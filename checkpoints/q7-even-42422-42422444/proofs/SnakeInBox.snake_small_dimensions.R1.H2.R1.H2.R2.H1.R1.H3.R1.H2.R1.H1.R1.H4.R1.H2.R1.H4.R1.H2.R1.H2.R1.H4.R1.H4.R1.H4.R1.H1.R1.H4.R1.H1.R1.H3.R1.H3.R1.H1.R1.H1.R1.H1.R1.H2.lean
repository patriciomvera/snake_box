import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10201530468) (lf 90117) (lf 90117)) (node (lf 1053937981860438178) (lf 116554944118856) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027432081) (lf 1130525566220091472) (lf 14027432081) (lf 14027432081)) (lf 3260715)) (node (node (lf 112711552868493) (lf 864785694911365164) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 128650914381914) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451415) (lf 6789149493632830849036) (lf 69825364451415) (lf 69825364451415)) (lf 3490139)) (node (node (lf 7822122132367603810436) (lf 963869284760207412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11732696719620923932718) (lf 1103466581033435156) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 13503584176538449985582) (lf 882790193923620890) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 94566456066059)) (node (node (lf 14966841503) (lf 1053947873035026490) (lf 14966841503) (lf 14966841503)) (node (lf 58829174317131) (lf 134701180977188) (lf 58829174317131) (lf 58829174317131)) (node (lf 991329) (lf 111056580591664) (lf 991329) (lf 991329)) (lf 9329164408))) (node (node (node (lf 1335443) (lf 7527091322972686172188) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 128650914381896) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 738665108900970504) (lf 48933972254741) (lf 48933972254741)) (lf 3522869)) (node (node (lf 1695889) (lf 1053936877918961708) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 8456700006) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332689952801) (lf 8191264172823892541452) (lf 53332689952801) (lf 53332689952801)) (lf 3391851)) (node (node (lf 118209782210711) (lf 1008906378532044854) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953509409) (lf 137998775877654) (lf 35737953509409) (lf 35737953509409)) (node (lf 2056437) (lf 855768597501820954) (lf 2056437) (lf 2056437)) (lf 100064887291958)) (node (node (lf 12013854883) (lf 8456454202) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 1130534359494672422) (lf 1679437) (lf 1679437)) (lf 3211529) (lf 98966247866420))) (node (node (node (lf 10000343173) (lf 954848890963263516) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 112158642733132) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631447) (lf 666609713886167052) (lf 122609976631447) (lf 122609976631447)) (lf 3547567)) (node (node (lf 3422773267) (lf 819754095073476660) (lf 3422773267) (lf 3422773267)) (node (lf 11511308769138242404404) (lf 137997836484616) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 195719848542244) (lf 7453223277486374420500) (lf 195719848542244) (lf 195719848542244)) (lf 3449251)) (node (node (lf 1269787) (lf 954863182198407222) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 1130494776270176282) (lf 1728707) (lf 1728707)) (node (lf 2007221) (lf 6789149506826970382372) (lf 2007221) (lf 2007221)) (lf 1053947873035026443)) (node (node (lf 810742502000967812) (lf 105561572573248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132620) (lf 16442392624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3326223) (lf 10201579578))) (node (node (node (lf 83572548509828) (lf 819749694074175532) (lf 83572548509828) (lf 83572548509828)) (node (lf 3959873587) (lf 117655797973078) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565960) (lf 6272586616372495335436) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211601)) (node (node (lf 99516071190675) (lf 864790092555223092) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414162721943142426) (lf 1130484879725854732) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224444023324234498218) (lf 6272631657866327261206) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 10201686106)) (node (node (lf 1279039888305635348) (lf 100064014581814) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 954875284410613892) (lf 138001460477984) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056381) (lf 7674674288259443916838) (lf 2056381) (lf 2056381)) (lf 8053800971)) (node (node (lf 12416491657) (lf 105561572720704) (lf 12416491657) (lf 12416491657)) (node (lf 16040714443) (lf 138001460691006) (lf 16040714443) (lf 16040714443)) (lf 3490077) (lf 116558433910868)))) (node (node (node (node (lf 286731) (lf 128653061980266) (lf 286731) (lf 286731)) (node (lf 1053937981793255562) (lf 117654455763016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839167571) (lf 1130534363252768862) (lf 5839167571) (lf 5839167571)) (lf 3457325)) (node (node (lf 112711552966797) (lf 94566456295468) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 123153758847072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12913288357382577635406) (lf 765688908372852748) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3277151)) (node (node (lf 7822230220957885309060) (lf 1008905281033994292) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864796144030826654) (lf 1130493676355878932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1958125) (lf 6789149501329412243482) (lf 1958125) (lf 1958125)) (lf 1008905281906409524)) (node (node (lf 158336117121052) (lf 8456306746) (lf 158336117121052) (lf 158336117121052)) (node (lf 58829979607107) (lf 1130496976098770982) (lf 58829979607107) (lf 58829979607107)) (node (lf 3187075) (lf 882806687940509752) (lf 3187075) (lf 3187075)) (lf 85772108496924))) (node (node (node (lf 1089541) (lf 918820090991296540) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674252) (lf 954875279644983372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1531272257522401300) (lf 765686709349597192) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227961)) (node (node (lf 1433759) (lf 1008900882987483180) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 1103463281693196296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709958095056) (lf 6272586620770541846548) (lf 123709958095056) (lf 123709958095056)) (lf 3162479)) (node (node (lf 963870386419859607) (lf 100063611666486) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 106115624304824) (lf 137998776008726) (lf 106115624304824) (lf 106115624304824)) (node (lf 2056439) (lf 90165859352608) (lf 2056439) (lf 2056439)) (lf 123154631229498)) (node (node (lf 1351717) (lf 8456536122) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1130507971483648042) (lf 44535388872717) (lf 44535388872717)) (lf 3326217) (lf 98966248079412))) (node (node (node (lf 11074117765) (lf 85769960767516) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 963886876946251860) (lf 16040452267) (lf 16040452267)) (node (lf 16577650839) (lf 7453151215494289850380) (lf 16577650839) (lf 16577650839)) (lf 3408201)) (node (node (lf 12013707411) (lf 864790088797077556) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 1103489669972656136) (lf 101717107974297) (lf 101717107974297)) (node (lf 13208400242012121219110) (lf 765693306419363860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075)) (node (node (lf 10404368996933625331722) (lf 7822338321638029361206) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1613893) (lf 1130507970409906202) (lf 1613893) (lf 1613893)) (node (lf 8121147447) (lf 936838887815643172) (lf 8121147447) (lf 8121147447)) (lf 105562445430848)) (node (node (lf 1324114368627269666) (lf 918839885153534016) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5436465227) (lf 1103486374658949176) (lf 5436465227) (lf 5436465227)) (lf 3162391) (lf 105563317846080))) (node (node (node (lf 614411) (lf 819749698637578284) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 117655798054998) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224209946) (lf 693631314334793740) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375445)) (node (node (lf 117110136283283) (lf 1008905279020531764) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 1130493675819008012) (lf 12685058221) (lf 12685058221)) (node (lf 1941739) (lf 747680007421476886) (lf 1941739) (lf 1941739)) (lf 10201579531)) (node (node (lf 103914386137229) (lf 100064014663734) (lf 103914386137229) (lf 103914386137229)) (node (lf 1753282) (lf 138003608223776) (lf 1753282) (lf 1753282)) (node (lf 1941725) (lf 7231979452087373643814) (lf 1941725) (lf 1941725)) (lf 123154631426144)) (node (node (lf 101166211170440) (lf 105561572802624) (lf 101166211170440) (lf 101166211170440)) (node (lf 1712209) (lf 1130514570298343492) (lf 1712209) (lf 1712209)) (lf 3244321) (lf 117657945456726)))) (node (node (node (node (lf 9518817198302440800260) (lf 7084324429206577840156) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 24741897609229) (lf 8456454216) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 630578717843881992) (lf 5839151123) (lf 5839151123)) (lf 3244337)) (node (node (lf 7527046286980976582794) (lf 918828890439909420) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638441930775) (lf 1053965466563592288) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008928926440472734) (lf 999876089398820876) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391845)) (node (node (lf 152837888065559) (lf 98964503052340) (lf 152837888065559) (lf 152837888065559)) (node (lf 864796144030826654) (lf 1103483073708097556) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 974947) (lf 8191120065332397817882) (lf 974947) (lf 974947)) (lf 100064886734902)) (node (node (lf 2617548835) (lf 112158642372666) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1130507971215212582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3252619) (lf 882809986475393086) (lf 3252619) (lf 3252619)) (lf 963864888458526764))) (node (node (node (lf 4630585349) (lf 864776896402423836) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 1008918473562914892) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364884) (lf 882780299661443080) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3440955)) (node (node (lf 9731940489) (lf 94566456541228) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 1103466580228128776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101296848) (lf 7453178241490100633620) (lf 15101296848) (lf 15101296848)) (lf 3359091)) (node (node (lf 101715094462601) (lf 7896071254737473241142) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953551032) (lf 1103489670912180246) (lf 12953551032) (lf 12953551032)) (node (lf 2056419) (lf 5905973280) (lf 2056419) (lf 2056419)) (lf 8456192011)) (node (node (lf 10773132750418740527108) (lf 128651317035066) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082885) (lf 1130525563669954602) (lf 114912724082885) (lf 114912724082885)) (lf 3260685) (lf 100065759494198))) (node (node (node (lf 13221798021) (lf 85770363502620) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 1008922872817385556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882133) (lf 8781316788803793485836) (lf 66526426882133) (lf 66526426882133)) (lf 3293515)) (node (node (lf 14161207443) (lf 7527136372163099492404) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 1130517864806744072) (lf 12953526453) (lf 12953526453)) (node (lf 58830516477995) (lf 828743701202665492) (lf 58830516477995) (lf 58830516477995)) (lf 3408255)) (node (node (lf 86871888846986) (lf 918834387998048310) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042086981) (lf 1130517866014703642) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798679) (lf 855774095059959844) (lf 7986798679) (lf 7986798679)) (lf 112159515148364)) (node (node (lf 12282355879) (lf 954868680830386240) (lf 12282355879) (lf 12282355879)) (node (lf 7449731147) (lf 1103496270263746616) (lf 7449731147) (lf 7449731147)) (lf 3293463) (lf 10201366600))) (node (node (node (lf 1663115) (lf 94566053527596) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 117656200872022) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 855760899175350284) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 99516071190661) (lf 918833288083767348) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 1130507969470382092) (lf 1564735) (lf 1564735)) (node (lf 1941677) (lf 855766398478565398) (lf 1941677) (lf 1941677)) (lf 85771235835932)) (node (node (lf 990895282651873420) (lf 1053942376819408950) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120437257) (lf 134701180649508) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735135) (lf 7231979454286396899370) (lf 8523735135) (lf 8523735135)) (lf 9329115236)) (node (node (lf 58827831877675) (lf 1053947874377547840) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513254010252525640) (lf 1103512763743715396) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 3162407) (lf 117657945702486)))) (node (node (node (node (lf 1597573) (lf 6715425576528734748700) (lf 1597573) (lf 1597573)) (node (lf 1351106279510409228) (lf 8053882952) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134467) (lf 666607517547266056) (lf 14430134467) (lf 14430134467)) (lf 3391797)) (node (node (lf 148439304617994) (lf 954857687056285740) (lf 148439304617994) (lf 148439304617994)) (node (lf 93696104730989123407855638) (lf 128651317035108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609909481630) (lf 855760900920426508) (lf 122609909481630) (lf 122609909481630)) (lf 3539301)) (node (node (lf 100615985504407) (lf 864791188308705334) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356228129) (lf 1130517865612050452) (lf 35738356228129) (lf 35738356228129)) (node (lf 811059) (lf 7453313352777456877594) (lf 811059) (lf 811059)) (lf 100064886997046)) (node (node (lf 11476967587) (lf 123151745499194) (lf 11476967587) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 1130517866820010022) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3318163) (lf 1071967769371279434) (lf 3318163) (lf 3318163)) (lf 98966247522356))) (node (node (node (lf 2483200005) (lf 864776898818342940) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 112158642569292) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 666609712812425228) (lf 1761367) (lf 1761367)) (lf 3244351)) (node (node (lf 1204243) (lf 7822239241346715402292) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 1103472077786349576) (lf 66524279136309) (lf 66524279136309)) (node (lf 15772442819) (lf 855765297221861396) (lf 15772442819) (lf 15772442819)) (lf 3539315)) (node (node (lf 101165338640532) (lf 864791190858891318) (lf 101165338640532) (lf 101165338640532)) (node (lf 13624713411) (lf 1130525562327777302) (lf 13624713411) (lf 13624713411)) (node (lf 1859763) (lf 104459510726688) (lf 1859763) (lf 1859763)) (lf 105562445135936)) (node (node (lf 12148121765) (lf 963875879145504832) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323533) (lf 138001460478000) (lf 130306155323533) (lf 130306155323533)) (lf 3211535) (lf 105563317338170))) (node (node (node (lf 145140366778372) (lf 1053928083168247836) (lf 145140366778372) (lf 145140366778372)) (node (lf 167130062790702) (lf 116556286443604) (lf 167130062790702) (lf 167130062790702)) (node (lf 53332287332425) (lf 675616913140924428) (lf 53332287332425) (lf 53332287332425)) (lf 3457357)) (node (node (lf 1220629) (lf 8265006135112823734324) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1130525561388253192) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407411962059) (lf 909808494495481876) (lf 131407411962059) (lf 131407411962059)) (lf 98966248185908)) (node (node (lf 18143888236565) (lf 954863185017077814) (lf 18143888236565) (lf 18143888236565)) (node (lf 116561924366530) (lf 137999849668640) (lf 116561924366530) (lf 116561924366530)) (node (lf 1693419988264353848) (lf 828753594659766310) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 116557561659476)) (node (node (lf 1368229) (lf 963875881427320896) (lf 1368229) (lf 1368229)) (node (lf 14966989007) (lf 1103489673596534846) (lf 14966989007) (lf 14966989007)) (lf 3244315) (lf 112160387399756))) (node (node (node (lf 9887797112474035109892) (lf 7896071249239915102252) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1387139475112869908) (lf 8456536154) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1826911) (lf 7453223273088327909388) (lf 1826911) (lf 1826911)) (lf 3178841)) (node (node (lf 117108525670533) (lf 954862083894837300) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956087) (lf 134699570364428) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076833871) (lf 765696601867157530) (lf 61030076833871) (lf 61030076833871)) (lf 94567328858156)) (node (node (lf 12819095707) (lf 105559156588602) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061188648968) (lf 1130507971080994852) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 14093884494345342271550) (lf 101160975794224) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 128652189565034)) (node (node (lf 90068884532267569981440010) (lf 112158239719496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448525) (lf 138002265997386) (lf 14027448525) (lf 14027448525)) (lf 3309863) (lf 10201530458))))) (node (node (node (node (node (lf 155653) (lf 10201579620) (lf 155653) (lf 155653)) (node (lf 8633859947400709554314) (lf 116556286296136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206673) (lf 1130534362313244752) (lf 15101206673) (lf 15101206673)) (lf 3309867)) (node (node (lf 95118293049477) (lf 954857684640268332) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 128651317035098) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364451407) (lf 747674509863337996) (lf 69825364451407) (lf 69825364451407)) (lf 3539291)) (node (node (lf 7822230220957885309074) (lf 98964100300852) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11732696719620923899950) (lf 1130488178797658132) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 16040943823) (lf 84668301180954) (lf 16040943823) (lf 16040943823)) (lf 94567329153068)) (node (node (lf 999903581552459926) (lf 105561169854522) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 50032947060803) (lf 1103503965503078436) (lf 50032947060803) (lf 50032947060803)) (node (lf 991297) (lf 122052099637296) (lf 991297) (lf 991297)) (lf 85772107989020))) (node (node (node (lf 1597587) (lf 819740902141902876) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 8456699976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531272257522516036) (lf 738665111585325064) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3359031)) (node (node (lf 1302667) (lf 94566053789740) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 128651317149802) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338081) (lf 675621313871790100) (lf 6510338081) (lf 6510338081)) (lf 3441003)) (node (node (lf 819742003801809042) (lf 100062269489206) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4362543153) (lf 1130493676490096662) (lf 4362543153) (lf 4362543153)) (node (lf 2007267) (lf 882790195266093082) (lf 2007267) (lf 2007267)) (lf 105557411708939)) (node (node (lf 15235080355) (lf 123153356161082) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 138000118186026) (lf 44535388921925) (lf 44535388921925)) (lf 3227913) (lf 98966247882804))) (node (node (node (lf 11074084997) (lf 954848891365916700) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 8265105231896812109908) (lf 7449600047) (lf 7449600047)) (node (lf 16577716439) (lf 6789068428839538032652) (lf 16577716439) (lf 16577716439)) (lf 3195205)) (node (node (lf 5570256915) (lf 8633895980591412068404) (lf 5570256915) (lf 5570256915)) (node (lf 1405189058732695606) (lf 1103483072902791176) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1603336999258325028) (lf 738671708655091732) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473785)) (node (node (lf 32437539397651) (lf 1008906378532159542) (lf 32437539397651) (lf 32437539397651)) (node (lf 1859779) (lf 1130496975293464602) (lf 1859779) (lf 1859779)) (node (lf 8523817079) (lf 6789167521225479897124) (lf 8523817079) (lf 8523817079)) (lf 105561169854475)) (node (node (lf 1368103) (lf 7822338327135587500096) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 134705073340464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3178773) (lf 963875883574804544))) (node (node (node (lf 106507) (lf 7084369473998944649260) (lf 106507) (lf 106507)) (node (lf 3959840803) (lf 117656200626262) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 6789095450437302304780) (lf 52232909840411) (lf 52232909840411)) (lf 3244369)) (node (node (lf 117108257235091) (lf 864790092957876276) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559221) (lf 1130485979237498892) (lf 12953559221) (lf 12953559221)) (node (lf 9224444023324234301610) (lf 738672805482364950) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 123155503644683)) (node (node (lf 1279039888305635340) (lf 1008906380142968886) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 116561924366468) (lf 134703328296992) (lf 116561924366468) (lf 116561924366468)) (node (lf 2007277) (lf 828753596807315494) (lf 2007277) (lf 2007277)) (lf 9329115226)) (node (node (lf 1515685) (lf 1008911877701107776) (lf 1515685) (lf 1515685)) (node (lf 1827023) (lf 1130525565012131902) (lf 1827023) (lf 1827023)) (lf 3522845) (lf 116558433927252)))) (node (node (node (node (lf 286739) (lf 128653062029418) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 117655797940296) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 5460866824533992112136) (lf 6107603027) (lf 6107603027)) (lf 3522861)) (node (node (lf 6346382602072256233604) (lf 7822338316140471222316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857885867424645268) (lf 123153356210272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025162959) (lf 8191120057635816423436) (lf 123710025162959) (lf 123710025162959)) (lf 3318163)) (node (node (lf 1237015) (lf 98964100382772) (lf 1237015) (lf 1237015)) (node (lf 105565935550638) (lf 1130494775867523092) (lf 105565935550638) (lf 105565935550638)) (node (lf 1958097) (lf 747682206444732442) (lf 1958097) (lf 1958097)) (lf 98964099989515)) (node (node (lf 1297089473536073756) (lf 954875276826345530) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 99739700883462732043010058) (lf 137999849750566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3195139) (lf 936849883469054008) (lf 3195139) (lf 3195139)) (lf 85772108546076))) (node (node (node (lf 872488965) (lf 85767947239452) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 963882478899740748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 828737104132898824) (lf 117112149942421) (lf 117112149942421)) (lf 3277113)) (node (node (lf 1695903) (lf 94566053871660) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 1130484879457419272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101313244) (lf 693635709696950292) (lf 15101313244) (lf 15101313244)) (lf 3244399)) (node (node (lf 963870386419851410) (lf 100064014319670) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115624304824) (lf 1103483073842315286) (lf 106115624304824) (lf 106115624304824)) (node (lf 2023651) (lf 828753594659684384) (lf 2023651) (lf 2023651)) (lf 128652189450298)) (node (node (lf 55528894275619) (lf 8053899322) (lf 55528894275619) (lf 55528894275619)) (node (lf 1495239061920104516) (lf 1130511270018580522) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3178765) (lf 100065759150134))) (node (node (node (lf 13221601413) (lf 1008892086491807772) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 116556286345300) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951382) (lf 7674512144379207122956) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457353)) (node (node (lf 14161191059) (lf 98964100038708) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1103492968507588616) (lf 12953526455) (lf 12953526455)) (node (lf 1612353544697692198) (lf 909808493555744788) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3219847)) (node (node (lf 10404369013426366930954) (lf 8265060179407863906358) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 46734412161093) (lf 1103489671180615706) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523800679) (lf 90165859450916) (lf 8523800679) (lf 8523800679)) (lf 123151745351691)) (node (node (lf 1324114369164197927) (lf 918839885556187200) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 6376005711) (lf 1130507972423172152) (lf 6376005711) (lf 6376005711)) (lf 3211543) (lf 116558433779784))) (node (node (node (lf 1155211) (lf 864785690750566444) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 117656200708182) (lf 12148170899) (lf 12148170899)) (node (lf 1558295504352788506) (lf 738667307118886924) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391829)) (node (node (lf 86321931657349) (lf 98964100153396) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685058205) (lf 1130494775330652172) (lf 12685058205) (lf 12685058205)) (node (lf 15906726093) (lf 765694403246637078) (lf 15906726093) (lf 15906726093)) (lf 819740903416971292)) (node (node (lf 846763051944411276) (lf 100063612026934) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1753294) (lf 138004682096672) (lf 1753294) (lf 1753294)) (node (lf 1941693) (lf 828755793683021866) (lf 1941693) (lf 1941693)) (lf 123153758814219)) (node (node (lf 1400875) (lf 105561170165824) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1103496271069052996) (lf 53331750412361) (lf 53331750412361)) (lf 3277089) (lf 1008923974476496982)))) (node (node (node (node (lf 1138821) (lf 8633850931400998748188) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 123152013983816) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 630578720528236552) (lf 14430150867) (lf 14430150867)) (lf 3260721)) (node (node (lf 7527046286980775231620) (lf 8265096202707324796972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 123153759010912) (lf 31339772698647) (lf 31339772698647)) (node (lf 123160269340830) (lf 7010591487311040937996) (lf 123160269340830) (lf 123160269340830)) (lf 3424613)) (node (node (lf 1252047979033059346) (lf 1053941276905127988) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105015575691422) (lf 1130507970007253012) (lf 105015575691422) (lf 105015575691422)) (node (lf 974931) (lf 84668301312026) (lf 974931) (lf 974931)) (lf 864791188308672523)) (node (node (lf 2885984291) (lf 116554944118842) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1103489671985922086) (lf 113813212455107) (lf 113813212455107)) (node (lf 3260675) (lf 8781532989073698357310) (lf 3260675) (lf 3260675)) (lf 94568201519148))) (node (node (node (lf 1409392645) (lf 864776897073512476) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 1008918474770874444) (lf 3288719399) (lf 3288719399)) (node (lf 1098995421161226388) (lf 909801897425715208) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473723)) (node (node (lf 14026940557) (lf 1053936878858616876) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 1130488177992351752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 693635712381304852) (lf 6913040483) (lf 6913040483)) (lf 3391859)) (node (node (lf 101715094446217) (lf 864791190053584950) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 1130514567211335702) (lf 1597507) (lf 1597507)) (node (lf 2056403) (lf 855785088431357984) (lf 2056403) (lf 2056403)) (lf 9329164346)) (node (node (lf 11611185315) (lf 8456699962) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 1130534359763107882) (lf 114912724082829) (lf 114912724082829)) (lf 3293453) (lf 1053942378564239414))) (node (node (node (lf 1122313) (lf 85769960865820) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430828) (lf 1008922873220038740) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53332287348809) (lf 5682272791614206427148) (lf 53332287348809) (lf 53332287348809)) (lf 3342667)) (node (node (lf 12013756563) (lf 7822284277342989189172) (lf 12013756563) (lf 12013756563)) (node (lf 106115288703129) (lf 134699301928968) (lf 106115288703129) (lf 106115288703129)) (node (lf 1630363545429098570) (lf 855765298966937620) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473791)) (node (node (lf 85772310036618) (lf 8265096208204882935862) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926090784102505085681668) (lf 1130525562596212762) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577650871) (lf 882795692824231972) (lf 16577650871) (lf 16577650871)) (lf 112159515197516)) (node (node (lf 100067236438178) (lf 954868682172563520) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449862223) (lf 134702523154488) (lf 7449862223) (lf 7449862223)) (lf 3326231) (lf 10201530440))) (node (node (node (lf 1155085) (lf 94566456180780) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 123153356161114) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832804045) (lf 882782497342226444) (lf 14832804045) (lf 14832804045)) (lf 3539285)) (node (node (lf 117108257235077) (lf 918833288486420532) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244535) (lf 1103489670241091596) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906480301) (lf 882787996242837526) (lf 15906480301) (lf 15906480301)) (lf 1008892087766876188)) (node (node (lf 8117414155484147122316) (lf 100064014827574) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166948361) (lf 137999715532836) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735103) (lf 855777393594843178) (lf 8523735103) (lf 8523735103)) (lf 8456536075)) (node (node (lf 58827831894059) (lf 105561572966464) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513262256791076940) (lf 1130534361507938372) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 3211559) (lf 117657945751638)))) (node (node (node (node (lf 1204363) (lf 810733702887145500) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 8456536136) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134419) (lf 675614716802023432) (lf 14430134419) (lf 14430134419)) (lf 3424565)) (node (node (lf 1187979) (lf 954857687458938924) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 8456700004) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 7453367388276404027404) (lf 1843297) (lf 1843297)) (lf 3359079)) (node (node (lf 118208171548823) (lf 918834384642457654) (lf 118208171548823) (lf 118208171548823)) (node (lf 35738356162593) (lf 134700107235348) (lf 35738356162593) (lf 35738356162593)) (node (lf 679987) (lf 828746999737548826) (lf 679987) (lf 679987)) (lf 1008906381418037302)) (node (node (lf 12013838499) (lf 6845841466) (lf 12013838499) (lf 12013838499)) (node (lf 1053955576194228362) (lf 134701315194918) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 3350935) (lf 864790094702706740))) (node (node (node (lf 4630683653) (lf 85769960620060) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 112158239932492) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 6051198665889813790732) (lf 52232775720983) (lf 52232775720983)) (lf 3277119)) (node (node (lf 1543675923) (lf 7896026217641687826484) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 1130494775062216712) (lf 66524816023607) (lf 66524816023607)) (node (lf 15772442787) (lf 882786895388737556) (lf 15772442787) (lf 15772442787)) (lf 3252619)) (node (node (lf 828746454143238280) (lf 8633941017687197483062) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161584323) (lf 1130534358420930582) (lf 14161584323) (lf 14161584323)) (node (lf 1728691) (lf 107758045659168) (lf 1728691) (lf 1728691)) (lf 1008911876090232843)) (node (node (lf 11611185285) (lf 1008911876090298432) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898132676) (lf 134703328297008) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3244303) (lf 116558433779770))) (node (node (node (lf 17717329929) (lf 85770363666460) (lf 17717329929) (lf 17717329929)) (node (lf 1466419) (lf 116556689096788) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 675616915825278988) (lf 66526963769429) (lf 66526963769429)) (lf 3490125)) (node (node (lf 46732801187861) (lf 864790091213045812) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 1103512759717183496) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407411962027) (lf 1071938082557329428) (lf 131407411962027) (lf 131407411962027)) (lf 100065759813686)) (node (node (lf 18143888236557) (lf 963870383869182006) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 138000118136864) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056427) (lf 7010591501604692099110) (lf 2056427) (lf 2056427)) (lf 116557561708628)) (node (node (lf 12416508041) (lf 963875881829974080) (lf 12416508041) (lf 12416508041)) (node (lf 16040730831) (lf 1130511271360757822) (lf 16040730831) (lf 16040730831)) (lf 3277083) (lf 112160387563596))) (node (node (node (lf 9887797121270128132100) (lf 864785692495446060) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1387137825643986964) (lf 128649974825050) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 7674584201973245181964) (lf 53332690034775) (lf 53332690034775)) (lf 3359067)) (node (node (lf 117110136348821) (lf 954862085102796852) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576148527) (lf 1103503963892465676) (lf 34638576148527) (lf 34638576148527)) (node (lf 69826438324303) (lf 84665616826394) (lf 69826438324303) (lf 69826438324303)) (lf 1053936880133685292)) (node (node (lf 14966579355) (lf 1008911876090232890) (lf 14966579355) (lf 14966579355)) (node (lf 12101460473106039078920) (lf 1103489671851704356) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1040505) (lf 882809985133166640) (lf 1040505) (lf 1040505)) (lf 128651317035019)) (node (node (lf 129204361732267) (lf 112158642372680) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206735) (lf 1130525565817438282) (lf 15101206735) (lf 15101206735)) (lf 3162411) (lf 10201579610))))) (node (node (node (node (node (lf 286725) (lf 10201530470) (lf 286725) (lf 286725)) (node (lf 1053937981860438154) (lf 116556688949320) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1008921229322190992) (lf 134705073340504) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326251)) (node (node (lf 112710479093893) (lf 1008900880974020652) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 8456699994) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12913153249393756520526) (lf 6789167508031340363788) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3162463)) (node (node (lf 7822230218758660702340) (lf 98964502954036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115691372719) (lf 137998641659924) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040943791) (lf 6272631660065350516762) (lf 16040943791) (lf 16040943791)) (lf 819754097556504628)) (node (node (lf 53330676293661) (lf 105561572507706) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 1130525563267301412) (lf 58829979623499) (lf 58829979623499)) (node (lf 794689) (lf 7231979461982978293816) (lf 794689) (lf 794689)) (lf 85772108333084))) (node (node (node (lf 1597603) (lf 819740902544556060) (lf 1597603) (lf 1597603)) (node (lf 1062952877763674276) (lf 8265096220299510841420) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1531272257522515988) (lf 6789149491433807593480) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3424567)) (node (node (lf 1433739) (lf 94566456442924) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 1103458883646619656) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287299617) (lf 693635708623208468) (lf 53332287299617) (lf 53332287299617)) (lf 3457387)) (node (node (lf 963857191877664914) (lf 100062403706934) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362477601) (lf 1130494776001740822) (lf 4362477601) (lf 4362477601)) (node (lf 2007251) (lf 909811793030365210) (lf 2007251) (lf 2007251)) (lf 105562444922938)) (node (node (lf 12013887651) (lf 123153758814266) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1103483075184492586) (lf 44535388921869) (lf 44535388921869)) (lf 3260681) (lf 1053941279052611636))) (node (node (node (lf 13221568645) (lf 963856090218020892) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 963886875201421396) (lf 11745452199) (lf 11745452199)) (node (lf 14967038103) (lf 7010429357724455305228) (lf 14967038103) (lf 14967038103)) (lf 3227973)) (node (node (lf 10134659219) (lf 819754096281436212) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 1130504670667014152) (lf 106115288719541) (lf 106115288719541)) (node (lf 195719848296484) (lf 6789149498030877360148) (lf 195719848296484) (lf 195719848296484)) (lf 3506553)) (node (node (lf 50031738724379) (lf 100063611781174) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 137999044444186) (lf 14161633475) (lf 14161633475)) (node (lf 8121147495) (lf 7674611236765148987428) (lf 8121147495) (lf 8121147495)) (lf 105562445381696)) (node (node (lf 56628540203047) (lf 8265060184905422045248) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898083468) (lf 138003608223792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3195157) (lf 105563317551168))) (node (node (node (lf 221195) (lf 8633895976193365557292) (lf 221195) (lf 221195)) (node (lf 3959840787) (lf 1008923972329013334) (lf 3959840787) (lf 3959840787)) (node (lf 1558297154224275530) (lf 7010456379322219577356) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260753)) (node (node (lf 99516339626131) (lf 954862082686779444) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559213) (lf 1130488178260787212) (lf 12953559213) (lf 12953559213)) (node (lf 9224435015574619766954) (lf 738672808166719510) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 10201686116)) (node (node (lf 1279038238836817932) (lf 1008906380545622070) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14362984642) (lf 138002265882656) (lf 14362984642) (lf 14362984642)) (node (lf 2007261) (lf 8191183122324250886182) (lf 2007261) (lf 2007261)) (lf 9329164378)) (node (node (lf 1351817) (lf 1008911878103760960) (lf 1351817) (lf 1351817)) (node (lf 1958095) (lf 1130534361105285182) (lf 1958095) (lf 1958095)) (lf 3178785) (lf 116558434074708)))) (node (node (node (node (lf 548883) (lf 10201579640) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 117656200593480) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 6051162634893771505672) (lf 6107619411) (lf 6107619411)) (lf 3178801)) (node (node (lf 7526974222789667537028) (lf 8633995055385167888428) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 123153758863456) (lf 1499191) (lf 1499191)) (node (lf 123710025162911) (lf 882782497342357516) (lf 123710025162911) (lf 123710025162911)) (lf 3514795)) (node (node (lf 152835740327954) (lf 98964503035956) (lf 152835740327954) (lf 152835740327954)) (node (lf 105565935550622) (lf 1130496974890811412) (lf 105565935550622) (lf 105565935550622)) (node (lf 1941713) (lf 6789167515727921758234) (lf 1941713) (lf 1941713)) (lf 98965375615028)) (node (node (lf 158336117375009) (lf 112156226453562) (lf 158336117375009) (lf 158336117375009)) (node (lf 99740291179273090748661770) (lf 1103483074916057126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3219847) (lf 999900278654959672) (lf 3219847) (lf 3219847)) (lf 94568201125932))) (node (node (node (lf 1409359877) (lf 85769960505372) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 112158239834188) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510330671253) (lf 7231979435594699227144) (lf 121510330671253) (lf 121510330671253)) (lf 3359035)) (node (node (lf 1695919) (lf 94566456524844) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 1103464381204840456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095056) (lf 7010456383720266088468) (lf 123709958095056) (lf 123709958095056)) (lf 3285391)) (node (node (lf 84122774184073) (lf 7527136373262611120182) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953567420) (lf 1130504671606538262) (lf 12953567420) (lf 12953567420)) (node (lf 2023635) (lf 91265370996768) (lf 2023635) (lf 2023635)) (lf 8053538827)) (node (node (lf 55528894341157) (lf 8456552506) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495237412451287052) (lf 1130514568553513002) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3195149) (lf 864791194214334518))) (node (node (node (lf 11074183301) (lf 1008892086894460956) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 116556688998484) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 666609716570521612) (lf 53332287348821) (lf 53332287348821)) (lf 3490121)) (node (node (lf 10403111059) (lf 98964502691892) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719513) (lf 1130514566271811592) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925227) (lf 81369766428692) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 10404369013426299748362) (lf 918834386387435574) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 55530505183301) (lf 1130511268944838682) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523800663) (lf 7010591500505180471332) (lf 8523800663) (lf 8523800663)) (lf 9329115208)) (node (node (lf 10847144912193109418018) (lf 7896161332227578953792) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449747535) (lf 1103489673193881656) (lf 7449747535) (lf 7449747535)) (lf 3227927) (lf 117657945423944))) (node (node (node (lf 1269899) (lf 94564040261676) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 117655798071382) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 765688905285763084) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 99516339658901) (lf 98964502806580) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992669) (lf 1130496974353940492) (lf 12684992669) (lf 12684992669)) (node (lf 15906726061) (lf 82469278056470) (lf 15906726061) (lf 15906726061)) (lf 85771235573788)) (node (node (lf 990878240020267148) (lf 100064014680118) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14362984642) (lf 1130494776941264932) (lf 14362984642) (lf 14362984642)) (node (lf 1810621) (lf 93464394334250) (lf 1810621) (lf 1810621)) (lf 123154631475296)) (node (node (lf 32438747504683) (lf 105561572819008) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750395977) (lf 134703328460868) (lf 53331750395977) (lf 53331750395977)) (lf 3293473) (lf 117657945538646)))) (node (node (node (node (lf 1204357) (lf 774704905868115996) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458404) (lf 123153356161096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916739) (lf 8190984947447971807240) (lf 14295916739) (lf 14295916739)) (lf 3309873)) (node (node (lf 385035) (lf 954857685714108460) (lf 385035) (lf 385035)) (node (lf 34638307581975) (lf 8053899364) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269275294) (lf 828739303156154380) (lf 123160269275294) (lf 123160269275294)) (lf 3457381)) (node (node (lf 100615582834835) (lf 1053941277307781172) (lf 100615582834835) (lf 100615582834835)) (node (lf 1581121) (lf 1103489670777962516) (lf 1581121) (lf 1581121)) (node (lf 974899) (lf 7010591495007622332442) (lf 974899) (lf 974899)) (lf 864791193341919286)) (node (node (lf 2886000675) (lf 116556286296122) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 1130511269750145062) (lf 129206375243971) (lf 129206375243971)) (node (lf 3285391) (lf 909831584239665214) (lf 3285391) (lf 3285391)) (lf 94568201568300))) (node (node (node (lf 2483134469) (lf 8633941003393546321948) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 1008918475173527628) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 5534689831825006821388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506491)) (node (node (lf 14026940553) (lf 1053936879261270060) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 134699301470216) (lf 1515577) (lf 1515577)) (node (lf 7181475939) (lf 738671705165398036) (lf 7181475939) (lf 7181475939)) (lf 3424627)) (node (node (lf 828746454143238280) (lf 8265006136212335362102) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5033730115) (lf 1130517865746268182) (lf 5033730115) (lf 5033730115)) (node (lf 2056371) (lf 101160975794208) (lf 2056371) (lf 2056371)) (lf 918839886428602432)) (node (node (lf 12148056227) (lf 918839882200711232) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 134702522892336) (lf 112713566560397) (lf 112713566560397)) (lf 3326221) (lf 100065759658038))) (node (node (node (lf 17716813828) (lf 85770363519004) (lf 17716813828) (lf 17716813828)) (node (lf 1369129474381430828) (lf 116556286427220) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 66526963769431) (lf 6051207673089068548108) (lf 66526963769431) (lf 66526963769431)) (lf 3375437)) (node (node (lf 14161240211) (lf 7896071253637961613364) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 137997836812296) (lf 12416622745) (lf 12416622745)) (node (lf 1630363545429098538) (lf 882786896731209748) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85772108652572)) (node (node (lf 86871821664394) (lf 954863183406465078) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289283) (lf 1130534358689366042) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121147449) (lf 6789167522324991524902) (lf 8121147449) (lf 8121147449)) (lf 1008922874092453972)) (node (node (lf 12416508069) (lf 954868682575216704) (lf 12416508069) (lf 12416508069)) (node (lf 14027448523) (lf 1130525564609478712) (lf 14027448523) (lf 14027448523)) (lf 3162395) (lf 10201579592))) (node (node (node (lf 42334217805837) (lf 7527136367765052981292) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 123153758814298) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803997) (lf 76971719786508) (lf 14832803997) (lf 14832803997)) (lf 3359063)) (node (node (lf 117110136316053) (lf 7896161325630509187124) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356244527) (lf 1130514566540247052) (lf 35738356244527) (lf 35738356244527)) (node (lf 1957999) (lf 909809594007109654) (lf 1957999) (lf 1957999)) (lf 85771236081692)) (node (node (lf 990895282651824268) (lf 918839882200645690) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 48933703852041) (lf 1103483074781839396) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523604031) (lf 8781505956480817807402) (lf 8523604031) (lf 8523604031)) (lf 9329115238)) (node (node (lf 90067113590792198824411146) (lf 112156226453576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513262256791076936) (lf 1130517869235929162) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3227943) (lf 123155503644762)))) (node (node (node (node (lf 1335435) (lf 810733703289798684) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8053899336) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 74772696530952) (lf 1744981) (lf 1744981)) (lf 3473717)) (node (node (lf 1302673) (lf 963864886311043116) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 128650914381926) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018385) (lf 882782498684698636) (lf 53332690018385) (lf 53332690018385)) (lf 3408231)) (node (node (lf 118209782161559) (lf 954863182198292534) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592305) (lf 1130534358286712852) (lf 4362592305) (lf 4362592305)) (node (lf 1666396739890462770) (lf 7231979445490303877146) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100063611633675)) (node (node (lf 15235063971) (lf 128649974726714) (lf 15235063971) (lf 15235063971)) (node (lf 1053954476615417994) (lf 137999850078246) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3383707) (lf 98966247637044))) (node (node (node (lf 4630814725) (lf 85770363273244) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 112158642585676) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856315822162) (lf 6124985642184786214924) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3350935)) (node (node (lf 1812111379) (lf 819754094268170292) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023605) (lf 1130496974085505032) (lf 66524816023605) (lf 66524816023605)) (node (lf 128658095751330) (lf 81369766297620) (lf 128658095751330) (lf 128658095751330)) (lf 3375481)) (node (node (lf 101165338640520) (lf 864791192066850870) (lf 101165338640520) (lf 101165338640520)) (node (lf 15235326147) (lf 137999044313114) (lf 15235326147) (lf 15235326147)) (node (lf 9224480056518695862450) (lf 111056580591648) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008911878976176192)) (node (node (lf 12148056197) (lf 105559827742784) (lf 12148056197) (lf 12148056197)) (node (lf 8117504253868195217548) (lf 138002265882672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3260687) (lf 128653061865530))) (node (node (node (lf 10268778629) (lf 810742498980167724) (lf 10268778629) (lf 10268778629)) (node (lf 3691421747) (lf 1053958869091172436) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 6051225687487578062860) (lf 66526426865737) (lf 66526426865737)) (lf 3539277)) (node (node (lf 10182836931262867980292) (lf 864790091347263540) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814629402) (lf 1130534357481406472) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407411765419) (lf 693636811892932630) (lf 131407411765419) (lf 131407411765419)) (lf 10201686074)) (node (node (lf 15944730714125) (lf 963870384271835190) (lf 15944730714125) (lf 15944730714125)) (node (lf 112163408068740) (lf 16844718112) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056429) (lf 7231952430489609371686) (lf 2056429) (lf 2056429)) (lf 117657073287254)) (node (node (lf 1515687) (lf 1008911876090445888) (lf 1515687) (lf 1515687)) (node (lf 1695947) (lf 1130514569895690302) (lf 1695947) (lf 1695947)) (lf 3440925) (lf 112160387612748))) (node (node (node (lf 95118293082253) (lf 8633941012189639344172) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387139475112755220) (lf 8053899354) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 69825498701915) (lf 738667310608580620) (lf 69825498701915) (lf 69825498701915)) (lf 3440987)) (node (node (lf 117110136283269) (lf 954862085505450036) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705591) (lf 1130525561656688652) (lf 69823216705591) (lf 69823216705591)) (node (lf 69826438291535) (lf 828746997589868570) (lf 69826438291535) (lf 69826438291535)) (lf 94566053412875)) (node (node (lf 12819095703) (lf 105559827677242) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 1130514568150859812) (lf 1663051) (lf 1663051)) (node (lf 1040481) (lf 104459510726704) (lf 1040481) (lf 1040481)) (lf 128652189614186)) (node (node (lf 129204227498147) (lf 963886874261880904) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206733) (lf 1130534361910591562) (lf 15101206733) (lf 15101206733)) (lf 3195179) (lf 123155503841376))))) (node (node (node (node (node (lf 155659) (lf 10201579622) (lf 155659) (lf 155659)) (node (lf 1053936882281627786) (lf 1008923970718318664) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 134706147213400) (lf 1728595) (lf 1728595)) (lf 3440941)) (node (node (lf 112711552835717) (lf 94566053642284) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 123153356193888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12913288357932668993614) (lf 7453250294686092181516) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3211615)) (node (node (lf 7822230220957683957892) (lf 1008905280631341108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691372703) (lf 1103472078591655956) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407344681134) (lf 738675004505620506) (lf 131407344681134) (lf 131407344681134)) (lf 864790093830291508)) (node (node (lf 158333969637404) (lf 8053653562) (lf 158333969637404) (lf 158333969637404)) (node (lf 58829979639883) (lf 1130534359360454692) (lf 58829979639883) (lf 58829979639883)) (node (lf 3162371) (lf 855785090176237624) (lf 3162371) (lf 3162371)) (lf 85772108349468))) (node (node (node (lf 873787397950750852) (lf 864776894657544220) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1062944631225090188) (lf 954875279242330188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531270608053633044) (lf 765686706665242632) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178809)) (node (node (lf 1695883) (lf 1008900882584829996) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 1130480481410842632) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025212113) (lf 6051225691885624573972) (lf 123710025212113) (lf 123710025212113)) (lf 3539307)) (node (node (lf 963870386017198226) (lf 1053942375476838454) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11806208975238511067168) (lf 1130496975025029142) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 2007219) (lf 1071941381092212762) (lf 2007219) (lf 2007219)) (lf 9328869434)) (node (node (lf 15235113123) (lf 8053882938) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 1130504672948715562) (lf 42336231399437) (lf 42336231399437)) (lf 3293449) (lf 98966248030260))) (node (node (node (lf 10000375941) (lf 963856090620674076) (lf 10000375941) (lf 10000375941)) (node (lf 12819226795) (lf 963886876543598676) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 7231790286609372577804) (lf 135804653068439) (lf 135804653068439)) (lf 3342661)) (node (node (lf 10403094675) (lf 819754096684089396) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 1130507969201946632) (lf 12416639157) (lf 12416639157)) (node (lf 1612353545167495266) (lf 7453250299084138692628) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3539321)) (node (node (lf 10404224881745549475850) (lf 100064014434358) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15235375299) (lf 1130504671874973722) (lf 15235375299) (lf 15235375299)) (node (lf 8121147479) (lf 765702102512386084) (lf 8121147479) (lf 8121147479)) (lf 105561572507659)) (node (node (lf 1324087980348203042) (lf 918839883811356736) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1695823) (lf 138004682096688) (lf 1695823) (lf 1695823)) (lf 3227925) (lf 105563317796928))) (node (node (node (lf 352267) (lf 819749698234925100) (lf 352267) (lf 352267)) (node (lf 12282405043) (lf 1008923972731666518) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275482) (lf 7231817308207136849932) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342673)) (node (node (lf 117108525670547) (lf 963869282075738164) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 137998104789004) (lf 12953559197) (lf 12953559197)) (node (lf 9224444022773874507946) (lf 6789149499130388987926) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 10201686136)) (node (node (lf 86322065875085) (lf 100063612010550) (lf 86322065875085) (lf 86322065875085)) (node (lf 1687746) (lf 16442392608) (lf 1687746) (lf 1687746)) (node (lf 2007229) (lf 8781478932684030279718) (lf 2007229) (lf 2007229)) (lf 123153356161035)) (node (node (lf 1515657) (lf 105561170149440) (lf 1515657) (lf 1515657)) (node (lf 16040845519) (lf 1103492972534120516) (lf 16040845519) (lf 16040845519)) (lf 3211553) (lf 116558434123860)))) (node (node (node (node (lf 548899) (lf 774704901707366428) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 8053801032) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 6272523563778688778248) (lf 5839151171) (lf 5839151171)) (lf 3211569)) (node (node (lf 7527046280383705464964) (lf 918828890037256236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930791) (lf 1053965466160939104) (lf 34638441930791) (lf 34638441930791)) (node (lf 123160269340878) (lf 76971719917580) (lf 123160269340878) (lf 123160269340878)) (lf 3375461)) (node (node (lf 152837887811602) (lf 98964100399156) (lf 152837887811602) (lf 152837887811602)) (node (lf 105565935485086) (lf 137998641790996) (lf 105565935485086) (lf 105565935485086)) (node (lf 15973843152) (lf 765696604954247194) (lf 15973843152) (lf 15973843152)) (lf 98964502642699)) (node (node (lf 1335331) (lf 1053954470104891450) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1130504672680280102) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3227907) (lf 7453367415764194721854) (lf 3227907) (lf 3227907)) (lf 954857689203769388))) (node (node (node (lf 2483101701) (lf 85770363158556) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1008918473428697164) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 855758701897170952) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3391803)) (node (node (lf 927837191354318986) (lf 94566053888044) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076626847213796245654) (lf 1130485978969063432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101313232) (lf 7231817312605183361044) (lf 15101313232) (lf 15101313232)) (lf 3482023)) (node (node (lf 101715094462613) (lf 7822284278442500816950) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953567416) (lf 1130507970141470742) (lf 12953567416) (lf 12953567416)) (node (lf 2023603) (lf 93464394285088) (lf 2023603) (lf 2023603)) (lf 9329115194)) (node (node (lf 55528894275589) (lf 128650914381882) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495239061920055308) (lf 1130517867088445482) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3244301) (lf 963870386016665654))) (node (node (node (lf 13221666949) (lf 85769960849436) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 1008922871475208276) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603593) (lf 8191020978444014092300) (lf 48934106603593) (lf 48934106603593)) (lf 3195211)) (node (node (lf 12013723795) (lf 864790089333997620) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 1103496267042521096) (lf 12416639129) (lf 12416639129)) (node (lf 61030076604459) (lf 7231952420594004721684) (lf 61030076604459) (lf 61030076604459)) (lf 3383707)) (node (node (lf 711654513434574986) (lf 918834387595395126) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 1130514567479771162) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523800631) (lf 7231979450987862016036) (lf 8523800631) (lf 8523800631)) (lf 9329164360)) (node (node (lf 12282290339) (lf 8265096213702441074752) (lf 12282290339) (lf 12282290339)) (node (lf 6375989323) (lf 1130514569493037112) (lf 6375989323) (lf 6375989323)) (lf 3277079) (lf 123155503644744))) (node (node (node (lf 1400971) (lf 1053936877918699564) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 117656200724566) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 828739301008474124) (lf 15101305037) (lf 15101305037)) (lf 3473749)) (node (node (lf 117108525703317) (lf 7822338320538517733428) (lf 117108525703317) (lf 117108525703317)) (node (lf 864795044384964764) (lf 137998104920076) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1941709) (lf 828744800714293270) (lf 1941709) (lf 1941709)) (lf 864776899690758172)) (node (node (lf 990895282651873428) (lf 1053942376416755766) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933703852101) (lf 1130496975964553252) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126034063100707004) (lf 7010591503803715354666) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 8053882891)) (node (node (lf 58827026571307) (lf 1053947873974894656) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396644407632502292552) (lf 1103503967650562116) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3178789) (lf 117657945555030)))) (node (node (node (node (lf 1335429) (lf 774704906270769180) (lf 1335429) (lf 1335429)) (node (lf 1351104630041640972) (lf 123153758814280) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (lf 3375413)) (node (node (lf 647215) (lf 954857685848326188) (lf 647215) (lf 647215)) (node (lf 93696104730989123407855654) (lf 8456552548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008928926440472734) (lf 7231979437793722482700) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506533)) (node (node (lf 118207768879251) (lf 98964503199796) (lf 118207768879251) (lf 118207768879251)) (node (lf 35738356228145) (lf 1130514567077117972) (lf 35738356228145) (lf 35738356228145)) (node (lf 811091) (lf 7231952423892539605018) (lf 811091) (lf 811091)) (lf 954863185889493046)) (node (node (lf 11208532131) (lf 116556688949306) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 1130514568285077542) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3293443) (lf 999910174259609674) (lf 3293443) (lf 3293443)) (lf 819754098428919860))) (node (node (node (lf 4630618117) (lf 864776898415689756) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 112158239916108) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653250196) (lf 5682263784414951669772) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3522875)) (node (node (lf 114358941221000) (lf 94566456688684) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737953558581) (lf 137997836353544) (lf 35737953558581) (lf 35737953558581)) (node (lf 7181492323) (lf 765693303332274196) (lf 7181492323) (lf 7181492323)) (lf 3506547)) (node (node (lf 84122707067016) (lf 864791190724673590) (lf 84122707067016) (lf 84122707067016)) (node (lf 1614019) (lf 134700241453078) (lf 1614019) (lf 1614019)) (node (lf 1859795) (lf 882809985133166624) (lf 1859795) (lf 1859795)) (lf 954868683447631936)) (node (node (lf 99517413499043) (lf 954868679756546112) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724033677) (lf 138001057775664) (lf 114912724033677) (lf 114912724033677)) (lf 3162383) (lf 100065759707190))) (node (node (node (lf 145140366778372) (lf 1053928082765594652) (lf 145140366778372) (lf 145140366778372)) (node (lf 167129056133164) (lf 116556689080404) (lf 167129056133164) (lf 167129056133164)) (node (lf 66526426882121) (lf 6272568601973985820684) (lf 66526426882121) (lf 66526426882121)) (lf 3440973)) (node (node (lf 7748434236364146507923) (lf 864790090541957172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 1103503963624030216) (lf 12953526425) (lf 12953526425)) (node (lf 1630361895557480490) (lf 7674755343157132083220) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94568201674796)) (node (node (lf 1286173) (lf 954863184614424630) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 137999715434528) (lf 117111747289221) (lf 117111747289221)) (node (lf 8120901689) (lf 765703202024013862) (lf 8120901689) (lf 8120901689)) (lf 116556286296075)) (node (node (lf 11208532105) (lf 963875880085143616) (lf 11208532105) (lf 11208532105)) (node (lf 1712335) (lf 1130534360702631992) (lf 1712335) (lf 1712335)) (lf 3195163) (lf 954875281389813836))) (node (node (node (lf 9887652997285959254020) (lf 7822284272944942678060) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1387139475112869924) (lf 8053882970) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832738461) (lf 7231862344203410636812) (lf 14832738461) (lf 14832738461)) (lf 3490135)) (node (node (lf 99516339626117) (lf 8265096207105371308084) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956091) (lf 1130517865075179532) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826438324327) (lf 738675003700281370) (lf 69826438324327) (lf 69826438324327)) (lf 85771236130844)) (node (node (lf 10671579287) (lf 954868679756480570) (lf 10671579287) (lf 10671579287)) (node (lf 1477229061658452036) (lf 1130504672546062372) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 69826438225983) (lf 7453367404769078444074) (lf 69826438225983) (lf 69826438225983)) (lf 128650914381835)) (node (node (lf 90068884478223274941366282) (lf 1008918473160097864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573325) (lf 134703731114058) (lf 123709085573325) (lf 123709085573325)) (lf 3260711) (lf 128653061865562)))) (node (node (node (node (lf 1597579) (lf 7084369465202851627036) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 8456552520) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369477) (lf 6272631650169745866760) (lf 48933972369477) (lf 48933972369477)) (lf 3506485)) (node (node (lf 1433745) (lf 963864886713696300) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 128651317035110) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018337) (lf 8191237151226128269324) (lf 53332690018337) (lf 53332690018337)) (lf 3359083)) (node (node (lf 118209782145171) (lf 100061598400566) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592289) (lf 1130488178931875862) (lf 4362592289) (lf 4362592289)) (node (lf 2023669) (lf 7453340374375221149722) (lf 2023669) (lf 2023669)) (lf 100064887242806)) (node (node (lf 11476983971) (lf 8053801018) (lf 11476983971) (lf 11476983971)) (node (lf 1053955576127045770) (lf 1130525563401519142) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3178761) (lf 963869286505037876))) (node (node (node (lf 9463472261) (lf 918820092602056732) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1053954471044661324) (lf 4228243495) (lf 4228243495)) (node (lf 14967038163) (lf 6272559594774731063308) (lf 14967038163) (lf 14967038163)) (lf 3522881)) (node (node (lf 1812127763) (lf 8264961099116549947444) (lf 1812127763) (lf 1812127763)) (node (lf 1405158271937331252) (lf 134699301601288) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 195719848542276) (lf 6789140490831622602772) (lf 195719848542276) (lf 195719848542276)) (lf 3408249)) (node (node (lf 101165338624136) (lf 864791192469504054) (lf 101165338624136) (lf 101165338624136)) (node (lf 1663171) (lf 1130493676758532122) (lf 1663171) (lf 1663171)) (node (lf 2007253) (lf 130849266401312) (lf 2007253) (lf 2007253)) (lf 105562445217856)) (node (node (lf 99517413499013) (lf 105561169920064) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707800064226900869260) (lf 138002668585008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3293455) (lf 10201530426))) (node (node (node (lf 10268844169) (lf 810742499382820908) (lf 10268844169) (lf 10268844169)) (node (lf 3959857203) (lf 116556689244244) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 6125012663782550487052) (lf 66526963769417) (lf 66526963769417)) (lf 3178833)) (node (node (lf 10182981046450943836164) (lf 8633941016587685855284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414164371814563866) (lf 1103463281961631756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224444023324234498250) (lf 82469277925398) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 105563317952576)) (node (node (lf 18143888187405) (lf 100063611928630) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561454579844) (lf 138001057775648) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056413) (lf 7453313359374526644262) (lf 2056413) (lf 2056413)) (lf 128652189450330)) (node (node (lf 1368201) (lf 105561170067520) (lf 1368201) (lf 1368201)) (node (lf 14966972619) (lf 1130517868430622782) (lf 14966972619) (lf 14966972619)) (lf 3473693) (lf 1008922874964869204))) (node (node (node (lf 112710479126669) (lf 864785694508711980) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517816152213) (lf 8456552538) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 8191093036038052151308) (lf 69825498701911) (lf 69825498701911)) (lf 3473755)) (node (node (lf 6641530511650192507012) (lf 963869284357554228) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11732417495893935570990) (lf 1130534357749841932) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 13503516619794991923246) (lf 855768595756744730) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94567329103916)) (node (node (lf 14966579351) (lf 105559961894970) (lf 14966579351) (lf 14966579351)) (node (lf 50033081294923) (lf 1130517866685792292) (lf 50033081294923) (lf 50033081294923)) (node (lf 1040449) (lf 107758045659184) (lf 1040449) (lf 1040449)) (lf 8456699915)) (node (node (lf 783720904639398026) (lf 1008922871206674504) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085556881) (lf 134704133767248) (lf 123709085556881) (lf 123709085556881)) (lf 3244331) (lf 123155503890528))))))
set_option maxRecDepth 524288 in
private def p28822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39262b0855d0ab608a4116806f048e1752040c1f30ac215742ad809b013e020411488a1845a17560cc8208810307cc04e809f061e2f1c18a8e190142026c10585610ab60204059839b18060cc45fe829b00d22e841198e2883e707cc6e58bb316d6228404e818102fa05e46048b3b16aa387471080bf00ce156c724809903da07bc4d88147133a175423e85891ca317940c44e49817e3922450cb6b1142158472881571c9e0cc45aa830f013e3882728cdcb176622847268e5105462e8411c8195051a2dac5eb8bc70642071c0c385f10d92179272cc1871caf026472ace2b0bc9394e0b7812d00c139464508e4d0ac214d429482af0496385a727c06d02a13886710815b00d62bfa726c5611c8f0cc418548a191422f1a71ec5890b3e0152450cdcb176607cc1068b87041e2bfc024806b046238f45b58e4702ae022c04e8e1902a20a3414e829b16aa2cec5d080bf032a2282723c23100ce391c0c0817d02f2302459d8b551c3a392e05f80991c9316dc2dc85bb0b1216342c885e50bae17340c4814908f6043a723c231061e165618a85949c8b05e47084e3d83e6372c5d9809f014a08bc5e3820d041e2e1c57f80490116055c71e830b062a2dac2cac1870bd6165430982589c7b372c5d981f3178e08345c3824b17420654117828d053a2cec0f08add1c6b071c2f885890b3e228470dc00300a92286086887b838e1be62e786ad0bed0b06086805504031724364859e83e707cc45282c1040215fc43d42c18df2372c5d9855b013a06040be817918122cec5aa80bf1142386a100c5611c4e0c5416041f39b962ecc033855b04021c0c43988b503e638f472283151c6a027c0568e469c8b372c5d982011102160c45b4e378d9e1ac271acdcb1766080418a8dcb176621cc2ad88b503e6019c5e38e350302302470e8e2e9c6b1584713c3131c270b2c1984dcb8ab609560378e348403095418a82011c7a019c6e5809f014a39226e5c313053a19ea446ce39038d204e2dd80988cf71584198438387660e6a12ac2011c7a0c2c187828d054608bc1238ba1178e2ecc0ca81c70be21624306857f04a9080671e8b3b1c6e3024100830f015a091c24c8bb30872391405c80bf1c25080671e831504020b0604f80a5015a08bc1238bc71766019c7134201862a38dc6048b3b1c7a19ec2ad85350a520c4c14682cb17ae0abc0e782011766392c5aa80bf021a0b04199838317fa01c46e543838ab60e2437d83828583172c2c6858b0b9216242d580bf00ce0b04014801103262e1c0268049163a2bfc0ae807685830c542e485cb0b121634313858b111a07041608813170e06ac008488d862a09c415f481383820b040d78b8687072d542ad8389070621bc446814507c6204c03f80ae858315ec1604e4b97ae158429a852100da055400a80b9018e2c7414281c1021a2e1c2e482750b12189c15f4e37967638f42b085350a42120471f806908c62d5403681551c6e005401080b9018e2ecc58e8e45062a392c189828d0596044c5eb82850b9207042c48b870bde064c0d8c275007206c2725c06d013e3926056822f1c8f2f1c713ce2716d53916185830f051a08bc12581131742390e2e88195038e39062cc85f89c7f156c70d4e3d8ab606040bc8c0916aa38ee2318e1a8d431b343504e398bf202642cc85be9c6f156c71ac247040938c60368e309c6706540e34e31819a0552717c2531c5b02643068e2b8d9216da714c55b04a618342c485b701320f2470d4e2784a6183430985890b2a16dc2f580991c3a302424a849b0316055c710815116a922865aa8b6b1c423874032855b08c6228443681f30292175c712c58d1c4716e404c4e2182ae05640ad8b1d15fe387e023808a9c3b156c1e78e1b9bbe2ff270cc09d013e0c4a70bc331061d385614d8bd69c272d54708c06d02a9383e299852906ce0da41f1844a861b0f8c254430b861a02a41854e0d8ab6093c2838dff81560c3a0d1cdff0c5906860d081a30a7901fe173807e9c17017c09e4e09823a0aba30cc6cd0c3138162a08e049c0f154421e4e0584ce0a12701c19d004d188e36786229c0314fc209847501de10c26ffc6cf0c2d37f620584248d6b1ad428e466d8d8219b233dc8ad0af622aa2cec59d0cf611926fdc46705ba37e6340868d0c6937de3348df58d9e19ea6f9c403096119d636786748bbb177430dc6c10c3537c60108023097901fe23b807f02e137be173856e9bdb091c0ff4deb889e37a620484229bcf0054011835a9bcb32741098d7e9bc7111421f80d69bc309fc06480fe9b7b0cfc6de4ddf80e20f7419f839e9bbb150416882e30505376e06280fe9bb317c46ebc6c90c19375604e80a10929374e172856e9ba31ab42e74dcf814e009a0cec19b033a14f26e6c3dd06c9372e1ef839e9b930f9c0574dc788de0f026e2c52b0a6e112a6e1c3c907e51a1636486849b8311bc1e24dbf8ab626c20dbc0e1036e009a6dec07107ba0e5a6ddc55f0961129e253856e9b732b342318ad89b6701c419c8db29b6f0f5c249c33706cd123e24980ab091d36d605a80609b670ec41ea83969b630f5c1b24daf88ee0bb42b74dad88ee15ba6d5c19f03fd36a635f86918d9a1a426d3c5330a4a13cc6d2c46f0add368e29d852d02ee05e41564da1870a11aa6cfc415082e009a6cec19f048a074a6cdc40d08c9) (ReplayFast.packedGroup 6 0x223411b81f30ab62e245a18ddf1cba2eb45d883d108c602642db85b90b7616242c685910c1a175c32785f51d023a6c0e38e9d851a0c2c18a82589d37082c2ad8ddf175a0f442ae800b001e06440a4839107162dbc0ab84f700ea1d94576850f016601240454e8187a208dc73ac0990b6e1624306825689ff05f47188081111a08dc0f9855b1bbe397427f8e7517122ec45a18bad07a601a474080991c5e16ec18a8591061617d414681ca9d0305f472e8bb108c601a4740809882e705cc7294e81841601a42dc85bb0b1a16442eb864f0bea072c0e4828d0016003c70c831302920e2c0528157074201d40488aec9ceb156c0378247040a3a040be85610aba07940f38225048e385a2f9c1f70be6393636585fc89ff02040f9888d02fa13fa53dc06702fa39742ad8ddf172e2fec0ca83d317ad1aae73a85f489ff397471882371d360f4426784ff0d5616442fa8a7b1c9a2e7a53dc55b14f639342318b409d37019c72e855b1bbe08dc5cb8bfb1c9a0f4c71c4e5d87c6397274cc3830a1d3a5e2db86c90b553a062ad806f048e08147408e489d2b091c1878313053a0cc2749c21304ad394e035803f011505ce2b0855f1ca615842af803f008205ca1c1c3d50705166e04c859b0b813a4671c81ca9d0b15742874e8180d605f42ad8247040a0c4c10e829d03d138b671682589cff162473cc5b7013139ce2cc82569ccb063c1044e4d832a0722725c28d1c990e0e035855b0705391e2b085350a520abc723488d9c9601ac040881103e62e2c120888d02fa05e45948b4500ca3992446ce4b00d607cc5c580811cf239fc5d1888d015a39cc40882410ab638c45a28ddf177a026426785b90b1a193c72e8bc508c60e441998366911b07cc5c580811c9639fc5d1819500d639e4408824106260a344464e7f8ac2091c7094e798ab601940338b45174638441238021041139ce59488110482399604c85bb0b2217d47328293176e078c0f38e729ccb156c0e38e33031e2e8c12382089c97020440881f3171609047248aef1b96018c5d18e4b0131397622284989c97065403182410ab616dc2dc85890b1a167c2fe8ddf177a133c0fb821116e607945608b2d80560152408c55b07a216566ef8bbc83e7020472585951c92092c2b081f306620c2c187828d054606040bc88111d0a2bba408c5610abe05c411e80671cfe083c4088b2d07a6397473283211d0107ce11e80670496075414d81db06160c4c18a818103e639cc72e8ae91cda2a9a739cb731cda2b0272ec067041e39ca0f9c55b07a2377c0f94e4b8b2a39246e5824b01022bb4725829b1cba0c4a725cba300c608dc125856106622d6c185830f054606040bc8b271762392c5a1481196d22d4c73c815b102139fe5718afd15ca0f4c73f4e8f813216dc2dd85890b22167c2e68e8d80aa000c0864e8b80ee094c744c5ad0c1f1b2c3074e8780e20f540574e85847a019c125856106622d74185830f054606040bc8b29178a2d14725c3d302b6392a741ce7701313a0659e8e7f817e185630a80989cfb1aec2e64e7b864238ba596cb21165a2ce419083d31ce539e65b4832117a9399611b8b2d168e02fc0868e651cef173473ac6bb0b7518562de8dd1021916560ec85948b33166430a4e73846e38ba712c06500ce2d0a2cac24b0ac238942ca4e7184ea0afc08686271cdf1b242e44e258ac21574125806b02860894040809d030205f40bc8e5d00ce08f47128b23167e2d5c5c283d31c962c26035815702b2022c0238b089c4b0204125806b0286397411e8067030238945e283d31cda077c5604e6d805e39ae02a8e5f813238ae715859e9c4b0204125806b028639740c981810ac21574112820d03ba1584198855b1cbe3894734cddf16c9397e11e80671cbe18342c485b70bf607dc7328321110213ec04c4e6597aa0f4c04c4e5f847a095a72ec17902fa06042b08ba316862c9c5d8823700ca02fc1e980990b7616442e681dd06620c2c146810c8bb71ab42ed4e25847a019c1e884cf03ee385671285fc83e708f40338bbd16fa2fec10683d31c5d050e2ad8e14810315842ae855b03e6397403581430102092c1128e15833e08226ecc02f00a92fce6ec825281032f1c0a18b871742064472e806b03e6082c2b0855d0ab608941238209004239145aa806517ae091c72e806b01020f1c70e80af030230225ebc233013238bc2dd83150b220c2c2fa828d038d050e72e81f3041608745d98bc700ce08c40a181811812387404c85bb0b2217d45eb8ba11c5e38cc18a828d06152f5e0a18e5d03e608745d98067178e08c40c08c091c3a02642db85890c1a082c1298b6b178e0c541908e150615050e2b0814304961656189830f05360cc20a1cb6b1cba07cc5e381e515ba08745d98ba1032a16540ab8e4f16aa0124040806b011a08c4033820b17ae0c2c18a82531c5218346018589076e0ecc2c385fb17e62ff40fa8031066a050c0084e3584960aba2cacb6b1cbe092c5d085951cca2b722cace5d03e608745d98e5f04962e845e3823117ae16541854bd79cba07cc5e3821d17660654118820b051a071c71a85f11676162414e860d17ae399e19082529ccb39740f9821d176606545e38231041607845eb8e4d06420a34731c2531bb2071a730c6c90be1397e2b08e138626384c1874e5d9c9207ca72dc6cb0bad)) (q (ReplayFast.packedGroup 6 0x37606e855b1d3e36fa241c32d130109961fe850e81bb099406e8ed4857f3a0c08842638d5a07b62de809881bb0994771820b1b960374131862d0d9e185c2ad82b5111a3a740bc8181168638945a981ed1dda2acc40587b30fee0b1c24187a51cda0a5e12f827684cb09945dc80dd04ca2d247188b2f041619445d481ed04c618b43678617041a083c5788ee9162602ec15f825f04ee0ad4750832116c1037613282630c5a1b3c30b8261052e237c14685c5041619445d48e31165e0a4c46180dc93df2f741e88be48ca301b42ad865081bb2f2c036820b0ab62de413b81e1158e2ee406e8af1041e2ea40cc820681bb3bac7188b2f1dd22c4c05d8abb1dbe037246fc28d0b8a2e4446f81d916f1237e14685c500da082c2ad89ef1c2202a410288de93df0a342e2806d0416156c010820711bf2ea4461c20d17711df62bd89128b8b3b8c2e1c17906250a5e130828d04ca098c31886c10c4a18b436786170416156c5a48dcb1dc60c2c1898b4302fa2c7c2e1854f052e0a4c5a38e9d05a22d1410682770f490a5e5a4828d061615842e282968b87158477881a90b86171615a83308b87156c5a3827705a22452132c20b0ac2156c17885c504ca0a3417e82f30efa27c42e18b43040e0814010819f01522d04194829505ae048c58f45c38ab61df41058e310b8619461038205004202a470845c3964e0a541488b890a4307745d342658b8a0bc42b085350a52156c2e182f704ca14847188e128a43082c2ad8b430ca201bc29045c38b8a0bc4105855b0efa170c7188b430ca214860c7820684cb156c13282cb14f509962ad89ef12e1098e29a85290ab6099417885c505c2098c130825f0ca238c42e182f70a423a840ea8ee5056624ea290c5350a52156c2908ee51bba0ab446145218ac2148429a855b11be24ec16382828ca3082c2ae855b168601bc1038205002e00940cc819f013e02b41178249073e2cfc5a08b4516aa2d3c10981c700d20f4457285f9011e1a2c1d08651071a0cd45a683b70a1d171617885c51dde3bcc17b8e1703c6385c2b085350a52156c194893b03b20aaa779ce1705e215842ad81e3168e2d14194831713e13bbe2e2855b05fa0bcc4f88ef103c60bc47774ef18a6a156c59f8ddd122a06b454c45c585e2156c2e282fd05e627c42b0832c9ddf15841954a918b022a422e2ce3105e2170c17b85c49d4338c42b085350a52156c70945c59c62158429a85290ab61714709c2ad065224ea2e2ce310b86156c2e289ef8af625ba2e2c55b059615ec4f745c38a6a14a42ad8971055a0b2c75089f084cb0b7416f826504c2097c0f682bf8b8a170c7098ab3057e3bb60f08e17968a083459f42bf967a2d1c70b817d163e04342e486c90c4e0afc1908b449c2f3b8c33dc5611c2d170e1058b49158e3bb45788e31165e3ba4589810d0b92173c36486ad0b8617dc06e8e3300722e440eb8b788b8b19ec2e28b489c6305dc71845c59dd6082c02a85a10d96171406e8af11ddb083c5dc40dd80da3ba458980dd02ae05440a9809d002a022a774c06d1dd13bae036802b005a2bc45898ee9818e059c0a9467b80ce3b8c709867b061e05f40c08b1f16a604342e786ad0b7a0264773c3cf17ae2d3a33dc55b0cf63b9616582d111853b8e12784fe9c2705e42b084ff049e384a770c26105fa0b7276fc5c50d96168276ecb43099e2d3a6dccdb915653b267648ed49db7156c2834ed987b602ba76bc23104662e2276ac4ff0ac20cc47064ed3879e3aca768c0b11ca53b3e0638e449c3f02740518e1e9d9b3b347678ae102b22b92767c15f02b62c0a766cb05167a05745734ecb828a3ac2764c4ff049e156c4468ec78156141a762c17d053a048a758c25f1d613b0e36485fa9d77160c4404e4b9d76392c5764ec18ab6377c5d64ea780de091c2ad8ea69d7f00ac03c46ab81321aac7194ebd8d7617d275dc213041e2dba75cc5e91d6f1aec2d14eb58ab60f44759cddf172d391e04c8e7702251626306825889ff13fc0f98e4703c61622758c27703460b72756c6cf0c59223618782cb062516262c48081111a08dc2ad81e71bbe2df4566802f1d5a095c757c6110b2316442d180549d5b082c1068dcb17593aae055831297af156c6ef4a7b93de15ec4f8458981022f5c53d83d100d216244464e9d85ae39e6167830a8b1308dc04c85b70b7616242c8860d0bea3a747194bd79cf202041e88069111a08dc5eb8dcb1d56079c55e4eab9cda078c5b74bd79cf215842ae8bd703c608925ebce4900d6082c53d808107a201a4446855b048e2f5c1044ea983ce2ada753c2050412082c5ebc18f17ad3a560fb8e898bfa183c12b4e7989fe07cc7234e4b841a2ba253dc4ff03e629ec7234abb805a015253dc08103e622341e88069046e079c0f18abb1cda2db227fc56102fa3a540be8e310102223411b81f30aba156c71284ff1cf229ec5cb80710a1e0e0c1ea8db315d60e6c5ca820f006e0e8412b8e8900f516b636585ac94f702040f9817d1c6239e427f8e25111a08dc2ad8ddf1cba29ec5fd820d07a62df40f180990b7616442fa8e4b1c653a961468e329cf3020427f84cf07a205f47188e25111a08dc2ad8e790b12183412c8ea38afe3a862c18aa29d3f15ec4d74e9b9cba3002740c4c11c6f147471b868e8b1b15c454144ff82fa38c471284ff0102) (ReplayFast.packedGroup 6 0x173c2e686ad0d7616f42ec814702920bd475943038062015a17ac0650a6a14a42318b9f03020acc5c8862d05ea0e1c04c41ef815602a4051855b02f205ec39183030a4207bc5c88b9f16b23c245c486510412082c010802502a60e7c0ab8b9700d23a0c747c31b17153a0e783818711be17ac75086ad161616c4774807715d507be74e8f0b1d063c140f74e8380ce01a476041ef9d3a1484181817903de2ea47478e9d015602a42ad82430a0e2eca0f7c521060605e40f780031dd6043411d8e8283df148418180a303de054c05c82c0927708ec1188bb883df055c0bc80ab0152156c0f78eed013208ec11e893a9ddb148418185b70b761b2435d85e50b9a043405d8f0f1dda16140c44f0f95ce3ba458241ef82ae050406e8f0f03de39aa787c521060602ac03b85af0d7617340888f0d88720daa785ce9d0a420c0c0bd817917c62da45d8806704763c2c04c85b70b761b2435d85e50b9a3bb418d8bc49e1705ec2ad8f0b1de3377c5fd452186061c8c0bd8179015602a4051855b051a14845cf8be31d3a0a445d88bd500ce08ec0ea8b851cda3c2c7788bfa9e1702ac054855b07a2141c60445218e4605e405580a90146156c2908b9116b23b4c7848b890ca208241058025073e2e5c0348b8b063608d47174f098e463c1c76981791722019c11d8e6a9e0f00ac0168aeb1dd22c2a769c55b1da514862908f0587a63b6c70e4f0384862eca780cba905222e9a77fc31b04b13bf65ee8291179d148677f852103b2156c6ef8b7c8a430c0c0bc828d1dfe3c041488e9d1dfa1482780c0ab0152028c2ad8ef117b93bf60338efc9dff3a74181814101ba05e40348eff099e2ea41488243174e07547368b6e9dff0a3477f80ab0152156c0e98507032e2e1a77fc0691d3a05e405580a90ab6141c5f28bb31dfb08ec73643038e46050406e8e31164a3a745938303051a3bf459984cf1db62cea77ec0ab0152028c2ad8ef1873e00940e943039c6205ec59c8ef102f22cbc3918b251d3a2c9c11d8b2100ce02642de86ad0c763b6c59d857706063bd618d8b289ddf12841fa4edb815602a476d4e658152028c2ad8e33038e399459347239c6205e47778b2f047e2c8439185350a52070c1598561065a2ca418d87131de93bbe3918eef1df708fc3454e8d8152028c2ad8e33038e39945ad468b9d1a1a2c2fc81c7001600141604e8d8b4e17447464ef787a63872777c7231c6205e429a852903860acc0bd80a31dd62d845f180550b3e168c2d286c90d761ab42e485e91dee04340888961017211fc7774ef992c20bdc48f4ef78bd6173c051810d022202e423d8eef82a6055c0c44eed814604340c380b91ddd1c8e77687229cab026472a818c8e4705e4718856116422cbc11f832d1dbe0c6c77a872305fa1d1a77ace31164205e4597831b02f62ce47788e2c9de716dc2c4c6c90b1138f671e85b69de3156c1e78ddf16653bb60bc82951dd601542cf86c90b6e3bb41198bb89ddf055c0a94eed82f205ec5f1855b1bbe2f740348ee5879e026276fcbb9052a2ca276ac62d130117562ad8b73174601bc2ea46458d76191274bce9701313a8605e80bb168238c45924e9f97460b645dc4e9d80de219274aceb9030d38ae03b80571c2f3adc2d74e13817e04326eec581142d375e03381f495cb3844063817490cb156c432462f8d9a18ba46fc187021a180e73e85e88b67180c34585b28b37166c3334865833e091410445978d16165a3a0ca91154519ae04c8e2b00ad16fe2df809889fb2d247188b2e83971b34335415184be09e20a1c25f05b903762ad80dd1d9213f40e5874117722d840a880a9015605ec5f188df175208240a1802503322e441cf8b7904662f7403483cf10c9237e2ad88df1277141c5f248df87a62b920a8c74116c22ee427e85610abe156c0aa81510042008c063817511be2ea449d897117ca2b941e383d1073e2f72572c23100ce026473d85b917961b2c2fe81dd03ee06545c8497187ca3b6a49dcbb9175208c403384fd0ab602b41cf8bdd127609345c881951d2924ee5dc8ba90462019c5f2825107a239ec0ee8bca91bf156c3288209043a0224056822f04922de41cd8be517ba01a41e888659cf639b45e581e7158d202e1048ba88e8338c42b0880b10ca1d0243ec1e30459219627e85610a6a14a42ae82b3055a07440a181d50596089437d480b89fa158429a85290aba0c5437d862d05660ab40e88143101518b618a855b0c59072e764855b1692072c43283150c5b1e943168dbe8bf717ec6eb825290cb15847648b4903961d0619685f38ab61d020e5c1cb01522d147648b49046a037429a85290ab60a340e88b4105560acc16585f304922d5459e831b13e215dc72e8b528df7156c43788b505ee21f22f9cb431c4a06542f98e3283973b2406e86fb03962d0237dcb4909fa15842ad81430df6219443788b505ee21f4461c2cb065121962b0855d0f67076411246fb968a2d242b0855d0ab61bec11281d5168e0ca418b87418f4a260237dc55b0f6621ba0e5cec90ac2070c19681ca89fb15842ae855b00de01ac11486fa83972cf47648b41168a2d2411a80dd0ab60c6c4c0874113e2094c71782fd0c220f1c35d85f503963b6c27e8b549017075411247b3916a0bf443247a58ab61e9417982fd13e11e962ad897105ee24ea316c2f9124d))) (q (q (ReplayFast.packedGroup 6 0x1bee18d886b0df638bc44084fb16a92c262b0855f03de01cc0b8817f03063a745a18ba9164e056c18d80bf0e46237c17e88388b4700bc02a85a30d76184412b8eff041a2ea2574c1831d3a07bc04e8e2d02fe38ec5918b79167e2ba45848b6f05b21c8a71dc1d9030538b60ec8b8490d70c6c16c886a9c3b3c140f781831d3a389476d81f31c42026470e85b70d92183477f8259064207545e54e21927608d45d44e1d813239d42db86c90c1a3bfc5d4820d16f116ae04c831b1de5060e05580a90ab6141c0c141c99bbe2f720c1c18302fa072417fc2ff0482090c5c842ff974208fc5f241c9830605f40e481ef0152028c2ad82ff17422d545b58be51812387403280990b6e1b242cf85ab176608240cc8dd9170d16ae0f78b5500ca387404c85b90d9617f42eb809d0ab60b640ca81f50416388471d814a85ff060c0be81c903de156c17f8b9f17c62d4c2d58bb105b238b41e88ef09c5b16ac5d8819503de2d4c032855b013216e436585fd03f2133c77845ab815602a4051855b09f30824012836685ff060c0be8561065a0bfc73284f90b562d645c88b97171615dc75745d5863627822d5ce2d0ac205f419680a90146156c0c781910b5608242ea857716b62eb4757c31b08c62782716c3d300ca02642dd86bb0bea16dc364860d0ac205f419681c7051a3b4c2bb8eaf1c5a2d94231880a9da702a4051855b17522ee41028ebf8416095a757c5771c5a0c6c757880a9c5b01941e989e11c5a3abe2318bbc9ccb15840c1817d065a0f4c0f78b4116922cf45a2857706361d1c71642ff830605f41e981ef00ce0bfc5a08b49167a2d1418d8e2c89f302ac05480a30ab60df41cf802504123b0217fc3d300ca02642de86ad0c76060c0be855b1bbe156c27c8b6d05fe2f725b6c57705b20c7c18044f98ab613e45b04639899e267227ccb6505b2133c231899c830707240c180a90146156c27c8b270412009405585290a66112c1b6458d8152141a27cc183015602a42ad84f90a0e2cea27cc18303922ce40f78b1f0ab62f5c59982ff88c6133c2c641c9830605fc0c08b2f16423bd40c1817f164a18e40c08b2f047e14d429482b305fe072459481ef163e01945978561065a17cc76d8b3b09f238b231cc0a90146156c0c7819504122c9a17fc18302fe060459781ef163e2c9417f823f0be21b2430682591dbd0bfe11f80a90146156c73285f10bea1b2435d860d0c720bfc16c8b27040a082c1298b289617156c1e88e688307060c5858b6d1d5e060c5b04eb3899e2ea2716c2411c593abe0c180ab0152156c750850716d53a8627a84fe9d1f1b34359c6b30a392db60f78b3d052a08fc70985cf0d5a17dc7464b0b83062d62405cef905f70bcc17c89a085eb24cc4f082fd12f1060e0c180ab0152156c28384fe83070bec0c18e8317720bec77d818385f6042c0f7818305ea2d045c880bf1c26202c46f85cd15d6055c0ac86bb161618e470f8b6d171208ec199c2d905fd0bee08581ef03060bd41998b411722202c57582fb02ae05645858e1f16da07bc5a08b9117120b642b0832d173b26145cac57b13052db6105821d17162db411a882f805e3abc12942fb83de2d0417a80a90146156c0c387230bd60bec16c86ad1712184c102820b04a62e2a405c1ef1682019417a80a90146156c0ad81870e4617ac16c86ad171216c4102820b005601da391c0bf00ca20bc0a343338ac20ccc1968b94866707bc14a8b4900ca16ac085809d01460d941998bdf101600a4015803115e22f6c045808d04160ed476f8bdd04660f2471742f5821607bc04e80a3062a0bd4146830b0e460a545a48065172a0d942d5833317be202c014802b00622bc45ed808d076a3b7c5ee82330792397c02d480b83de2d2405f810b0306157c02b859f0d92172408784390962123a199c36503de2d2405f80650216060c05580a30ab62e7402b859f0d92161c2e48011021e0ccc21c839f091e2f7424d880a973b02740518029005600c45788b9d17b5202e0f78b4900ca015c2cf85a30d921aec2c385e90022062419a8e8f17b516ae05480a30ab6063c0ca880a86cb16ac5ef836517b62f861b98be08b570dd45f0436583de2d2405f8065015602741b2810f0b921b242d585e51d1e062424d840507420edc75f8af09d1f0274051815902b62c4c5788047173b0edc0464365815610e41b24b9583de0a341858295169202fc0558157172a06242f486bb0b46173402d810f08722f841b98bdb06cb0cdc1b24b958ac2157c0f78171051a0c2c14a8b49017e042c0c1849b091e10e408785c90d92167c02d8be1093602ac04e84a517be0dcc20283b717b520be2ec85d70d761b2c2e685e7021e062421c849b091d1c8e18a82f5051a0c2c0f785610abe2d045c88065017e0bcc17c87c10e46055c0b7814701de17642eb8997173a1aec36585cd0bce043c22681888e4707bc5a0809d0146157c417815902b606145858aeb134a011c0468b9d09620edc5ca837313110bd60f782f50e462d040328e130b92173c36486ad0b3e16f474780991d4237645b64ea1813a028c02a802900562bac0458b8b043a3b5a747ced3173e06047478b909d0708cc34542f585ea1c8e3918e130b921b242cf80a90d1601541198239005e1752391c1ef0d1614861198b4485eb07bc0ab810b0ab62d0403280bf1c26) (ReplayFast.packedGroup 6 0x3b5c11c8b8a9e1f0f8c1f28f0f1e223c5c78a86389e2f0f5c5ef4f1585b215dc4d04f1187ca0f5c6014f0f87ae2eba776c439088a370c59346398ab62ec46048ddf05b218e45fd46038c060632759c2391c651d7e2ad806f1d661d7a750c6cb0c9d12262588494873701c41cd44838ab60f2c1e48ef0848315dc24441f38ab63bb412084830496141c0f9448384823a7477684830ab62ee46ef8f031c4227bc787424184823a847884f138bca0632788c24109ea120c2ad8f110c03377c4f742419dda120c0408f090481173e2858080848309042418eed0306126424a849b087201942ad8b9117722d846ef8e5d17ca3b5c5ee8b2f17523c3c1c380bf032a043c2e485cf0d921ab42f28601031205140fc4f1185fe3c3a6ddcdbb09293c3e12081831dda126421c848300ca39745978f0b817e39de04c8e77021d3c262ad8f07849e141a782c55b073f01c41cf4eed84820f9c5b7c3d91d09249e267892689072f5c24149918ab60f347768e3e931f0dc41f744838482060c4c883c70932125421c849b0906397459980bf021e172436485e516ca063418d8bbc890709045b7899103060f1c24a82d90ab60f441e4837f070e263c2418f0307fa300a241c2f10306158429a85290ab63974159862d09053bd618d89809d73016c712ceb9031926465b7823b048201940c180990b761aec2e689910b4639741f18e25166526465b7823b00ca02642dd86bb0b9a09040c183e3093210e477a8f03164a26444b88e5d16653c0e2ad8eec9deb060c1f1849908723afc6e1c0bf021d2646120818307c6125424d849908722dbc11d8065013216ec35d85f50b9a16e436585fd0b6e1b2432f82d905e211e42b08b25032a07e41c289711b862cd41fe832d132225d417c8e32966b3a6c59a4ebf9cba2cea4b8c06512e1383e1ec83e718052dbe2ad8ddf0482060c76e8ef51c1e0f445848e5d00de21945b78eb5052a3a0c5de4e0f9dea090c1208065030602642dd86bb0b9a383c74e8e5d07c638945934e0f9dea090477982410486019404c85bb0d7617347078b25830639741f18b251c4b126405f8439021d383e0378243013216ec35d85cd0b6e1b2430682f10306156c71280ad093210e472e8efb1c1e3afc1034e0f804a383a77dcedf02222ca2712c1830abe0f8c24a8e2509613bce121806503062e2472e83e31de62c9a77cc3d909313bd61208edd05e2060c29a85290ab62ecc5fe806f10ca2e8477a83871cba0acc59d862d017e0a545b58927028a237a77acbb300de21945d082f105fe01940c18e5d07c62cec779c499017e0a5421c8e469dbb156c1f38edd1ddb09342834edd83060f9c7328e5d17ca2e245938ed3852a1a2a732c235047e2e2a5f4c3e7093210e40328e5d17ca2e244b88b2697cb156c5b6c2490a0d25c605f82951c8d09062ad8ddf04822fec5b68be312e213fa355c313051a1aaa5b6c24112e230241e88065178a2ba61218e3a89f30fa428742418ab6377c120408181022f9218ec02b00f509064b88ef700ca09041178463013216dc364859f063a36dc5f4803100b20dcc5fc424192e2118c5fe8241175a08f477b8065013225c42318bfd04822eb411e818315d1090612084f8863b25c42318ef700ca2db411780990b7a1ab431d831d175a39947718bdc863b3bdc032822f013216dc364860d048e2f7418e8bbc96db118c4b88bfd1dee01940c18edd09f22eb411e80990b7616f435d86ad0b9a17d431d8b6d1dda2f74189828d1da53bb65fe82d90aee2fd42af84ad16ca12844d24b6d847a060c5cb8b6d17ba3a96752831296db08f45b644f98ab601bc27c4edd88c625c45fe8ef700ca060c1208bad047a0264574c5bb0b7a1aec35685cd0bea18ec7328ae906260a347198b971da70a8c7098b389ccb118c5fe823d08c62db65b68b648483029c4b8846317fa3bdc032855b10ca08245cb8199048239b45be49718ab6377c2858e6517f6019460083c912e208bc1278bc51c762f8a757ce330b1316242f84e658a1625c41278ae912e208bc23180650ab6377c7324e698d92197c1f84e6597ea2ef41e58e3b813216dc364860d063b0c7412c4af595ea08a4716c20f10d538962b0855d0ab601bc1028209015e06647124e2b87b6141a712c0b30459387e037855b0492082401283e1073d0e0e5d88aed175e118c1c18bac9c3b2cbc599830186021bea2e0c5c10131168e16c855b0b452ce659c846316652dbe59d83d116652c2676083d117652ba62ad8be31bbe118c5ee472381ba3b745aa46fb899e0e421b2c23b1e0507be75b86628307060c1b281ef17723b6c0f941ef86ca07bc4088edb178d168e267857313610c0611d82d9001a003c0a6838903f107be0f781831d3a38941b28ba3047602642de86ad0c7616ec35d85cd03de0d945a281831d3a2e8c16c85610aba3b6c5e38b5d06022f140bf8b29017e0434391829102ae05640ad8bb7161e2bbc0ea82251c3d0c0674e8ba304760b642bb8301063207745db43659db60d940c181f316c21bec0c18e9d03e60d940f785610ab62dac59e8b5b065a0b644c084cf0b451ece10682528df7060c1b281f3063a2d822d1c55b1cd10d960c18e9d0ac2157470e8edb03e60cb471087b303de060c74e8e250ac2157c2d18e2d15d205fc039802b02e22c2410786fb16922cbc1b2815b1c55)) (q (ReplayFast.packedGroup 6 0xa343008067013216dc2dd86c90d7617942e68187021a2c820e4c0c105e200145a28b4f168207241e883c90b9e2d420e4c005169e01a4060818301323a9c2dd863916861aec12785f51d4903062ad80c1039200140608b491dd60374034824117223a745d4864f099e020417d8e6a85ff0f9c78142fb878e3c0a120c0c11772001427e8b4900da060c0aa80c716262aec2cf86c90b9216dc11980690172026408783c7079e10e424c8be28183156c6ef86fb01823a7431c806d030605540638e31000a03743af836500a615841208e3f162e2eb401680671c7a026427d832d16160c6c09b87c884831bec0608e9d0c7201b40c18155018e38c400280dd0ebe0d94029856100d2090404c83d1070e0cb45b5813706361f12120c00501ba3a742db86c90b3e090426786b2848316dc364859f15762c72060c6fb05fe134471886cd0df60bfc268800501ba0bec0f580c101860f441c3824081831944034806d0306055405c8e31013216ec35d85cd018201a424140c1965203045c542fb80da060c0aa80b91c62175417d44d1800a2d5431c8b45169e2d0403483d100de00142ad80990b6e16ec36486bb0b3e17d44088b1f052a13440e34811800a20440628abb1605204603780051bb2015459f80290062066401383371699202e18d818683e707cc59d475f977a2e8c2678bc68df70f9478183e503061bec03681550e4f008c1b34723852a044a37dce65000a060c5a78b410df612642228ed3163d1bee0028069168a2d4c7738e3a8d9b2e5c7698b328d672aec586464f927638845d142fb96762ecc5d082951c860bea2eac06d0306055405c8e31000a037403483d1099e2e242ea8b268c7300143914601964e237c5ad45d5852a185217dcb3b01822e820f9c4cf164d030614a810c801f026473485b6800b001427f800f000a156c1e38f06800b003c0f985610ab6030400280c305f60b644ce89a109f60cb45b58595863625e217dc00f000a156c30040058a16030400783c7000a07cc0c185350a52156c5ef8f0305b22e646ef8bf5079e2cd474d82950566247a17ac80b05e9030600781f30306158429a85290ab6030477b80c304820f44584806f10ca0bec1968b0b1bbe39741598bdd06030c6c17a42fb8ab63bc2120c5610a6a14a40408bb300de21941968b6b06360bd43e282cf0555030e4088bc68183003c02c8ba91d820f3c76e8bb080b30f1c5f2400f801e13fc00280590a1603045cc4059818601641188183001e093c189828d061e0c547574059801e093c06180050a16060c189828d061e0c542ad8baf00de21946e582091732082c0c782331cc5003e061800503e601940c1855b00b23a7471080990b721b2c2eb85fd0c9e0bec120830117be02046ef8bdd0ebe133c37d838f001a003c1d0814903ee055c105820f15e202cc04843019c42019416c8727029a052c742800b017a02fc0ab81f50416083c1068bd70602387478a8e5d0c710c0658e8aff170e0134359424185f6001403280c300b23a7471080990b7a1ab434485bb0d7617340f98ba91e1e0dac5d981f308723bb4120863885f7001403280c300b23a7471080990b721b2c2fe85d70ab6093417d83011c562f7a180c00503e6019416c8727029a052c00580bd02ae07d4105820f041a142c58c8af716fe3c0c02680a101150bee1268e9d0ab638ac5d74059800a07cc032855b05f60bfc04c85b70b721b24365859f0bae193c02c830117be02046ef8bdd0df60cd46db8bda860301940f982d91c36053202cc00500ca0bec17f80990b6e1b242cf830117be36dc5ed803117c20162180c00500ca0bec17f80990b7a1ab434485bb0d7617340f9830117422c945cc83d70b2a2e7a180c06505f60bfc061855b0baa01bc18080ad1cea082c1b38025040d175617d80c303e615845d98ef30c7215dc19685d516b50c0603780c30ab60c02359c0b3011513460c782070907082c73a42fb8906142c49d80c3000a07cc2b085350a522e645ef819505b20bec1068b7f03c60aac194880b12f1120e28580c3000a156c5cc8baf17be08fc037824906030824102818f04160bea061c0c309fe030c1788005177e13d42e740c3800a2efc0f980651772120c5e38243013216e42dd85bd0d961aec35685d70bfa193c2e6868909a2030c74e83011745030e1eb8bb9178e07cc5c580c3178a16567868240890700142858bbe800b07cc0c185350a52156c00283c7079a0f242418e3f13223c246ef8e5d17ba2e5c76e82b316660b6414a891e89a3156c2ca400587d21574002850e85f7019404c85bb0d7617d40f98e2f05f6071a061c1830932111421c8efa800b00141f28f08800b0014060c3e51e05001626883e503e601942ad80051722377c5f2823317ba2ea404c85b90d96141c2eb864f014a027c73a820b041e08345788b790092023c04583a102ae0e3c0f8814a800b134427a81f300ca156c11a80990b721b2c2eb800505b226744d0814d018603044cd84b70a961a762638e8f0d390016268823507ca2f94002837106ce0cdc5d544d189ea07cc032855b1772377c1f28be5177a3c0c5d18e9f1cca26744d0809909a2266c2dc854b0d96131c2eb869d029a1b3406180c10d65001603280990b761aec2fa85b90d96175c2db86c90c1a167c0f98b89175201640018005029a071c17982588473) (ReplayFast.packedGroup 6 0x2ecc14a83328307156c3af8e9f1da9030e2b0832d02e600140c78ac1178e060c5e240c18ac20cb40b98e6500ca03045de8b650636030c0c28bfb0a420f1c244418596ca2ff40328ef70aee02644f089850b6e051436485e50316127c5fc40c3977a2d9418d8005159a1584196855d04a22eb40c282d900d602c413181f48183158419681730182030c0c7821d0b460c5c5af80051d51168e5b58b590a6a14a472e82b31642165614a829b8ae624fa10ece6500ca0c6c10e8ba11d6a2dbc24a8e570535087618d8065043a0f4404c85b70d921794244829b09291226037855b015a0e0e102820b1c5d087618d8065043a125424c8439053617a435d85cd1d7e02fc391429b8936063210ec06f0ab602b47078205041638a20c7c561065a05cc0c7829b043a2e840c18b9e853717545b4421d8ac20cb410e83d100ca2ba210ece6500ca302477b846301320a6c18085bb051a1aec2fa81e1038e06445c3418f800a2b7455b8db915b20c6c2bb89e0818715841968e65000a2b045c580c3178e060c5e2838307c6126421c818f1cba2ca476f80bf10f6044a0c7c06f0ab6063c0c88207043a2dca1c1c365015a126421c89711cba2ca21b2c06f0ac215742ad88a10409060e29a852908c615dc14d82f5056604c43fd40c18ac20cb40b9855d04a2168c060814b030601ac0588263815e0f64287418382e6158419685a30abe157411481710306175c0608561065a399413183d9092a126424d838284c7157c06083e30911060e7328b5b15da0c6c0ad82630afa20e20a5c0050ab62b7455e8ab7099e0b6477a40c182e61584196836509a2052c06085b8829716542688e650296060c5cf45a39746168c5e3417382e609242ad806f040a082c73280650b9e2ef45b2831b00b238ba2e7c55b02e60924763855d0ac2156c0378249040a08240cc822d04163994032800500b2173c1f380af016218b456045cf8ac20cb473280650c0218b405880af07b6019473285cf0b6e1b2430685d51dfe2da2316c005156e0c6c7174601800a157c5608b5d178a02c423180af07b612b45df84a113ba266417b8a7482e73b6c0b945d796b238b457545b98baa2e7a1b2c561065a2e24060836482e705cc5d682d9177a39942b0832d16ca0c6c0fa83e70a43125424d818d0bd61ab43098efe83eb25e44c2855f17f611f4255897a830b2eb45de85610aba2bd20b9c18507b6399403285610ab60cb40b98b8917162d6416c831b130225e41c3846301322e7c2db84950d92126c78941738ac20cb40c283db1cca030424a8499093610e41c180b30a420b640fa86390bae18b4300819505b2019404c89710b7205cc590462d8ab60c6c3164639800a156c55b831b130225e41c389711cba2aba0fac185018239942b0832d07b6126424a849b0706148416c80b30872001456085d70c0207d2316c981070a0ff44ba46018a6a14a42ad838713023974159862c83eb0014560819505b2019404c89710b722ca40b9c6cb0bfa07d410581728a430f6c24a849b093215841968e65000a156c55e8ba316b60c6c2eb852113020e1c5f445d7807e14d429482f5056604746da452180ca14d42948145031617ac35685bd01320e1c3d28e5d05650e0e21c80650ac2157c2ae855b045205c413182d9032a0e0c31c852115ce083c43781f5070e3852290c52105b218e42b0855f02e2156c18d886b1302209c1078e4b070e3b34021897115c604b46da4521800a2adc7168aa687070b640028ac116ba2bbc0ad880f104e084418c8b7303c22eda131c0650ab62e8c5768b5b02b60c6c0c58835106217ac1c38262818315841968e6500ca156c268859507060b64300852108c62da418d8981070e02642dc85bd0d961ab42eb85fd0c760304199820d051e2e140f08bd48c0317545e24383807e01cc05a8561065a0fa429a852917462d6c1c1830105360acc09880608b2b15842af855d045205c42ca82d90c0218e42318b691c5a2bf231cc97910da0c6c1078ae68c032d745778bc502b6118c415459597462bb45ad8bb102b60c6c231883089a3001455e8ac1156e36e416c8594830b06145c482d9171615842af832d16b20c6c4bc846309a22e7a2eac4630a43079c14dc5610a6a14a4155832905e9061614d8e650ac2157c196818509a2052e058806506ca0b640ca85cf0b721b2c2eb85fd03ea082c729852102ae052c0a380bf1671173e2e78ee51801173e1e480988a4302c40b943658abe12b45d18b5b17622ebc18d8463094227720c2c561065a157c2ae83c102e213442b0855d0452157c256852105b20d94231882b131a26644bc886d00ea061457345218abe12b45d18aed16b62ec45d783a5063612844e2429b800a2af416c855f053613461f384888307118c78a818289070a54748436595fa2da4600815b074a20a214dc55f095a00146dc8ad915a22adc250899884830b64493423987b202ba03dce9700f507260c881c6830730242af84ad18060b6478a899909422daa060c1f5001606540a68b9708c62e7a002cbd7018200140c1824b06260a6c33d40058182060c2ad81c9045e0c3c1898315051a00140368e311c9e05540ab80210172082411c8600800b00142908b408393030427f81c9078e3c2406041c981820724771806d0306055405c80211c9e055c71880c10ab60c3c1898209062a)))) (q (q (q (ReplayFast.packedGroup 6 0x17ae32086368bc7190431045e18c82182a2ebc6410bc5175634686808b9f1a3433b45cd8d1a19c22e4c68d0cb516f6346864c8b771a342f045b98d5e1a922dbc6af0cb116ae357864a8b471abc34a44fd8d9e13f22cbc6cf0d3d1656367869a8b2718f4333458f8c7a191a2c6c6ad0d11162e356862a8b0f1ab42f544e78d96139a2aec6cb0c85147635c851c8a431adc28e44fd8d621472008c593002113ee2c7801089cf162c00844e58b0e0042271c3d706d51386771888c89bf01bc6f644d1809a37821cbc071072d024e0358092811f01ac04742878a820a1a144c54105110e660388398873b01c41ce44898ab61382104c06f041107fe03781fe840701bc101420580de081221bc06f1b55081e0378206886314fc21844358ab61392046c06b0119022e035808a812301ac04844338a7e10da217c53f08650e2629f842e870f14fc21a43838ab6138a1b2c55b09cd0d862ad84de850b1504142428b8a820a2a141c5410505053e036814e82a701b40a94333867e3732192c00515a90c7e0028acc8603001456242ff800a2aca17dc005158d0bd61278ed8856717ec0fb42579d2a0152120c4a506ea3ae210ec4b9004d07ce0ac8e951575063e357860882db0b94112416b82da15b40b54183846a0c6c12941558c1e17f20a5c4f30775030614a8e1281330cdc1ae4081804a070203dc63d0ca5016600285610a6a14a42ae80c1028238c412b8329055a037403d8acd17ba2ef45e78b331dfa0c5c48c80591d3a2eb40f881830101016603d8b6500f62ef412b8b970ac20ca429a8529018238c41568b331dfa2f745e78317127e246438982350282037404c8bad0ca2082c73d84fb00b22ff204cce3303e22fca040c86310c20bdc434407b80d203040a085350a5238c412b82ad01ba1584194821d00f62d845e58bb901322e4474e81d70c9e2ea45bc84cf041a020417d8e7a81330c840a084fd00d203741498233126624641c38e7b041607c43288ba880f7030412b821d00d2050429a85291c620ab406e85610652157417a8387070a055474e81d70c9e0894120818f1c2202a40a5807b16be2d5c5ad831705220834431407b8c9e050429a85291c620ab406e8561065201ec774809882972d745db8ba30522052a0c7c64f028214d42948e31055a03742b083290172031c0f9809916be2d5c5828317052239c204cc31b013238bc148818f1e0107ce5ae8bb716e62c3c14881f2848301a41204155818208740f2815481330c6c7178099123216ec0f886bb161a17340fa426380c6084c01a807684af030412b8005159a076c5cb81e116fa06445ee8e651c622ccc14a81c70be21b2430685350a520acc5de814101ba15841968b650636246412981f1041619445d6425783ce08720aac561065a38c429a852905660874034814101ba399417a838707120e1412081550152027412b8b59052a38e474642579cca38c403d8ee904ae0c6c04c8e2f0b6e082c3648e530bca055c0c3407b86ca01ec18d8e4b1c5d01ee5778b731746084401a807a82ab3994120806d02aa02e4063826316b22d5c5828295032200e40e3829b8022165c2fc426380da05540638e4f02ae399471882570636396212bcb8b161e2dcc76f819110f607d2120ce3116422ca4591831b1c5e082c1068651164d0876034814101ba38c403680050ac214d42948ac7158208d41968ab7043a0c6c328886504160acc7178387060108760348e31000a2b045578ab70636087455580bb048205ec56c83cf013216dc2dd86c90d7617942e6818d021a043c146847b05e909060028e31155e01a47278157030e17a42f586bb0d5a17342de810f013210e41e383cf09322b6210ec005157a2b042b0855d1dd2031c55382291c22083c0bd88810aea2b620fac0bb0219052e18c814a83e70c64738414b923207c443140c1800a03040a581df1565063e1068b76831700941b0414b8182052c00281df158d052e2b0832d01823a742ad814b177a2d945d6831b05b226144c081f505fe2ff427b897e8307075c112414b8182158419681df1d3a001456084d105fe052a0b9ce1503f103060608b4f00d22d247328b450ac20cb459e817303062d541e885aa830b05fc72e41839692037429a852903060e1c18082b31db639720c1c0690b5505ce0608b45167a2d245a780691cca2d4c77385aa818701146da40c181822f740618b6100ca2ee45c8823313de02642db86c90c1a001456381e717960c8412c40c397722d845c88233000a2b1c2ad80c307ce05cc05a858d000a2b1c24a84991cba126c21c8b2f017e043c2e486c90bca18340c4825702ae056c1058e5315e105ce1f3855b0b1a36ea061c50b16c22ee45f184630ac20cb42af8bdf095a128419289dc818305cc73280650ac214d4294855b065a030405180a901862e5c5de8bfd16ca0c6c0c28bfb02fe0acc59985f3052a246449f82d909f60e0c5d640c3818202a40518561065a05cc00285350a52156c061817f0566060c102818b16b22d7455b8b6b16420a5414d831703ce2d7a0c5c20b0a6a14a415982f51cca01940c5831b0be60e1c717418b8a6a14a41598b8b178e3b7c18f829a830714d429482b30ac20cb4732855b0306062c5ac8b5b16d62c8414a824083170bd4032831b0be60e1c0f980990b7a1ab431d818b099e16545c4418b9742) (ReplayFast.packedGroup 6 0x1a0c18487170dd61c540a2872105ee1c2238bc7170e930bcc17e87488e2f1bbc0a286f380d601b438446838146006c09587291302182c37680a50de612ac23c83130e0e1bdc0a2868316711bde2bd86f68d0701ac03681450d061d6c17e8709964e33fa341c1450816117423386830bd63b843a746f38146006c09587291302182c37686f30dd61c5c0a28b388de70c54051801b02562604091810b00d601b4379813105a62c8c0a28b390b021d54384845d01b630dc60b8ca500562cf67128056967301ac0368b3919651bce37982f1065d1bce2a482610b021bcc0a282dd0c6217ec14c82b90e120b8c19849798a8225e259dc06b00da102c22d84251673340c0af8c688e53028c05283130e512cd617e87648e531ca4051801b024604bc1974b238b021bca394c0a30036048c097860b0e522c7e2c187148e531ca4377c5830ddd1ca658f87288e37006c00985410a7e041a388c02b00ae385c18e460b8036028c0918b230e222cd4388801b0146048c376810b014a01ac03682f106120b9c599816b01b203b430585810e35182e30585810e11182e2a48261057209e43058298966b2cbc173832a8e2f1c5c22d871a966701ac036847102e12cbe2c187298af61d22383c57b0e411c163838715057a1c12383c2bb05721c1a388c01b0146048c59186ed014a1c442b582ed05ce0bac1848728964701ac036812f02d51ca6038806b002601bc38f87450dfe1c3417982b71ade324c0f882110ef218fc6a647118dda006c051812302563804035806d02d605c406c80ed025e11dc3a887630e3e1d643868711056e0cc43a247118816054430f85cd084e0d443b846ed8e5e1c44376806b00da2c8c0b884710e512c8e38886ed05ce2c8a388c0a3014a0c4c3884b298ada0cc2388cb29065e1c42394c5810e512ca6397801b0146048c16b8b22964f32b40af8c64964b05640ad8c449647160c3924b2182ba31d2388c72f0e4a1c4405180a506122c7e03582bb16422c7c649815b1a652c860368d15163f0bcc17c8732963b012c047443d8a22145c21e4b19823a104c1c4844b162f0f8c24941a5834a069c29e4b13933a0bb40464b0f83221392586cd3702b63472585c069079e39fa584c0f105152c1624e848695ff36241b88d8a95fb0f941b54af78af6160c4f64af58832110c1a1853c95e311c441ac41310692bbe25a84c295db0e941d18c4695d719b43514ae9899e18b2573c04d02090e36267838c8b2316442d74ae39c2e01da320c03b0c811406267850095bb01bc12380ae95b302ec05f8c3689cf0cd427385a095ab014401341558462094c0aa8dd683ef08c40c9820d03ed2b460bb80cd02552b361f1836a93bb0f744ee4ac784ce0bac1424ac582f2091c18445df80ea0ebc2ef8164958311dc0448174957b12cc2604ab78b2a1a3a559c4b31d012abe0768284955711b42b74aa788da0e22084c0c7029d040e0848015020527be274856e93bb0cfc1b349c5897e249e2fc86a286c7249c1d6435986b200641b1499d8166023a4cdc5e304ed266633f85b7075926460e58691097e145c21142ad8aa60ab24c6c413085d2606209843092f30b8c2b7497584ce0a1a4b8c1a302a124ee2a9811d0559249e2cb8654923f154c08e844a91bf091c18748a181f60a22446c0ef086121ee2f0821690df16dc33f486d84be0b82435c06900ce2182432c3d910c7100c0574861896a135a41ac0fb086111ae205846a8b87091c2e145df8b6e177a418c06907a239fa349c56b0ada0eea0c3c1870d2601da415c04b011920a61cd839f06723702408c47102e9203e01f808c8f8b0a4408647a580ee1a4c0c4475f81a6053a391c2cf02551c4e09f81228df70cdc22286708c5b08340c9862c843b12ec10e46cf897a14f2366c4750add1b2e1a183410a7908ee175828282e7019c11d82d902e51b261eb836683eb0a540fa46c1820a11d40b846bb88260e2235cc40b08c91ade13382828d6b0f2c73f46b382fa02ba358c5a90b260fd2357c4eb08691ab67378e5083eb07d42e88e411d651aa611e8812828f0b640a346a583021a2234fc503015d1a6e062812a85eb05f417a4695851a3aca349c5ad0bcd1a3619d835e8d13093c6e446818b8e16ba33dc4e9086919de119862a8ce30f8c1b646679b320f4c6cb45b382be00cc2d9465b84be0b6a32cc3a900f1194e23984308b67083c2d94651894a0622327cdd1002119361eb84048a1b14342b7464b813e02741874647804a0d72321ce7f1ca1190621080de8c7f10d425d81c08c7b11cc2b7463b833a070231cceb700ad18de058803f00c1089e0be80c50245088e113856b044518b61188e8903ed173e2e785208c570154314c5a70b320962312c0b3076e023a311c33706bd188627682288b6701dc2d981f68567019c106819305650cee19e833b0a79183e02a82011c25182e3118616856300d4109860a85530aa429782b0856708c4159408180320202305c0631d1506de07881b68c130f2c777431d80c60c72300c0051b71051e032814683ef019c0fb414980ca05220a6c065029901de0318076871b01a41c6438b80d20e2a1c7c069071d01e6031807883f3019c0fc439180d20e422fec6c10d6917ee36086248bf31b0434944fb8d7613ea2fac6bb0c51171e35d85c689cb1b2427245f38d921aa22f8c6410c7d)) (q (ReplayFast.packedGroup 6 0x30aa68bc51f0add341e1fc8d0587c2143a094c129027933fe026822c99f715fc2c189b2834721b40d1829699f3249c26b4c01980224242bf88d8997319b42134cb7869e37aa48ac3fd09591df63be8914995b26942bd89a29957116422d8a189953178c0a8427d84fa10a2652c57b13a5324e47e857b11f531c62bd89e8833f067c122820898db0b941964c69818e041a226c45908b611345054c65908615ec4204c5f94a215ec529484d8af62132629c907181315ec4844c038af61ea2600c58517f52ff622c845b11d52fee4708bf98af6238a389c17f0e252e7e1f08b9e8e3f0d3438f4b0587962c122d9c2310b651a260358688963f14fc58f438b87920e2a5fac17b029d2abe1758aae96ff00cc5bf473d88de1cf2589c0b316252fce0a980230ab6393c055839f02f201625d9c17b17651d6e076875a886f091421b4be986720e1a5f2c35d07112f8e2d285870947128c0c44be180ca019c4364bdf87ce2f7612480ae97b706b410b487b90d606b443d86a697ab0a4c0e4469b8a760aba094c1290d3604fa5e5c0b301212f1e1f38bc5830212525c2c70d0ee21bd43a880db06a22c52590cb851642340a5dfc46d08612ef62a885470a9a2a825dcc553088a0aba50fca1f069a28f25dbca5906a228ea571c02b15c52ece06a8e108d1302c43444bb186ea12941fa4baf8df204425d6c191047e071a407c0b1101d2eae02080c5025a04025d4c17b02112e8e19b8db097431edc3d482b910190e2e19a83a307152e7e26e839e95c72b8c02a4b9989d612e41ca836096cb11c41768b64972f012c0454b91808a01825c5c47702e92e2623983868847102c2114b87851a2b125c2c15f02b231a25bfc15f00f12df623a89808bb3171c2ec468180661a025b0c55916c20de25bcc2951d052dde2cd83f284fb19cc2f1827c96e708cc73f8e770b3e386a5b7c47909552dae0d6827d16331cd426245918aa62c6218ec02f0426164418e4b69842639d25b2c4f10add10f621e84c696ab15045aa4b618b7a1b125afc47313011a060af868096bb0a5411f82be96b706b4262468180f21a0406f4b59896612fa5abc2e506610d6e1ad8abc8227073437c811295830bb45604b5585d636b25a9c60b02a1173e2a885cf1c0d2d462a986ca969f041407f8475071118e631c8662969b006400f80251693367c2174b459b9e0d9a5a1c3e506cd2d06050809f0a0d2cfe19c8396829b118c0a64b3b88320d1e1a3853c967314f41f084d9068e0e6259ac5b90cfd2c9e2cb8616964b178c36385588f0b1e843c280db0fc12c8e25883fd06b92c7e20985530a79271620a835c93370d3c3c0c4b5097d1b062a9844a8a27144c28a86c08edb11c4256475b85922b1a3a9c34d097d1c861a789908e3f12cc25f83ab0e13172434b4707896a2714269470585da13cc04482288def12d4260835b93361a62091c1230e121cba091c7050e521bdc1ad83090dfe1bd436b8123014a028c035806d0ea201d43b1814518a6318c148831318c91c161ad87048e0713a428346f78e3e0d6e1ad87068daf11bc390435b82460c24381858106b61d3c37b857b0dae11b43b646d78af61db42bd80a500d6007403687210ea601d43ad878086b70c2438185810e9e1b5c37b857b0eda0c24091857b0e421d943a98145014a01ac00e806d06b51e060e987808e7b01c4035801f002613ac39e478198c6314c1498c5e8eb705143b2435b80ea0d6c629829303a6317a3aac57b0ed91b5e2b686d68e9f0b9c19845218a421d262e684228daf0c2405280a306260ca21adc07100d6007c009806d18c634641d3835b1a2d0c26184873305ae1b5a381c57b0e051c8627787208e7b0d7c1e1473989821cd62d1861c8e670b94377c06b00de1bba36cc25d04f10c2618486d88e530b9c59947098af61cca36cc2d70db917ee236898086130b5c16885fb05ce0c222fdc2d70daa006c16b801305a203fc105806b003a01b42fd87090e521cd436c81c10dca06b462e470985ae0b4400d801301fe17ec05280a300d61c2239bccb502b630ea384c2d906261c2239ac20f02be33ea394c06b00da30dc1078caa8e4301c403583fd07811c6625a84c08bf701bc2fd871902b6057465b47198bf601ac0378c3f02b231b238bc0a5014601c418980588e2b12d40f884d48de712d40f886ed870a135a360c42504f2182e2f18672861301ac00d801300da1b040b5429980d601bc0368c5d1a0a083c68341238de60294051860b05320c24189801b0146048c376832e8e0b1da42be87808de70a6437846ed8dda1bd2378c7450afe1e02376c12f0de50c26376829906111bbe27882288d0716e431943098e3e0bf43c042998dda1a0c18482988dd7168c25f430985e215b400d80a302460c2416b832a8bf701ac037806d18c233e40af8ca886131d2439082f70e290a6630586f705321a0c05180a50626006c05181230de615b4097832a85332c7c30586ef0146029418486830c161bb4375854904c2006c0518123021601c4035806d028a319468f82dd0c6217ec336829905761c14378846d08de1c5c39b873501b2102c1d384268de301ac0368c650e7a33fc0af8cad01ea2cec39b46838146182c37680a50e521a0c37883130e322cd4379c06b0de61c265928cb902ba31c2375c5830e711a0e05187290c161bb4052806b00da) (ReplayFast.packedGroup 6 0x348a7b6c225065a3dae12382089ed315ec5034f67922621724a9cf0500b125064a9845f12812cd604e8b349e532ef47944f659a260c6c6814f6387c60d9a7aecf5d116d3d864d982f312e53d3e6eb839a928701a41e88e58928325044a1845b12893d067a08f4e9ebf0cdc5a24ed5930a07c44f847138e2604d222ac4551da9244e46581f112253d7655181f1136534662a98d189eb710d428281fe81cb03940134f59910a116c4414f5784d209ac0134f5184da3d427aacb410a1d18960258624914f221c453845911313d4e0bf813c9ea309bc0134e0d87b210123e7ce0d00b11f2e3e5845b0f9d3d3e4c182fd1279298623f8a609e9b26bc27b89aa9e8b03ec1454e078aa6106c137853c9b0f10342408e06940f3d146c38a069c13154c7044f4b823a0aa27a4c0ed05153d1e29d82aa939f1f2440682bd0f51258e4b18956937726ec4df89d308b2278a4ddc9cf08ba116c4dd4f459446297c22c8a929b0f117422d8a169af3361c6bc831b1a691fd618b83191a611fae17987c08fd31fa43fa84810fd53d0e3fd847b0fe524be4bb82fd125d3d0617c82f712513cfe276855b0add248612f825d12413cf60ca817294df15145374f3b89da0bb42ad8f3988e215ba79bc4ed0ab611c46e94f358fce1f5422787f29e67270422b89da9e633cc43f24a4387fa12c23c7ca43057222e23c6c78f08ba1e324e6c9b708ae2732798c7d3089e1fc258ccb1904ed3cbe78e88809e5b12d43a94f2b87f61262777ceef1b413ca62a58a6c9e4f15fc48b4311813e02741884f25915e06b44874f23866e0da2790c4b509a53c7e35f855885a30b441984f1d84ba3bd278dcf0305050ffe1a883fe9e3321fc2bf88b69e2f288c78ac57f137d37966f28d529e2711c42584b35814212621ffc34f13f10fde1ff83f7015d1ec659a8da08f431ec43d04b8b971609da788c4d3166a11a2787c355070d3c264ef82b712bd3c0e0da81bd004d3c062a982cf1c110f1627783c49a9b353421146a38d463bda44ec1ad11392abe16a8aae9ddf3bbc5774efd9d82185a74ac4071d292e2e39a8aee89230f64248459d8b3a1a3a042c08517153bee23a86ba8fd311f423f87e89def12d426a4217835a2d6c10b85e10d313bd60d686f69de7109c6a6878087570e141d54ef1835a3972777cdf50d1d3bb6365836c9dd70d442118ee99a9a1312773ca750af63a9a772c44b07c6125275fc01700423afa76fc04702093b762a884090a413b6e05584049db3106429e4ed786fa0d241dd4ec19bea119a75fc10502dd2ff61a58dea94cb0b3449d45b78b6e19ba529c40b1b41290e15e892e91b3116c22e87ce917f236415d88be940f294c22f8a0492c7258c22c8944939f281c4e748f791ee23ac483845911f523de47b8bfd08be239247bc8e908ba23da503c45f136d254e4a9845d128527fe3fe879b8fa611643f247979d821e5c3cd82bb0f4d27f64ed8e0713d922e647d88d3057622e249ac9351d7d11364ff844d13fa3b5a4ffc9ff140e29924ffca4314a2115c4ff4a0788a211745034ec78faa15ec3e94ec19d823b1c3e34a65942a113c5324ed7948e114c50147cd8a8615242a2896c88ab115422f87cc9dab1f3c22b87ea9d9b15242a389309d8f0af415b87b49d830ae415e87ac9b7736ec1e14ebf92c60adc4f1493585720af449a4eb987ca0db275ac33907393abe023808a9d53146413d4ea794e615f45424ea5890211f45324ea388da12b23d8c2b90f613a7e2bd881c9b5336a42ac4e9b8672013c1ae4e97939601d44404e9586920e22433c2b710cd3a46028804d070d3a3e278850e8e9310241a7899b0e921a5a746c40b08122982745c1d303d12a262c08a889d13288c742c57d142937866048de08edb1db47074e83953615fc4f34e7b87aa39ea740c05106bd2a3e2c189ca8e831d042bd8a8e9cf70ff41cd4e7182ba0eb2734c34f01b638745774e1b9c361a5a732c2d70661398e479857b11e1397612e8276909721344254e59817639da72bc99b119d394e1d68709098539461d687090f01392e1f484f50a1d390e02480929c7f097415c8276868f20742bd881a868b0d141a34e3d916e15f44534e3b896e13dc2694c098b02302271cc57b121938ce0d68075042d21362c0884c9c5f178c13d4e2d86a21e02715c25d04f528ce519857d148138a654d857d150d3896024808c9c431cd413d4e0f9c1e30ae2c18c2a9c3b1a5c34c85e30b9a146e13d851b084d386e2e684289c2f151c4ed4c5f98be15f42c08a5e9c2b0d4425f4a8f8afa2a3a707c85b0afe20da6f6c9c90afe2902425c85b0afa212a6f0c9170afa241a6ebc3d51a090e661ea83989b9f0d446f44dcd849e143a6e5c2e5045937262fc8aee9b770e7c1ea83c497d301c401380ff17d11a8e3518db98bf21e02541ca830afe15ec4ef4a8393c2160c54240dd9506051406e4dad828a21b2652cdad0afe32926d6c9d50b06297a48ac46f122929ee7518a7a8b0b16146d5c5810b0615ec4f245859b5615fc2c28a929b5727cc2be89e29b2f365c6ccc58317f1365e48b857f11c134ce05480ab1a65362e0bc830e9b1310640134d6f884e35362e686969a6f0f841248d33841200941cf4d1f8d7e18640e582790a36109268ec0db0f1527f622a845f13f9346620d853c99f312d467c899a985715ec41c4aff95fe))) (q (q (ReplayFast.packedGroup 6 0x83c67146398c7240fe19f8b4293a7274c41b80db11c132d665a87e69af3112429e42ad9ea20ab266bc1210d811fd63fa8d788e071c0c66b83a718951c0e1d483a3189118e612683e50e0640fa0fcc2d903f10fc631c83f0a07f09341f28507086a0d0c1b3503d9ba2004281dc047020d40e6027810687e30e8c1f84daf86ea347631c83f499ef012c8054cbb86720d7a280c23d0a011eb60bd8e4e8f571eac3d64cb59a3a1ea2653c0b51f2d321e4ac899705e62752635c1451bf5318678182868e4704fc39181369843102422884248e5707c4038806b00de01b403a8c8718c20e140a2872a96432c8465d47558b021d52310c06b00de188260fc4f31b5d304603a83ae82470b9409147378e6e329a607cc6b19ee057465a4c0d981e307c606820d1821307e107821118410c261848c1ea06f01c4037867a984f056c0c44c1f9f92048a184c2cb0611303e6078c1f0426309a81ac2e903720892819c57b14d540c629f8623177540be2bd88eca05b1f1c815c57f1019070e0e181e8a05315ec4ed50278af6295a803c3af0e12131245cc51904ed1e6e81388b908421e6c2bd9027117210843cd845d0fa91e6e29f879b0fe215943fe9007096214fc1fe83590a162fc2803c80d200e40662bf87c6a00f13d480c85650a46158c28784ab200e100c2468add100a122427b8808a04f22e429f87e70a7e15ec3f250259c6e12fa811c1ad06b5408606c813e97d70dcc1ba8beaa03f16b45bf5011876e0d626b5c3b7105522e62b38e65202215946b584aa8f1f1e3c45c8957056e274a80ec5652037123425550198aca122c1fd84a89ad735ac06c844520253e062558f2b096135ae7c0857b0a7e35aa7c0c53f14e23e04524501784960c3a80ac1810955404e09b81e7027140462c285671cc932ae2a0853f11ee229c0d68a8794aa32ac543500f88ba403a7c7c2cf1f1d284e5098cab1401403e22f8a4ea01b0114311500b8a7e188a804c7fd0afa2032803c567065940163d381ad1001400e2bf8a709e870d6456447e98fd23d0c3ff4f11870a3c42800c25f03e20b82366c53f05da1b327ffc2f105b5191e00b86469ffb011c04949339266009a158c31b046a0ac27dbc4751f6d35f601f8d7c9ff701244ce417387a2133c0b94ff992a60ce402c491f8826247a2cec40b096a0d4425f83850b393fde2fd846d1fe3013c1c44cfd85fa098416d4c639fe2318c0ae8cfc9feb0ecc023899c9fe711d41c346b7858e1ada7f8c15f18c53d1e2bd87c89a0314b47a3497f93da25fc17e893898e734040ae815918e53406633815f1a0132ee6268cb302b632f2637ccaf02b632ea631cc6f02b2318a7f7c7710dfe06b43864fed8b0e184a7f5c01f06b901de01580769fd315ec4014fe79b6e12c27f2c2e702e13f8e0d281fe967f0f7c59f4fe188da12aa7efcdb71f313f765f982fe9fb710e45d14fd98056015a7ebc5fb08da04fc255813708620b340bf80d102553f5603a87929f9f00547e74fd384c20b7214fc2a3053e0cba7e8ce5b0bcd05560c9820d02a90ace6208c3b056630fa7e7c02306b9180e301810c84b308c412c4fcd88da290a7e5c4ab05ae0cbc0c08ef88b1f163c2da4ddb8082376a7e4c2e506513f1e31b81e882db13c40b64fc5825e03140934fc381b61b62447c11d02791a1e343888e831701440c581c09f830b9c73243f187920fc27dfc05103813ef67ab802701c20a127ddc0d9177d3ee607d8ac68d0f15ec44844858a7614bc2254149890a052472d86869f6f367c1c44fb583d6196a281cdd70a060d827d9c56d08613ec6183832e9f570b8c7d54faf859a0cba7d6c2c51c093eae16286b69f3f12d42d185b91f3e13026fccdf908cd3ea64b589eb056e243a008c335007a00427d3c02d017a05640a48f3500ad08e605a81810471081605e8148834f08140ff81a706c13e9605983d50766023400c83969bdf11d46f74fa385ce053a7d0c25f09f93e7e77b81a903d608927cec1a504113d26174826705920a1214dc19105362eb269bc2eb1e910b4617182d0911b11d4446468989ba34da1dfc1810d110ef61df856907793e6e1b883029e1701947854f9988da12c27cbc04100c13e5617481b905053e4e06d81509f230ba42b74f8f823a04ea7c6c07d04593e0e03580710785346608f8f63089524ce7a88d1891af3e0c49f82b911c522f645e893311ad3e2e08a82ae92670ae449948bd857a0aec45e4f8992e627cc15b89169afb02c404749bb9376365a3fac7f51afa0c8469c4f878af6273a7c2c1f10cb526ee2bd8583057224fa45fc935117d250647b89bb056e25027c1c2bb057a231a3c7c78f11713cd672d85a09e633cc42bd8f349e53150c7944f8188ba11445064f7f85ce20427bec40b084d35ae2bf8d6b19491eae17b87aa92c7060418749419282258a7bdc4171c213a960ba8171018e2b9a530cea514c229ca7b0cf6113e53b662a98ed894df2ef45374f7981de12ac0b58bb3086135ae4df844f13b108560f88214939b2734228845d1371350e2bd85830f9132166b58d43042632127b8c0711ee1351e6a38d6d191e08446a54d479a8e08341098c889a8f31f41078d469eef3b2402c4ae595ca05c27bac1f105b53b6e04e8eda8cb300dc32c4f738332081a7b8c339004d3dbe19c8dd7072d348e05d810e83e734ec6188cd503e6) (ReplayFast.packedGroup 6 0xcba0d0cc3907d203040058125088a313c25783cb0dc63952055cc39094a313202dcc4d06ea0f8c5708adf04020db421c8445034230d402d859f1d6e39bc05581d3051a0442055c24b048a09346228c3f18a2019c0554201866e311c018833f189231341ba83f083f33adc02d41ed988e00c41ba83f1039b277462441c786e636dc623417d866e2d0a08ac115029b030400e8013003e2d1208acc0b188204540058865078e002c24a4115849a093c61e8b7918890436148904c8183008c060836681ab080408740c1818230d406a80b9078e0f7462480691cee030461a83e3039a313a068c295038d030606080ad0e4d033e3358031021903063938115187a033c61f83c7018231140668c3700ca035400586aa819f0f740668c370042082462483c700ca03542e0807b099a033c23183e3189d033e1e38023002a0e441c7833507420d7462340c182fa0f94011817d029a033461b8115187a033c06880c10a0e002c5708adf099a07b429e84db03f107b62238498829b05f40668c37022a30f401180cf01a203040f685db017200845708adf189e0a3c624814d05b230fc10484db0a7a112475c428f986e0e7c26684dd03f33cf461f40c195c22b7c0fc8c4f079e312475c80c11af107e62228eb883db03543098c391dfe31020becc51019a30dc03280d502fa07b42c681f90872008c2228c4f189a15dc58286c9189507e6011836882fb033c066802307a60f346278c4b1bc636c208ac0cd186e05f41518c45022a047c0118eb906660db46288c4907c6313c23185770ff505f601081d28227071473540d5845e008472681d304de0a340be8c51022639345708adf188208c411a8c3f188a136c15182a50a7a30d406a8c3713fe183c0e2c02f2091065601782c08227044c628817d846e3102089c3e5045e141a060c3e109b20e7a055c3cd0486204a04bc50b18a102567b18019012a079c6da8139088a138a04acc4112e230e419f8c4900d20cdc6238c4b0e060f2462684a506de166c1f7400b8f6630f404b8c4b001630e40558c4f02fe06040bd8c35188a30dc56c823f052a019430a83eb012902ae04b8c4b187212841e587b3187a02ac61a817d02ee311461b823f00ca07b42c381f88157025c62583cb0f6630f405580c102f2311411f829506d6277421c8c4900d20afa060c7b3187a065461b809718960f2c2fb400b989a1ecc61e80971896002c1e58c4f030231140bf8c35052a30e40bd8ad9094a02560e286028017025c6258c39001631140be8179030230d456c8c4f189a10ec08781130ba5002e04b8c4b0182002c61c87b3187a08fc0f68587012a30d40bf8c4f094207e60c681c58636310204ac7b3187a002c11f848280171ecc61e8065012a30dc0bb817902f630d46228c4f039a002a08dc05b0b52044e2c9860881830304605809718961ecc61e80ab013a0d9c1b589dd00320cdc21c8c49077a01840348aed023630d45ae8c4502f2060461b8c4f08c627d2060c0c10f6630f411f81c5188a080482240c181560304086c493188d030601881f8812f1ecc61e8c4104661ecc61e80c1189e40fc0898065000e30dc0bb8179186a31140868295012d0306060817f186903060bd8c37030231143d98c3d052a030404bc6f9188a1ecc61e8097181607945d68c3a8227025c60581e5187607b42df8dd11c820a3c0898c34851f1ecc61e817d188a079c621828f0391044e04b8c0b03ca30ec3d98c3d021a2b640bc8c450226411a086c09718161ecc61e810d0526411a04bc7b3187a025c622817d02f2060461a8c3715b2313c032903f209637440878439174631046238233006239aa825c097188a06046278179207e30dc032904b03d940fe1e983cf18a240fc624504b8f66393661e81958466310204bcc41209e30d461c817f189e0c6c825904f186a05dc61b806502fe313c3d98c3d047e179c2f28e4d1cfe025c0ca8c50a09f1ecc5cfcc3d16f23102100c20100b507e63d98c3d1cd6019461b817702f207e204bc0970f6630f41e98c4f02fe06040fcc8d91889065604b87b3187a02ac1e78c49067e23640bb8c37073e2e7c2668c3f032a07e23d9c7b31881412e825818c8f6741343d9832118711ece3d986111d6e413a825c49f18991ece82581d91876367461f82310f65413e82789fe9ccf08c41068e66a09f07646ec8c3aa097076461d8c4103be302c017828d00aa167c7379045188a412c826c1dd188541160be8179208a30d2825c317046a20bc105820d086e30fa824c1d91875411e0f38c42a08b384c61b45f79e16073621d8c4c82270a440c8823f038e17dc75e8dd11026001c086400b852a044c4098e471d7a002c0e64113800e00240894723823a0454029809d0e45053e0ab814ea08708d473f5035a08640d46255043823a0f241998c48a0831b2c6d85035823a138a56ac33b15a925c611989709da70c840c649ff83be302a4b8c1df187923667698c348fbf25c40a146b1879a1ac402d47cb93fe1f2c46c845f0fbd26b61418e05009a04024bfc4f1206924de6f080db109524964bf89ad05e625b2491c96913d20bcc4d447eb8fd624dc17e897c8fd70be417b89228f9325fc17c82f71249068621f844303411ede3d587eb0f911eae3d587b69ec33d047b04ce39c7a31662bd8c558b0222a2108cc550422083462c4c5598aa)) (q (ReplayFast.packedGroup 6 0x9361858cf119de337c33d831902b6209c17e881e83eb39f46e885e90b4a309c5968c1c82e705cc51a856d1fcd05ce4b8844505da25c42468e4f05d2040c4ff843905ca15b42b5817306160c3c46f828d045e093c2588b211f4a0e0c12681f5128605140ac87f71a5e34fc2678d3c849b32cc6518cdb19b2019405f83d11c8d05ce4b8848d091627fc2b68173096107d63c1879882e70bb472782e9020610e42b58b2100d63e9410f82210fc602cc057822f03ea09341c182d91966334c66d8cc319b233240c9817285b3250c0ac8d391a7a34bc69f82d9099e1ef24a1ccdd1a4a250c69341f594de025c66e8d211a1e07d4685409780ca056405e8cdf1a7234f46948d3b1a5a0cd401c809694df32f46598cd302ab330c6648155199928d62098aa693ff0bb41728e0e93eb160c4b149ef96a637f24b8c56d0955258e3f2878901b61e9a3ddc62f05c11e0e3c180db0f75067e0cf82228c1710a430586149247182c13d47eb8fd6248a49ac52f0a4e14d429d8f9c920f298454248d981c603cc013423f85ae382a068c23f01a114061e885008a0713a428148d785ce3e321cfc523073d04561748114917f11cc78748bd825a376a102c159040922e61668fb0914313c46e5481388263fda3f1c0b31ad51f165eb80588f7311b421947b789e23db23d9c54117091eae2748f5a8f4713c4116478788e23de239dc54314dd1c9e2778d068e470d8421a83e517b91c0e45e8f0912051a6e0268e0280ef083c03b433980960ce41da835c8a6305e456e452b8a5a1a6a1cfc52b0a7214c41cf469f8966114434f46f981ea2602371c4f10d991a7e34f8de88d6303bc09f46ab8a7e2aaa34fc6eb0cdd1a3625984c68d17036c214416181b60582342c4c10e6a1852341ca85028a216a33dc8d71f1118a64ea80db107115de2398388842315dc1088c568c2b097c13d44d3870a1ec426946139afa04d22c7c03706a6163c03c460f835a1a4430c86099d521302301c1ad0d2218642fbc8b90981176e10e867a8b1b093c0c0858d05ce389a2e3c2cd0661163612789628a3b12cc2a8851c8b13097c58c443d8aa219d42ca843c83db0f7c0f6400b87a2002a2bbc073042233841098cea8a0f005c010810089bb1e1c3f180db0f4509f606d827c89b7012c346415586360b640aa43d587aa0e5a26cc171008e05ba26ac4451b0508ce1198e6a892b0d44779448781963622241c2cf03a20c147a5444985aa11b407a83f188620fae29d8415082e31821eec4d50d060b6a1dec04701190e7e36583688733160451a438f917e0e3a1c8ca6115250e3e49a8906871b00940ff820704922e62160c2d51a6d08061008558857f13bc6d242b389e206ec11642b18ab627ba152c5050d3d0a8e1ab8b88853b0b8c7d5804d1f590a1e13382c901e20a1a14dc267059224ea147c2ed02dd0a262b6901a848b099c1648e088403150c2a28a7e83f30ba40dc86b683db0ce41cf41d38046006407f41cd82f638420e4c1f11909071e12f81ad200207c45ed815d04f507162a08f90837f3b8c18741a19d5a3ed20cac2eb1141037e2e380de829b11446e7412b828221b2092c05306f504560df80fd0511044e1e1810d8166022a067c7ab0f6e0be417e87b88183057c1584097852a0a6a04ac2e70659016e1d9899d00320e6202ac2e31f59002e19a838c80130ed458e4007812a001c02d8c41016e08dc04b4007800e025402d80b7039a033c61a809507a20f3c6288115189d001e0038c3d001202540898c0a80130304005806503a5001e6208007062a18a404a8c0b00aa00040864007800e0024086cc41019e30d402d80a1012a302c7868b728013033c61a80951816019c0328c3f186e2e1c3454007819e30d404a8c0b188a2e7c04a8c0b038a02546058e6b188a033c61a8001000e00240868c3b024a167c7378e6101a230f40ea87c51885049604a8055181504360678c45012a302c08688d91879043662280951816001c0678c35021a0652067cc4d012a302c0678375038e312a067c095181607e42f480cf088a313c6268c4100b630e424f8ed3031a310c18a831b188a0a7418840cf812a302c060800b024a04ac391805b812a302c02d8c4b019e0f8c1f28c4f18a231341ba849d0d61033e02d8c4b012a302c626849303d902ae1ee849280b7310402d8c3d046627746248069012a302c05583d7019e071c62640ab815631441e881cc815706846278c4100b630f41198095181602ac46c8c45029a1a920d0cc4100b630f41198095181602ac46c8c4500160f2c1e983cf18963144624824f1d0d02ae060800b034202ac09241a18182002c81a812b0157111481f8c4e80b7016c1228c3f049631141268c511882277462484cf03ba076462183170565016e02d8c4b00160f5c057801f0d91016e04a8c0b03b2016c61d8c4f005e0f2c6268375093a347204acc39012a30d40ef81e503ce310461e8c3b188625c419082930b12072204acc4d0156312c2858c51034202d40f38c43012a313c1e981e5187610e461c800b093e0f5c6208ed30bda17942cc86851cce121c61f857715ba31120e9ce11186d068605584e3189502ae62080ab12e230e41f481e718860c840d08095031a313c25785e50796074c1998b0b1891074e61c81e718860c840c685e512e2047473f806700ca1cec61f8c370b86) (ReplayFast.packedGroup 6 0xcf60bd83df1c22008c782431987822e5c1dd430d881a051426942d984f212cc71b42ad967e36cc254427989661d4a129c453081a11ec2e742218aa215ac34786970b2a16f43468e4b06ed004617280110b09087e59281508193104c4c088d9066e0e2201cc0131fd5004617682e905ca00e40088583019107561f08396819303642fd8d970afe297c06d885a8023004401c81d505e6098417682e9043e3c9c15b82790c2e3ab40648fd2843f160c01c4011807200442bf858312e506c62468cd680230044110856d05d20bb408e811f043e17ec17284ab03aa06c417482ed023a047c10f85fb04a5004600881d505da0b9454181451c1d088e0358222822f373418740118ada12c417680110aa60ab42468e4f05d20b9410583fd080636dc6de8a350d9200640ed8b13022e01841298cb1195e305c0038373074e1c42156c56d0952112c20c86c884c715b412dc3d70619045e167811682ab210c22e883c822f05541378116836311e44e7878b0ff61f9c0d887a884a700e417682e913e908862bf8038843f040c40980fe83b7008c00c810683ab33ec01c4155823a04e44478041020d045e08b893a80730ba4172856102aa204c51a81db03aa0884392821f007108860ed85610ada0b941768155044207542ab8010844328d41a48813106e277c3a289f3028a087c255893d1e8211e477081470c62145c2fc84bf13cd07562b082e502aa07540ed82530ada0bb42fd80d9146a204c2b582790c2e3ab45ce825b106e277c3a2822084b709e430b8ead1bea15ec41c89e1028a21b425584b103d611e46d9846908ce10d428b89f1099e3c441fe89ca84a7096c12e825f163e2462110c9f3028a050c7a0821f963e07d619b8f5083b7055451a88130ada0cf459141d585d20b945fd415582aa25c20b0c1451f2617740b0415580220b940aa89d513e611744e0415585ca2a0c1728155081632920aac2e5194a0554099847905da0ba41728e0f0af605144e983fd08ce26fc4e4867d069632e20d8c14508163bf40a84173828a102c0a3415585ca2e520a3cdf91fa504ce2b684b0802315b400884b08263014431140c98afe1a0a01ec819057a208a01cc91911920ae44c1401180220bb41448e4f09360b94689803d019200e41908d02822f405c70440c9845e08d41878d208073082c01c403d85da05cc1448e4f002200f41678d1a807b0bb41448e4f0022344c24d82e5061634847b2820b046a00e604b8d02802315b400884aa805306cc0dd802680230c640b9849b08720b941058029002200f401c8c95191e0c840c685e90bda39f42cc8dc318b604741858183193100e60b983190052004401e848b091a11e424d82ed05d20b94105806b1f4a087c11087e3016600e401f80af045e032481d8139023a0c2c3fa809709a903261178439004602e408b813901920ab418587f50266025e1298fed031900f6032843905da0ba41058c751f4a087c11087e31a7a34bc6948d3b032600f419a8039012e40ec45e80b919be193c6e140979a6a019465e80bd036213942f74039827a04fc08b903a802300a4032831902e60bb417480110072025c63a8cbd1f4a087c110903b0fc634f46978d29017234ec0c9802f09ce376204bc49b02e600a400880390872025c0988c5b1b86174473e8dd11c8217a42d2818d191e0b946ec831b18fa326410d81d50616322434a8c82826305cc00880530052126c246848b0072025c09b831908720bb417482e5041601ac7d2821f044240ec3f180b3017202bc1178133026239e40328cf11b2a35cc6a88d911b860cd40c9802f0c9d04ce0328d6d1a9636046bf8ced032640f46e141318636063441785e919ca39f46e1409785ca0474097830b000e334c10f822102a900e602980d9088a04da008c02902e6126c21c8133007200446e88dc303e900e624d8173005204cc05e806508720b942f485e70bca39f472d8dc3012e056401c811d02620c2c6098c2f043e051c614403985da306c62d8fa504421f8c67a8ce519e60cd401c8b0f03b633a2008c49b02e600a4099801103eb025c0ac8188812f30740988cde802302f406c802900ca05cc24d82ed05ca042c09b81f504c63e9411087e3059e076c1858097031234f469480111a75098e0a0826283eb03640a0849b03ea098e63a8b21031107d606c810b026e126c17682e51f4a087c11087e3059e076c185809703ea062469441f5832606446ab41338872098c6e18e7d1ba217a40fa82d90266304c10f82211852064c61142d9800e087c1108cc90326330a0fac263017e019416c8133197a07d40c442d985da304c7d282210fc630cc6118011186107d6032814105da2c847d282210fc63364661801119a900a6245848d063205cc24d8439041600a40fa815b184e1e942f48033005639f46e1826384c604bc0998c1a84c7328c0988c1883eb10e424d81f4849b379c81c41f580e605040fa8dc319be04c40978c1d16422b8a0fac0730282172c0fa85ad026607845908d3104c634a2014c43905da0ba41728029027204f402080b5020e006c01180c9015e0ab41268dc30ba21664172830b045e0bb410587830fea094c69842ad8aa638d4156402985d20bb4172820b023a045c18580290cf61e0c16c8d388f07056c70740299a6a056c3d280290066041c66843199b6e28d216cc57b1e81))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236a363cdab08e2350c2a486c711a60bac0b78141111a26dc4e6855912ee21dc35f82610f7526de1758b330891234e6a18dab11a605ac4e648d38a921b1c44685590d7e18640b58c32911b2b0438889cd1b52234a388c47105da05d40418ac1111a271438848d3936e2742363c54901b203bc07688d30db2178c36389cd0ab126f64e889d7137a2ff44e349b793863cb44db4c3d8af6365c7978b0e90f3235443c8f1d13ad107e20f8780919309744644c3b84ee14542ac4c3980ea325249ac4f1013e24d4112487792ee07c443b48c984c2232261bc57b139530d651a85849867274443b8ef111a530c62788225045a36747e341c380a6070a3c1c4f103720ba4116846d0d560c2c02c87831d31136e29d84da85831d6c1604c2f8d2a38a2460c1791c9d0cae1fe832a917f123425747b7882a22fa3d9c2e50f6d1c6e38d87b2914f0b2c197489391823ea2269c8a71eb2134c22f8892985313c4355419f808e01040cf81e88faf0d3c1a687d69847122c7ca80fd0a760b8c7ab4c2188ba1f9a4c5c34f069a262a3e1c4570f852da60318b68983b0bac7a2430f8af62922052c0a5061d29265248a0d08a22812524c45708ba292226dc26909b60a8c7ab4c0b85aa3d5c6054c1b882a3c6a60ccd9f177d305e2388f7f018e3f92607c9d71842274241ac4751069302e7de80211e352f7e07a85fa97bb036c6104bd785ca399249cc13f018a04f22e8c4630ba12496176808305651f263e4892491bb00941ce48c191820ae415d88dc918324e415e88c081ef3b5444040e581ee06f40da80e488b7259422d895881ef0bac11d828b01ee3d5a072c2eb01ca3d5c1424bb3813e02741898094975f145c2614bad8b0640a25cfc5830af624fa2dbc5b707592e662fd8b9783a62b7a5cac4f309c9184e23a82e71c0203bc0ba861302dd1e0e3c1897f1c3e01625c4c48d1fc12e1e209847305c623644c04b8588061a92557c103000d09f61a5827c8593209412f82c8948b15ec2c089648e27115c22e8a4485830b542a08aaf05d603b416085350e252d7615c82bb11b52d4e6be8174964b106c2004b2385961d3a58ec5831d2e30aa58cc46d07ce12a2589c41303611ace20183fb0d6502de05b82a48803154c68c43f988020fe40574b0f8b0631c24d6c267135a2c2e6f88e06960b00540474aed8af616045464aeb89b2023c7f241a7834e0e0a571c851115a01d451c4a0f80820e1a504c0470459136e07e8a0e86af11cc1ab843107120d5446c435788e610546cf88d906ae10ca1e0c3bb09b60f02500ca0908a22802570cff108612b7e409835d14692b663f984510fcd2b1e063815292a706fc4a94a7f858a3ee249dc93b02a1283e0748026940709bc7c54947921a0af44f449458af62142491c307015d0b2620480db12461092143c1bd050d06de17482671e920b240db82828bfb0b4c5118945128e3a1441d8987144628642fe8a0f04c20bf40a28aab141612042068dfa8bfb20ec50185fd141d27d615a8b568bfb09842a7814508163b8431885fd096628724c4cead0cb5251e169874505ce39943e9474585a63c5a389c26b0e250b4e169874513ea0ae42bd82d111d91d16169857b128e0aec4e042d38af60b4a30dc2f118d90b4e4fa8a5f14fe26241698ddd0c362aac506461b8c360bc441e8a1b13121f547f0874508f231b44768a11111205142068efd1de1186e30d8aab9fbe28d230dc989107a28347f0847914220514206814685a73774502883d14361f5443689fb06a2186c17882d318da23b444480db16d5186e5558fd30c62186c7e1874511d92aae0a28a10951315ec6ee4a7f94be15ec7e087d48e2711c44088b65057e3fec6be87130959297e2bd8a5e94df13c4176822494bf160c4e049ff85da022423b8170838b11bc0e249f58af6251a4dfc57b143526e6238816f1c6204e24dac1a5040d135e25a86310c6617e40c785b909862f6c1d384d68de7051420686f292e709741ad49718a7e37ba4a1c2d7065d1ec62038fba8de71ec4379493b828a3bf2499cd9f08612466722809487bf38447f240fb81f60f7a0cac47501f606543888bbf00a22712417cdc90c611e1e176882e82d711d43c3888d01de1c4425884ab00960edc5d9816a8bdf130c28c85ee91bf2bac21341c589e60712442cbcb0a1d05364da814d137118260d680db1bfa19bc33985a30bc61822436c46f148520be279808904551c1e1c28706904f0bc416e481f94060ffc50c4819843a14f2195c4ef1b810b8e1aa857681cb03dc072402f805e095a169c2d305c60caa3fbc4ef09c9065607d81950a7610c23fac53b177d05ae0b78b1302d51ef617680890f4b13cc11647998cde1bae25986ea8f0713c40e241c78d1e1a6475685e10bc6071a3a9c40d18d51d161718e648e6f0d8421a82491fc5184e56886128e2311d421946958af62a22346c68d0e6d052e4078ed108de052a346cc0f02be056462e46838ace0cc2327c075000d18f627f8ff88bdf1a2c06d8922861f028c187418782b6061a2f6ced9126510be46c842e851f11c414745e7879a0fd22eec4030a1d17461028f3515750a5621b82550555034614a8baf01a1173e0378bde89cf351463d820f1a91139629f863c89ab3d8c6e244d388ba116c442448b85d206e4145441988aa1f4a1efc2c7158d0e5e1a88e1b1c29) (ReplayFast.packedGroup 6 0x2e7c2c18549130a1f2413084b30a42102c541439393ba26fc160c02504d109fe13f82c113a21b5c22442c184fe03d4067856d058200e41f842c181ea10ca142ccbb1b8d09fe16880cf05d209fc2c2428384261e3213fc9dd04c60d9c012826909b509ae5e580930a1e00645a141b98ffa2252094cf530251065625f838681cb01740f440cf93a221b44e880cf08e21504158828303720b040728f7305a20c2c0768f61032a0ffa072c2d1019e27442388541056203b47b0830b058209ac27782bf0dae0ff402c82fb01ca0e4c31b882884d70b444e882830e8a033c2388541056203b47b08af103723dcc0d4830b05820d641458d71064609ac14280d905161fd437086970b9a109c20587f884d706f40dc847104d609fc0b786d502e90ffe1ac87451e621aba141c0cf13a211c41418535183a0b442a082b101da3d8415f8f3916ca0c2c6ef87f5194a0a0c29d85410a6a14bc4da8c1d05a203b41ac874507fe353c6b88d8f0a12131c5748d7a8dab023c04e8e108cef329c25844c79b2635d41a78322872b3d344d9438d8966131c55b84c086472974419899485e712e41c6839484d312e43d541fb9426403c54341c583ca04f20a6c9eb0afe2a82078c57b1e29033e0788f950a6a27440e289d101e23e5413481b9019e0534278897f045a07ec4078e8a85171b6c36e8a5481e32744168830b019e1b542a0828b0dae0afc1fe80f109de302c02c80ed072620a47b08ed105f50a2e168828b161e3a0a145c2d10e8a033c4e8873706b21b54049830b05e60a2c652834f192e36140f281d9185a35a46bd802b064619da145c30b0e6e0d643a282f305162b1c6528e0f069e271a179c7450f920be43c182f3069e353454147f581da3a0a39ec57f15350d967ae81ff9c1e15fc43f8075139103c639b86d506ca1cf40788c0b036a12e40ff47839ec2117417ccc87125e0bdc17c891c8e6f03d43fa46d5837a2c22078c55b05160a0c078853b0a5e14e436a46af9b221abc6b946e18db61b7e55e8aef15391abe43c86db0dba21da0ffc4eb0d5e07fc1b046dd86960d3c51b46db869a0d3c51346d58a820d942758736897f14dc81b8d9e819f12fc168830b00da1b7c36d80cf0dba1b5437086e7028a0aec68a44bf938a0b4425f828b050a06f47ab81b5137a136e076902c897f136c3fe84bf13a20fec1b344bf89b61ff44e88f63095d0bce25984bf04f20d3c4c5894905e6270a26dc2d113a21e0c4e884db0feb1fd414244db93a211b407489f70712136c168854113ae0ac407686f293ef14ec60d49d781d2274451a893509b70d5426d49d185a216124e3cb0d192d27160dc8c30937f0d9c5a189dd015a069a4dec4b9067e1eaa272c55b09c91eae27487ab06c11bce40487890fe21fe43df88010fb61bcc3c947ff8b021ffa4dbd0370bd90e561ca86ae933715ec3ff4907946615ec1cc447b8afa2a2a1c8ca610722241c23d8a709327293c1a58a2e91170d341a7888a92fb0d341a78a2492ef28d419d8ade9297008c5924935946a0cdc56f493183e220b247ac1810625239e2c0894a906b20d43e5832491cb1a9428748db874627da3c6c78d0f25234e4df8a1884930ccc1244455893212aa229c7f10ff2120440644198832115422948cf88e60f0a464c46d1ba50d9603883951815092657e836483ff09240ff4895809e0d7a446ca891d1121e652e834b147d1ff6011801902011a76206869c88a71ff422987f089b7136c78d4877932607c444a483383e2226212bc02b04ad1eee0568eaa8e930d3c7748cb68e7f12cc1cb46a18d221a843c08ed71e411c46077871081db03b45cf4317857a24c210ac31704291c961a7869e8e27145c21340ed81da29ea115c06f00d608aa37cc86d1b551b1e23986f88d7b104c2bb40ed81da1676436858481db160c0768dab1a8616741608bdf0d8d16762c1859d0af619ec61e459d8b0636ac35e857b0b3a1b1e2bd8ca513d230ac4e58a831c5a0d4420583850d1e1a5c24a8df50b9239c4529459d88e212ac65289e9139611e42ce8a828d7b36ac0768a351fc213c459f80110d56122e185805881db160c076414d85aa053429a8f9488a3114422e845711e91146473845111c9087e3898a0081db03b4587414d8a820ba4278848b03723e5415f80f1045a24d404640ed8af603b44ed833d14bd03b665280ed1b5615246a1846d01ea10c421984070692087c130814d0e7e112210fc725089103b610f80ed05722d743c788d5067a233a076c21f01da1b1c46d883313a21af406d861f0b9a303a363c21f0a92273452f85590d7e1c8465246bd91b620cc7e189d0843f087c15c8d96843f36ac52f846d0a92232410f80d9177e10cc20383490d8d087e464846d0a921af43a487bb13ae236c22b821f12f91eee25a84bf1d2a13f23a4c5490d32168c2f186c30e911af62a486170d7a1d2636c855908ae2352363cb0f029b12d481240ed9a8636ac238814d056a1b1c07682eb02de2b4409c46c79376053219ec4570e9105366d584711a861524363841d0f7621dc175816f139a156435f869103960534175854109de245479c830b067a016243bcd431b561b1c3dd8549083a27342ac86bf0d22072c0a6891508f22b0443c84090d7a19d42bd89fc829b10744de899b02991eee20e854901b203b44e685590d7e1a4430c86d91cae)) (q (ReplayFast.packedGroup 6 0xc243e683150ad6221428785dd1c9e0fec1ac82d3015e0cbc0ee81e704a207ac14d8559164207cc35f84370c5e15ec26d46d58af623ca367c32d0ad63b6c28746c78af632d235bc56904591abe0d689728d2713d4351464b8a7e156c27688c88c732f2c7cc45ed90a2243452b834508ba286a2d3c351069a28122b0c81d00ea23ca29ec851068a2432297c97d13250f161e284868a431f342ac86bf0d22186434a8b591322255447c8ef1112d144e3e685590d7e18642bd8581148a37846178ef1115114260518f86885f104c217450788da16441ef44e58af6137e3f984570fa913762bd8eba89b7265c47e8a4d1b5a210a264c62911c5131e6cb8ca5068a30aa228c9cd057a1142056c0ad1bfd125e083813e89230b2c7e4417588ea03e40ba43c59c8a2c141e2448788e20b9c57544238af61ffa20dc4b107f60be21f3c49709220f9c28744019fc23be47cc43ff8826154c08e8ee487ab104c4c08ae107a90fae2bd879487bf17ec409841307ab074c20080fe8277047409d80451ebd0f162388c1707bd0a7e16581e9053e04d21e1c11d02710f0626e8a5b068624421b2c5811512115c533435585962d5a1a2c0db0687144c68f8558867b15ec46688f310be207448281450bbd0be6255832f03021262175c9090572259204bc2350636025a163c225077a027c104429b8af60a5661087d485031174211414785fa05140a3426b9b7a1c8a11dc55b103107e619d8120803f007400f84bc837f2f2c25841bd8ff20e143ed41b586663ae41c14121833a1b3a07dc075070a394a07ac1450ff103862c08a30819f012c11640a385a2167405140a583ae08ec03040a385a2028c07082c7019e07e405282eb01f61adc0d482e906aa3a0a070c2d10b0a0294175854108e20ac206bcbbd0719029616380cf024203d413380d7037a06d470480e10d6e073c05241bd814606fc1ac82e901ae0b4416380cf03f203d42a98267052a04847fe87fd073a0a6a06bc1bf02420b1c06780f501ae141c13581bd050109ae16380cf03f203d42a981bf0242035c3fe8507068a0be41ea850705f218e20dfc26b058e033c07a82d104ce15040df426b858e033c07a855305a2099c2a0855b12ee161207ac0a301ea09ac16380cf03f2048406c82d11d060cf465283431d1a237a1aac6df0d1e165c1a1c14d14f62a0c6f683851c763d74430433d9d0637b41a68f1681eb0b1c06780a304d607e409080f50de5048613582c7019e07e44ba8e050ad60b4405181211ee6390c1ac82e90b0a0a6c73d8d0507350ba6145881e853729ec5418ded070a326c1b28d7682430b1c067826b014607e4090834284d70b1c06781f90725081e0f2813e837301d480341218ef21bd439786ff0ea21cac3b141139132289c03a8840821b31cc637800681fb0d4477740f78966081a051c0a303f209aa074c027090e031422540a7991e304c6418c5b16f23262051c39304d6099c16382d101ee0a6c08980e9003a007c05180a7097a254c58f40e98d8e3ee4239855309de099c2a081b901fa03a40908ca7021a0cf4012835505d20f0c35b8b3b03b23b24155433d804e3c0c0e781e8824306e407480fd08e63ee42a984ef04ce0b44090802506aa0ba41e286b70116076411dc64b055504862a9826705a2009c0e782ab02420aba0dcc7b707d5044e07b886d04d60a6c07b84ef04ce0b1c089875b04762d540f2883482270a6c07b84ef072609ac163833d03720e7c08941b98a82157c2b689ac8227154c1338541037238144ba83eb078215840de8b3b0676044a0dcc7fd0372032c6dd804702010f062a982670a8238141f5856116760f021f5c5411c0a25d42b08b0b1e050e7e00983fe867b0a6c1c9826b058e09140e781b512ea1adc07080a58ac2029214dc0f7067a11cc521829a86870fac1cf42e98a8203f407482e885370b446d541bf837e1612090c121022d06fe2a98a3516263ad44bb81bf00b103de1c982d104d60b1c07b8fb9161e15ec2c18a7b163a272c4e0834d083639420dac1b50a820a6c7648b0b01490cf61c982d114be2c3c2bd8583050f329453d833d13b5029613382d10a820a1c14d80a50bda0d0c01340f787260b4452f80f7083715ec2c18a8314f60e144e540f78af62c3c2c18ca514f603dc67c428185020404702854104ce156c4db84b901950fc6152848884d30d747e78f7104d1035e13382d10536091408e83f103a2038420d8d8b01ad112677589ca886f0d2c1a7883e872713a41c943d589d20e0c1ea850e868b099c11d834487ff007c1af8f8287e30a1c2ad826705a2150414d8245014a073c10e85ec85f310dc26f82f905510e7e7d98e04868b099c1a289748197032c2004345855e0be65d581e885d315b42b0856b05d212f4013853d08563e0a174c56b06aa0d14467810d0d250b5625984c8858f0b1c135427f89d61392135c27f019e0b54406857f04d509fe2c1826b819e0b5416887c7019e0b541688f4684c728d4652424988be266a107c98504c224fa103c3511ade38520ffc39f0491033e06782eb05a20c2c174856b13a221b413f82f9040e3b441ac874503ca0e4c076828b192e353c6bd821303fd081e3a2856b06b209ac1c9826301da0d9c1458025192e30b41038b2d1ae235ec2d38231041e39ca0ffc1ff116d0be63a282f91ec21e0c3f5857b069e) (ReplayFast.packedGroup 6 0xd3422b825117ae1ea2128c0051c86094416b8fe11f321eb41f48c63067909465cc82508613151400281a9157a168c361855911da117447e426b9d3e15ec1358e9f0af600140d4882504ba09dc00281a90c3a168c262834d107909ae15c8824800b029c0028b0e8197047470580cb0a7614e40d8826a858f0b1c1164005814e0c2400280a71b5500162bd8005014e0d2c2ab8935042e160c52f89ed04f21a5c2de837707d22b34751434b8b0615ec00285570146029c1a1cca513da12cc2648396862f0d4421340cb823a3c041e181cf03b6032c09e805d1689091e7d08407177d001600282468613160c61b40058146001216ac1451fb9085e1a68a5e824b160c16a40058b06029c092821706120d0c2bd898513e2097c77a88810b0a13c418b8a5f0a0e00141a6873b1e662d821a1c5830af6261441c89d513e238b439a8f928613160c0538bf8842f160c2ad80a7042e13b418483178af61614355801114be3ccc4ed89ed069a088413c4309814e15ec16ac9d5098e0aee22e8a5e842f029c2bd82ef05760b54471825f042d0b562ad858112f613a435542bb814e15ec471888113aa13241a88b6a824b029c0928daa85370a6c15c83168537235415d88ba8513208406d8948824b029c05189bb0249091e2bd80a7151d085e4f6902311010496053857b151e029c16980a31b321f34092858304be27b413c82d90d32101c2f1815101b22efc314412599f62612054c4e90152091c1f840a7814e1a5409282e50af6029c73287fe824b029c2bd83990af6029c09283150b02212c45481ad00ea285c1a68b5b042e1a3c34b86990b2a17242f085e3075a086471f82590c22183475e85f3151a3acc280854505a909262c08908838716044258c5f05d60d12092c0a31bc2029e09280a71f562f5c73288b9053609a40e18289049215ec4288ae314ae036c00381db06d109261ac857b049228a451589fb0e4a28f2124ca490b4e092417188b1113e1a7c44d42e3835a01d463b428997ae3ff4407829e8493211c40b883d10aa08845ad41c385c638e2092c0a7024a0ad45ab8fab05120c2431c8fe9056a070c2bd87d50f2a1e2c3ee81ad069a01d47918c768387070c3ce84570f3d070e39d857b11da23cc1248911069a1a3c34b84b30b2a16f426581c306f10c260538fab0512040c1ac8f3106121e1466a87d90fc20d2c3e8430986b23cc42bd8103196a1f543eb8cd485c715ec1844289824a029c7d5835517323fa4144857b052a0b263ca878b0fce18243fd42898aae15ec65a88fd11e61cfc4884125814e3eac1aa812511720a6c144857b0bd90a6e7cc8fe10a0e3caa144c2690e7615ec0aa8a491e3d09a616583c3111e252c02e8106824b3fa40538fab024a2e641aa873b0af6137c0aa8f1e824b3fa4053835505963eac0928359020615ec65a8295197e333c1a181ad1116220a092c0a71f56300a091c0db035a38745ad40a7824627d40534123824a029c051812304d10496053829b1cca15ac44285dd0a1e0fa42ab89430f76028c05381251fc206042bd8add1a8e217c15c8868824b250c73280a3014e15ec092896905722432092c0a30f7617f415a82e30c920b24144831315ba092c6a381e911160492164c30905720b244344309920223cc48888fd0b4e1a7a164c2b9035a24ac4ac82c912b90b8e348872106120ae44ac429b8146029c134c57b1741029e053816d11422f5c134850b05c612c4236829a85c709a427a87cd17ae0b942ac861b0d7e18bc30c86910d8607ac27880a30af6200c1848f9f0cb636fc3558cb50db224aa134c4f11d1e17741fd808d00320d9a128c79f0f221ebc3f686af0fdd07ce2188ae107123f3c07f41c9882a0b8a0cfc04d033d0656051863a824f06b426b40a78146065405381270247250c732856d024612c45c284aa824f049c05181f282ab1a440aa4127824e028c0e48694824f029c3e685590d7e1a4405182511286093c1698127062509467f481c98f9a156435f86910af60556124860302a9029e05180a7032b30bc2bd85811bc2291445486af1519055645883c11111029e05382f101460fac16b8e650ad615b409182d30f76221428785dd07d2065422e84ab08360604432857b15ba092c0f4805d02aa17ec51a80d90692191c134833d04a22a6445681c9135109461288b6b0d3232a4439415594ae055447e8997149a226c0a281ad1d6106563e680a30ab21afc3488195024f06047f0857b024e0c243908603113506562ac86c30b561eec16b80a30626092c0f48053032a0dec7f08349146a12621f5c7cd014607cc2ac86bf0d220b4c2bd88030612180c45883c184f22242184c0a304930c2448841f385362e6427241958ab21afc36185ab06f6049c445834f069a180c47741278af614f452b40a783e61b3c0f98943065e0cb42b680a70956123427240a783ce077416987cd0146156435f8691032a2e2405383eb0af6200c1288603069a23ca053c7cd0ab21afc04e8091024e029c2bd88030f2a180c2b041958f9a156435f8691014615ec1f588030782180c18441279f8a049c01080151f9e06520f9c94303e6028c16982490a250c2605188f304f223b2128c78116b22a7a0f9c1f308da028c196856b0a1e0fec1288499172e2602128cfe103e7250c05181f30f96148454485810a5d07ce19680a30206))) (q (q (ReplayFast.packedGroup 6 0x4ec0e781a90722028c18a832f026a02dc15380730092065403e840706fa3a9c71e8de108ca19fc0c7821904b22f6a05bc8b909d20cbc18283f9016e143a0e7c1cf03d1001e05188b902760f9c1c88e3d1bc2212c51981ad00ea001c76881e518fd001e14f8e43000e2aec60a425188f62a8209dc209131a252c09d42499f821612110c99f12063e1454041958a7e0a8c0ca4117922e1df4487891304a102a612480a9022e0884009801d0146070439486d7000909263aa811684432cbc08bc0a30aae045c12480a9044215ec1648c02822f15ec0548249022e09fc3ca87a9035a0ad43e0825f0aaa1d3c1ef87f30ff61034559880684ff15ec3ff824981460ad408b8249165208e625584b107b20be4241888f0472229a0d8cf991fc206c423683d905f109ae02681c08493155c2bd8249044202a42c08ee71bc2317c42686091151094627b86a2849315ec6f08221056a06c408b85811dce213453389a5028a103412f832f05e20b742f5851d1519073e0e783568443045c15a874e822f028c7c380a30aae0ad405481171b5606c42c1857b1b2e32944408a8310da06b4224420984da073c70441b1842e380449a81b10009065e2a18e16822f1be4051819714be160c08b857b0412329434f89da832f028c6d580a9056a0884124800508da0cf45538433082a23640cb81198a5604647c0424988da03bc5a986b0844302a46d5816b05dd049e0f88127200108262bd8208843b14d42938c1e842f11cc2c841b1923e0f8c5e281759e96075c4474083810605d2054c2b50152085c0d88b570a1106c62788011014604744a58e0b041e141c10e8005044a369c13289150362173a107c20f111e077c704421d89e2004405181bb03b207947048f8f041e041a10bc2b516ae36aa104c911057a27b2054c217056a1d3c0518f87042e3f040544117869e0d344e140a9842e0bb427882211b5602a40ec81d1039e089410482ed09e23a7479c85230a060daa054c2ed124a1bbc15a80a9022d083e29a85271e71045e2bd8583050e297a054c2ed08e213c41078a030562087429382af0556046408b840301521aca110c21702d636aa10bc9f50146085c7c3421b823204f210bc59d0146085c228857b0b060d0c4e542178b3a13c400281b3037607946d580e30b06155c19286ab0af6297c4f889cb13b627b479682170441038e23684f10a7e0ac425f821b177e0e240718f6f0072176a111c06f0445070e4368155805e36aa03ec1c1033218fa017c0a3005e0ad43a780dc805f037403e802f02aa022417388a10fee3924124415581ba01f40e180dd02aa00ba124c1e31f9100be06e807d005e022423b8fe518da170c382420f8a52345a017c07d09de083c06e824908ee0b9c18a815706623da419687bb1e0e143c27f81e303ce14345698b81005e2d9a042c0eb0109092603e824789d60bcc4df420f81ba01f40e1c91507fa13bc287858d012904961a487b880fb01f429f80dd05ce11d4158812509e21b8c7a781c300b1049606e807d024a055629f82e708ea0ac40aa412581ba01f429f82e708ea0ac404a81250dc6070e27f87bb1e0d049606e80951766121c0bc83c480fb070c06e8fc10f960d64092892500fa0b4c5d98061041e3a3c57f81e307ca2db40b6420f976610143dd8c6c838701f409280dd012a1d3c7e08bb30f76078c04a847105ce05b43d985311d7d01f606e82e7024a1bbc7e084231f82156c27882e708e202545b285230a06070c46b807d1d49070e23880a9202a02ba0aac57b049231540e18740824b1f3406e8fc10af6055414a8f1e81c3028c33d40dd814603742bd82470b020baa06ec0a301ba161413580e101ba03b4275855b0f9a04945ca801104ca13d4541857b0b0627b410789db09661a72092c0dd0af6049206ec0a30af60384128827f01ba13cc17280e108e614fc2c0884d0ade26945f9830914e9037606e837704fe070c62c43778af609fc1244309828a0bfc144c1e7168d09fe0708fcd04a3091c06e825118be15ec184827f10990a0627a86a084ff09742a484b51f860d1430e86170b46107c27e41c39dea160449040dd8af6038413584f3038611cc13f88590a7e26c406e8dd284ff070c13580e105ca09fa0e1c26b0af60a240e182471521070e2bd80e10502281c0e14309904a116c1a28958851309ac3be80e11bc20a061fe8e8f0a0a31b447a891484d7091c128857b18aa06b41bb42519812091e43680e1814603820c5c34f050103861238251031600140d4826b04ba0ae41ad80e084d7091c0c588e6838f071c38c424784a2062c00281a904d60ae44a6891b0a8a12cc55e86850d1e0364123828884d709440c58005035209ac12e835b0af628f2135c57b12a1094636a818b8b06062c4dd818b0af6094400281a9173e09741ad89ec84a32fe40c5c57b04d609440c582b91742291400281a905722f5c43480750bfa0d3426290070d2e155c1f485cd0d163e644ac418b981200140d488c717422f5c4a18e4310be2334178807504c223b41a684c5200e1a3c34b855707d23ab42e68f9905ba23f40c5814118e610a2128c57b061209421bbc581148a09741a5c35b15190cf63238fbe861300140d4830912da397430e85a3143e1312184c35b04be097449542518af609ac1248911000a06a41848545157a168c361855911da) (ReplayFast.packedGroup 6 0xb2c5948305096208fc74340a981522172140c18115b909fe17e83dc84e728342bd8a0a84d3137c51a8294819f158442f405180a2033a12cc02f01d9094e00387968493001c44942478332028c0e042398666138c79183ba84430ff423784ef0502143a10ac1ad04be07c45778b8b0d1e1a6475685e1042a0b6a10fc441088e067210dc3c90746263a007ce75001e082c1d08d7c827740143c940cb914e032c183830505960394198856d1be604ea0e7c021002a0702065c41905960cbc18380e507ce001c3f48d8c814f01845c88a0e800f028c00380cb165e1bc2003c21b039e2f5c065872900260074003877103821b5c053421b8196001c37240cb8146032a10cc6c712c508460e98b4c841f279c2bf89471535032e065820f000e2c3a107c219039e0ad4107874f04120324134420f839e08640658007056a083c10f874f066203942b682110806177425684f508f215ec52b885114d6243454b8bdd087a19a210cc0cb000e3fa2108cfb10b8e3ebc2b68305027702bc1fd88e50959032623680c88197001c74182b5039e084406582b5000e04ec40040cb841e032a108c007056a1d3c4278a691216286454a821114aa102406d844f084a19a433a8a9b1b0e29da108c007056a073c107880083a307443c9420f88da08e20e8c7db0206258c048864f0f1106ce76881b2839f001c61741c78af6251a0d9cffd027d021627882ed02d602241fe8085050a0caa08bce1d098903de42b80db14b9035e52c80db10a502de6d18f7a8153226406d881480fb01ac009801d00da3fbc0e0868c800f02a403e80070dcd01f615a807d16ae0ad4003807d01ae1d3c05180a9022e258c07b81cf016e09d43c981b3038d073e15a832f00f906ce40481a1826a1e2207bcfb1065e0c1407b84031f31045e15a807d16ae001c05180a903421e9a05bcfb10e9e11b418280a310ba23ac05b88f1069a045a0d0c2b500fa035c00380a9034221c40d681b3135e1d3c4168987038e39a44ca41c79366032c7948395071a26aa0d9c87113663ec4274832f13560bc4182854b01ee183c19884030bba1b442b684f5095a11e42bc41a1856a01f400380a903420cbc17881b30c2a187430b85a31d5a050c3a780a3038e051411088a2838f2af442941b3835a1e4a0d0c2b500fa035c099cfb1065e0c1407b8331080604ca08cc1450285035e08c807d01520ad406b419583a61eda06bc74f01462d5c06b8de10e82212c71e857d026a268a08cc07d056a2d5c1c940f789d202bc1528dd7034d03962b583308197028c06540d7916e2a8c42d8917026a26ca065c74f07bd01f600380a9014640644e74007800e01ac00d8013003a01b405180a9019601f43948bd70e1a1cbc37a8fef03821a3412f80d9020e1a1413d8fe10ec6145c30b8479028a3b0203ec0a9051a032c18a82c30c4e39bc003806b002601bc00e80a30eea1ccc7f781c10dfe0a643a68e1300fa047410840cb800e02a4378407d8eba1da438684b30e5e097c1298762800f039400380a9056a032c5eb813b1f8239942b58faf11720c1403e886d01460ba406b88eb141628744fc883b01b6102407b40d782322d6434b86990b9a178c6f588ff108a036c06b407d814623ec44c8995108204d403e8a5d09ea069c28785dd1d0d04ee051874f04d104d60d681c6823329b4792874880fb296447d889900fa291a06bc4270a36102444e40cb81ca001c054886d05d2046406b801101ca0ad40038ca50146032c6cb8a8314f6102c77980d901b626e470740cb802213c4051820f0195035e0548f170152001c65280a3069e05346cb80f301ae12cc139844f1db904660518d97056a02a400380e5194a053478c84b3035a035c08e886d15060ba420584c30d2e173421380d90271035e07980d70e9203c2079d00313b103960548585000e028c15a8fc118be039417284f11f920bc46f0884b01b63a241a781191516268c0798b5903521a3c0d0822482330d3c2be845915421e6421440e59bc2212c71e80db035a03cc2be8a23069e0392079ca8b134612cc34240e58afa116430589b281af288c3a48a7080fb06b406b404989721352003c2b5000e11b411c800710da0ad400380a908da24d403e84f101c6012422a81df0435038e1fd8b190a1d012607180f3177e105c02440e3814607a40d481b30376038c60c8d9f01b22a9c1a48ded029a365c5418a7b09661c1c342839480fb001c15a807d126a11b40ef821b1f0101f649a807d08da046203ec07d01e6039455340f3926a05ac23680a3117a12ac25882a903023caa072c0a3067a07a203ec46d177e10cc20a835d00ba04fa024c46d177e10cc20a802901ca0d72003c0a9056a0a341248585062a0b0c2fa8611000e2d5c45c804908e6091c03e80b6809303cc05188b90092024c1ff8391091e38f46f0884b14661d0475381ad00ea0e1463f8ca111ba0702024c0f309d2024c05188b9062a0ffc1f383911c7a37844258a33035a01d463f8c910382066412c8c8a800f02a41468585062a0b0c2c585a504920ad4024800716ae11cc45c80b7060a074409a40b789de0fe47aa80b6826b340432940b789de0fe405787270631001e5ab80070ad63992024c58501520a3418a82c30b1616942fa861104920ad45ab88b909d2001c024805f054a143c1fc807d860a3eba024c55b09d2)) (q (ReplayFast.packedGroup 6 0x2c40888d630f9604b4695816107b2383405188f7089a2e345c781e506ce35040fd8af503b608740d684d282c3358c3e5844d1aba00046b28485093e193470481fb038628541a78a508237358c05881111a5635741b784a5140e15ec50a4111809e02c43114105814640e206ac04f0c45034e21c843b06da0f8c6b240b1816235846b180a71a5612943a580d51aba034c19f81c911b6357a06ac0b11ac2358c0538d2b094a1d2c19b80d3968635646b385e7079a08dc2cd40a780020dbc1ba8d5d184a10ac21681e502fa029c6a08d591ace03bc69583cd046e12945b48c8110560e841da8b7700d2357a058c0b100021932058cdb7039215dc2098db0813b370c684409b8752163a015c0a3020900060158c81016230940008d651a5605846b0829f0235000e6af80692085000659a800102c2358421c80031aba026c6128f9b0b3e16947378587088a358c6738dc31a12034c69584a50312055c5fa409b8006357421c800102c2358404e80b1190234ac2228d6319ce129412a8cc5013616bc2d88e7d0b0e370c0c48d0902ae1d7a04dc1611ac219640ab815b17523422001c1611ac2000c1e682a68007358c0b680030002026c02283371ea23862001c16d000230940018ce705423862001c1611ac234ac00185d30b262ec2001cd2b08720a7c0b08d610222043c146800306160c5406a416d9a56356c6b18d59063608d40b68c8102c2358425280631ca905b60b08d61016230946ac8d2b063609046b140d5894a2cf2000c1611ac200040158c810552357415580d5171a2e3c1e683c91ace357c21f8443076a2ce206acd6302da309469581611ac212946d78003055610e40b68c2500020a7c22280d519cd0aae59a80008553358c0b68c251a5605846b084a51ab2000414f83030b4a16a42c385930436357c19f818d062a0c6c6ad8311177219c20dac3c91abd00ae695816d184a00ac000829f02c2358402b85a10b5a06d46ae82ab055106d60b68c2500560a7c02b85a10b5a05846b0809d075219645bf81b482db02740588c811a560abc0ab815f02b605b466242af816232040b08d61055e35746b18d2b0cb216c42c3865085570e841d28b3f1abd0aa604e8b7f036a01e2000c1611ac23594000849d1ac500066b280010552357c6ac82370462359c3448d54855305846b083cb0552198c3308eb71d4216b46ac81611ac208d411b8d5b0556320415e82af1ab90af61c5865908c6055c4608d08855f028424942ab816230946b381611ac205f47cd8d5c85530a7c0b08d6107de0e8c152cd5d1ab208dc153400182c235846b283cb054a320405882a9184a05846b0829f0cc6197c75b86b50002015a154c29f02c20fd46b042a782fa359a152cd6500c605846b083cb053e39fc32f83ef07420e9413d429f82c235840508d6306de124c6ae41b5836a331213dcdbd1abd09560af86ad1a4509461b9817d1ab906d60ab815b02db0424684416182c205962858d6682c3358c6db8d5d1ab208dc05a8c2501663204015806306e6015c2cf81611aca0f4c73f4161816a02cc6408db71aba3094015837300ae167c6ac8237016632040318e7f013a027c04d83d11abe36f41fb8dd4829b097c0d6871903e21bdc34782b51d5a3ffc194412b83d604aa06bcd331c2102de0a680b717ae201205bc25114fa058442980a3121e02dc4b5825d152a3c944368a3b01ae11b44d58145100a05947f08a6d08f210346fd82f11285035e1d08a5901ae2edc13d8e1d0c3e130c2e6871282cb058442980b712d612ac550847905fa05cc5558a5882c33f0440240b7964626ac42981611476028c487825f016e06d430b8ead0c3e16ec1528164816f214c051890f02c205b400380d901ae20141668aa10afa2a2c31c8bbf016e318a0dac16d115e26ac051890f04be001c12a827682db0b942e3880482cb209c0b24161814605b42ad88531356001c48781b505ca29f43fb8a5901ae102c0b089ef1276127c23c8915151506d64d5890f152a05b4429800705e63c940da81eb054a068a0daca7d1356001c14b86171bea05b42758853028a3ac40da843506fa11a42ba8aa0836b001c4d58853028a3ac4178816d09d614e44028a65036905b600389ab153a028c0b6890f053e0a9c54a88af03e2243c7928ef7164e0a5a153c16d18d90a7e54e829f092222ba14fcaa11356001c0f88255052e185c2b9898884ab06b454a416d860a0c1c12a877509de0fe40b6850f13562a7445781f11542214c3ba8b411e0e1a941f08319054a11bc53e8e4f151611f4688416d85e2214c4d5800702da06a41528eb1053d0a960a28a7c84ab2a744d5877503d6066448782a505e20c1c18282550cb60fe43198e8f0b7213d477b8a94854b0cbc166880483330b147d581991ed60cba0b2c16500ea31b4457429f8146243a14dc479079e199a14cc0070f1d0a5641180db12ad0a1e4ef857f1509045e06d8116850b001c14d88ff12b60adc4ec423f8146365a0d3c0670d5104ce05e8463029101f61658b57059604cc0d380a3003a004c00d872901fe08fc0e086d7000a01f437a423f85ca18820d3c8a705e2028c0038bd7034e007400981c10e521b5c002872f1fde1bd43b18ecb0e19069e5eb88a7060e0c14165823f01ca2ca425881a707b6218a11fc2cb165212c411f88a7060a1aca11fc8a7060e) (ReplayFast.packedGroup 6 0x2ec4ee8d5f079e01a473b4003805a000c01f8d0900da05dc6b189dd1abe002c1e780690002127c1eb811b0c8500fe6128037198a27746af85d10015000e01689dd1abe002c1e78037198a358c24f8fdb000604cc684400380da002c6b1849f005a27746af83cf00d200040f28d411ab2000c3218d5b046e0bd46b3402d806e33140ab815f0fc63202005c9dd1abe00dc6628d651ac6002c1e88d6700c200fc612802d00ae167c73780531aba1bec19b8ce701a6348a029cd6513ba357c00583d11ace01846b18037198a00fc612802d00ae16942c385a10aba167c76183c70002108419a835307420e9c1c0837f19023e9c0358d0902f6173c0578d5500a635640ab81f71c4a350201fcd6513ba357c00583c91ac20f446b38037007e357403b844515f901de01b8cc51ac610844ee8d5f19ce04e405d863701623202030cd63006e00041288c2515fa2d0c22280190272018201fc09d0185002e6b18d650136359c0058251184a00fc6b0800d014e320201fc09b1ace358c0058251184a359403d8afd190210e4222809719cd002e0058d5b13ba357c0348037198a00fc612802d00ee19aa01fc00b1ab600fc03bc2351ab100fe0058d5b13ba357c03480010b7e39fc2cc85e500ee320401f80bf02ae022c10581831ab102fe4ee8d5f00d239fc05f4077806e33140af80768137002c6ad89dd1abe00dc6628243013632040af8831017f179403b409b813635746b18d6500022e345c780bf01be309405380c081bf0dd408740bf813635740058d5b0486358c6b28001171a2e3c05f80c19ac20f6431287e3076e0bb427884a7080902fe4ee8d5f00d2000425285c10c86164c0ab81b5105502c61d38680813727746af80691ac6002c6ad8243001e309401b8cc500f632041d3901f1c4501ee6b280370c6e0614809407790163562007c3731cbe0c0a005cd631aca27746af8037198a00040c0800f07b22b746aa80771aba00ec2108335001630941b983030b423adc2ae8353074e02c4640400b806e33146b180771aba10846b289dd1abe00040058d67077e1a94640806d074e1a0405e8d08801701dc6b281810002003c1ec8add13ba357c6aa84cf1aba00dc6628001171a2e3c6ac81e51a82064c0fb85b30c0a320403d800b0742026c20240779aca003c03b8c25030200041ec8add1aaa07946a08d5902ca27745748d5e80ef35940c08001001e0f6456e8d551ac627746af8069006e331403b82511ace2e8c37d823d087239646734077806e33140168d650302000400783d915ba355402b85a10b5a02fc640815f00ee356205fceb7030200041ec8add1aaa02c603586a5034e359a007cd63006e33146b084a5001e30940168dae801f00346408d651ac2029c000806b0d4a359c4ee8d5f00d2356411b800e814f358c01b836f0c6e357404ec6fb0271003601b8cc502be003204dc80f16ca35f203cc2ed1e7d00ce1b78d62801b358401b8cc50066358c03c8d5d06de108432c809b0b5e003406f40799ac6358401b8cc500660cdc4ee8d5f074a0f2403c85b50b260fcc24e8f631ac9025e01b8cc502be000469182550b9639f424d85ad0bd22dfc1d08e0d09463592029c24f1ab2202c6ad4009800201bc3528d65006e33141ed8d2b0a6234240ac846303123f441024003806e331400080c10636025c640818d0416002400185e480833e6c0f7821a806f00040588037013a35740208ce7018a014c6b081111f322eac6128149017e32041e583c900d6011c757903b1aca357c0808445067e06dc094405387ae0d9c04e803701620d0455380a68083010402980b1095e02ae0118f6280a7010401186c8808302746ae8d63006e02c4029836f06e6358461280410146041c2368a35071210546d840538216027401b80b1171a2e3c0558d0900a6309402080a3020e11b451a83890a5a14ec8208f9880a734ac04e8d5d006e02c424d800100a60c0c09e85a50b0e309c640806b008e3abc1de8101184603fa063c0a301fd02ae01b8152813b02c404e846f085a00dc051824c814f028c0ed409d809e358c01b80b10936000419b80c7015630940308105025a107467380d31b6e3584053846104e619e445f8e6f02120272055c0ab021f36dc6b040ab821e32040638149074a02ac6af41499ac60dd47ec85a90b2616942c380370162126c1f783cb1aca2fd40b08d08821f00dc3f184b10161031e19b804f1ac600dc0008021003602e40628ce7018e32041de80d3021e174c2c98149184a01841ab835e829300dc3f18d6100020ef46b180b109360dd40da40c7866e031467380c71a1202e46b180b10936034c0878e7d0bd2058205fc0370162126c0888f9b03de263a01bc0b11e2607246ae8d2b0162055c24d8037184a00c40c485e91d6e015c1b98d62806f00dc64081671a1205a40238157016200045c68b8f1ac601840968ce7043a02fc24d8b8d171e0ecc1dc8d5f094e3594231843b079e052210ecb65011d072601b8c8101622e345c781c916ca18920dac3a1076a06d41f7403781623c4c01b8db71ab9072678980b082db359c11b8d5882c3309c6954037806e055c0b085b100f20e841d3827a82c3055c058849b0b0e0624695411b845e02ba015c0c5008204b4015411180020e841d483bd190102c60888d5d1ac602c46128373111902c608d8d610002)))) (q (q (q (ReplayFast.packedGroup 6 0xbc055c09700c5029e2c0876a814b01f43be40978af61dca046c06500ce11c45638b57048e3432045c719124e21aa041c0630af61d1a031c0630e8615fc3bf406380c61dba034c4791fc1018e031877710d61a9c2f58069012e1bf2034c08d0115018e04580690dfa018c033872d17c218cc0c78bdb0edd01a6041864b0eae01a431a80978e5a0b94032806717c20b7c170870b05e2098438e82c5065101a603280690baa11ac3b0408d80c6019c43d408b81461c2a041c77f0afa1d9a013c417082a004c0418026810f028c2c080a680e315ec0388007005e02fa038c0870116070c0388dab14fe0234576407180e22132045c071109615ec043820b01160ad400380970c2602fa045caed010e02340458584811b30240d6835b0b02097c6564087814615ec0aa8007181206b430186bf140e01aa038c5810af6055c06e80070146314c0d68cad04be0d2a035c0070ab230ec288873880b300bc34a40518a7e1f2c5e9404f860a248a025c4ef04c9011651a801108da14fc0108915056207b40224021804230d474d8585008b0034008848b185100de0e3820e803f007c23a801102de1b8c700800d08261c5c294855b1bbe016470c822708961a9427f401f96fa039c48c84f102ce00340088229158a11d429f8f3f0d9a035c02c4013804a13b425d8012802b01bc0a9401383fa054a006c355002a078c0258015082611d4748853f0aa6004c01b8045033a00340fc8b1f003e3eda025c037002a004c0068553082614fc1aa804b024207e405182108097154c0f18045800e029418040378026247c1f1853f0b220d9c2af8b50802b00dc00a80130aa60044209853f131a0e242b4855f0456089436581a511b100de01b8015023a191c7e78039066e23640138045026d00de10b8014804317ec2c240158022004c00a800d082613c4112822d0c6e0084003855f06020e1c1658339005301643e784fe8043154c209853f163e069425e801906761edc7f9808d01663d5200ac4f1002a004c0108b1f09aa004c01085530a7e1b2a010c0150042104c01b402188262c5c3604015802208ac009800d0aa6001c209853f023e008402780f900520cec1ae8027034a1e1c05180148053377c01440378abe0e22014c3011d8a0162010cefb0022282408f80c6802b005407f401380262634014804b006e0082025c01304da00442098e01111e0e2407081e50d6d00de006819f00530b2c0098c348043004c137826708262d3a009c01304da09bc010806b0155008600887a304de1bbc19b8028802709b400680130022104c279808719fe0a8a009c019002600442098ae10ad211d4028842f131a1344163400d804209b4137804b001a01c419f8026801b0034008853f006e10b479f4037804213b429c8361146a052c48f8bc7006e0b3c0ba4037829613b40108539086a01bc025826d04de009c0068e01123e28d405180111baa00dc116414b8096008413784ed014600342ad86cd01fd012e006804700220aca006c00d037600340a5804b1319054e24481d50869052e2768011045903a6276855b0d990036010826d04de0044276800d0456009c19b80e881f318dc11640e9804209b400884ed001a08ac5a4400d804214e4051800d004209b45a481f5004102ae19b8026809309dc62940218042156c58f84b9097613b42a980110a7e2634024811f015608ac013804b056502ae2ad862115a901262ad8049163d00862a980a30ab62c7c25d84b900420044209853f0c42236411d80f909da18842ad81d30d36282407f40218826047c05586c08037040c21680a307aa040a00ac023002a008400d8553162e03a20a4c433008a24ca099c35906be012c3d2412987620d8208dc11b08ae0c3c08781111fc204a40c088a705a504a61878401021d046e08d8111061e043c2008307114d046e12c903282232eb422b8a5e821f15ec1b24109816e001c0178248820b050c0ac815082031c643be40e180d60d5c407403780d640ec01b83bc81bf1efc2bd87c0807b001c01e408385da020a069c53f1191030e003867a8083151402040c1859e082205fc00701c102f60038702814b010c05240bb800e2502058c007071d029e003802f071d027612f81ad052e187430b85b91d5a1c542b98f74813715ec4b44097800e00bc007408b94fe00ba03dcc030f4d01de1f683af0e1209e2019c033001d01b60de880880c329ec6f683851505015e3be84f7122d014e14a88c48083152c2a88a70807f1f6c7ea8788807721c445b82f710fd00de5c381948067001c01787a0805b258c557400f8146094a006c01d00de004c03881c109da10d2004c4b709ee0022005c46f08e20012004c1f104c209fa000cd2b0002003464080091aba002c1d0804b0131002e00580011ac212844ee8d5f079e01a45bb82a5001300040068c810016358425089dd1abe0f3c01b8cc5066a0e8c0208c250066028c01d834907de198c33286450b0e0d4c0c480db02ae052c4744003877213c44ce4001800627746af80011aba002c1e78069006e33146b1800f184a00246848e3100ed002605e815908c619042ec82048007356400589dd1abe08d411882371ab635546b38009093e358a000c00319ce00dc6628fdb1a4639f42f4802d007e062424d8001012e32041db840507b605b201fc00b0006339c7ed8037198a) (ReplayFast.packedGroup 6 0x316341853f020603141ac80d68217113c3cd40d78aca14fc2a084ab01762fb2062c0f90a7e15041fe80bb178214fc2a080f907fa02ec05880d70206042c0628bed16ce0edc81c832115f2055c12b410b827e033a081c6830032019a06bc51f0a4a112c06b40198a7e150400c40d789c603e2058c5650a3e14fc29280b115a6112c255844c816302c45698abf0ace14fc2b1854101ae10e43cd8aa9018a3b7c5738aa5045a0a0c55c40d78a7e3cc2058c0b10aca14fc0978ad30956043c55440b195ae15942a08ac3019e2b4c06b84390f362aa40818ab50956127c05840d79586033c56b856502162aa408184ab01ad042e5619021019d03e607c8ad301f22ffc03385630a1e03e41b8817d17d903e62b2851f0a7e149425480f90216112c22640f981f22b3c2b1850f00ce03fe0be8bea81f31594254853f01ea2b5c55680ff0cca161c07c81111552040c3e541118a7e043e3cd84390899040e097868281f314fc24e8c5f0a8202c46008aad158603e40978ab51552036c32840ff893a0f2c29f83f507e60dd41b783a11e8503e629f87ca81eb0dd403340f1957e0dcc5dd40ab80ce14fc0558caa81cf15ec05f40d78a82035c05840e1852224f206bc541050a11fc06140cf8a8200ce01980168197150442e80c990ce21fa063c4390a7e00ac01640c18c6e3e5c408406791a6019c060802f14bd030603380c10af6297c44482e50b8e3b1a060c00d0d7e028c00388d30c0640ba033c5fd1446019c060888680cf261c05188eb00ce17f44698a23111a03c404e807d144103061aa80f08157117462f40a788de0e7a050c9a7035a232a024c581009101ae49c849680873a04099400d8af6160c2c0804313ca010c003800d0b06065c0888558801b010c2c1857b00d6003415d89d4801b27a4003800d0bf628d444080d906922dac05188e280d7001c2bd80430b0602842ac404386aa001c2bd80a70156030402182cb0e9e21b40028e43192a028c00281a90af6033c035880281830b2c43680430e9e0014051833d04d1010e166886d111e1d3c00281d700860914704819b038102ae2c0857b015622a40388c2e8157029c2c080070af602ac2ac8545151902ae0068a06814f1604003857b014e299c2a3810f0ab1029e2bd80a705ca171c055811b0c962b62055c0070e761562053c007014e15ec05585590a8e227c06080a3120103060d6806a815701f408d40a78af629ac2a3855908ae234a050c54513d9015602a8642812f0154119409380aa39da045c05516e5020e02a84fa80db0154736402d805a2f4a034c9150d4a012a033c0070bf901965eb8016807f04546cf403594222a1454180a3120a01943fd8035007d019600382b912c100fe10086bf0c32028c482803f052e268201fc0a3120a29e40d68bd7114900d653c87fb006a2a143b2845d08be115c5268a7514c603040644035950a00d401789e0806b0c54541402d8f362c42012c15f17c62aea011c00d0195007e01a8186803300dc1a78298802f402403280a30106019c00f806d00461e4c01f801912c6040c0e8802d013e0284049839b002e332c6608203041a331a00cc0a300ca019c00f846d0032008c01f806d0fb6020c4048801027612d47298c791ffa0492011c0670ff2007c3c4808320561f1c03484f1011500661ce80250046006420a8be88117034c5f980df028a0bfc4078dca80d320043fc87e50816007c051896300ce1f6c03284951011007e03387db1002022c04b80651012200425a902b0f8e11c417380670fb6028c3fc806d00d205c40398e53075a04ec32a801f1bea1fc42298d9a80d3019404b8801101205040348db90cf901a6032806700da1fe40348468812f025c06c880120561f1c23880670fb6019440487e506a2029c0398fe502821fe47be8df714a5029e04b806710021f6c3f2835101b21f6c03287f900da16dc7be409780ca2024400902b0f8e11c417380670fb63dfc0b780730282025c05587e50ff201b405340aba0561f1c173847102de05047bf807300ce007c09287f100ca20243ed87f900da10341d6886f1b41029e1a8899914a5025e81587c705ce11c40b7814100ca202440080670fb6028c03d8793024e037a033c08320561f1c0328809014601ec04b82e70f7a1e4c0338800812f037c04b87930f1220040328809014604d403d4097814e11bc05184f3012e040c81587c705ca1e243fc81450156374c5808e4f02f20cb2055cbf31605025e279902b0f8e0b943c48083012d029e3c4808320561f1c0328809014601ec4b1880101be04d43c982e509e6025e5ca87f901f20b52046c0891efd020e04181a920561f1c051807b011a1a3c34c8ead0bc6037c14b82b51f921d3c178878901ea050a046c8010352019438c88088107037c3c9880100ca202481587c7014601ec04181a081170d343e9408385ce019e0a680de80cb402443687f920561f1c03e880d09d2156c051807b0f6a153c12e80b70fb6200481587c701463b1c16c840708161f944b8846d03e5018e478881b00ea217202ac0630b06018c04b806300aa031c045857b0ef50156063808300c60194033855b09d202ac01780070af61cc40d1870f1f560a74162805512f2023405340c78106018c06381a90106018c2bd8fab01561c3c04180630af606b43748bd70e01029e0538062818f)) (q (ReplayFast.packedGroup 6 0x160c03380250016002401a8ca508ba062c2e686c50af602fc49f85490ab100d601280dd001600d40778f46806b00940aa80dd02d6028c0008067001600940aa80dd01da3cec0aa85fb1d9a003c3e185590d7e186434881c3006a09e457b4035925a23447788874804b2c3c005c02f00163fa200ccfe102fe404a005c00b10da0162005cfc1001600640338059006a115c2bd82d10016001404081a9003200bc033802515be29aa01ac0051c8600bc16b8035057215ec42888ad187228e201ac02f0135002e0178c2f0af6002a015c2e5011a27fc767832c8017002c01780011e6e2a643948b6516ae31b40048bb30f7601a41cd8a39070a079c18f400b803200bc033800b0af625a454c82b909e20024015800514723d3c0d48385004a034c5e781e1063d00ae00082e50012214415f89a917e605141448fdc801700041728019005e019c3258f3f08de002c0d4857b004b25a44288a5714720ae422e827c80330b440178e388013006401580a3001202f47e08016801300d40338a83000200ac01282ed035229dc278822503d608b40398009145a0d3405b807714e63cdc5b2809515021a4c27f4035800200940518903001228b453b802b00ce0d34143899f04be2e2c5408f371d4d009675388a3133e000401a802b08e2028c4818a77008e2a0c04e82e70049011e051802b056a1d3c05e402d869a019a004ca771506000401a899f005a257c17e802b08ee0b9c1588a81008e228c00480b6808f0004277847705ce15bc04488a11c92079417d402d800213bc015847715060b9c2b7802d114602247248490805b0004015847715060b9c1588a8109de15bc003899f03e205344818199058a2e9a015ca83003200ac01682e50b8e005a016c8a30146240c0158007006a267c7538a7700fa0274540402b805600b400c8a771092292c03288a3035a010e08b8039869e019a01bc351175e0c5a016c019005629dc0328ea7114606b44af825d006a153c016403188da3f2c7cc402d816e267c25986850f622aca015c0a30032240a012c2b1150100662bd80348003011c01885630a1e0004003802d00ce00ac012853f0a8202d402183d70d0602ec02a801905321174085844f00722c541428b63025a40741908b3100a202bc49e829304962e4a000c025006e2f4405a802d00ce010c1eb8bcd03ca138c5da8b75004a077c00081910062148c28f85270ace14fc2b18525087238240638b2b089603443418bc903022b742448225174a03b410688ab069e226201bc06700560dbc0218bcc805b00ac01285650a7e033c3e58f31087219dc016402b8062158c012850f00ce017c0f3853f00560794291854117822f4c5c08b1b000e09d45b386830642006401b88e117da0964094835880bf019c0188c07178208dc59b80250ac6143c0f28b8103ce077c5e98b9b17aa3af43088e9315f201b45f68683003101565dd8019176900c6018804783ce0092018c56700620cc40738031019e00942a08567008e0cc402f805d0a7e0a6403380190aca00e402a812d09561a94311805080db14fc8084055808e00c406780550aca159c0b784ab027203340e640558062159c198805510da011a02ac0250a7e019c00c8359101e2bcc5b18bbb004a033c2a0805d0a7e0c844e98837162a056c6348b4a8073159c29f8563014e2ccc01c871a80a3001c5dd8b6316622f6419080e0808f00c429f8541008e1a0c05d40478062001c2a0804702aa1a0c01b40478062011c3418067003233dc5f64047804a159c2b18af9008e07941164047978200c400380471702084c34180ca808f07940124043804a14fc80640318a162f445e9817d179a0dbc0334025804a06140128acd0062019c02183730a7e011c02883fd06b22cc4078850b17e208dc21c8dbd17ce0f44045806d172607645bd40518ac60142023c03100ce010c2b1804700a303fc2874047806214fc01280670086014408881fb0a8223dc3e58373008e193409e80b3056a2dac04b84d2808f00c40338043004a0f640888373008e124c58a40478062019c021853f004a01443e58373008e0ad409e40478a1614fc2268439022207ec2a088f716d6134c023903120162cc45f88bcd046e025c1d9808901562f9a028c53f088a1132021c043155a06140124043804a2b3455f80430a162b6c11b843900a2126c80e83fd156a36f456583d101263c2c02a80b9029e2ac2028c03100ce0144564853f03f60d3c62f40ab820e0f4405c8092812f159c2b1887c808f159c2b1804719fd014602180310a7e0d641fe811101aa2aa2021c03100ce158c2878acf06de05f4564403195a614fc0188bc117da0d6467b833707422be4740831d170100c65e089dd00ce0dc45ff850b180e08dc0188043062a18aa021c06706e22ffc2858c0717ee0f4411b801917a6078c0368b80804b159425580d701f202c4012850b00a2010c5f68031018a0f5c1b3833f0536077404b8b9a8087019c28f853f0a4a0dcc3e5844d0222112c0978b14804b031405880f90ace14fc1ac83b7066e22547408043020602ac57c8b1b004a2d9a081cb8102222c1a06bc06701f2159c29f8bc101e20d6419b813116e20ff402180aa818b30145e18067016203e429f837317de0d641db813107422bec18e8b8280a3019c06280b10aca14fc5e984ab06e601445e680d5027d) (ReplayFast.packedGroup 6 0x3647bf802b012e016c1738f770069006606c800b1fc217ec7cc80191df1008605d8020809f12d405a80c7015e03ec707403785ae002a00ac061095e00dc1f48015068e0ff40188e6300c600b4608865d0bae058c0048145010900de257803100c224540318e6300e62fec0148015068e026c1f483fb1796100c0168c110cae19542fc866d1d5a165c7f08c9306b2325c64f804f0ae2021403f87151dc233f40ac8c8d0c5a00da039c3151b2d019e7e0800a80c302ec6cb405182d6003a025c0010061011612f825d007d009605b803100ce13e438f400180021614022802500062bbc34b85c900121674057806107560fa40258f991949012e022800115de1a5c2e483ab07d212d472985cd0d1e37d42c286b91efa02fc23c815d0ed9009601280458b0a019c1a4834f04c500960128ca50b0a21b42c2804508da28d415682c115bd009600480010b0a028c6cb801101b6383c01284c50d32178c14b8cfb1739004670e8f7d098619cc28c8e2e80031614033804b0ab6031c05a8011008a00040288ca51c1e0024055823f01b63df433786eb016d012e00181a90b0a019c06380b509e200440048225045a07ac03980bd015e01440258e1f0f9d032673181ad0d0d031e0d6823e818b0e1400440c187da019a05fc40b01f902f625a83850dda0d341b140bb97ae002a02cc06d0afa0232001c00314f500160028058804b00140124031800a00c2050c0050141018e002806280c3001403040b9800a044a029c00500a5015e00280568077001401d40a9800a02a205bc005016d02d60028f188167001407940b1800a0ba2057c0051bd902ae002828a814b00147b0409d800a3fba04dc0050e19023e0028758811b00144f1408b800a253a043c0051391021600288ca80ff0014462407b800a2262038c00510fd01be00288b680db00144f94065800a290202fc005136501260028a92807f0014494402f800a2652014c005122d009e0028836804700144164017800a216a00ac00510b9004e0028822800700140328005135e22cc051877d006206b400182970c3a168c55e80b6800700144d788b301461df401880030e82215c5518779056a001c4b7832f1c32019c0348a3f069a00240a28ee10c6200362fc8b5a80071d04002800d05ce028c3be88b3006206b44d7877908e2000c758814102e213643a780950026023c1658e188027025403f8068801b001417382f11186022a005c017000b00a401380131f320ff400582cb0e9e003435f8619014600140d4802f00160b2c0d880138026409c0058015164600a200ac03f0046004c00a8345128900fe22e8066805f005406f829700f500a60098b0e804f004c6174015802a0ae4011c0130af6021200ac0070136004e0178013000e021c04e8258802700bc038805f004614dc29d8415002a003435f86910c32009c00281a9098a13041a48519009200a4276801302a601bc01f8d9f009a09dc3dc8c008053005400686bf0d2201c401380050352130428c8619014600a2024c0a3002a003435f869100e2009c00281a90982146430c805f005e01b4325804880db005400686bf0d2201c4013800503520232014c2770201009e01784f1005e008c29986cd00bd005602f8023082a14dc038802f04b203742768015004d008e02f8071005e0294002800b0046017c03880a5000a11d401782ed00da13c43718f4f005102960d480a5005e017c07481a900be037400686bf0d2213141a48aa701ba003435f86910982146430c80a3009102960518259001a1afc348808d8c320232011c2231f82008a02fc02f00be09640aa809d8002037202fc09d001a1afc0e5806700be002204ec355005d01c64368dab005e0d540e1402f8af602ac04e802f001a1afc00380a3015e01c430180a4815f02ac1c988b4815715ec055807118a902ae04e802f0596003435f86910e3206a4110874f0009027626e80a3013a002c00386031b31027635f800d001502362fb8100810b028c486405f8316329202cc0a906463d9c06d893101ed00ae1aa80951c3202541aa874f00563f0402f82e7018201642788f4f0b8a138400481810c01009615a874f004900ce2278066804b09c40018033000e0bb42388059008e02142788f4f0915000e1388033000e00c400182e7018600940d6808d130624f412f854f013a0422053c82f1ee902760b582e70532024e559840b0011023613880758afe030a012c0070191000e03a82b5000e09c4019874f08e212c4255817b137205c426c8ff50006122c012407584e20ad400380330e9e11c42588075004a2b944dc8ff5091501d615a803308e22b944dc80b3077203ac047403180621cf404e40318126269c54d884f0062295406d8009028a102c03a808d0aea24ea03aca9b001200c452a884f185e269c39e89e7000e029c4b3856d05fa2dbc0b94031802e269c4278009028a02ac4558c2f0e7a279c7f087ad0ee221b451b863900ea0d2451a803080eb01d47cc83e908da177c63380d90c8e05247eb40ab8e7a2f5c4f340a79cca200204ec9e71f82200204bc2e7008d024e051890a811b036c3ef408b92de26bc17e8aa2811340a44ec400180023cea03cc00100f101de000821e80db000479f405f80023cda02cc00116c901560008eec80a3000415f404780020ac201ac0010a190096000856e8017))) (q (q (ReplayFast.packedGroup 5 0x15b412d84b1095606cc1ac840308f200241408f7d0cd237d435c837d0022027406486a5070a0e0c001401198ee00440314023806200e4051801b017623dc26981231095008600d80bb1f82028c0188c9300f6319401781ad18be00144a1861505e2185c0048ead0231007e00d800b1f8200c405d8315007200840028e65085215b443684ab0cd206fc1ac8479001237d469d8d53193a3794205801f08cd008600d800b006200e47e080a3126e028c00d8de1006a212c70e85ee8037008c00d80a31b2e32942bf8021018619a43398ead0bc633ec2c280311f26054414b8e0f01b206a40d680b514de04ac14740238036028c652806d17f62e7402580b30812153401880210cd23e8425980b68043012c05980331bd1006e65280390061006615b803e8027028c01440018062000405d803100020084018801b0056004c010800b05ae02045948018802700c4000802100260fa40188f99006a002c16b80230016380405d8ed100260fa47cc8021006200f402e8de1120e338c425802d01320b8a011c01307d2002c7cc80bb1c02008400d81e91b3a00f40d9802319c500f6018801b00571af401e8b5e804300ac0184013806200ac026800b1c0200c4000801b0042014c2fd8a3515be3a6c1a4800900261a1c03782c1000602dc27b8706802700140188013019206b41a385df028a0282009c4c50d2e1a642e485e300ae401c60880631c56004a02bc08b1c56398a029cce3120e00d4425802d0371013623980310002006c35e8981007b0d2406c80bb10da338c6f0803516b6011471040359bc206b405d8ce280570b4400040239a8e303407a84e68037028c00d803100020b2c594401b80363804005401b93021aec2c8801a803b009c15b803c8033104c5708be4802f002c7e0801700160b5c10340178302005c00582d701ca027c02d8312802f005c0c084010146006400e826a8033002c23686bb04b60b5c05186a51f7e18f403b81c4802f028c026800b05ae07940354005806a006401580a304322f5c00b8023010a014c00180050062250c25a82f1002a11e402b8ef707ba16e428a86d30af1015e0518057016d014e01580a3068e006403e805305fa005423c81730011008e01580a3006a005c00c821917ae02a406d802304be00c44a18039035a0bc4053800300fa014c05b854f0125005e01480db002d00d605180190056086416b80e5128600d470c805b8bba01f45a040358056028c00c821917ae02a46498031035a250c7328c65011e036403480b901220d64058810d18ee05e40e78fa28057036423882e702de00ac198809500b600d4789405b82f61382015c471095a) (ReplayFast.packedGroup 4 0xc34004400d99f6001e0518007001a13c4008800500da15f40468bfb01c6004400a802700da2e740028001011215f4046801d177e0364004840d090224ea00ec005000214b4299853b00a9001e00a80a3000d0056002800d002a1c44005401580220162006c0110b0a00340088017010e00c4002805101462fec016801c801b028c0188011002e021c038802717f600b400a81eb1c6600343034015802e00c40088087000a00b4000801503fe000a00ac017006200440278008800f0054003401d80222e7403881ad0b1100660088d96800f001c008808500322e7200ac0050002004405182850186001c0528009002a120400e80450ea5004e0378031035a004a00dc011014600a45fd82f7010900562068029010a0d1c03f8481028d004603380a3016e004400a8005006200040208003006a006c27b8031071a02da00dc0150092005c00a8907006202ec05180c100a5005e002800108e613bc11c4015800a002c7f08001128606042004011800a00041b489dd01760b02002c005006e006a002c01b0176001400580110662250c2b680170955004601880050352004400a8c5f0086212a00ac74f003500460518005003602ec0058de11f82250c17880170029001600d800b1f82028c05d8031004200e400f8023000a39944a1886d0ad6)) (q (ReplayFast.packedGroup 3 0x24008803b000e000c2bf80090036001c00b803100ca017c0168214801300440518d97002a0034008800502d6003c0038017006202bc2bf802d0012004c2c44009802a005c00880af000a11b427880790dc6000c00487c5070a02b47838024802b028c003801919f6028c003801100ea0044051800508da001c00b8031015e15fc016801505de01bc02382150005005600380110062005c057802d1c1e001400080b304be005426680b7177a12cc2c48b59204a06ac0d7868f0d3210442078ead0be2178c04181050cb617fc0fb8326802b13c40188017002202bc7078005000202cc00184b5002a13d40628024802b) (ReplayFast.packedGroup 1 0x88585000a000c278800101c60daa001c011014600142368003008e0bbc0b5800a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28822 : (runProg 6 (evenMask 217) (s28822,get4 s28822 0) p28822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h64 h80 h84 h88 h93 h99 h108 h109 h116 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s28822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4892 u12 12) u114 114) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1071 u93 93),(R (R Z5666 u100 100) u114 114),(R Z1071 u93 93),(R Z1071 u93 93)⟩,⟨(R u120 Z2072 120),Z6680,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3522⟩,⟨⟨Z289,(R Z5246 u127 127),Z289,Z289⟩,⟨Z1331,(R (R Z5833 u109 109) u124 124),Z1331,Z1331⟩,⟨Z2413,Z6961,Z2413,Z2413⟩,Z3739⟩,⟨⟨Z488,(R Z5389 u127 127),Z488,Z488⟩,⟨(R Z1577 u15 15),Z6106,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2849 u56 56),(R Z7299 u80 80),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5517 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1874,(R Z6386 u108 108),Z1874,Z1874⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z7719 u88 88) u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R (R Z4732 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4955,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R (R Z5703 u100 100) u124 124),Z1119,Z1119⟩,⟨Z2151,(R Z6795 u88 88),Z2151,Z2151⟩,Z3570⟩,⟨⟨(R u71 Z322 71),(R Z5288 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1379,Z1379⟩,⟨Z2463,Z7024,Z2463,Z2463⟩,Z3803⟩,⟨⟨Z538,(R Z5424 u93 93),Z538,Z538⟩,⟨Z1623,(R Z6176 u80 80),Z1623,Z1623⟩,⟨(R u121 Z2950 121),(R Z7366 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4368 u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z6448,Z1924,Z1924⟩,Z3352,(R (R Z4793 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5019 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R (R Z5752 u124 124) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2228,(R Z6890 u88 88),Z2228,Z2228⟩,Z3620⟩,⟨⟨(R u1 Z404 1),(R Z5322 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1416 u20 20),(R Z5988 u88 88),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7089,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z599,(R Z5444 u100 100),Z599,Z599⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6244,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7491,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4455⟩,⟨⟨(R Z915 u114 114),(R (R Z5597 u100 100) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1974,(R (R Z6518 u88 88) u108 108),Z1974,Z1974⟩,Z3390,(R (R (R Z4825 u12 12) u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5208 u93 93),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u57 Z1248 57),(R (R Z5794 u109 109) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u12 12),Z6920,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3690⟩,⟨⟨Z469,(R Z5350 u124 124),Z469,Z469⟩,⟨(R (R Z1472 u30 30) u61 61),Z6032,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2767,Z7203,Z2767,Z2767⟩,(R (R Z4020 u12 12) u109 109)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5487 u109 109) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1763 u114 114),(R Z6316 u80 80),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z3199 126),Z7592,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4643 u109 109) u124 124)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5631 u109 109) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2019 71),(R Z6588 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3456,(R (R Z4862 u12 12) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4899 u12 12) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1075 u93 93),(R (R Z5674 u100 100) u114 114),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2086 57),Z6708,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3531⟩,⟨⟨Z293,(R (R Z5257 u100 100) u127 127),Z293,Z293⟩,⟨Z1339,(R (R Z5842 u114 114) u127 127),Z1339,Z1339⟩,⟨(R Z2427 u15 15),(R Z6978 u108 108),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3754⟩,⟨⟨Z492,(R Z5402 u127 127),Z492,Z492⟩,⟨(R Z1600 u93 93),Z6116,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7322,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z4288⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1888,Z6404,Z1888,Z1888⟩,⟨Z3318,(R Z7744 u108 108),Z3318,Z3318⟩,(R (R Z4749 u12 12) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z4968 u93 93),Z35,Z35⟩,⟨(R Z1126 u88 88),(R Z5716 u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6825 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3583⟩,⟨⟨(R u71 Z330 71),(R Z5297 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨(R (R Z2501 u108 108) u128 128),Z7056,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3818⟩,⟨⟨(R Z544 u67 67),(R (R Z5429 u93 93) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6192 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2954 121),(R (R Z7407 u80 80) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4396 u93 93)⟩,⟨⟨Z864,(R (R (R Z5576 u93 93) u114 114) u127 127),Z864,Z864⟩,⟨Z1937,Z6460,Z1937,Z1937⟩,Z3359,(R (R Z4798 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5034 u109 109) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),(R Z5760 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2235 99),Z6895,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3653⟩,⟨⟨(R u65 Z421 65),(R Z5327 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1423,Z5998,Z1423,Z1423⟩,⟨(R Z2635 u52 52),(R Z7114 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩,⟨⟨(R Z621 u15 15),Z5454,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1712,Z6260,Z1712,Z1712⟩,⟨(R u57 Z3022 57),(R Z7517 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4468 u127 127)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z5606 u124 124),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u7 Z1981 7),Z6534,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3422,(R (R Z4837 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5221 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5805 u114 114) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6928 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3707⟩,⟨⟨Z476,(R Z5356 u100 100),Z476,Z476⟩,⟨(R u126 Z1544 126),Z6048,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7223 u108 108),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R (R Z4047 u12 12) u127 127)⟩,⟨⟨Z695,(R (R Z5498 u114 114) u127 127),Z695,Z695⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u115 115),(R Z6340 u80 80),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u115 115),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u115 115)⟩,⟨(R u126 Z3207 126),Z7597,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4668 u124 124)⟩,⟨⟨(R (R u84 Z1017 84) u88 88),(R (R Z5642 u114 114) u127 127),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2030,Z6608,Z2030,Z2030⟩,Z3471,(R (R Z4868 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4924,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1082,(R (R (R Z5686 u100 100) u109 109) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R Z6720 u88 88),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3547⟩,⟨⟨Z297,(R Z5267 u127 127),Z297,Z297⟩,⟨Z1347,(R Z5849 u127 127),Z1347,Z1347⟩,⟨(R Z2449 u109 109),(R Z6989 u88 88),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3776⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5411 u115 115) u127 127),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R Z1604 u127 127),Z6130,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2939 57),Z7340,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z5541 u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z6416,Z1897,Z1897⟩,⟨Z3322,(R Z7772 u108 108),Z3322,Z3322⟩,(R Z4775 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4983 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z5733 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u108 108),(R Z6859 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3593⟩,⟨⟨(R u71 Z361 71),(R (R Z5306 u115 115) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,Z5966,Z1392,Z1392⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z7062,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3833⟩,⟨⟨Z580,Z5434,Z580,Z580⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6202,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2958 121),(R (R (R Z7440 u80 80) u88 88) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R Z885 u20 20),(R (R Z5583 u93 93) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1951,Z6484,Z1951,Z1951⟩,Z3376,(R (R Z4807 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5046 u114 114) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1177 u88 88),(R Z5772 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2245,Z6900,Z2245,Z2245⟩,Z3668⟩,⟨⟨(R u65 Z428 65),Z5341,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1431 84),Z6012,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2738,(R Z7133 u108 108),Z2738,Z2738⟩,Z3882⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5463 u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1729,Z6276,Z1729,Z1729⟩,⟨(R u57 Z3032 57),(R Z7535 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4548 u124 124)⟩,⟨⟨(R u84 Z948 84),(R Z5611 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1993 7),Z6550,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3428,(R (R (R Z4843 u12 12) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5233 u93 93) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1288,(R (R Z5816 u124 124) u127 127),Z1288,Z1288⟩,⟨(R u126 Z2390 126),(R Z6937 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713⟩,⟨⟨Z480,(R Z5371 u124 124),Z480,Z480⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7261 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z702 u80 80),(R Z5505 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1831,(R Z6358 u88 88),Z1831,Z1831⟩,⟨(R u64 Z3219 64),Z7652,(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z1032,(R Z5649 u127 127),Z1032,Z1032⟩,⟨(R (R Z2053 u8 8) u56 56),Z6626,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3498,(R (R Z4874 u12 12) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4937,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z6744 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3564⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15),(R Z5275 u124 124),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15)⟩,⟨Z1364,(R (R Z5859 u114 114) u127 127),Z1364,Z1364⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7005 u108 108),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3783⟩,⟨⟨Z525,(R Z5418 u93 93),Z525,Z525⟩,⟨Z1612,Z6152,Z1612,Z1612⟩,⟨(R u57 Z2946 57),Z7356,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4340 u109 109)⟩,⟨⟨(R u65 Z843 65),(R (R Z5559 u93 93) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1920,Z6432,Z1920,Z1920⟩,⟨Z3326,(R Z7839 u108 108),Z3326,Z3326⟩,(R (R Z4785 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4990 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R (R Z5742 u114 114) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,(R Z6886 u80 80),Z2189,Z2189⟩,Z3609⟩,⟨⟨Z387,Z5317,Z387,Z387⟩,⟨Z1398,Z5974,Z1398,Z1398⟩,⟨(R u121 Z2550 121),(R Z7073 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3841⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5438 u115 115),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1692 65),Z6224,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2962 121),(R (R Z7457 u80 80) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4440 u109 109)⟩,⟨⟨(R u84 Z901 84),(R Z5589 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1966,(R Z6500 u88 88),Z1966,Z1966⟩,Z3384,(R (R Z4813 u12 12) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5053 u127 127),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R Z5781 u115 115) u124 124),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨Z2253,(R Z6906 u88 88),Z2253,Z2253⟩,Z3675⟩,⟨⟨Z440,Z5345,Z440,Z440⟩,⟨Z1461,Z6020,Z1461,Z1461⟩,⟨Z2757,(R Z7159 u108 108),Z2757,Z2757⟩,(R Z3988 u12 12)⟩,⟨⟨Z653,(R Z5472 u127 127),Z653,Z653⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6300 u80 80),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7578 u88 88),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,(R Z4584 u124 124)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5623 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2012 71),Z6570,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3445,(R (R Z4853 u12 12) u114 114)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5238,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5827 u109 109) u114 114) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2401,Z6953,Z2401,Z2401⟩,Z3725⟩,⟨⟨Z484,(R Z5377 u115 115),Z484,Z484⟩,⟨Z1560,(R Z6086 u108 108),Z1560,Z1560⟩,⟨Z2837,(R Z7295 u80 80),Z2837,Z2837⟩,(R Z4224 u109 109)⟩,⟨⟨(R u71 Z745 71),(R (R Z5513 u93 93) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1842 u35 35) u52 52),Z6368,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R Z3237 u61 61),(R (R Z7693 u88 88) u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩,(R Z4716 u124 124)⟩,⟨⟨Z1049,(R (R Z5661 u100 100) u124 124),Z1049,Z1049⟩,⟨(R u120 Z2059 120),(R Z6660 u108 108),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3505,(R (R (R Z4881 u12 12) u109 109) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4893 u12 12) u114 114) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1072,(R (R Z5670 u100 100) u124 124),Z1072,Z1072⟩,⟨(R u120 Z2076 120),Z6688,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3524⟩,⟨⟨Z290,(R Z5248 u100 100),Z290,Z290⟩,⟨Z1336,(R (R Z5834 u109 109) u127 127),Z1336,Z1336⟩,⟨Z2415,(R Z6967 u108 108),Z2415,Z2415⟩,Z3741⟩,⟨⟨Z489,(R (R Z5395 u109 109) u124 124),Z489,Z489⟩,⟨(R Z1578 u15 15),Z6108,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u120 Z2854 120),(R (R Z7303 u80 80) u108 108),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4252 u127 127)⟩,⟨⟨(R Z754 u80 80),(R (R Z5519 u93 93) u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1876,Z6390,Z1876,Z1876⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z7727 u88 88) u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R (R Z4737 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4964 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u88 88),(R (R (R Z5707 u100 100) u124 124) u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6802 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3572⟩,⟨⟨(R u71 Z324 71),(R (R Z5290 u109 109) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R (R Z5871 u124 124) u127 127),Z1384,Z1384⟩,⟨(R u64 Z2464 64),(R Z7049 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3805⟩,⟨⟨(R Z540 u67 67),(R (R Z5425 u93 93) u114 114),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u64 Z1624 64),Z6180,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2951 121),(R Z7373 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R Z5570 u93 93) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z6452 u88 88),Z1925,Z1925⟩,Z3353,(R (R Z4794 u12 12) u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5020 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z5754,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2232 99),Z6891,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3633⟩,⟨⟨(R u1 Z405 1),Z5323,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5990,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7091 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z605,(R Z5447 u100 100),Z605,Z605⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6248,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z3019 57),Z7502,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4463 u124 124)⟩,⟨⟨Z917,Z5598,Z917,Z917⟩,⟨Z1975,(R Z6522 u88 88),Z1975,Z1975⟩,Z3412,(R Z4829 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5209,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1253 57),(R (R Z5795 u109 109) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,Z6922,Z2310,Z2310⟩,Z3691⟩,⟨⟨Z470,(R Z5351 u127 127),Z470,Z470⟩,⟨(R u126 Z1539 126),Z6036,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2769,(R Z7204 u88 88),Z2769,Z2769⟩,(R Z4023 u12 12)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5492 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6318 u80 80),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z3204 126),(R Z7593 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5636 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6592,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3458,(R (R Z4863 u12 12) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4900 u12 12) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R (R Z5678 u100 100) u124 124),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3534⟩,⟨⟨Z294,Z5258,Z294,Z294⟩,⟨Z1340,(R (R Z5845 u115 115) u124 124),Z1340,Z1340⟩,⟨Z2432,Z6979,Z2432,Z2432⟩,Z3756⟩,⟨⟨Z493,(R (R Z5406 u114 114) u124 124),Z493,Z493⟩,⟨(R (R Z1601 u93 93) u127 127),Z6120,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7328 u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4307 u124 124)⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5532 u93 93),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1893,(R Z6408 u88 88),Z1893,Z1893⟩,⟨Z3319,(R Z7759 u108 108),Z3319,Z3319⟩,(R (R Z4750 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4971 u93 93) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z5724 u127 127),Z1127,Z1127⟩,⟨Z2171,(R Z6844 u108 108),Z2171,Z2171⟩,Z3585⟩,⟨⟨(R u71 Z331 71),(R (R Z5301 u114 114) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,Z5960,Z1389,Z1389⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z7057 u88 88),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3821⟩,⟨⟨(R Z545 u67 67),(R (R Z5430 u93 93) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6194,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2955 121),(R Z7413 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4408 u93 93)⟩,⟨⟨Z873,(R (R (R Z5579 u93 93) u115 115) u124 124),Z873,Z873⟩,⟨(R (R Z1945 u46 46) u54 54),Z6464,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3372,(R (R Z4799 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5040 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R (R Z5766 u109 109) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2238 u108 108),Z6896,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3656⟩,⟨⟨(R u65 Z422 65),(R (R Z5338 u93 93) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1425 84),Z6006,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z7122 u88 88),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3868⟩,⟨⟨(R Z623 u15 15),Z5457,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1723,Z6262,Z1723,Z1723⟩,⟨(R u57 Z3029 57),(R (R Z7518 u88 88) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4487 u100 100)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z5607 u127 127),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u7 Z1986 7),Z6536,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3424,(R (R Z4839 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5222 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1271 121),(R (R Z5806 u114 114) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6932 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3708⟩,⟨⟨Z477,(R (R Z5361 u100 100) u124 124),Z477,Z477⟩,⟨(R u126 Z1545 126),Z6052,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2806 126),(R Z7227 u88 88),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4064⟩,⟨⟨(R Z699 u80 80),(R (R Z5501 u115 115) u124 124),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u115 115),(R Z6348 u80 80),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u115 115),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u115 115)⟩,⟨(R u126 Z3208 126),(R Z7633 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4671 u127 127)⟩,⟨⟨Z1023,(R (R Z5645 u115 115) u124 124),Z1023,Z1023⟩,⟨Z2035,Z6610,Z2035,Z2035⟩,Z3472,(R Z4869 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4933,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R (R Z5687 u100 100) u114 114),Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R Z6727 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3548⟩,⟨⟨Z298,Z5270,Z298,Z298⟩,⟨Z1349,(R (R Z5852 u124 124) u127 127),Z1349,Z1349⟩,⟨(R (R Z2450 u109 109) u127 127),Z6992,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3778⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5413 u124 124),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6136,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2940 57),(R (R Z7349 u88 88) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4319⟩,⟨⟨(R u1 Z817 1),(R (R Z5545 u93 93) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,Z6418,Z1898,Z1898⟩,⟨Z3323,Z7775,Z3323,Z3323⟩,(R (R Z4782 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4985 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R Z5736 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u108 108),(R Z6870 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3594⟩,⟨⟨(R u71 Z364 71),(R Z5308 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,Z5968,Z1393,Z1393⟩,⟨(R u57 Z2509 57),(R Z7064 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3835⟩,⟨⟨Z586,(R Z5435 u109 109),Z586,Z586⟩,⟨Z1659,Z6212,Z1659,Z1659⟩,⟨(R u121 Z2959 121),(R Z7444 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1954,Z6492,Z1954,Z1954⟩,Z3378,(R Z4809 u12 12)⟩⟩,⟨⟨⟨Z141,(R (R Z5049 u115 115) u124 124),Z141,Z141⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5773 u127 127),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2247,Z6901,Z2247,Z2247⟩,Z3670⟩,⟨⟨(R u65 Z430 65),Z5342,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1432,(R Z6014 u108 108),Z1432,Z1432⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7141 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3884⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5466,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1734,Z6284,Z1734,Z1734⟩,⟨(R u121 Z3060 121),(R Z7542 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4552 u127 127)⟩,⟨⟨(R (R Z969 u67 67) u115 115),(R Z5615 u124 124),(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,⟨(R u7 Z1997 7),(R Z6554 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3430,(R (R (R Z4847 u12 12) u100 100) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5234 u93 93) u127 127),Z247,Z247⟩,⟨Z1290,(R (R Z5821 u109 109) u124 124),Z1290,Z1290⟩,⟨(R u126 Z2391 126),(R Z6938 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3715⟩,⟨⟨Z481,(R Z5372 u127 127),Z481,Z481⟩,⟨Z1554,Z6070,Z1554,Z1554⟩,⟨(R u126 Z2818 126),(R Z7268 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4096⟩,⟨⟨Z703,(R (R Z5508 u124 124) u127 127),Z703,Z703⟩,⟨Z1833,(R Z6360 u88 88),Z1833,Z1833⟩,⟨(R u64 Z3220 64),(R Z7656 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R (R Z4691 u114 114) u127 127)⟩,⟨⟨Z1038,(R (R Z5652 u124 124) u127 127),Z1038,Z1038⟩,⟨(R (R Z2054 u8 8) u56 56),Z6628,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,Z3500,(R (R Z4875 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4950 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R (R (R Z5697 u100 100) u114 114) u127 127),Z1107,Z1107⟩,⟨(R u121 Z2125 121),(R Z6760 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3566⟩,⟨⟨(R u71 Z318 71),(R Z5276 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1372,Z1372⟩,⟨Z2454,Z7010,Z2454,Z2454⟩,Z3784⟩,⟨⟨Z526,(R Z5420 u93 93),Z526,Z526⟩,⟨Z1614,(R Z6154 u108 108),Z1614,Z1614⟩,⟨(R u57 Z2947 57),(R Z7358 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4344⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5561 u93 93) u109 109) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u109 109),(R Z6434 u108 108),(R Z1921 u109 109),(R Z1921 u109 109)⟩,Z3328,(R Z4786 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5000 u100 100) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R Z5745 u115 115) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,Z6887,Z2196,Z2196⟩,Z3610⟩,⟨⟨(R u1 Z389 1),Z5318,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1401,Z5980,Z1401,Z1401⟩,⟨(R u121 Z2551 121),(R Z7074 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854⟩,⟨⟨(R Z596 u108 108),Z5439,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1694 65),Z6232,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2963 121),(R (R Z7464 u80 80) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4443⟩,⟨⟨(R u84 Z902 84),(R Z5591 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1971,(R Z6502 u88 88),Z1971,Z1971⟩,Z3385,(R (R Z4816 u12 12) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z5056 u124 124) u127 127),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1235,(R (R Z5782 u115 115) u127 127),Z1235,Z1235⟩,⟨Z2254,(R Z6913 u108 108),Z2254,Z2254⟩,Z3677⟩,⟨⟨Z459,(R Z5346 u114 114),Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),Z6026,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2758,(R Z7169 u108 108),Z2758,Z2758⟩,(R Z3992 u12 12)⟩,⟨⟨Z654,(R Z5479 u124 124),Z654,Z654⟩,⟨(R Z1760 u100 100),(R Z6304 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7588,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4588 u127 127)⟩,⟨⟨(R u84 Z1004 84),(R Z5624 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2013 71),Z6572,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3446,(R (R Z4857 u12 12) u124 124)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5239 u109 109),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5828 u109 109) u115 115),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2402,Z6954,Z2402,Z2402⟩,Z3733⟩,⟨⟨Z485,(R Z5380 u124 124),Z485,Z485⟩,⟨Z1564,Z6090,Z1564,Z1564⟩,⟨Z2839,(R (R Z7296 u80 80) u88 88),Z2839,Z2839⟩,Z4240⟩,⟨⟨(R u71 Z746 71),(R Z5514 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1844 u52 52),Z6370,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7697 u88 88),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R Z4719 u127 127)⟩,⟨⟨Z1053,(R (R Z5662 u100 100) u127 127),Z1053,Z1053⟩,⟨(R u120 Z2064 120),Z6664,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3517,(R (R (R Z4882 u12 12) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4896 u12 12) u115 115) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1073 u93 93),(R (R Z5671 u100 100) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2078 u100 100),(R Z6690 u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3525⟩,⟨⟨Z291,(R Z5251 u100 100),Z291,Z291⟩,⟨Z1337,(R (R (R Z5837 u109 109) u124 124) u127 127),Z1337,Z1337⟩,⟨(R Z2423 u15 15),Z6972,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3750⟩,⟨⟨Z490,(R (R Z5396 u109 109) u127 127),Z490,Z490⟩,⟨Z1584,(R Z6112 u80 80),Z1584,Z1584⟩,⟨(R u120 Z2855 120),Z7308,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4256⟩,⟨⟨Z774,(R (R Z5520 u93 93) u127 127),Z774,Z774⟩,⟨Z1879,Z6392,Z1879,Z1879⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7733,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R (R Z4745 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4965 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u88 88),Z5710,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6808,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3575⟩,⟨⟨(R u71 Z325 71),(R (R Z5291 u109 109) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,Z5954,Z1385,Z1385⟩,⟨Z2472,(R Z7053 u80 80),Z2472,Z2472⟩,Z3806⟩,⟨⟨(R Z541 u67 67),(R (R Z5426 u93 93) u115 115),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u64 Z1626 64),Z6184,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2952 121),(R Z7384 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4372 u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z5571 u93 93) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6454,Z1928,Z1928⟩,Z3355,(R Z4795 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5027 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),(R Z5755 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 Z2233 99),Z6892,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3635⟩,⟨⟨(R u65 Z415 65),(R Z5325 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1421,Z5992,Z1421,Z1421⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7097,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3863⟩,⟨⟨Z609,(R (R Z5452 u100 100) u124 124),Z609,Z609⟩,⟨(R u65 Z1703 65),(R Z6252 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3020 57),Z7507,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4464 u124 124)⟩,⟨⟨Z935,Z5601,Z935,Z935⟩,⟨Z1976,(R Z6524 u88 88),Z1976,Z1976⟩,Z3413,(R (R Z4830 u12 12) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5218,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5800 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6923,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3692⟩,⟨⟨Z472,(R Z5353 u100 100),Z472,Z472⟩,⟨(R u126 Z1541 126),Z6040,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2770,(R Z7211 u108 108),Z2770,Z2770⟩,(R (R Z4028 u12 12) u114 114)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5493 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R Z6328 u80 80),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u126 Z3205 126),Z7594,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5637 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6600,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3469,(R (R Z4866 u12 12) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4903 u12 12) u124 124) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R (R Z5679 u100 100) u127 127),Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6717,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3545⟩,⟨⟨Z295,Z5264,Z295,Z295⟩,⟨Z1341,(R (R Z5846 u115 115) u127 127),Z1341,Z1341⟩,⟨Z2434,(R Z6984 u88 88),Z2434,Z2434⟩,Z3763⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z5407 u114 114) u127 127),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6124,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7333,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4308 u124 124)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R (R Z5534 u93 93) u109 109),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1894,Z6410,Z1894,Z1894⟩,⟨Z3320,(R Z7763 u108 108),Z3320,Z3320⟩,(R (R Z4772 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4977 u93 93) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1128 u88 88),(R (R Z5730 u109 109) u124 124),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2180,Z6848,Z2180,Z2180⟩,Z3589⟩,⟨⟨(R u71 Z332 71),(R (R Z5302 u114 114) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z5962,Z1390,Z1390⟩,⟨(R (R Z2504 u80 80) u128 128),Z7059,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3823⟩,⟨⟨Z574,Z5432,Z574,Z574⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6196,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2956 121),(R (R Z7419 u80 80) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4415 u93 93) u124 124)⟩,⟨⟨Z882,(R (R (R Z5580 u93 93) u115 115) u127 127),Z882,Z882⟩,⟨(R (R Z1949 u46 46) u54 54),Z6472,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3373,(R Z4800 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5041 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R (R Z5767 u109 109) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,(R Z6897 u108 108),Z2243,Z2243⟩,Z3658⟩,⟨⟨(R u65 Z424 65),(R (R Z5339 u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1426,Z6008,Z1426,Z1426⟩,⟨Z2719,(R (R Z7124 u88 88) u108 108),Z2719,Z2719⟩,Z3875⟩,⟨⟨(R Z625 u15 15),(R Z5459 u115 115),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1724,Z6264,Z1724,Z1724⟩,⟨(R u57 Z3030 57),Z7522,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R Z943 u3 3),Z5608,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1987 7),Z6538,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3425,(R (R Z4840 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5227 u93 93) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5809 u115 115) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R Z6934 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3710⟩,⟨⟨Z478,(R (R Z5362 u100 100) u127 127),Z478,Z478⟩,⟨(R u126 Z1546 126),Z6056,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2807 126),(R (R Z7244 u88 88) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z700 u80 80),(R (R Z5502 u115 115) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u115 115),Z6352,(R (R u99 (R Z1817 u67 67) 99) u115 115),(R (R u99 (R Z1817 u67 67) 99) u115 115)⟩,⟨(R u126 Z3209 126),(R (R Z7639 u88 88) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4672 u127 127)⟩,⟨⟨Z1025,(R (R Z5646 u115 115) u127 127),Z1025,Z1025⟩,⟨Z2041,(R Z6614 u108 108),Z2041,Z2041⟩,Z3473,(R (R Z4870 u12 12) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4935 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5691 u100 100) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6728,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3550⟩,⟨⟨(R u7 Z309 7),(R Z5271 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1358,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1358,Z1358⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6997 u108 108),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3780⟩,⟨⟨Z522,(R Z5414 u127 127),Z522,Z522⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨(R u57 Z2941 57),Z7353,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4320⟩,⟨⟨(R u1 Z823 1),(R (R Z5549 u93 93) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,Z6420,Z1903,Z1903⟩,⟨Z3324,(R Z7783 u108 108),Z3324,Z3324⟩,(R (R Z4783 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4987,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R Z5737 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,Z6884,Z2187,Z2187⟩,Z3595⟩,⟨⟨(R u71 Z367 71),(R Z5309 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1394,(R Z5970 u80 80),Z1394,Z1394⟩,⟨(R u57 Z2512 57),(R Z7068 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3837⟩,⟨⟨(R Z593 u80 80),Z5436,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1666 1),Z6216,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2960 121),(R (R Z7449 u80 80) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4428⟩,⟨⟨(R u84 Z892 84),(R Z5587 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1957,(R Z6494 u88 88),Z1957,Z1957⟩,Z3380,(R (R Z4811 u12 12) u124 124)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R Z5050 u115 115) u127 127),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5777 u114 114) u124 124),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2248,Z6903,Z2248,Z2248⟩,Z3671⟩,⟨⟨(R u65 Z431 65),Z5343,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1434 84),(R Z6016 u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7148 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3976 u12 12)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5468 u115 115),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1743,Z6292,Z1743,Z1743⟩,⟨(R u64 Z3078 64),Z7568,(R u64 Z3078 64),(R u64 Z3078 64)⟩,Z4564⟩,⟨⟨(R u84 Z998 84),(R Z5616 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2007 71),Z6560,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3441,(R (R (R Z4848 u12 12) u100 100) u127 127)⟩⟩,⟨⟨⟨Z267,Z5236,Z267,Z267⟩,⟨Z1302,(R (R Z5822 u109 109) u127 127),Z1302,Z1302⟩,⟨(R u126 Z2393 126),(R (R Z6942 u80 80) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3716⟩,⟨⟨Z482,Z5373,Z482,Z482⟩,⟨Z1555,Z6080,Z1555,Z1555⟩,⟨Z2825,(R Z7279 u108 108),Z2825,Z2825⟩,(R Z4116 u124 124)⟩,⟨⟨(R Z704 u80 80),(R Z5510 u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1836,Z6362,Z1836,Z1836⟩,⟨(R u64 Z3221 64),Z7659,(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z1044,(R (R Z5655 u100 100) u109 109),Z1044,Z1044⟩,⟨(R (R Z2055 u8 8) u56 56),Z6656,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,Z3501,(R (R Z4876 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4951 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1108,Z1108⟩,⟨Z2136,(R (R Z6789 u80 80) u108 108),Z2136,Z2136⟩,Z3568⟩,⟨⟨(R u71 Z320 71),(R Z5283 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,(R (R Z5864 u115 115) u124 124),Z1373,Z1373⟩,⟨Z2459,(R Z7012 u108 108),Z2459,Z2459⟩,Z3786⟩,⟨⟨Z529,(R Z5421 u93 93),Z529,Z529⟩,⟨(R u64 Z1615 64),Z6168,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7362,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4363 u124 124)⟩,⟨⟨(R u65 Z847 65),(R (R Z5562 u93 93) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u109 109),(R Z6436 u108 108),(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3341,(R (R Z4787 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5001 u100 100) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R (R Z5746 u115 115) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2210 u35 35),Z6888,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3613⟩,⟨⟨(R u1 Z392 1),(R Z5319 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1407,Z5984,Z1407,Z1407⟩,⟨(R (R Z2556 u114 114) u115 115),(R (R Z7078 u80 80) u108 108),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3858⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5441 u124 124),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1695 65),(R Z6236 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2964 121),(R (R Z7475 u80 80) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4444⟩,⟨⟨(R u84 Z904 84),(R (R Z5592 u100 100) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1972,(R Z6512 u88 88),Z1972,Z1972⟩,Z3386,(R (R Z4822 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5206 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1239 57),(R Z5784 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z6918,Z2256,Z2256⟩,Z3679⟩,⟨⟨(R Z461 u12 12),(R Z5347 u115 115),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6028,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2761,(R Z7184 u108 108),Z2761,Z2761⟩,(R (R Z3996 u12 12) u93 93)⟩,⟨⟨Z657,(R Z5480 u127 127),Z657,Z657⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z6308 u80 80) u88 88),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z3197 126),Z7589,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4616 u124 124)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5625 u109 109),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6580,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3454,(R (R Z4858 u12 12) u127 127)⟩⟩,⟨⟨⟨Z287,Z5243,Z287,Z287⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5830 u109 109) u115 115) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2404,(R Z6955 u108 108),Z2404,Z2404⟩,Z3737⟩,⟨⟨Z486,(R Z5381 u127 127),Z486,Z486⟩,⟨Z1566,Z6092,Z1566,Z1566⟩,⟨Z2842,(R Z7297 u80 80),Z2842,Z2842⟩,(R Z4247 u124 124)⟩,⟨⟨(R u71 Z748 71),(R (R Z5515 u93 93) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z6380,Z1871,Z1871⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7701 u88 88) u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z4720 u127 127)⟩,⟨⟨Z1056,(R Z5663 u100 100),Z1056,Z1056⟩,⟨(R u120 Z2070 120),Z6672,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3519,(R (R Z4887 u12 12) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4897 u12 12) u115 115) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1074 u93 93),(R Z5673 u100 100),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2083,(R Z6698 u108 108),Z2083,Z2083⟩,Z3530⟩,⟨⟨Z292,(R (R Z5256 u100 100) u124 124),Z292,Z292⟩,⟨Z1338,(R (R Z5841 u114 114) u124 124),Z1338,Z1338⟩,⟨(R Z2426 u15 15),Z6976,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3752⟩,⟨⟨Z491,(R Z5401 u124 124),Z491,Z491⟩,⟨Z1585,Z6114,Z1585,Z1585⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7309 u88 88),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z4264⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z5530 u93 93) u100 100) u124 124),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1885,Z6400,Z1885,Z1885⟩,⟨Z3317,(R Z7737 u108 108),Z3317,Z3317⟩,(R (R Z4746 u12 12) u115 115)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4966 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1125 u88 88),(R Z5715 u124 124),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6818 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3581⟩,⟨⟨(R u71 Z326 71),(R Z5296 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,Z5956,Z1386,Z1386⟩,⟨Z2482,Z7054,Z2482,Z2482⟩,Z3809⟩,⟨⟨(R Z543 u67 67),(R Z5427 u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1627 u30 30),Z6188,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2953 121),(R Z7394 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z6456,Z1931,Z1931⟩,Z3357,(R (R Z4797 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5028 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),(R Z5759 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,Z6893,Z2234,Z2234⟩,Z3641⟩,⟨⟨(R u65 Z418 65),(R Z5326 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1422 84),Z5996,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2634 u35 35) u52 52),Z7112,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3864⟩,⟨⟨(R Z620 u15 15),(R (R Z5453 u100 100) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1704 65),Z6256,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3021 57),(R Z7508 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4467 u127 127)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z5602 u114 114),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1977,(R Z6532 u88 88),Z1977,Z1977⟩,Z3415,(R (R Z4836 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5220 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5801 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6924,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3696⟩,⟨⟨Z473,(R Z5354 u100 100),Z473,Z473⟩,⟨(R u126 Z1542 126),(R Z6044 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2771,Z7217,Z2771,Z2771⟩,(R (R Z4044 u12 12) u124 124)⟩,⟨⟨Z683,(R (R Z5497 u114 114) u124 124),Z683,Z683⟩,⟨(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u115 115),(R (R Z6334 u80 80) u108 108),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u115 115),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u115 115)⟩,⟨(R u126 Z3206 126),Z7596,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4667 u124 124)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5641 u114 114) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2023 71),Z6606,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3470,(R (R Z4867 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4923 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R (R (R Z5685 u100 100) u109 109) u124 124),Z1079,Z1079⟩,⟨(R u57 Z2097 57),Z6719,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3546⟩,⟨⟨Z296,(R Z5266 u124 124),Z296,Z296⟩,⟨Z1346,(R Z5848 u124 124),Z1346,Z1346⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z6988 u88 88) u108 108),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3775⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5410 u115 115) u124 124),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6128 u88 88),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),(R Z7339 u108 108),(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,(R Z4311 u127 127)⟩,⟨⟨Z811,(R Z5538 u93 93),Z811,Z811⟩,⟨Z1895,Z6412,Z1895,Z1895⟩,⟨Z3321,Z7770,Z3321,Z3321⟩,(R Z4774 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4978 u93 93) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z5732 u114 114),Z1129,Z1129⟩,⟨(R Z2183 u108 108),(R Z6852 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3591⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5305 u115 115) u124 124),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1391,Z5964,Z1391,Z1391⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z7060,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3830⟩,⟨⟨Z575,Z5433,Z575,Z575⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6200,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2957 121),(R (R Z7430 u80 80) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4416 u93 93) u124 124)⟩,⟨⟨Z884,(R (R Z5582 u93 93) u124 124),Z884,Z884⟩,⟨(R (R Z1950 u46 46) u54 54),Z6476,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3375,(R Z4804 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5045 u114 114) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R Z5768 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2244,Z6898,Z2244,Z2244⟩,Z3663⟩,⟨⟨(R u65 Z427 65),(R Z5340 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1428 84),Z6010,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2735,Z7129,Z2735,Z2735⟩,Z3881⟩,⟨⟨(R Z646 u93 93),(R Z5462 u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,Z6272,Z1726,Z1726⟩,⟨(R u57 Z3031 57),Z7531,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4512 u100 100) u127 127)⟩,⟨⟨(R u84 Z945 84),Z5610,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1992 7),Z6548,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427,(R (R Z4842 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5231 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5810 u115 115) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R Z6936 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3712⟩,⟨⟨Z479,Z5363,Z479,Z479⟩,⟨(R Z1547 u93 93),(R Z6060 u88 88),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7253 u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4072⟩,⟨⟨(R Z701 u80 80),(R Z5504 u124 124),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1829,Z6356,Z1829,Z1829⟩,⟨(R (R u126 Z3210 126) u128 128),Z7643,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z1027,(R Z5648 u124 124),Z1027,Z1027⟩,⟨(R Z2052 u8 8),Z6618,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3488,(R (R Z4871 u12 12) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4936 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5692 u100 100) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3563⟩,⟨⟨(R u7 Z316 7),(R Z5272 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1363,(R (R (R Z5856 u114 114) u115 115) u127 127),Z1363,Z1363⟩,⟨(R Z2452 u127 127),Z7001,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3782⟩,⟨⟨Z523,(R (R Z5417 u124 124) u127 127),Z523,Z523⟩,⟨Z1611,Z6148,Z1611,Z1611⟩,⟨(R u57 Z2945 57),Z7354,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4332⟩,⟨⟨(R u65 Z840 65),(R (R Z5550 u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u109 109),Z6428,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3325,(R Z7837 u108 108),Z3325,Z3325⟩,(R Z4784 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4989 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z5741 u114 114) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2188 u108 108),Z6885,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3596⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R Z5312 u124 124) u127 127),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1395,(R Z5972 u80 80),Z1395,Z1395⟩,⟨(R u57 Z2518 57),(R Z7070 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3840⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5437 u114 114),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6218 u108 108),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2961 121),(R Z7453 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4432⟩,⟨⟨Z895,(R Z5588 u100 100),Z895,Z895⟩,⟨Z1963,(R Z6496 u88 88),Z1963,Z1963⟩,Z3382,(R (R Z4812 u12 12) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5052 u124 124),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R Z5778 u114 114) u127 127),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨Z2250,Z6905,Z2250,Z2250⟩,Z3674⟩,⟨⟨Z436,(R Z5344 u109 109),Z436,Z436⟩,⟨(R u84 Z1437 84),Z6018,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7158,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3984 u12 12)⟩,⟨⟨Z652,(R Z5471 u124 124),Z652,Z652⟩,⟨Z1756,(R Z6296 u80 80),Z1756,Z1756⟩,⟨(R u64 Z3090 64),(R Z7574 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩,(R Z4583 u124 124)⟩,⟨⟨(R u84 Z999 84),(R Z5619 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6568,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3443,(R Z4849 u12 12)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5237,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5826 u109 109) u114 114) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z6951,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3722⟩,⟨⟨Z483,Z5375,Z483,Z483⟩,⟨Z1557,Z6084,Z1557,Z1557⟩,⟨Z2836,(R Z7293 u80 80),Z2836,Z2836⟩,(R Z4120 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5511 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6364,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨Z3231,Z7661,Z3231,Z3231⟩,(R Z4715 u124 124)⟩,⟨⟨Z1046,(R Z5656 u100 100),Z1046,Z1046⟩,⟨Z2058,(R Z6658 u108 108),Z2058,Z2058⟩,Z3503,(R (R Z4879 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4953,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1110,Z1110⟩,⟨Z2138,Z6794,Z2138,Z2138⟩,Z3569⟩,⟨⟨(R u71 Z321 71),(R Z5284 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,(R (R Z5865 u115 115) u127 127),Z1375,Z1375⟩,⟨Z2461,Z7013,Z2461,Z2461⟩,Z3801⟩,⟨⟨Z535,(R (R Z5423 u93 93) u109 109),Z535,Z535⟩,⟨(R u64 Z1616 64),Z6172,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2949 121),Z7364,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4364 u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u109 109),Z6440,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3351,(R Z4790 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5006 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z5748 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2226 99),Z6889,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3619⟩,⟨⟨(R u1 Z398 1),Z5320,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5986 u88 88),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7085,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5442 u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6240,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7485 u80 80) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4448 u114 114)⟩,⟨⟨Z907,(R (R Z5596 u100 100) u124 124),Z907,Z907⟩,⟨Z1973,(R Z6516 u88 88),Z1973,Z1973⟩,Z3388,(R (R (R Z4824 u12 12) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5207 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u57 Z1242 57),(R (R Z5788 u124 124) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6919,Z2259,Z2259⟩,Z3689⟩,⟨⟨(R Z462 u12 12),Z5348,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6030,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2766,(R (R Z7198 u80 80) u108 108),Z2766,Z2766⟩,(R Z4000 u12 12)⟩,⟨⟨Z663,(R (R Z5486 u109 109) u124 124),Z663,Z663⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6312 u80 80),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z3198 126),Z7591,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4636 u109 109)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5630 u109 109) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2018 71),Z6584,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3455,(R Z4861 u12 12)⟩⟩,⟨⟨⟨Z288,(R Z5245 u124 124),Z288,Z288⟩,⟨Z1322,(R (R (R Z5831 u109 109) u115 115) u127 127),Z1322,Z1322⟩,⟨Z2407,Z6956,Z2407,Z2407⟩,Z3738⟩,⟨⟨Z487,(R Z5388 u124 124),Z487,Z487⟩,⟨(R Z1574 u15 15),Z6100,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2848 u56 56),(R Z7298 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u71 Z749 71),(R (R Z5516 u93 93) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1873,Z6384,Z1873,Z1873⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7708 u88 88) u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R (R Z4731 u124 124) u127 127)⟩,⟨⟨(R Z1070 u93 93),(R Z5665 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2071,(R Z6674 u108 108),Z2071,Z2071⟩,Z3521,(R (R Z4888 u12 12) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28822 ok28822)
