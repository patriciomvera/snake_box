import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s15178 : Store4 := (node (node (node (node (node (lf 286725) (lf 1515685) (lf 8855378520966094717072) (lf 1117002669220233244)) (node (lf 7527046280383705464964) (lf 16174817457) (lf 15772442819) (lf 125359359688800)) (node (lf 7822230220957885309060) (lf 106115691405471) (lf 202317723467824) (lf 738667310608580620)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 3473755) (lf 936836689329520672))) (node (node (lf 1597603) (lf 129205167022243) (lf 117112082825364) (lf 1117012565898772524)) (node (lf 7600842271574581133446) (lf 101167217918100) (lf 1071983720075411622) (lf 10738139168)) (node (lf 18143619751945) (lf 106115691323553) (lf 16040845503) (lf 891789697939456012)) (node (lf 123708011454621) (lf 129206509478091) (lf 1035911486239457304) (lf 101166881636400))) (node (node (lf 188423) (lf 130304007577741) (lf 15101321435) (lf 16644866228)) (node (lf 14027071633) (lf 101717107974297) (lf 131407411765419) (lf 6493992579054663139336)) (node (lf 102814874558611) (lf 15235342531) (lf 3318163) (lf 720658409657204758)) (node (lf 11476983971) (lf 114912724082885) (lf 1008916276754251848) (lf 7674737355146901635140))) (node (node (lf 1155211) (lf 12819226791) (lf 1585320401054597152) (lf 136354744238144)) (node (lf 99516339626131) (lf 172627486793770) (lf 8855504637150434525356) (lf 891787498916200456)) (node (lf 86322065875085) (lf 125908377182341) (lf 3178801) (lf 7674593216869081333786)) (node (lf 125906229502117) (lf 14966972619) (lf 1116992773347000344) (lf 125906229502117)))) (node (node (node (lf 1106053) (lf 1515657) (lf 1745107) (lf 1026943870812553244)) (node (lf 1187975) (lf 12550840499) (lf 125909316706469) (lf 136355147055210)) (node (lf 10671562903) (lf 12953575583) (lf 141303419117745) (lf 7453250294686092181516)) (node (lf 53328528777241) (lf 48933703852103) (lf 3457387) (lf 7010555471708161441828))) (node (node (lf 2483134469) (lf 8633913990596238000266) (lf 14094483606) (lf 136351925567546)) (node (lf 2214731785) (lf 34638307581975) (lf 1892553) (lf 6051162634893771505672)) (node (lf 84122774184073) (lf 1153027620231119024) (lf 15973728446) (lf 675621313871790100)) (node (lf 123708011454609) (lf 129206509461699) (lf 864776899690758172) (lf 1071953475720118320))) (node (node (lf 1237127) (lf 1062944631225090188) (lf 15101321375) (lf 136353670414390)) (node (lf 10134659219) (lf 16711622839) (lf 1062978719843958954) (lf 7674638242969750470664)) (node (lf 6862900449933387776138) (lf 112713432342723) (lf 3178761) (lf 6494019608349008805910)) (node (lf 15235113123) (lf 114912724033677) (lf 16644735115) (lf 936859779073704010))) (node (node (lf 1155085) (lf 11215908654132681342992) (lf 140752589668560) (lf 136353670561864)) (node (lf 117108525703317) (lf 105015911276699) (lf 132507192090831) (lf 6051207673089068548108)) (node (lf 86321998758028) (lf 8412670170696942895236) (lf 3440955) (lf 7674755346455666966554)) (node (lf 10846928735012479320070) (lf 16040845519) (lf 1117004867975086104) (lf 10846928735012479320070)))) (node (node (node (lf 1597573) (lf 96218878664867) (lf 1794259) (lf 1117024659453116444)) (node (lf 1302667) (lf 12282388643) (lf 61029808136231) (lf 1117024663613866074)) (node (lf 6715326495144419672198) (lf 12819292335) (lf 1728691) (lf 792710506137124876)) (node (lf 106113677910173) (lf 44535120437257) (lf 3252619) (lf 1071946878650351652))) (node (node (lf 11074084997) (lf 26941055131661) (lf 190221619118106) (lf 136352865091656)) (node (lf 9731940489) (lf 105015642841239) (lf 2040049) (lf 828743704423596040)) (node (lf 720660063086346376) (lf 1597507) (lf 2105537) (lf 828750302298767380)) (node (lf 8265006124671624773776) (lf 8634058124478226456714) (lf 981884783653765174) (lf 936857586492899398))) (node (node (lf 9740205138888510980100) (lf 4228243495) (lf 1827035) (lf 136353670447162)) (node (lf 10403111059) (lf 12416622745) (lf 15906726093) (lf 936849886690279432)) (node (lf 8043618172539877081226) (lf 125908377182403) (lf 3227927) (lf 101165136805910)) (node (lf 12148056227) (lf 1062963875027648652) (lf 16644866187) (lf 12148056227))) (node (node (lf 112710479126669) (lf 12953460911) (lf 140752589553824) (lf 1117021363870974024)) (node (lf 99516339626117) (lf 104466155454618) (lf 16040943847) (lf 6272586616372495335436)) (node (lf 4228112411) (lf 98531217785703672605851654) (lf 3408193) (lf 792721501253402656)) (node (lf 15503646887) (lf 62128917192777) (lf 1117015863091527704) (lf 15503646887)))) (node (node (node (lf 1335435) (lf 129204227498147) (lf 14698569875) (lf 1116994973712465964)) (node (lf 1695879) (lf 6863008549520194945170) (lf 16040911015) (lf 87970325725196)) (node (lf 48929945346069) (lf 175926223028272) (lf 2097388) (lf 936849886958714892)) (node (lf 106113677893785) (lf 13490512069) (lf 83571943604235) (lf 7010555475006696325162))) (node (node (lf 11074183301) (lf 97318390292645) (lf 122060489244826) (lf 136354073051226)) (node (lf 10805715081) (lf 855785096552431766) (lf 61030076604459) (lf 675614716802023432)) (node (lf 50031738724379) (lf 14161584323) (lf 17248952513) (lf 101165002588180)) (node (lf 2617548835) (lf 44535388921925) (lf 900825487650652224) (lf 130854232637528))) (node (node (lf 7379382255801213173892) (lf 16040468655) (lf 53332690018385) (lf 136353670496320)) (node (lf 1220629) (lf 136902151184537) (lf 16175177901) (lf 7305793433487435923464)) (node (lf 18143888187405) (lf 117111478853765) (lf 3227941) (lf 6272613645666841002010)) (node (lf 11611185285) (lf 14027448519) (lf 1116978479695626264) (lf 11611185285))) (node (node (lf 112711552835717) (lf 16174686381) (lf 15369789603) (lf 1117015866581188684)) (node (lf 6641530511650192507012) (lf 1564735) (lf 16040911023) (lf 693631314334793740)) (node (lf 14966595743) (lf 15503794375) (lf 3547567) (lf 7674701306558673305632)) (node (lf 1450151) (lf 123709085556881) (lf 1116987276057215004) (lf 1450151))))) (node (node (node (node (lf 548869) (lf 1351817) (lf 8855446076609906966672) (lf 1117004868243521564)) (node (lf 7527046286980775231620) (lf 132504104607889) (lf 15772442787) (lf 136354475966560)) (node (lf 1237015) (lf 12953575611) (lf 16175194349) (lf 828753600296828940)) (node (lf 14966579351) (lf 44535120453701) (lf 3318163) (lf 747687704002871332))) (node (node (lf 7158066364012550996100) (lf 6862972516324592599178) (lf 14295793812) (lf 1117015864433705004)) (node (lf 1187857) (lf 828761849185206420) (lf 1892581) (lf 13960151120)) (node (lf 48929945329673) (lf 141300197695649) (lf 17181819102) (lf 936825694213242892)) (node (lf 106113677861009) (lf 120410282221763) (lf 1080947482513244184) (lf 891809489148756016))) (node (node (lf 319495) (lf 792728653582860428) (lf 15101321435) (lf 136354878357606)) (node (lf 14027202705) (lf 12953526455) (lf 1071986469458690250) (lf 738665111585325064)) (node (lf 120407060603027) (lf 14161633475) (lf 3449251) (lf 6272631657866327261206)) (node (lf 12013854883) (lf 114912724082829) (lf 136353133191244) (lf 891820484265033796))) (node (node (lf 1269899) (lf 16040452263) (lf 123710025113761) (lf 1117021363334103104)) (node (lf 117108525670547) (lf 172627486793754) (lf 1957999) (lf 936823495189987336)) (node (lf 88521223348365) (lf 8412670172896167502018) (lf 3244337) (lf 855785094605422618)) (node (lf 125905692565637) (lf 16040714443) (lf 1116994972370288664) (lf 125905692565637)))) (node (node (node (lf 1138821) (lf 828759099600830600) (lf 14698586323) (lf 1117015863359963164)) (node (lf 1302673) (lf 12148170915) (lf 15906676933) (lf 136355549708400)) (node (lf 12282175639) (lf 12819325111) (lf 9445818464107209818288) (lf 765688908372852748)) (node (lf 53330676293661) (lf 44535120453641) (lf 3457393) (lf 792723700276658212))) (node (node (lf 2483200005) (lf 8633913991695749628042) (lf 14899789974) (lf 125357211942976)) (node (lf 3288473609) (lf 170428463505430) (lf 1974501) (lf 6272523563778688778248)) (node (lf 101715094462613) (lf 1153027620231119008) (lf 2105593) (lf 7010456383720266088468)) (node (lf 7084274890716363292816) (lf 129207314800843) (lf 136349911965724) (lf 891820490707484740))) (node (node (lf 1368199) (lf 1062946280693858444) (lf 15101321423) (lf 136354744156214)) (node (lf 10403094675) (lf 12953526453) (lf 1071985919098699946) (lf 792708307113869320)) (node (lf 8043492070650799079562) (lf 117111478853827) (lf 3227913) (lf 7674638250666331865110)) (node (lf 8338730055520019054755) (lf 936861435992506508) (lf 136354072715354) (lf 1071971067906162768))) (node (node (lf 42334217805837) (lf 11216124835161333678096) (lf 123709957996704) (lf 1117015866312753224)) (node (lf 99516071190661) (lf 105015911211163) (lf 16175194343) (lf 6272568601973985820684)) (node (lf 87971467526284) (lf 8412670172896167501956) (lf 3473723) (lf 738678305724858400)) (node (lf 10847144907794593103878) (lf 53331750395977) (lf 136353670168600) (lf 10847144907794593103878)))) (node (node (node (lf 1204359) (lf 102816082665643) (lf 1728707) (lf 125356406571052)) (node (lf 1433739) (lf 12282388627) (lf 16040911075) (lf 1117021365481586784)) (node (lf 1253401) (lf 12819292319) (lf 15168323762) (lf 882806691430170636)) (node (lf 123705863954589) (lf 48933166948361) (lf 3187075) (lf 792724799788285990))) (node (node (lf 10000375941) (lf 24741897609229) (lf 122610245066955) (lf 15302557876)) (node (lf 10805715085) (lf 855785096552530086) (lf 1974473) (lf 666607517547266056)) (node (lf 828750302635278472) (lf 5033746499) (lf 17249018081) (lf 7010483405318030360596)) (node (lf 8265006124671624741008) (lf 8634058123378647646346) (lf 136351656796214) (lf 108863999901766))) (node (node (lf 13490004101) (lf 7449468967) (lf 14967070879) (lf 136354744188986)) (node (lf 12013723795) (lf 16711622837) (lf 15906726061) (lf 101164197281800)) (node (lf 18143888236565) (lf 117111747322053) (lf 3244315) (lf 7674701301061115166742)) (node (lf 125905692565667) (lf 5302214727) (lf 136355146457194) (lf 125905692565667))) (node (node (lf 112711552868493) (lf 132504104607919) (lf 15504023779) (lf 1117024662405906504)) (node (lf 117108525670533) (lf 104466155389082) (lf 16040943823) (lf 828747003226963980)) (node (lf 10805829787) (lf 113812943986883) (lf 3473729) (lf 8781442900588476366880)) (node (lf 8486322024707295297670) (lf 123709085573325) (lf 136354743910424) (lf 8486322024707295297670)))) (node (node (node (lf 1597579) (lf 129205167038635) (lf 117112149942421) (lf 1116998272247398444)) (node (lf 1433759) (lf 101716973740181) (lf 15503777959) (lf 96766418878476)) (node (lf 18143619768329) (lf 175926223028256) (lf 17248936159) (lf 101164465717260)) (node (lf 123705863938201) (lf 58829979623499) (lf 900803497418096664) (lf 792726998811541546))) (node (node (lf 13221666949) (lf 97318390292621) (lf 122060489179290) (lf 125359359426656)) (node (lf 11879456905) (lf 855784546461073558) (lf 199018987479082) (lf 828750301493461000)) (node (lf 85231410240267290920763402) (lf 15235326147) (lf 17248821441) (lf 7674701299961603538964)) (node (lf 11476967587) (lf 44535388921869) (lf 981890281211904064) (lf 936853182003937342))) (node (node (lf 106507) (lf 11745452199) (lf 53332690018337) (lf 1117012567240949824)) (node (lf 86321931657363) (lf 16711622809) (lf 15906676941) (lf 7674728314962298044424)) (node (lf 1279039888305635348) (lf 125908377247941) (lf 3162407) (lf 7010483408616565243930)) (node (lf 15369347237) (lf 14966989007) (lf 1116987275788779544) (lf 15369347237))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 15772475619) (lf 136354744336460)) (node (lf 7822122132367603810436) (lf 35738356244535) (lf 8855513644349823500462) (lf 7010483400919983849484)) (node (lf 10671579287) (lf 13893165251) (lf 3162439) (lf 855771896036704288)) (node (lf 1515687) (lf 123709085524113) (lf 136351522717724) (lf 1515687))))) (node (node (node (node (lf 548899) (lf 1515697) (lf 8855446076609906933904) (lf 136353670201372)) (node (lf 81605370723245044590002182) (lf 8855301943827497320592) (lf 8634112179769926238370) (lf 16644866260)) (node (lf 10256524826167014998022) (lf 12953575607) (lf 132507191877809) (lf 747674509863337996)) (node (lf 14966841503) (lf 48933166964805) (lf 3490145) (lf 7010528450110397169700))) (node (node (lf 872488965) (lf 8633859947400709554314) (lf 14899888326) (lf 136354744074284)) (node (lf 1140957193) (lf 99517749035156) (lf 1974503) (lf 1507416)) (node (lf 48930482233353) (lf 141300197630113) (lf 17181819070) (lf 1071933684510818316)) (node (lf 123705863905425) (lf 129206375243971) (lf 136349643530264) (lf 909823887658270768))) (node (node (lf 581639) (lf 1062946280693907620) (lf 15101321423) (lf 136355549446256)) (node (lf 7674638256168252833928) (lf 136902151184567) (lf 1071986469458690218) (lf 828753600028393480)) (node (lf 120409073885339) (lf 15235375299) (lf 3482023) (lf 6493992586751244533782)) (node (lf 15235080355) (lf 112713566560397) (lf 123159530496096) (lf 936856480538820676))) (node (node (lf 1400971) (lf 16040583343) (lf 141302345490593) (lf 1117024661869035584)) (node (lf 117110136283283) (lf 172627285327898) (lf 62129856929895) (lf 7010429357724455305228)) (node (lf 87971467575444) (lf 7822338331541218279556) (lf 3424567) (lf 936849887898239002)) (node (lf 125906229436549) (lf 14966972615) (lf 1026926278357811224) (lf 125906229436549)))) (node (node (node (lf 1204357) (lf 1400875) (lf 14295916739) (lf 136354743943196)) (node (lf 1433745) (lf 12148170899) (lf 15369543845) (lf 1117015867520712794)) (node (lf 12282159251) (lf 12819325103) (lf 1859795) (lf 7010555458514021908492)) (node (lf 53330676293657) (lf 48933166964745) (lf 3482023) (lf 891802892078989348))) (node (node (lf 9463472261) (lf 1417261) (lf 122059885166742) (lf 136352328220736)) (node (lf 5435957257) (lf 101717107957911) (lf 2040037) (lf 6493884492663606050824)) (node (lf 101715631349911) (lf 1153027620231053472) (lf 2105585) (lf 7674539170375017906196)) (node (lf 8264866511433774596240) (lf 8043708269824413548682) (lf 136350985707564) (lf 909834889216999492))) (node (node (lf 1630343) (lf 3288719399) (lf 15101321375) (lf 1117024661197946934)) (node (lf 12013707411) (lf 106115288703129) (lf 16175177963) (lf 882806691161735176)) (node (lf 8043618172539944263818) (lf 117111747289283) (lf 3244301) (lf 792716003695263766)) (node (lf 1351717) (lf 1062963875027697804) (lf 136354475368544) (lf 1351717))) (node (node (lf 81000834017446539126980612) (lf 11879702701) (lf 140752589668512) (lf 136354744303688)) (node (lf 117108257235077) (lf 102816351084699) (lf 16175194319) (lf 6493929530858903093260)) (node (lf 2214846487) (lf 56630151028807) (lf 3162431) (lf 6494019613846566944800)) (node (lf 12282290339) (lf 62127843418185) (lf 1117012564556595224) (lf 12282290339)))) (node (node (node (lf 1597575) (lf 129204361732267) (lf 1728659) (lf 136351522848812)) (node (lf 1695883) (lf 12550824099) (lf 15504007367) (lf 1117024664016519264)) (node (lf 18143619768341) (lf 7084410014100092207262) (lf 17181909176) (lf 891813890684928012)) (node (lf 123708011454623) (lf 48933703852041) (lf 3416479) (lf 101166210547750))) (node (node (lf 11074117765) (lf 26941055082509) (lf 122610245066907) (lf 16644735156)) (node (lf 11879456909) (lf 855785096552530070) (lf 2040009) (lf 6493929528659879837704)) (node (lf 828750302635262088) (lf 13356277955) (lf 17249018049) (lf 720657310145576980)) (node (lf 8265006124671490523280) (lf 8634058124478159274122) (lf 1053944576715079738) (lf 936859785516154954))) (node (node (lf 10268844169) (lf 11879702699) (lf 1827023) (lf 1117024661466382394)) (node (lf 12013756563) (lf 12953526425) (lf 16175177957) (lf 1071957875511640072)) (node (lf 18143888236557) (lf 125907840344261) (lf 3375389) (lf 891795195497594902)) (node (lf 125906229436579) (lf 7449731143) (lf 136355549110384) (lf 125906229436579))) (node (node (lf 95118293049477) (lf 12953460909) (lf 15772459235) (lf 136353670594636)) (node (lf 117110136348821) (lf 102816283967642) (lf 16040943791) (lf 7010456379322219577356)) (node (lf 10805829783) (lf 13490512067) (lf 3506497) (lf 936849888300892192)) (node (lf 11879637157) (lf 123709085556937) (lf 1117021360649748504) (lf 11879637157)))) (node (node (node (lf 1335443) (lf 102816082649251) (lf 14295908548) (lf 1117002670293975084)) (node (lf 1695903) (lf 99517816152213) (lf 131407143526599) (lf 93468823470106)) (node (lf 48930482233367) (lf 175926222913568) (lf 17248936127) (lf 1071957875780075532)) (node (lf 106113677893777) (lf 113813212455107) (lf 116558434197528) (lf 909828291207708714))) (node (node (lf 13221798021) (lf 130303739125925) (lf 120410617757850) (lf 136354475704416)) (node (lf 14026940553) (lf 106115288719541) (lf 199018785882154) (lf 720650713075810312)) (node (lf 102815008792731) (lf 13624729795) (lf 3187075) (lf 7674539171474529533974)) (node (lf 12013838499) (lf 42336231399437) (lf 136352327884864) (lf 8191291221909447508030))) (node (node (lf 221195) (lf 12819226795) (lf 53332689952801) (lf 1026943873228472384)) (node (lf 99516071190675) (lf 9150449853405433594008) (lf 15906676909) (lf 882780299661443080)) (node (lf 88521223397525) (lf 117111747289221) (lf 3309863) (lf 720660608680460314)) (node (lf 12148056197) (lf 16040730831) (lf 125356406407192) (lf 12148056197))) (node (node (lf 6346382602072256233604) (lf 132504104607917) (lf 15504007363) (lf 1117024662674341964)) (node (lf 7822230220957885309074) (lf 11732417495893935505438) (lf 1974385) (lf 720652912099065868)) (node (lf 12819095707) (lf 15503777987) (lf 3293511) (lf 8191210140623480274976)) (node (lf 12416589989) (lf 8855446076609906966728) (lf 1026926278626246684) (lf 12416589989))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1450121) (lf 8855446076609772716176) (lf 1117012564825030684)) (node (lf 1187979) (lf 12282405043) (lf 15369789637) (lf 136354878619750)) (node (lf 10268893331) (lf 12953575599) (lf 132507057660081) (lf 7010528436916257636364)) (node (lf 35736342732825) (lf 40136939708425) (lf 3514795) (lf 765702102512386084))) (node (node (lf 2483101701) (lf 8633913991695816810634) (lf 14899888278) (lf 136351657132086)) (node (lf 3288473613) (lf 101167217803412) (lf 2040039) (lf 13959364688)) (node (lf 88520954929301) (lf 869299194036617376) (lf 17181687998) (lf 828744804740546580)) (node (lf 123708011454617) (lf 129207314784459) (lf 819740903416971292) (lf 936845485422542896))) (node (node (lf 1122439) (lf 1062946280693907596) (lf 1843423) (lf 1117004869988352054)) (node (lf 1543675923) (lf 12416639129) (lf 1071986469458493610) (lf 6494019600652427411464)) (node (lf 120409073868947) (lf 8338874188302428700867) (lf 3383707) (lf 738672808166719510)) (node (lf 12013887651) (lf 130306155323589) (lf 16644735111) (lf 936857580050448454))) (node (node (lf 1663115) (lf 62126769446957) (lf 141302345375905) (lf 1117004871196311624)) (node (lf 99516339658901) (lf 105015911276715) (lf 16175194347) (lf 666609716570521612)) (node (lf 87971467575436) (lf 8412634141899923931268) (lf 3359035) (lf 7674701303260138422298)) (node (lf 8412526040113556504708) (lf 16040714439) (lf 1116998270905221144) (lf 8412526040113556504708)))) (node (node (node (lf 1335429) (lf 58827831877675) (lf 14295916691) (lf 1117021360918183964)) (node (lf 1695889) (lf 12550856883) (lf 1062975421309026468) (lf 136354744451162)) (node (lf 12282224791) (lf 12819325087) (lf 1859763) (lf 7674638245168773726220)) (node (lf 88521357631641) (lf 48933703852101) (lf 3539313) (lf 936838888352776228))) (node (node (lf 10000343173) (lf 26941055131685) (lf 53332287234073) (lf 125357748813896)) (node (lf 5436219409) (lf 105015777091735) (lf 1876169) (lf 630578720528236552)) (node (lf 88520954912905) (lf 1153027619828400288) (lf 2105569) (lf 693635712381304852)) (node (lf 8265006124671624773784) (lf 8634004080183119200394) (lf 16644472971) (lf 936856486981271620))) (node (node (lf 9739988966106397196292) (lf 4228259887) (lf 14967070927) (lf 1117004870256787514)) (node (lf 14161191059) (lf 136902151184565) (lf 15906726117) (lf 891813890416492552)) (node (lf 8043618171440365453450) (lf 125907840311491) (lf 3162383) (lf 936849887629803542)) (node (lf 1315075282931302404) (lf 1062962225558880396) (lf 16644866183) (lf 1315075282931302404))) (node (node (lf 95118293082253) (lf 106114751783085) (lf 1153045214564843680) (lf 1117019164847685704)) (node (lf 117110136316053) (lf 104466155454634) (lf 16175194287) (lf 675616915825278988)) (node (lf 2080595991) (lf 12027628456416746422278) (lf 3375425) (lf 7453277327278972731424)) (node (lf 15503515811) (lf 62128917192781) (lf 1026943870544117784) (lf 15503515811)))) (node (node (node (lf 1204363) (lf 102815948431523) (lf 14698569923) (lf 1116992774689177644)) (node (lf 1302663) (lf 12550824083) (lf 16040911047) (lf 136355147186282)) (node (lf 13745439023113) (lf 1581121) (lf 2105581) (lf 909828289194442764)) (node (lf 88521223381137) (lf 114912455614661) (lf 3383707) (lf 936839987864404006))) (node (node (lf 13221601413) (lf 1351106279510458404) (lf 122060489244874) (lf 125358956773466)) (node (lf 14026940557) (lf 828762948696850582) (lf 1117024664420122824) (lf 828744803935240200)) (node (lf 1269787) (lf 13624713411) (lf 17248952545) (lf 7674638249566820237332)) (node (lf 1335331) (lf 1679437) (lf 136351925231674) (lf 114361558040656))) (node (node (lf 13490135177) (lf 12819243183) (lf 1826975) (lf 1117004870659440704)) (node (lf 14161240211) (lf 16711688377) (lf 16175177933) (lf 7674701293364533772296)) (node (lf 15944730714125) (lf 125908377215173) (lf 3490077) (lf 936831191771381782)) (node (lf 12148121765) (lf 14027448523) (lf 1026906487148216344) (lf 12148121765))) (node (node (lf 112710479093893) (lf 11879686289) (lf 15369789635) (lf 1117012568046256204)) (node (lf 117110136283269) (lf 855786745484361882) (lf 16040911055) (lf 7453178237092054122508)) (node (lf 12819112095) (lf 13893181639) (lf 3522881) (lf 101165807894560)) (node (lf 1368229) (lf 132506252353741) (lf 1117024659184680984) (lf 1368229)))) (node (node (node (lf 1597587) (lf 129204361715875) (lf 14295908500) (lf 136353670332460)) (node (lf 1695919) (lf 101167217918116) (lf 127008828350631) (lf 12349341728)) (node (lf 48929945346057) (lf 106115691389089) (lf 17248805055) (lf 7674701295563557027852)) (node (lf 123705863938193) (lf 120410416455883) (lf 1008889888475185176) (lf 936842186887659562))) (node (node (lf 73735) (lf 97318390243469) (lf 999919527894007962) (lf 131956697628784)) (node (lf 11879587985) (lf 12416639157) (lf 130307900334251) (lf 6272631650169745866760)) (node (lf 120407194837147) (lf 14161600707) (lf 3293443) (lf 828750302432985110)) (node (lf 15235063971) (lf 44535388872717) (lf 116561655423048) (lf 999903577189843006))) (node (node (lf 614411) (lf 16040452267) (lf 53332287299617) (lf 1117015865775882304)) (node (lf 117108257235091) (lf 1531963) (lf 15906480301) (lf 7674737322161552801800)) (node (lf 88521223397517) (lf 125907840311429) (lf 3391789) (lf 7674584209669826576410)) (node (lf 15369412773) (lf 13893198023) (lf 136351522684952) (lf 15369412773))) (node (node (lf 7526974222789667537028) (lf 12953460881) (lf 15504007331) (lf 136354073313370)) (node (lf 7822230218758660702340) (lf 106115691405487) (lf 202317723713584) (lf 7010501415318493364236)) (node (lf 14966579355) (lf 15503843527) (lf 3391835) (lf 891800693055733792)) (node (lf 1450149) (lf 8265082710607389065360) (lf 1116998271173656604) (lf 1450149))))))
set_option maxRecDepth 524288 in
private def p15178 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21c22a9c5530142018c17a42af855e0b7440d8177035606cc2b18201054a1ff40ae82f500ca14bc426481b8512231a157c177036614cc46385151036233c28882e9055e2312467c81b118e05dc0d985330356145417a80630282205c42648cb899613441d6484d861a111c291846908560f74426481b82ee06cc2998065088e148c234881b11962336026842a919714ac0bb81b30aa6111c21588c987ce148a020c1170081231e0bb83150ac602340d948c5888e109a461c3350851154e032825d014105be3f887e109a2131209dc0d5100d0106063815702de01042a9813a918300f401148bf8a5e148a45ec47d0a2522b61ef88ac917701ec0b548b985a60a8245bc0e7054122d60eb829e916703bc16682a08203032c0a440fd8202003407e480588162012458c4cd0a3122be16c8514915b0cf41c0436b89ba14621b1c36300220daa455c0b7010122a6287848e914f0b6c28a48a58816107a451c28905e922862058420913f0784152489d85120a9244dc1df054d04d602b81349133102420f4897850e0a8a44ac35b091d224e10d82f4912311d4261488f874e10da446c10b084d222e29c8281065d222629c8518910f03cc210488588f211dc0114883881610da440c14510ff104421c487d89de028243dc19f0326028243cc0f5054921de13284fa8aab077c14f45418a82155243ac21b098921ce13a832890e303d420f486f80c202cc0504549806e01fa056c0ad014a02ac387436f86de00fe2a4803e8af305e4060857890db11ec261486b805a01fa434c44f10cf104421b486582f603440a4486389be0f3a430c12b0221217e2088441086d20be267882e90bb01ec0b3455d8906157224ec49d0a252166297885890b712142894859888e11a242bc341067e144a42ac58f06c9214e1ec838090a3102420e450982c61422427c4ed0a45213602680a090970a1c14f484987320e02423c04903020282422c52f088e149a421c1830221210626884c8907f13cc2914813899a139c2634509824e06aa283c0491025013e28485070a3100960528025009d20f62988524830b061418a483b89ae20e62968518906f0c04050457b84ae06142bd483581f60404066829e90671024402481b8302012440d48318562144a417c475099120b61ec83fe905700841b34829837a079a413c3e7104b0cd41c04587862a099429142af855e161a411c4d3048920860c0881f819204422cac4d10a31164619a83668a9f0cd41b440418a9e01022c7c33b0672144a2c6c52b0a29161e2ad80d305ea158e18a826502db14bc2238522808b03041ff4003808a000a042c16d01090dc6026858e80a3016c2b1403f807e0142027c03f009d04ee02e813a83d3010c0f4406d80b601b21b7c04506e10416022836e80830104082455f8b2a157a2acc5910ab116162c385848aaf161c2ab45898b1a1622203c065080d1fe603287f8875b019c1d6408380c2020a040c06101010ebe03383ae8767019c1d941f3809607ca115c0650455088e0328222844b0194112422780ca089a114c06504510e060268380822301240884059808e016203fc06100fd01f6030807c8297018c0a5414980c605220a7c063029d1ff609587fc8f9b012c3e6481d8a5e146240dc2650af9206626d8518902f01240ba812d0221202e0ba8049024e202a2aec481004514fe2698246800f001c29f855c902b032c011481382ea02823edc37908511f4603287da83d7010c0f5458f81860f64050457b818615e61ed80a08a9315ec2a445778aee15e42c787d09023163c2bc85770639203e032825501410ec603383b0901b02fc0d643b580ce0ed22b1c02500d9152e2a58562837706ec12347fd8192156a29ec54b0a9908fe03080b5047e14f22c1c1a708e114fe2c1853e8aff16542bf45678ffa159a2cbc3e70859151e18c85470acd164e0fa82b28afb0f74050455b8092060415781108a9716442a545418b2e159a097c02f025d14f601a807c8007156c2ae853d0a8215242be800300a115461eb80a08a9f16442a8400380060dc2042c041004e02a408d804f010a153c2a4457b8b2615ea0a6c0630299202e06481108b1701942c547e780ce1f9a2c5c25d044d054603180d102a1153e2c9854e8a8b15142c5480983be1fba403c06302a113ae29684eb0a4920161a9841c838b070c0e285129007042c15b480180e20f420adc13902b51ffe14382a0858b14d416285148adf06f401145478a8e15ba18dc57506351ff62a3856f0635159620480e9083d150e29a82d70a290aae2a1856505550a0e17882f3052a0892139c28304e602823fdc01d003e12123fcc25d0445101e12d822487fb0ff404784068fef003400f83648feb0bc417a80650376097411247f386060bc23f0c33d0fc11fc603383df067a0ed23f7c2cb053d15b609380c901f115862b085930ad91fb629885188fd7023c04e81ac825f011c05c812f00b11fa624a8512837f0a2414f41bd837a06fc28947e787c20ed23f2c50d084d06d606480fa835f06d404581ae8fc7026c0d847e180ce0f7c1d6439787b201341cb833507011f7e20984150a220a7c3eec1e503aa008a3edc25f044d1f6626f85188faf144416381f1056d1f561cd84308fa7103420780228fa3099c28047cf85f60b823e6c1c104b607ca11bc267046d0fb61f683f10cf1) (q (ReplayFast.packedGroup 6 0x235e11580210769232e085842a914b0ad444dc17b01a2052a448c0c10809055e18181568bcb09d42f2486b80460a5c430c4150a251eae20a810d08591e0604d81b28eff0d7c0f1848e8eef05cc050459b84fa166a3b5c35f07a11d760ed848e8bcb076c125425b831217920e0c1c104b608aa37fc27704951a7637f869c8a9b134c2a6406d805201b23abc52f11c5011e29c80468eab0b2c44d4051814a01422dfc5310b7d1d1e14482ee8e63133c448425182fe0942299c5330a291ca625284b30701000624880008df310e428882f485670a3c15945c588a2148a2dfc3050a4916e646584c489830a24178400387c6097c26084fa8003000400145a388221144212443588a221fa0a9c15311ae1d72128c0d7086907a60dc825103d102c6058886a8b4305fc080459f8a26163c2cec47f0045166e29c850a8b33125c45744078382101a284c175016614222c2c0d10ab515d62688481074a130a04cc5370131156606482ad10c1153610d8244839f15342ac81ce82b3057c03f415382b2054c37c4461863a11842c2857486df22941b2436d84ce0c7218fc50d084101b611a806c855f0c7c15742db87161eda126c3950f61002600484471035026626c8518812f14342144009801217142e34089870e1eba042c11b0e51012e26f807b07a10126288842c800b00543674001800a00041b7404784fa0cba00ac38b07221eaa009c4dd0fd900262b480850096004c2c682d7012e02240d984b5009a011c00a8009096212b404c80490dc20e0c36e85c506d10126026804907161d5408d877e8133167c1f885a2802712d42b48085012e02240248047002600242cd873105ae0b4c0d985b90e821af408b87350b8a03fa042c569096a1672025c58d05b6150c2c68099012e0224026804b0092011c0d984b5040a080425384b1080a167437187570f2e1f1c3c787810f4e046c2dc824d0b3216841b680848b3b16742e285be8b3b17142ce473f8e8e1b0c08d876a8b8b01340248409085116fe2e2842f0b7d1cc604b80890092044c3988777023e0494475873e8eef1cc40898097011201243a8811b11d61dda398c113012e022439888eb91aa06ca398c7310092011c369811d0d6d23a608a86b68e63011c35d45c18b82046c09087268b831cc408b873e8b7317042cd818d0b71239e181832c915313740f081eb91520a7a001c00303d5239628685110395237e20e80fe805b00b4058805891bb004400a801b0042236e3e98420915f0f9c1c048a788f6132a427c52d109d21ee1e28337075910d621a88068f3b104c1a285128ec701ec26f83cc893b0304236439782ce05ac06588068563111c0b688450a5e2264471876308d2202c1588409084a107424e83968b1321ec23745818b1216023c4c06f02cd1da620485128eb30c140ab472b882210dc456842c8de7059c0b280330101173614680e5054916ee01b808287ef0fdc0d045a780c2019426e81e104910fde030806504ea075c12143f583ae0a9a0d0c1a10ed216da0d0c12d0b7614ec28a85bb034204b42d685ab0b9a0fd424985ca87eb16b40d085ab02720fd42d385d287eb0fdc033806100ca20bc26883cd09920fd423d84b68b9b018403185c300d6124c37985ca8b7704b403380650ed216b43c482d90b9616ec2e185cd0eb2174a2e6c76900ce01942e646f382721bca2ddc095010e019c03085bb0ba613441e7872b079916ee16c85cb0b5a0184031820f0b7604e42d585af01ea05a23c4c5c90ed314d409685148ec71024462475b834e0cba3acc20f07361e72399c4d50a3104b616b812c87ef135c1fb472b86a6146429c84048e1b0184032827d0b510686030806303411bfe119822f0e191a7637f82310f11169e10785ba87ef019c03083f70799124e0338063088610ea0d0c1a102cd0b660338063081610f2096c2cb0b5d040e0488017022204b416a872b05b2236c09688d50b5616cc21f81030b95055e2988526825b0b6446d872b002e02440888093062a055c09682db0b550b96249851282af16342d58063087e172c09c8762825b04b4095815685b31cac00b809102220b6417285698a56229a172c5b305f616f216cc5310e56024400b8111087e0b6446d85a702720be40338065115e211429282e50ad216b42dd820f0ba6173641785d08b770194031869c8ad317542e68095010e019c03185b10ba615a426f85c308060e6c1f787688b63134c3f642e589c6018403284e70ba60a0417285ad0b53136412342e5841e0b9425d856b8b1215aa2d3c5a70b560bec2d488df115d0b662e585b111ba0bec28a82d90b751bee10787588deb09240ff82468dcb11cc289456980ca018413a82468557075c124415780c2018c0ab85688207040c15541578dca1ccc0ab86fa8ad31bd43ad42ab82720b8c155856891c7111c23648e1880a0f3246ec2fb11b910fe0338063087d237e29885a891bb14c42dd48db80c2018c46c880b02d12366030806302cd234e030806302d11cae39588d291ab14d428a472b91aa16da37ac72b02b21bd2372c15302aa1b9246bc1570df9235600b809105b60442469c58d0b6d10fe2088451087d071e0e381c90a25212619a884891a321fc1da48cf859a233607582a6918f05dc0504871817e21360bc80a084af05dc12b8321062900c601880589037012446645638812) (ReplayFast.packedGroup 6 0xeba4b2c00d003e0d9a22ec021003e0a642c7445988b211720bac91702ea05924b1c0b903652546267895092c3145c122495f805a082a4aec10b0265256e07782a692b324e401180dd0541255e1f083ac92ab144421348fd8fa61072274c8fd09d2130a4a9c1df10cd243e20a842890cf0af442547e78fce243a2bcc45110cd15462bc83d908490f4e0b9806301821542199c49b109104161e983330209089e11382230392130a1e1c0b707ae0f0c03f80110759254623a84c4929f139c262489589b21fb243ac47b03711b1636284910d9d218e296852483d3137418f848e8373134c43a40078372001c0f4477f80f6218a13dc4df0efd029e26d889480db029c036426f84f609bc05047398a5e1ce24a6c03b0fee03ea43ec4f90a490d9601d836490e30a34150457d818215f21fcc52504be0fe417980d5029513b6276887c84b30964438475186120c1c0504739888611ba08bc7390da6045c3a8494b80c2019c1e74949821a251e2148943084d24fe08682b690d3144415a4437886e10f4434817f014124b61b0892c91d305f40b348dd91a603a43bc4781811a1e023cdc173100d03fe01d80fe8f33050c06d81688f0f079449f46bb888221fa2e0c5c10d7623a4358478586a22372383c06300ca0bd234ec69d0f321c1c11a87848e17201c0b3411580ce0452380c7010f361c44119878a8e031c0411782350e151c0638082310f0d20060a188008e83095411146bd85120a8235cc17b01a20442359c32b024305f44034115866e008a042c1150e6a02143594115822a1ae40908740822b045408b86bc928b0d0c1d6494387ca0e0221cc2870a2504c60838130827f04fc21c493f8fba24e449f49419266144a49fc0e1054124f619a893892770384011493985160a34011492d86a224b2499c291126524d604e838092670a4c01143ff87b60ffa496c0f5123d206640c8916863b17ac18e8682923f1734152828b004523ce07a82a691db1f4c01180e3083d22e60b58169031e201a445c0e7054d20e606680cf0a2520de047809d036520660bc81649023034c2144801883210e23eac10f08591be623a84d3043613143ea81450df2148417947d58faa134c10d807b03b609223eac21b08ea134c26484c507c623cc1d642ff85fe20da3ddc1ff053d0b5e16b85328ed70cd43a3c42910861092340c80b085118ae165888a8b9f184c14f42af83360aba26bc1f7056d1186167832a88b70c3c09e82f087f30c3441c82ee87e70fe41f980a0826f04dc230864108c204dc14484d701ea0a9422d85cf0ba218aa33fc3b111d909ce29c8273065d19d6289859d88fa1672334c34d084118fe18584068c5707740e886130fa6163c210461383a207740114543882622f226bc461026e1a1226ac4550a45118623081370d0219d431d4407851e101c159445b803a116a230c5430ad212d426a852b0a32135c09b86690c7e18ac31786130bba0fc4133842f031a1182280c8110a0119a63348675851203d445c4669826e18cc2e3c52b05a614522bfc3e90a4d15de22a83770855135609b845f8a5612c418cc4e10a3104de4408319026e206429587bb0d050c6609b88190a561dac3dd8318863b10bc33443198512200440c85310a56135426d891b0d16187c2e3865904ce247c18c82a5091e039c1aa85eb0cd206341f88577063910c62a2857286330a24400891b103214ac2e3891f0a260754209845e826f1354496813705121eec4998682826f04dc3dd89350cfd04de09b87bb126a1a2209bc28910120a243dd81371266187a17cc0c103660274201413792720a243dd893b126a19642f5867504ce039c1cd82a50fea04dc218820d0e8e0be418c85710afe1f5249dc93905121eec499867507de12bc1fe8669085e1a9a49cc2890f7624cc34548b785a222da49bc289101124d6144893287630f841d8493385a61552498c4130a2524be01b8168925b12b43b5492b8822144a494c2c71005249e0c6831c924b05940b480b30101248e007802106c924861cd8430923f11e423b845e91031144440491d869e123a3b5c7bb0c6901de26d80770ed5246e26d801100ee0d7c1e848e180c2019c043809511c1244648c82ee9003018c00c89088f7f030440047bd87c20f8c48847bb90a20d841a8856508122454004845f00c61de4181877d85e20bcc03289188ef7018c03282f28ef3021c04881b311b1117e48c802308b70504484445988b21ef422f877c88b3116c22c877888bb1dec3dd845d0f7d246614a8297004523b63f883b111da10b248bc16502d202cc0d943d187a20f3a41cc25f0a49135626a8838875f0cdc1d74915852a11e42894913851e0c2c17844ff84ce13fa488c52b0a45243e3f88424921b0444216490b806602d403e4407880e0bba484c2f505e20974112490789ae22222abc03b06cd0c6e2ab831a920b136441c4903881600f601e80390841166e26c859a9203026c0d54035806a01fa47fc0b700fd23f61eb83e30a1523ee20c8147087123e6208842491ef0cf41ef83ae91eb076c12248f3866e1d72478c2ef02fa052a2f7c18b030e17ba1e8c3b507ae0f4212dc25b0bf923be0648426902b019c20e841f066e2052443c35d110d23b604e811091af026c04e88d691d7007c00880fe91c70d5402545818826008a25ec5310a4510c625e85810861))) (q (q (ReplayFast.packedGroup 6 0x75c43c46e180f61b823c4c19d0f1124be01d892e927b0c0c3bd893c934f1d44375411d85aa0472459c0ef11662696288841e931f130c264825f12cd257612e86d88eef245443546f792ba10a2276c4ed0ea2218a219c0630eed017e25e831480b7016c02f86f687c310cc1f089448833037c21044178a260f8e20c84170045031e29780c683731dbc1f181b885d3134c2418219098905260be82e902910296052800091cf022c04e840490cb21943f247598302044212cc52504b2149a061c0c308091d0e29888e6857b1d6418282bd0e8525f615f87fe8b431444206840f0c2621e2128c2510b42107a4b5c07b09be0f422b3c1db0ee50b8e09c82fb0ace0b8a4a5c4091295257619a84e90701252e20e873512961cba4a7c05712b9252e19a89429193102444c873501be0c6e19a841c82b70c6c0ad47cf82ee1f3a441c00b12d521fe1f183ac8eaf111c293875702ee04aa224c449129521964a1809690b3111c2c34849892a2122063c52710b2031c3ab42e385f60b8a3e0c41108a21f023e1c4110f8321fc43284268dbf02c410545c5882211442e2843511062194216872b09e223da36dc4e70b891b6628886ec89d31154464414f81aa053a06fc0df01da008a141c77b0505031e06080c6820b032408243fb899a13a21d5c0c3075506961fd81a48adf0b444be4549899a253a225c52f089510de0b1898e87f31024373415182f605421c9c30d07f10abe2088436833f067c157433f866a0cfc2104391816615220acc0b302b10e3e01c856e870f210c2944385871e0e1c1c68389070a1b6a1c7c3910db20e4c1c786de8db31f041ca86d887230e443e14005800a1ec24c0c0f301c6167247ac0ef1131229622885a311ee220a28ac1830a29206e16186eb8a6226022cfc35908411416489828f06162292063c3dd018d0e461c887c688d3137413a88f4839f073c2008468879f136c1d1834f079d0eae1ee8504845f10dc1d580a1027f114c09f406980d208bc37542d988160b6444c84410d76217c37380cb10360ebc213846b10162194212828f0b3e22b24d1c0bf036526864bf8856933f10a40648746933b08840e542c9859216324ccc5351331266e105826184c207ca4ccc2cf0a29150609c818705f6056c2a082e28b270c142c949818e86149a0c1c4091132107401d836706760cd42128429030615643b4413581ce04d249ec3030e86055a08ec1a30239229e2678980911f1144208888e823b09fc197411b8236047435744ed8ea2229c27644618a6a1182225c44b0e9313dc29147438a620cac19482590a490136026893c80d301a41178743046a1d224cbc00f003a03ea480c08d1201265607880e10b3904ae2c38526820b04ac3fe87cf022100fe01f81048b03021c04881b083db07b4401456b819e160225dc44508d60f6421542e1897615ac1704993910a07843b949918196052a47fc03311fd263e059898d806601fa4c5c9390a252626273886290f7132412483e310f5261e01082230452097c2ba498589a6086c124498381e22272434c939054921361ae842085830a1c16088028e4f075c2be46e189be092a2c9c28710ce0af42c98328834b069423546b7803e004407c46b180ce0f8442641238a2e0ca208cc8690859045e08b81190e4e048c35b4119823e04643584391870e0e4437048c788f611d425b484b8812212a44fc28d01c2227a3b9c4dd091d138e27189508edf134c10d84c88edb0e9c42042a9830e099c3b7877309721db2063c265118d001e06382a9000d260623a848e8b33125c424859909f612dc1a084cf091d0f5600483d49183123410547c589a6092a3a2c2f10455127e24f85128a0b141420246ed838e08aa371c58f118102be0578253071600021d7c3c1075d1b76037816a870f0e1c36e838b0f890e1e1c183870dc51ba614f87ff007203ea119c409084d08c626c82790a7908be1188233045e1bb2118c6e904621d124a5c10f084d229e29687ce85df0bd40be82ee829303540a448a381ea234a384c0e711a51bc6107849d84ce12722dac4db1145054e10781528557018403282aa82a7019c030806500c601ac38486f1073604e42da406d82a601b2451c35b1295179626e85e483cf002c00c81e68a7f0184032853e83cf09e40f346c186ae21421fbc6bf07ed1ab60338065114d16a603080650b511aae26d88e106aa252a354c6ab0d821aa411786ac8d8308c411986c08d3b0184032869c8d8f024c04881a106291afe032806311451aae35586bf046a1b1a4bfc021003e0a624bec1d711150c7e1ad831f014d051e01181470ef925ee0328067105d25e610d854d12ef092405ac0b500fd25d623c81d3014d14f60eb824480a314f402845978e1a06822a5c5970a4509ae2a5826a92e702fc125484f88aa213a4b8c17902ad25be23d84f1098920ae007882a911b00cc04140b9817206b2425c35b083909661f482588f9f115c293474d8822251239ac409021610a2397c40911191b9e44c86b5807610722bec2bf10950f56032825f0af900061ea80008aff15fc27d454784be08aa24ec7cf05f6151a0e7c49d08d101b6373872f02aa1cd2014c029046a073c03641258d6a049408d874c8d6b1ad408e86ca92db007407c496b80360d9a4b4c83901f1259e0e382228ff3071c3fc43d78116027420043af87ae) (ReplayFast.packedGroup 6 0x24b607980e31109029e18f80a701e6038c2da88849203012c08a87628e8b00dc02645a38b4622b42bc46a993d60dd449c43bd88ae0ef22f7c27909b217ba32ec90110dd0bde3a282f68b43168435441d583be07522f7c24504961f344af45d7814e16d44f1831e84b7175c2f7825b0cb9154604f8550909b1444426485388e6214a43dc6bf1395075649688a303a90c4e298859280bb14bc189405b80ba016a173c2e712b919a62068668808721ec26240078086001a2ccc3e70b311ba614386e88aa302542a8439381360e4a117c411045d051e3bd81469223134c4bc400184a600023c3c5a7132518263bd89108bfb1e1c4f445d78bfa175c0c68608940700ec41a492d914624b237fc4df00e61bfa3d7c41108a21ebc21a41cb83de072a250c50f094224e24ffc4df03ae0fd445a828b13fe20d403c8a01849627f412449ff8a921b844fec26d0455106e289858f08360d924fdc45503c912861be84a093f30a1c15f81f1056e04342a1861293ef013433a49f583ba00ec15347498a621d240f242ff8d7e0bfa4f9c8450d8e031a4f8c4f90c260a9a4f7c01f06fa27b24f3c37d13d5213614584f9109a24e22a9c30f061a154a336c2d1127219b2207c2cb0a22103c206843093bb20f44d9c4550ea121de181857e88d707bc43b415d82ba11aa336c945003a10c20f2c5310cd9075607a89b3084207940ea443382d220dc21948cf83ba233a43bc2170395160e29d858287b70f6c1ee805e908f211443b816c8feb02844238457084d09ce42784ed01160674139473993221fd20a4c3bf0e7104060a4817d02020a821acc359069624e2486c9e903ba07444f3480193ba1044400890c93db104c3a3413585a204d24f5c511051a1d1a4f4c29f054e03c449c49e7927624e415049a78516269a4f2c10710a500d601a82448fa702cc12341d583aa1f4a4e9c351051613e23eec0df11310c0620a87dc85ff0b4414481bf0d7a07440ee80dd0b3a274a166c2cd06020bfc0d1827292a3254441788f989e60eb2431c83901f51cae228872a8af710544a444ef862213bc431447183be15f2236c85f11ee23e2195c32b08da15ec23849b989ba26e24f1c47708f213e201ac035048d214e23b8864889b214c1e541b1811e02740d843138626113429349e1869623b23d5c2870f561ba24efc40908592776208813e93b71b9c01149d98066092a40ac6e7102913e607b84f893af275c20f841d069a037a4ebc40d0fa6037c1ae842293ab0fe41b3885091f3110447c44f981ca008a27bc4f909ee02824e7c88701c6008a203c30b080e14124e5c2cb0d7a0a243f781d103ba272c2b589d30cea262c23d80e501ba273a4e9c56b0a2527462098674939f0a243f782cb03ba1fd435e89cd819603ea4e5c289059622d23f1c47b0ed1168645185a08f5f1ae4213475b8a761d6a34cc2050dc1138e0e38228899b062c0358698844f14b427384cd1312089c271457f8afe1492336c11d132918be336858d05a618ba3d6c4090ce9101e20b84068e2f09b413b80a087af14bc23783d702551c4e04687e2877f023c04e81aa877b115405043bb8402090a12cc531064209621dcc3bd077e0eec1dc8712877f1eb41df8716877b1c643da83bd0f5d1d2622a8748938327040b4412182420cb24e4c45d06cd04960928770917301ec45c4935926a207a294c4fb0a5105d635c817492fb03d44be49a7932e0a92276c84f09d9236e181877b059a1baa004c00911b510ce0048432932b00244d343e380120f8a49ec0091279106600484188eef00243bb48c9801223221c7c009071d168600485a084b3002412c40df8012037a4c0c009130108be004822e8dd700243754869801221a24c9c00913251ac600486b08ad700242b54589801216222cec0090b3919d60048674931700244ca49598012262a276c00909d91b8e00486e2928300244a041478012051a442c009110921ae004886a91fb002447e491180122442137c00904dd1d4600487508aa300242a8494580122562157c009055d045600481148f0f00243c342ff80120bfa476c00911d924e60048938925b002449643f380120fca48fc009123d24ce004893284e7002413946138012184a48cc00912311df6004877c902b002440a480f8012203a2a9c0090aa521be004886e8af700242bd47dd80121f723efc0090fbd028600480a08047002401147d380121f4a063c009088e031a41fc48112610f4e004807b1176012c3bf83d302d10976115854704ba149240dc52b0fb1204e004830510351fe629887d88a93137c03d824887c314bc3ab422784ba089c1f087f889c7204c2718548857b002415e43e1928a0f8441f49c7830204aa265c47b09e2132a063c0c702d9255e2958518917f0b440df46db8a5a1b6a2e7c4930a25157614b828901f1124e004855c888700242218493018e173a43ac4f110e9173e22188be886300242e74417801207443098481082d0db61b6843109fd138e2408956841b083427149c589a614624e1c451084d27063cd816a937f0d3420e493b801203c449d49bd803a085c3cd49bb901212da052c253014926e60f0824a936f06644dac531065d26ae4d582a4936703d44d58878936303d44d28878935f269415246a981ea1082034c6a90e02047c03445378a6e1cca4d6c201113926ae28884209353)) (q (ReplayFast.packedGroup 6 0xc9c1658005053e1e8444589e9054e0384022827f0a2209642308821015726cc21640458a2200e60618746800b00e443382cb050e001402284d70eb6219c1438533021a06d420488510ed206f437184890ba100e61658005008a14ec19781a9007202ac276403981ba075c06e80050a760b2c3d080450eb60cbc0ca803f00720a84288828d08520b2c29981df0c26030e1be84b68073001402287a101ba00e4165875b0a760cbc0ca803f0a66077c0e8856b018612da06ec005059601141fb829f0a220a9c29d832f09fa202c061c0c308510116165800507ee0114190853b06550116422800585962354002890701ba011423884b681bb01144a988670ba227e2022c045120e0012055c6bf0b520682022c04501f6001407580ab05960df406e82a705420a3430940dd8156011416580c3818600e414e81d1092a19aa061c49b041501160558045000a0b2c1ec812301860a9c150823f051a01341e5833d0c25030e002804501560f6409180c301b9048e005806100ce1afc0d083cb0b4e153a06ec8ad04e209d448580dd03be07742a783cb11ce0dc206ec8ad05960a7c0f5804d0899030e055837f018602ac1bf82cb04e209fc13a80a112161eec43d800501560b2c288850f009a259c1e58497057a05ba055c3f701ba048c29c82cb0c560a0427e81d103ba07dc1508511051a1d1c4fd80aa83ef202c2b5842882470fdc06e8005137614441468747119e19b409181eb8596181425b40dd859607ac0e881dd01ba0a84288828d0e921d1a06ec29d0ad619d406e899e83d70b2c14f8511059903ae35f81a109be2382022c00505960fdc20740058626266400281eb008a07dc0ff83f705960a9c14f851105160d8c075894506f607921b1c8350022250c1c08521084d0c9e1bd8994808b07ac00283f7008a0b2c0ff84b7053e1f7c166c28d0e8e27ec21241f783d6011416583f7088212da0f5c005008a0b2c0f583f706fa07dc138827f06fe028443d827507fa07fc251849503f21664153829f0c5e128428880eb12ce0c7416688f70d761f2c3cf87c909721a22166c5b9057b114c3e141f788da1da4146828b13e107ae02281eb07fa0b2c25183630f2907ae1fb82cb08da1da445989ea800b011400280fb81f61d5425b40fb81f6048e0ef84b681f70fdc165829f0416144414584b704c20b34091832701d619b40f583350d0100161fb80fb008a0ff416581f7054e0a843aa81dd06c618bc49c837d000907de1fb81f700720a740e8856b0cea037437741f785960a7c105851109361a044da40fb808a0b2c07d8755096e0a9c0ee83f703ee0a8445986eb12720a343ac84bc81f722cc02282cb01f60a2c14e820b057a0b36130871b03e50af602280fb01ee0fdc49c80e5081222cc4af40fb81ca03dc1fb88090f5a12da022c4b105020112055c097054214442124097901610aa026c9f5009901161658045012e219c143810b09ad025e29c82cb065e01140d180970b2e13b204bc539065e068c19481770d7e0a2416686bd037e03ac40580ab012e0dec33640978a7210ac04b83e9089e0fec2cd8738815720b41ff842a808b14e41658329065e05dc0d68087057a14e41658329065e05dc0d68087007e01144fa80ab12f20a82055c94d081203944cf89f70ded011629c82cb06520cbc0bb867d007e1fac022886f10a20c7439988890c5e0e1428184a50e52008400f801104c203ec055403f901621c408840278f161e943d1838b004e00fa385c3c911ce1c2a37ec0e101e20a6c44285128cff1fc43a3801f0fcd0ece33f801f07651bbe3f4899e8603144c498830087bb05b41ee88468cd721844e880228ccf1434287847710a60a9449a899e8a43027440f4369803e0da225ec4a106fa14844ef438b8d961e9c1c587a282371bbc08d86fc87cf0f9c25e43ef8ce6199c1f7866a85b7144420684f90549093612682da8f431afc0d04795800a18ba3c7c3850c5d1c6e33e832687d724e41f546d38a6a129c00a46cd914e045441746bb87da1a2a16dc7b305b61b4a12fc25f04450b3e1678535065d1a8601d8862822f1b0c3c7838b0f1902ae08b80aa89fb0a7c145801481570a0427e83170155022626e80888d07007c00880fa8cfb023404d81ac8c0b136c1a781ea87b30f640614089854e03ac0df891f1372091403f808d0dd900564cd8328800b001400a80890da1103e207841d083e0d34072884d0861093612686d107121b3a126c38d0499110620787550882107223ec35b07f911b6287847d08fe0fae27c82a0870718142f5868303121a82135c20f0c3d094e1f5867c81571ee436987a10f2a1c6c12980ab04d6009200ac01507061b32201c0c1080506d614f82a1007206d2220c48d13a60a7a1d7c8a903c2280c15342d9910a24cc3b4415d88da201444c885110be1aec22082d9075e05722cec8bd0b3a25021d1c6e10a92095437641438af210d41d181430045098e1318524923f22fc2d381e111520a7c0758992863f10444e14009863e0d6c4ba81e3001124760328061049122fe0f084df054a22fc287891c917f07842d382a510d2143c13d478583be22fa2a3c50f051a0a2c247834f06be008a173c54705ce1492383c78513560d8448f40e981d21c1c06f8295042e0bd617a82ef1321264e1a7893892f301344f5495f86fa1d1a4aec3511271) (ReplayFast.packedGroup 6 0x85429f87c500de134c287807510d2045c050881d05a200c40c2402985a2009c102853f03c20864014817d05a61a141028027005214fc12f40298402009c01482050a9a1f02014c201004e0a9428782050f8a134c1698029027e00fc342413f89ce14b428583c3098500fe01382d30052080415282050a2214fc01cc2a1096d00a61008027054a0a34287851109a60afc16884af005205ba013c2bf027e0b4414d803f00720c7c013417d82de12bc157894c807f04fc14d802705a200c401f80f101c2110c3bc8493125504fe0138201057e0b441528511051a05f409f8111138505f6100889d007f1f04013c1fb0402009c35f8289113a00fc4c180e10926267411f403f8402009c44e828905a20b4c17a822102fa1a0c01f868482fb227414486bf046900fe0b784af06c9009e1698027007e0a6c07a80f102fa1a12063c2bf05a200c436388450ef100fe01382bf0062080416882a50a22143c146803f0016088c0638457100e245a01fc8d3007d09ae0ea826b096d009e15f82d305a200c4013830901b20b6c12f8684859b184432a85f7059a1992111c4270ab60e1c293851704450c2616980270d0a0c0610089ae85430d64210402782de133c257847503ca009c23a8201095e133c0b7897b057e0b44152870705160a3415042db8b5616942db85b30b7a15042e542cf8c3618642ed86170bf2150431042cd8c9a150434842238022003c27a84f304460eb4264417f8ab6149a0bec16f095e21520a6c14d02fa05fc293411d84da086416680f1127615d41d2811d0efd0b36219816a8597008c2b588ee857b1aa425b40ab81ee02ac25b418588ae14440ba8426822f0ea427984c2815f24440198984815b134c09a84c9098a004447c40a98a5e211407387f4814b0614291409783ae1b7c4dc402983ca1d1a013c29b0835000e3b886cb0152009a000c88f03ca0004001851b079a025c3854001876e130c1e080af000200a43c887830d86045c052878c80031ea436587a307161e4c0568000815f1c9438886af0e461c840578704855f0d4427c42a18542131426182230e8e027c3a642a18fee248c27a84f3044620bc3a68746853f06a43b440eb807611d44bd89230fee15ac075429d88ea133c4bd85fd066e0ce44c742818682109213fc833096d09ce41f863e828710fc0a14271837e1afc1438406824700c40ca812284bf102412f426b9146168407a834b06b2184c152425f8dce0a6c07285ce844f14b427386db044e148a12cc4d11039090e29688b0847f20fc49d422586a61682061c0c3044a063430541c985ea07240fbc90903ee264211ac5cd01ee0b6c2e742258bce030c2ff420f883a1b9c2c841f781360894177411b8bce046c30d41ef86ea10aa0f5c47f08d5049635f893b08f604920f2c8ad104e130a0f0c4d30a7904960f7899c8237046c39f8235024901f603e85d883530d844ae40818ca6083c312403f851a270401f89250102022c4034189894a06220ccc68904d619420cac7090ef106260eb856f096617ba0b7c1df114d0476010801f06760d2408e81d712020eac3704123921a12044c380448113048c0eb891f09ba04d445a828b0a2227f4044413592ee0912091c1dd11990476268884104be130a07dc3ed07dd03ae45384cf022a263a06ec0ef00bd030e0c481870cbd01f62f8818b0bcd015e1dc80570c05017e4d282a080af193c32386770a82195a029c51113a61072017c02f005a02ec0468014807f0a2449c8987018500e635c882105e100c62988593000a00c401c8199026900e601888db007e233c1fb866d000a12bc298811d00ae017c165803903ae01f402983490dd62654183830907b60e741e54053800a015c298811d095e233c336803903ae0c6201cc531000a0b2c3f780530a22143c13a899506e600e418c403187ee00c402f81d103ba077c00280dd004624e420a851309521fea06ec005003e0dd44f6405f87ee0b2c02f80dc81cf13cc26a405f8dd60c24183893d13f60794279805e81bb0b2c1fb8005096a00c40e881df03ba02ac34240c38a1e011449c40ab87d61aa441f40538afa001416584a909f901161d28840807f12cc002403986920e741a34031800a0b2c14f886707ee00c402986a880630014165829f10ce0fdc1458031041612a413086ea80630b2c4338005054e0a7c1fb827f0a221bac410899506ee1154216402f8062016401782a6800b0b2c00240158486092c26986ec800b00141018005054e04bc10389b4800b0c4c00282cb002a225401c81e1113e22a42d387df11161dac4f4403987ee0054002856f002a0014165890d03ae09d4010801f0826030a00ac039126e1e8400282cb007217f401087df008a0664055803f03be14c400a403f800a0b2c01c87a10332064401f819d04e22024050895507ca27aa022c2cb136a00e43aa87a1000a0b2c01c85fd00421d0423b8011003e039c022827104fe07fc404860513d6013447b848f055e145c35986f28157007c4af40458d9a0a7418040398596001401c87a104e500e600282cb00720a8407880e10f42235425b89d1121900e60228005059626dc1468511008a1e8400282cb121a00e429a82cf065206440ce803f01ba013405540dd8a6a143c28889950f7a13a41a340c38da6082c3a3849b096d01160ff8281059600143d089e904fe)))) (q (q (ReplayFast.packedGroup 6 0xf840d7831d0705009e01c8027005e1af407081bf03ba074414488b7116a1afc486845b04e604442b5883f10ae04dc223842c805f017401c80270062015c39381d7116a15bc01f85110516013425a852b005e01a41058519048209b42bf831504ae23a2026c039004e015c1fa80f1116a075c479856f0e4e01342e486a8809b00e40138057116a0a34288803f0ade1c9c25b88a90b4e013202bc05d00ae12b422f40578072015c4be808188e21a1202bc08103be015a040c039004e23cc3428031004e00e425588f300ba045a02fc52f00621d5a02ec039004e017401f822680bb00e4013805d0e4e22d41fa856f09a603c41558957004e0af4146851102de0136026874680bb009c2c6805c80af015c342405d80ae009c01c8685053a05ba02bc563007100fe39381888073009c01c81bf03ba1afc0e8803f07c6077c144851308a2015c140848480af11440ee82890d7e23ec20b403f804e00e40df81d10d7e1af40ee856b051222d40fb82f5107e144c33683eb097e273417885190a3e0b2a01cc7c1004e00e445a828b007e015c29682e70461015e013858d007200fc01380530d0a02241d7405387ea036445a81d70e4e00c42c6895b01ee0b6c02982bc807f00e426982ab0e4e009c45a850f03ae02b43e68215006202941fa803f00ae255c342405789a60aac01388b50a1e1444257816f012e079413b83bd084900fe145805d0b1a256c0554039804e00c401c852d109e089c01f84510822149c080843b11ee23441a2842d0872271a01fc039044e12c42558080807300e429584ad00be0c6201cc03f00721a1201fc4710062017c08b803980be1f0401c84af010100e602f87c1018e009c01c82870ed202040ef847708f213e444b4039807e0ff43e0805f004e020406384090062077c05480e501ee221414f80ef111a03641d98057007102a615181a90841017e054847101ba12d434280dd096a02a42388287107e009c3b4805f0906033a06ec027015211c406e40cf8ba213e2054c0270152033c07384b50d09039e0548027019e03762c684b6819f077c257816f01d60a9a054c02701ba102402e858d096e017c07280f7133e1744249837512b1017623a816f12f60a7a01fc027006214bc1588447007e04fc42384e9015100fe15880270a6621140b68265088e14bc073803f050e017408d85c9014206943ff86e9036a033c213411b804e00fc1588287107e14bc0738447070202a646587aa807f21140b68265088e14bc01380310d8e21640458181007e07bc0548955082a10c201fc0310a5e111c01f83d6822f192434486870cb219440cc868b09ca0bec17040a58a5a139c0528988810319ec34b86530c1a1a3c0408139124102060408696820b14342408367084100e60d78038818f174c2d585b70b5a170c0a985ca8123254419b882e810b0ef42a5408391ee2002036c1c90ed201b2035c06b026d01b64cb81f680d307cc13082628073179c2ed85e90bb213342f840298cc2096c041402780720a6c014802705a626a407880e10d0a12bc42a8786804f00e4013802900d20b4c3428027007200a40348201057e0b44257894d0cce1dca034c90501ca03dc14d82bf0812144c03482d105a6021425b85770852212442840698b4e2212014c039053608041698029095601a443c868480d300a415f84ab096600e42968105004e0b4c14d80d90412081410082d10062223403689a70d061214289841103ee04ac16780690bd501b6296810501b210243958513039204ac16780690be500a6169806d057e0b440138039010a045c0144085903e1ff4064884301360274294402985a612dc03682bf00720a6c01381fb040200a407880e110aa01ac09b8853018e144c498848f0046239428b812a80d714bc422844707ba067c237402980da009c169803905360364104820504020afc1688031111a269c01483fd063a06bc18f811b03ee01ac0a7817d059900a62978029108e0f740a481f680db0afc01c829b004e0b44169803101ea039407b84090a2601b425b817f110a024440f406d895e198445281c9010a01b20bfc0d9096e1cac44281c905b505f61f686a680d717dc2ed85e70bd21764133806b0d35053e33986010ce219bc30e818709ca0db201cc039029e0b4c2558684829f0afc16880390a5a0804152828d029e210c0bf414f881212cc21084090a5a1bda095c7d10b161492042c60d030e020e347860d0ca60b8c325403985a600e41808201054a081416882bf022e0a342878511096e1d1c2d389b90e8a1dca01cc201113a009c15f82d105a600c401c82a5051a09ac09f87af02ea01b41048083010a045e2578684810b0c7404240838a22205c3cd8819084d00fe09581770a4d00e6100889d004e081415f82d105a600c41528511051a138c0be80390f8200fa036c5e30bee176c2f085e70de217d201fc1af0a1e14440a78685095e0c743a38117091e145c27483810022020c036803e8073080444e87c100620b440be81af004e0afc10082a50a22227427182d3040a0ecc0c287070071061604980950b5616942de85ad0ba6175427d82a882fb080444e8027057e00c409fc52f0051045e2dd892300da08a401fc7010bf100a64238845088e02742c34027840a009c29f81e1043200a401f829b047d00fe1028201004e0afc152802903c2) (q (ReplayFast.packedGroup 6 0x9603d816902e600244bd847504f61be402889c10276035c289400989ba00240c78197004a01dc06d81db00f605a41e685490dc2203c1cf89bd1402050448040db8012049c0cb807b09ba00941e6804b069e065406d81990a9201dc48082110d62063c370880f07be10aa012c4ad0226046c012411383b61a6207ac1db14010096004819b09561aac0b3818f022601ec1db822d02fa1524370825506e207e425181a907aa03d436a80250e3903d6362802501e905f603d848d03321e644b54167869e11dc2b340f58e2a1244381400989ba2074255817d0d5620dc07a881b000205941da800902ce238c18e804b091a1b8410286a482cf05f4257817e82cb05f441b80f509ba007c008834f06861efc0d9809b11be0f4a07ac763018206e203cc8bb10ba032c03d84dd01ea01e40b2814502cd06e63b1877f06aa10120dbc4dd103906d628b806f12e61b720d5c1db0a9106a60008642834b003c4b6419f8772170a034c4a71285010e26e84750df2086c45380430eda01a20ccc1e303a6008a0cac06100ce0f320c4c40906a20d843bb400980f60f3c205800912ea273a0c3c379133d0616256862e82d70854124414982d605240b44181801a0da20bfc837112105f613a81db0dc105be0fa824682db007c03d83cf1171059e26e88a71401059626e847903a6123a01ac7d30069054e0de8130829f1cd41ba80de829305cc4d1408186b6020208bc1f9022d02a624380a88203144414882930dce107c08080f8828f0a4c49f4119821e05e408c41398272040209fc0f3125e108209cc0f30b3d04d61d2877e81f703ec34a82530ce504c60e3813482570a440f6412580ca0184123412380ea022208ec10b0fae231208dc20704061b8208bc30b056504064f088fc81ff09140e0820a81eb01ec45d80f502cd03de10c8548810b102404240f5819603fa078c53113ba148a03cc8eb01fe0f42039c7fd0b0a0592017c4d10436261403c8073008a018448c860905de154c01783a1098d03ae00f814a81c30a54070405d80ba280205ec0bd0801039e20f86e7083a259407c40e5858e253a070c4831339037600f857a808b120402240d1881a26fa015c0011051001e0158006819f11cc4f240af8436244403480af001a004445080cf0a1e23c444940cf8ede06e41d640c788aa1c5a02ec03300b902ee2048418815b252c04140ab8616051c28240a98a1a24b421040a586c20d4416c409788121cbc39a894306a21072044c00d01e62702043c66b004614441be842c810722641fc84090d6e252407c40818ee624b40f440718176092a036c131004501ae26e824a8087086c0214051874e1db410c802307c610f406a8512804b0144012405f882a017a034c911006e261202fc8110a25017609a898d011a08aa02bc2190085014e2c780308033006400d8484809b17b41cd85e8807f22b445784c68073195c331839b0cb500c60de885a805f13d427980a0805315e42288082804f071c12e40038a620c1c43e40018002000c35f80270002129c00182890d7e00042a18029005e00c40eb81eb12762272018c00100060a242a186bf005200bc486845b006222744c18125131624ec09b81cb043a2114223844b0a5e067c175858902ce0fcc455403180061afc100890c805310d401480030512104428984510d721f92017c00100060a242a186bf006200e40eb81eb09f200ba01cc00305120004014806d09461f8c3424031800626b435e402980020bfc001c001094e000c018843f005100c60008003050e0afc2a184a300621744486403180060afc143800103e20adc0a8810f05821c9c018802900ca019c04385ab0b5a16dc2de85a50b96132c0d5818702721bec2e940298002009e14382bf03e20adc2a1810d0861000e001868511ea009c01487c108a210fc000890d06fa2002014c039006200040138029116a0a34145803f01b203d416d89e713e100a601c803113e600fc07a8003005100fe44c8038804f1ebc0138039800200be2518684804f080402f8031000626c40144003894600062e380010d7e0a240018727057e009c139890c804f0004001857d03ba0afc39382890616244c13880d10569000e013883b00061a1401f800380020a2435f802703be1e1425784db0072015c0df8667040a07ec247851306be1a842b586e1133a01aa000c04d004e00bc000800303ae15bc370820513fd000e02680810062009c41d8001009a0172000c04d0d0a009c017825900a6048c16882bf009a00c40ca859509a220ec0ef84af02de11d402b86fd063a0d7c0f2820503f60824070856b11ca06dc10f800102c601c41e283c9077a1cc4001851d0d16196413386170c32188c17d845880bb194432486590c3e1a2c0cc849c80af077c26d85470549014e018819503ae15bc37f807b0dc204742a4404d804e00bc11281d5107612da01cc1df0bad00be017883b004d00be01c8027009a014c017891f0d09014e3e08052809b00bc47a8081005e009c47a80390d0a23d401881df0aaa18140268651010e024c36385b30b5a16f414282fb0d3900be02b802f0d09015e01f802f88e2015c017868480af00fc017c031004e077c25785d7005d013626d850f12720d7c247403f84fe009a01cc20100721a1401c803105a20afc15887c1005100e601385d7095e0b4415f8031005f) (ReplayFast.packedGroup 6 0x6ec125403b8f360482019c4b510a20d5c018c0010c81006e010801989a6120c10c8074802b006404480150066006c42884090952014a00dc03300620b2400d40318032076400c803103e200ea018c05d0fb2137c00a80310f5a0654092804f11c2226423388d900c500ee100814680630054018894b0e6a102424f892880631cd408580190066005404484090fb60dd401840198066005404484090076042c42880590fb6226400c812b029d016602c803b006620ac44188c880b300ec08584091066137c428841f06ba016201dc033059200ec2b1864080330064289403b9132102420e86e7007501760198409002a22f44ea4059923a00542048429084e0cd44a184090ed216744c080828077000401d402d805a0172019c01509ba1da423b805903b62474033810d05b201bc019820500d501be0ed84dd123a019c08680a50845019e00a81db00b20224204836b03f6081415d896106220c2c3764059895e00543b4847909ba022420481db00b20d8421080331402045c0354059802a1024372876908ee13740ed891d05b2051c04b8071011207e402c404d8af201343da405989ba076c48e847708f203fc05480aa8077020c07c402d801e04c2012c15501b5006e48284b6802b2144482801b07f20a44149801500c2008c1a5834d066a1cd401680a50306030200dc3f905220a4c00a806100460d2c19a8735005a0d340528287081210940738183088a0264037840100cd00561fc801b05260a3c143808908120054224889902ba0e5c07c80e5023a02b200ac40907f20a44149809300460cd421482ad00760224143828f004a0d2c39a8087012a030402c808d04060052060c3fd00cd025620483f905220a4c0498023066a10a408780c70849024e0438089050e0a3c1488293004a0fe400d88830126236407c88988127006c072408785220a3c04484dd01e900ee044828f09b2102413c824709de1bb2012c4091066137c06585b5140223840f3812480370fe41498291050e03043ec801b004600ec44c88511192040409780a5066a1464012818300cf0934317403b85220a4c00d80c10fb2143c01d806709b2137446481af02721e0428a8093055a02540bc8087096d0256148801b007623243c08093051e022436c883710de268c1dd4093818200ec03384d90522006c46488370112102404982930522143c291852709f620c404340938522006c01d8067119206bc09c84d901821f6417c84dd0526008c204817912c618bc18d824c80cf030428c403b9026006e03282b1018611a406087d905620254061870d08060b1400d808900760d9c03380610586067a01dc09501260a1c44c84090b7e0c1427d87db007615b2060c291051e0224204851701822264428853b08ca109421383350a1224cc50081ff0249030628b80c11266049419280c28183145c3f682910036232408c8517051e02240d781150182058c09a809b021e05dc36c816f05710306148801b119206bc08c8517051e02242048669067e06040608159026b06cc4d1808d02f90456148801b119206bc28b828f0112102408a41198a2e0a4c148828f0112102419180c30046232410081af022b28041d18437026a0cfc0c040c391ba1602044c4090002030c148829311320fe40448067022a008c19e873511bd0226061850f05220a4c1fc84d308121324032802310a20cd44e2842509a6143c28d84c280eb131443f84c88017002c269851900ea022448181b5023208ba0c0c8190faa245a038c02d00e20162061c0c3113103f6011877901f1030e00087690906120407e80c309a606040c38023123a20740fe81f511ba200c07c418788121ad20c0c0010ed2120c24080fd04ea030e204853f01be173c07980c281fb102407180830839030e269853f0d6e0e3c4ec80f88107020c086818680fb030c03e4083830210540868293000203f448787e90105061e1cc890e83030b1c0868147003e003400e8017121e0b2c1f2833282fb1b64123417388f627bc20488990fc61b9c0d2883912320a620b6c0d310c105ae00e800d0ff621aa0b4c3c707f905860b0896482cf1f1c3e584910f2d0596204899e82c3007400b89d70301057e03089d7016104d609a815f077d054600082dc826b05cc09a411989a605aa060c177023101e6060807882570b1c095405789a6015a082c4750209051631e84ad0c75050611b820d09fd04e62048138827725fc41f403b8a621494419803b0fda14c427584f10d8221cc270403b807606740c8812d09ed00ee46c8851081222642b287db030e00ec071810f0ab2167209ac15f0cb9044e0008112824f0f941f3411b8a621464204848b0839044e2ee84ad0bbd036e30786070736180a026c04d0be9035e0008630819703444ed404383b6010a040c0330196058407c407988c60ffa03bc33706de1f82031c00101f101460008634804b119c231885108120f1c2a88425039e14dc10740098356002445d885d01960144031807b004a06641a783cf0efe1e7417688d70275009600488bb10ba032c02880630dc2020403b891b110a1dcc1a782070046085c01240778dc20954004885d1176032c028814508221bb2012c1510002081409980788013002423a802510720146028847504f625ec0cc80f7004501461a78134804b06dc00484ab0df222fc012816d02c9))) (q (q (ReplayFast.packedGroup 6 0x5e35f85ae8027022c0c9813d0de5001e028800700021fb440e88dd026e006430a8645028a18b413385650226249c0c685710ae6157c2a28013002e0074280401388ea062400988a6800f0004003401185ae0004008402592b225a2010c35708f900561c48014803f0e3400a401d87e2005200dc3950029001e31a80070086190200cc4b1095600c2006c4510019005e2048139002e07140704017807a00aa007c42f002900360068001001d00560c280d6802707340a04011856218d2007c4ad0c6d0036000863880170cd42ab400980660054158801109a6004c00e80090aca1fb4006800f0d72005c0a4800b00f608ec082896f0e5601d200bc00f00121594158801109a61fb43bc801500260074000840901e6038c04080fd071e0864124400f80121594158801109a61fb43bc8015002600740008409027e10d400780e301fa0e3c07b8018801f15941588016801b00242b282b10022134c3f68779002a004c00e8409001a003c09f84350036008c071801782ea2064119400f8022134c00487ed0aca0054009801d056200042048017001e108200bc0f301c6020402780fc801f003400485650562004426987ed0ef20054009801d000200cc005810513921da406a829903320864411400d80121594158801109a61fb43bc80150026007420486e1110e06f44764009802200243f1800d002a00cc009801d001e14fc23d84f105d2008c00084d310da03340b98023004202ea004c011001e14fc00a8013003a10243e0800910a2226401280de8013004c3e08011001e14fc00680150486007400484d3000200cc463876912d2005c01180d30846079428c804908aa146c26183ad06b612da00bc01108120094211400f802a004c008824300120004019840910a2003c3e08025118e1da414c80170022134c019876903ca034c00f8048804b06f42418056801f21440068025002a0044009801d0012134c158803309e225bc356886d08f60ba411c802302da20e4007802193ae01dc02f400f82a206bc03885c102250036019801500260044121800908120004007800d05320082012c5b100210076000813a8027004410d887509a60ac401980150812004c2ca888f005e011412181bd007a182401f88e113ae23b428f801d13bd004e00880130066241400488750df212da010c8c70a25007610d889b11260bcc14b830f0221004e2048011015e06f40098435102a15e2009c011043600cc204841f083a0bd404885570a1e0cdc3b74011800e002629587d900660dac28a4007802a10240038565001200a44408887074606f40a14009800e24142b282b100660054204801102a2002441b817f002603ec1d9804d083e202c097874f0da2047c3db401389be01ec1e6804b069a0ed2004c007120a0ac4019801307fa00240184013800e159400a801102a2241415880330812004c07d83b300a601343da8039031a1a4c346839b0cf1004e2b280150812137c03d867f079900460088007004209d42988565065a0cbc03987f9002614c40008033002a10243a1832d0246272421080e300761e2400e87508043001c0198905002600440ce819101e213dc25b401d813e0212008c0070aca0ac43bc80130ba1001e00085af000e009400e89d7114a004413b801d0812009c3738020804f1024213801f88ae031a008c007004a00744eb88a508120fe40088021084e115c00f83bc804304240838023003e0ef4050837b0849007e1868213006900460038011004a007400f89d7056200cc0108851004e1464296805507fa0312013c03309b205a444c8129018900860038025003a0fe44eb8033081210a44288335123221ac1b386e510c9007e0038025003e0ac420481b10e26009c05f8020804f0ef428384268043001c0088025003a0fe40198021004e008c0008409113210742b688c28043076c035401f8a62055c181845108ae11543bd839304de0ef40d18742802301840038025003a00440198021005a007c067886a805b1374030801d0022008c44283510eb90086003802500c200740088033004e0082008c061002200dc05d4027803e058405d402180c2001c012801d13ae01fc05b815f004600cc3178409083a060c19a824c803b00cc007801d00420a5444c80e90f5a168a012c007000210240128027001e054c4258640804f0054020802700c2009400080330812057c4eb80470846106447f802d03b626843c7404780c2275c0af800108ba00dc1c880df00d90106000840900ca071c20e845d0fb9009e37a802589be000401980150812137437389c90839001e1fc80590a621f6418b82b100660054204822d004a09d401382df0e86055c181807912e219f40d680b9016604b422883b1107a028c2f28035008e1fcc3be805b052e157419881110fda225411e80fb10ee1264003806300ba1cdc364870f00821d2a02ec24f00ba158413440638e761d4c38f80410dad01760b882fc800f1d8439e872d0ebe001c3b3404782960bb400f82e502d500d630480eb05e5009e01980590a621f640128409004e11a40c1402580b214c43ec82b1000200cc00a8409127a009c2e2814d0766011c012803509ba039a012c0fb07fa0cbc05a87650f6a014c0128718806b1f3c4068034808f136413e8035008d0166158801502a201f40d7869e80a70ff407d8774809f) (ReplayFast.packedGroup 4 0xcc4288351128e04cc0d18009127a000c0d083bc802b00cc00388530ed100460d38583097602f4099400f8022002c019800501f60ff40a2800f0d4d004e053800b0aca00cc255801d0562046c0a883fd0956029c07d86a2800f002c00e80151096005c0048565000e207c0098136802f007400a801b0812245442883510016005c3ee401b81921ae4410881f0982026c0d280f906c2229c17b850f0ee60a0a00cc02101f600642fd876502aa1dd200ac01510a20d8400e8103019222143b4401589561024428835b06c2007408180c906a2008c442801b103e159400f82b10029007e26e8152802b21441ad801d02060d841a880c9110a006c40f81290ab2008c0e18409002a027c047801f062a11540938424803f23043758284802b002c428835b00420074081836106a20324442801b103e00cc07d81290ab2008c0e184090916128c28c81a9104a109428d801502cd006e00e880b0812022c0bd8109004a0024379400b913212b400e84b50ad20594428800b0812107400e856902ca12d400d8427103e027425388248037034400e856902ca12d40344015802a1ec400d86ce802b005400f86d0803b007425683f9003a128c014802701b900a600e800110a20d442d782d8804f12bc00ec2c90061006607d83fd0e31001e01884cf000d)) (q (ReplayFast.packedGroup 2 0x5400580030026001c06c8033003a0ac41fe80fb000a03bc076885112aa0d44005801d028a16bc31385fb0c5a24640c5862905f6056c006400582a206bc03e87748007003c08982d5001e044c42880330026001c008801512aa000c09780b100660014005893d04a20062001c007001e044c00a89550812) (ReplayFast.packedGroup 0 0x1000618cc25680010c6a000e00580311132214424684ab1096)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15178 : (runProg 6 (evenMask 217) (s15178,get4 s15178 0) p15178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h84 h94 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s15178 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u116 (R u84 Z1011 84) 116),Z2079,(R Z5000 u60 60)⟩,⟨Z296,(R u84 Z1226 84),(R u121 Z2550 121),(R (R Z5768 u42 42) u50 50)⟩,⟨Z492,Z1582,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6955 u108 108)⟩,⟨(R u71 Z748 71),Z1814,Z3738,(R Z7479 u108 108)⟩⟩,⟨⟨(R u65 Z33 65),Z1067,(R (R Z2187 u110 110) u122 122),(R Z5290 u60 60)⟩,⟨(R u71 Z333 71),(R (R Z1337 u94 94) u122 122),(R Z2665 u123 123),(R (R u58 Z6333 58) u108 108)⟩,⟨Z557,Z1640,(R u127 Z3257 127),(R Z7018 u108 108)⟩,⟨Z800,Z1900,Z4030,(R (R Z7693 u28 28) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1118,(R u107 Z2428 107),(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨(R u71 Z369 71),Z1423,Z2761,Z6795⟩,⟨Z631,(R u65 Z1701 65),Z3326,(R Z7198 u108 108)⟩,⟨(R u65 Z849 65),Z1951,Z4486,Z7798⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u71 Z1172 71),(R (R Z2480 u46 46) u64 64),(R (R Z5641 u50 50) u60 60)⟩,⟨Z472,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2821,(R Z6865 u108 108)⟩,⟨Z683,Z1758,Z3545,Z7327⟩,⟨Z908,(R u71 Z2018 71),(R Z4811 u60 60),Z908⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u116 (R u84 Z1016 84) 116),(R u121 (R u107 Z2112 107) 121),(R Z5036 u50 50)⟩,⟨(R u71 Z319 71),(R u121 Z1268 121),Z2596,(R (R Z5784 u42 42) u60 60)⟩,⟨(R u107 Z526 107),(R u127 Z1589 127),Z2924,Z6976⟩,⟨Z771,Z1823,Z3806,Z7513⟩⟩,⟨⟨(R u1 Z41 1),Z1074,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z5338 u26 26) u60 60)⟩,⟨(R u7 Z339 7),Z1358,(R u116 (R u84 Z2702 84) 116),Z6717⟩,⟨Z574,(R Z1654 u94 94),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7049 u108 108)⟩,⟨Z804,Z1909,Z4072,(R Z7729 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1127 u94 94),(R u107 Z2434 107),(R (R Z5471 u42 42) u60 60)⟩,⟨(R u65 Z415 65),(R u84 Z1429 84),(R Z2770 u125 125),Z6834⟩,⟨Z646,Z1739,Z3351,Z7227⟩,⟨(R u65 Z856 65),Z1963,(R (R Z4584 u42 42) u60 60),(R Z7833 u108 108)⟩⟩,⟨⟨Z247,(R Z1203 u20 20),(R (R Z2501 u108 108) u110 110),(R (R Z5670 u42 42) u60 60)⟩,⟨Z479,Z1485,Z2854,Z6903⟩,⟨(R (R Z703 u94 94) u110 110),Z1762,Z3593,Z7383⟩,⟨(R Z938 u20 20),(R u71 Z2023 71),(R Z4857 u60 60),(R Z938 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1050,(R u121 (R u107 Z2121 107) 121),(R Z5054 u60 60)⟩,⟨(R u71 Z324 71),(R u121 Z1276 121),Z2632,(R Z5835 u60 60)⟩,⟨Z540,(R u127 Z1597 127),(R u121 Z2963 121),(R Z6988 u108 108)⟩,⟨Z787,Z1831,Z3854,(R Z7563 u108 108)⟩⟩,⟨⟨(R u65 Z64 65),Z1079,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R Z5361 u26 26) u60 60)⟩,⟨(R u71 Z361 71),Z1379,(R u116 (R u84 Z2710 84) 116),(R Z6738 u28 28)⟩,⟨(R Z594 u108 108),Z1659,(R u127 (R u126 Z3294 126) 127),(R Z7072 u28 28)⟩,⟨Z808,Z1921,Z4340,(R Z7749 u28 28)⟩⟩,⟨⟨(R Z164 u20 20),(R u7 Z1146 7),(R u127 (R u107 Z2439 107) 127),(R (R Z5549 u42 42) u60 60)⟩,⟨(R u65 Z424 65),(R u84 Z1434 84),(R u126 Z2806 126),(R Z6843 u28 28)⟩,⟨Z651,Z1746,Z3425,(R (R Z7253 u28 28) u108 108)⟩,⟨(R u84 Z892 84),(R Z1976 u110 110),(R (R Z4688 u50 50) u60 60),(R u84 Z892 84)⟩⟩,⟨⟨Z288,(R u84 Z1213 84),(R (R Z2506 u108 108) u110 110),(R Z5703 u60 60)⟩,⟨Z483,(R (R Z1496 u94 94) u125 125),(R u127 Z2862 127),Z6920⟩,⟨(R u7 Z719 7),Z1788,Z3615,(R Z7440 u108 108)⟩,⟨(R u84 Z952 84),Z2047,(R Z4887 u60 60),(R u84 Z952 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1056,(R u121 Z2128 121),(R Z5233 u60 60)⟩,⟨(R u71 Z329 71),Z1282,(R u116 Z2646 116),(R u58 Z6041 58)⟩,⟨Z550,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R Z6996 u28 28)⟩,⟨Z796,(R u116 Z1847 116),Z3895,Z7634⟩⟩,⟨⟨(R u65 Z69 65),Z1103,(R (R Z2344 u110 110) u125 125),(R (R Z5395 u26 26) u60 60)⟩,⟨(R u71 Z365 71),(R Z1392 u123 123),Z2735,(R Z6760 u108 108)⟩,⟨Z609,(R u65 Z1694 65),(R u126 Z3305 126),(R (R Z7133 u28 28) u108 108)⟩,⟨(R u1 Z814 1),Z1925,Z4422,(R (R Z7765 u28 28) u108 108)⟩⟩,⟨⟨Z189,(R u71 Z1165 71),Z2459,(R (R Z5615 u42 42) u60 60)⟩,⟨Z440,Z1439,(R u126 Z2813 126),Z6856⟩,⟨Z663,Z1753,Z3491,Z7295⟩,⟨(R u84 Z902 84),(R u71 Z2010 71),(R Z4749 u60 60),(R u84 Z902 84)⟩⟩,⟨⟨Z292,(R u84 Z1221 84),(R u121 Z2542 121),(R Z5736 u60 60)⟩,⟨Z487,Z1553,(R u127 Z2869 127),(R Z6928 u108 108)⟩,⟨(R u71 Z740 71),(R u107 Z1799 107),Z3620,Z7456⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2071,(R Z4935 u60 60),(R u116 (R u84 Z1003 84) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u116 (R u84 Z1012 84) 116),Z2080,(R Z5010 u60 60)⟩,⟨Z298,Z1228,(R u121 Z2551 121),(R (R Z5772 u42 42) u60 60)⟩,⟨Z493,(R u127 Z1583 127),(R u116 Z2905 116),(R Z6961 u28 28)⟩,⟨(R u71 Z749 71),Z1819,Z3756,(R Z7497 u108 108)⟩⟩,⟨⟨(R u65 Z34 65),Z1070,(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5296 u60 60)⟩,⟨Z334,(R Z1338 u122 122),(R u116 (R u84 Z2696 84) 116),(R u58 (R Z6549 u28 28) 58)⟩,⟨Z561,Z1651,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7027 u108 108)⟩,⟨Z801,Z1902,Z4038,(R Z7714 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1123 u94 94),(R u127 Z2430 127),(R (R Z5410 u26 26) u60 60)⟩,⟨(R u71 Z370 71),(R u84 Z1425 84),(R Z2766 u125 125),(R Z6802 u108 108)⟩,⟨Z632,(R u65 Z1703 65),Z3333,Z7203⟩,⟨(R u65 Z851 65),Z1954,(R Z4548 u60 60),(R Z7799 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u71 Z1174 71),Z2489,(R Z5648 u60 60)⟩,⟨Z473,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2825,(R Z6874 u108 108)⟩,⟨Z689,Z1759,Z3547,(R Z7353 u28 28)⟩,⟨Z909,(R u71 Z2019 71),(R Z4824 u60 60),Z909⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u84 Z1017 84),(R u121 Z2115 121),(R Z5040 u60 60)⟩,⟨(R u71 Z320 71),(R u121 Z1270 121),(R u116 Z2598 116),(R (R Z5786 u42 42) u60 60)⟩,⟨(R u107 Z529 107),(R u127 Z1592 127),Z2928,(R Z6978 u108 108)⟩,⟨Z774,Z1825,Z3829,(R Z7518 u108 108)⟩⟩,⟨⟨(R u1 Z43 1),Z1075,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z5346 u26 26) u50 50)⟩,⟨(R u7 Z340 7),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u116 (R u84 Z2705 84) 116),Z6719⟩,⟨Z575,(R Z1655 u94 94),(R u127 (R u126 Z3291 126) 127),Z7059⟩,⟨Z805,Z1911,(R Z4116 u60 60),(R Z7741 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1128 u94 94),(R u127 Z2435 127),(R (R Z5497 u50 50) u60 60)⟩,⟨(R u65 Z418 65),(R u84 Z1431 84),(R Z2771 u125 125),(R Z6835 u108 108)⟩,⟨Z647,Z1740,Z3353,Z7243⟩,⟨Z859,(R Z1972 u110 110),(R Z4644 u60 60),(R Z7845 u108 108)⟩⟩,⟨⟨Z267,(R Z1207 u20 20),(R (R Z2502 u108 108) u110 110),(R Z5691 u60 60)⟩,⟨Z480,Z1487,(R u127 Z2856 127),Z6905⟩,⟨(R (R Z704 u94 94) u110 110),Z1764,Z3594,(R Z7407 u108 108)⟩,⟨(R Z940 u20 20),Z2041,(R (R Z4866 u42 42) u60 60),(R Z940 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1051,(R u121 (R u107 Z2123 107) 121),(R (R Z5202 u26 26) u50 50)⟩,⟨(R u71 Z325 71),(R u121 Z1277 121),(R u116 Z2640 116),(R Z5848 u60 60)⟩,⟨Z546,(R u127 Z1598 127),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z6993 u28 28)⟩,⟨Z788,Z1833,Z3866,(R Z7584 u108 108)⟩⟩,⟨⟨(R u65 Z66 65),Z1082,Z2332,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨(R u71 Z362 71),(R Z1389 u123 123),(R u116 (R u84 Z2711 84) 116),(R Z6744 u108 108)⟩,⟨(R Z597 u108 108),(R u1 Z1672 1),(R u126 Z3302 126),Z7073⟩,⟨Z809,Z1922,(R Z4364 u60 60),(R (R Z7750 u28 28) u108 108)⟩⟩,⟨⟨(R u84 Z183 84),(R u7 Z1148 7),(R u107 Z2440 107),(R (R Z5575 u50 50) u60 60)⟩,⟨(R u65 Z427 65),(R u84 Z1435 84),(R u126 Z2807 126),(R (R Z6844 u28 28) u108 108)⟩,⟨Z653,Z1749,Z3445,Z7260⟩,⟨Z897,(R u7 Z1990 7),(R Z4716 u60 60),Z897⟩⟩,⟨⟨Z289,Z1217,(R u121 Z2535 121),(R Z5705 u60 60)⟩,⟨Z484,(R (R Z1497 u94 94) u125 125),(R u127 Z2865 127),(R Z6922 u28 28)⟩,⟨(R u71 Z733 71),Z1792,Z3617,Z7443⟩,⟨Z969,Z2058,(R (R Z4892 u50 50) u60 60),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1058,Z2171,(R Z5245 u60 60)⟩,⟨(R u71 Z330 71),Z1317,(R u116 Z2649 116),(R u58 Z6057 58)⟩,⟨Z551,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u127 Z3245 127),(R (R Z6997 u28 28) u108 108)⟩,⟨Z797,Z1879,Z4002,(R Z7639 u108 108)⟩⟩,⟨⟨(R u65 Z70 65),Z1105,(R (R Z2345 u110 110) u125 125),(R (R Z5397 u26 26) u50 50)⟩,⟨(R u71 Z366 71),(R Z1393 u123 123),(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z6783 u28 28)⟩,⟨Z620,(R u65 Z1695 65),(R u126 Z3306 126),Z7140⟩,⟨(R u65 Z843 65),Z1928,Z4440,(R Z7787 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u71 Z1167 71),Z2461,(R Z5630 u60 60)⟩,⟨Z467,(R u84 Z1440 84),(R u126 Z2815 126),Z6858⟩,⟨(R (R Z675 u30 30) u46 46),Z1755,Z3498,Z7298⟩,⟨(R u84 Z903 84),(R u71 Z2012 71),(R Z4782 u60 60),(R u84 Z903 84)⟩⟩,⟨⟨Z293,Z1222,(R u121 Z2544 121),(R (R Z5741 u50 50) u60 60)⟩,⟨Z488,Z1554,Z2874,Z6937⟩,⟨(R u71 Z742 71),(R u107 Z1802 107),Z3642,(R Z7457 u108 108)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z2074,(R (R Z4950 u26 26) u60 60),(R u116 (R u84 Z1005 84) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u116 (R u84 Z1014 84) 116),Z2081,(R (R Z5019 u42 42) u60 60)⟩,⟨(R u7 Z317 7),Z1232,Z2556,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨(R Z515 u43 43),(R u127 Z1586 127),Z2914,(R Z6967 u108 108)⟩,⟨(R u71 Z751 71),Z1820,Z3762,Z7503⟩⟩,⟨⟨(R u1 Z36 1),Z1072,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z5301 u50 50) u60 60)⟩,⟨(R u7 Z335 7),(R (R Z1339 u94 94) u122 122),(R u116 (R u84 Z2699 84) 116),(R (R u58 (R Z6553 u28 28) 58) u108 108)⟩,⟨Z564,Z1652,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7033 u108 108)⟩,⟨Z802,Z1903,(R Z4044 u60 60),(R Z7719 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1124 u94 94),(R u107 Z2432 107),(R (R Z5415 u26 26) u60 60)⟩,⟨Z386,Z1427,(R Z2767 u125 125),(R Z6808 u28 28)⟩,⟨Z635,(R u65 Z1704 65),Z3335,Z7204⟩,⟨(R u65 Z853 65),Z1957,(R Z4562 u42 42),(R Z7808 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u71 Z1175 71),Z2490,(R Z5650 u60 60)⟩,⟨Z476,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2826,Z6892⟩,⟨(R (R Z701 u94 94) u110 110),Z1760,Z3575,(R Z7357 u28 28)⟩,⟨Z910,(R u71 Z2021 71),(R Z4832 u50 50),Z910⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1023,(R u121 Z2117 121),(R (R Z5045 u50 50) u60 60)⟩,⟨(R u71 Z321 71),(R u121 Z1271 121),(R u116 Z2602 116),(R Z5821 u60 60)⟩,⟨(R u107 Z535 107),(R u127 Z1594 127),(R u121 Z2961 121),Z6983⟩,⟨Z777,Z1827,Z3830,(R Z7548 u108 108)⟩⟩,⟨⟨(R u65 Z62 65),Z1076,(R (R u107 Z2241 107) u123 123),(R (R Z5350 u26 26) u60 60)⟩,⟨(R u7 Z341 7),Z1370,(R u116 (R u84 Z2707 84) 116),Z6720⟩,⟨Z578,(R Z1656 u94 94),(R u127 (R u126 Z3292 126) 127),Z7063⟩,⟨Z806,Z1919,(R Z4248 u60 60),(R Z7742 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1135 7),(R u127 Z2437 127),(R Z5506 u60 60)⟩,⟨(R u65 Z421 65),Z1432,(R u126 Z2800 126),(R Z6840 u28 28)⟩,⟨Z649,Z1743,Z3375,(R Z7244 u108 108)⟩,⟨Z864,(R Z1974 u110 110),(R Z4668 u60 60),Z864⟩⟩,⟨⟨Z270,(R u84 Z1209 84),(R (R Z2503 u108 108) u110 110),(R (R Z5696 u50 50) u60 60)⟩,⟨Z481,Z1490,(R u127 Z2859 127),Z6906⟩,⟨(R u7 Z710 7),Z1771,Z3606,Z7423⟩,⟨(R u84 Z945 84),Z2042,(R Z4881 u60 60),(R u84 Z945 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1053,(R u121 (R u107 Z2125 107) 121),(R (R Z5206 u26 26) u60 60)⟩,⟨(R u71 Z326 71),(R u121 Z1279 121),(R u116 Z2642 116),(R Z5850 u60 60)⟩,⟨Z547,Z1600,(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z6994 u28 28)⟩,⟨Z794,Z1836,Z3875,(R (R Z7593 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z67 65),Z1088,Z2334,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨(R u71 Z363 71),(R Z1390 u123 123),(R u116 (R u84 Z2712 84) 116),Z6753⟩,⟨(R Z598 u108 108),(R u65 Z1689 65),(R u126 Z3303 126),(R Z7078 u108 108)⟩,⟨Z810,Z1923,Z4408,(R Z7754 u28 28)⟩⟩,⟨⟨(R u84 Z184 84),(R u71 Z1158 71),(R u127 (R u107 Z2444 107) 127),(R Z5584 u60 60)⟩,⟨(R u65 Z430 65),(R u84 Z1437 84),(R u126 Z2809 126),(R Z6847 u28 28)⟩,⟨Z654,Z1750,Z3451,(R Z7274 u108 108)⟩,⟨Z899,(R u7 Z1996 7),(R Z4724 u60 60),Z899⟩⟩,⟨⟨Z290,(R u84 Z1219 84),(R u121 Z2538 121),(R (R Z5715 u42 42) u60 60)⟩,⟨Z485,(R (R Z1498 u94 94) u125 125),(R u127 Z2866 127),Z6923⟩,⟨(R u71 Z736 71),(R u107 Z1793 107),Z3618,(R Z7448 u28 28)⟩,⟨(R u84 Z997 84),Z2067,(R Z4899 u60 60),(R u84 Z997 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1060,(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5256 u60 60)⟩,⟨(R u71 Z331 71),Z1322,Z2651,(R u58 Z6245 58)⟩,⟨Z553,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u127 Z3246 127),(R Z7000 u28 28)⟩,⟨Z798,Z1898,(R Z4010 u42 42),(R Z7646 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1109,(R (R Z2346 u110 110) u125 125),(R (R Z5401 u26 26) u60 60)⟩,⟨(R u71 Z367 71),Z1421,(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z6789 u108 108)⟩,⟨Z628,(R u65 Z1698 65),Z3318,Z7183⟩,⟨(R u65 Z845 65),Z1931,(R Z4464 u60 60),Z7788⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u71 Z1169 71),Z2463,(R Z5632 u50 50)⟩,⟨Z469,Z1443,(R u126 Z2816 126),(R Z6859 u108 108)⟩,⟨Z679,Z1756,Z3505,(R Z7303 u108 108)⟩,⟨(R u84 Z904 84),(R u71 Z2013 71),(R (R Z4793 u26 26) u50 50),(R u84 Z904 84)⟩⟩,⟨⟨Z294,Z1223,(R u121 Z2547 121),(R Z5750 u60 60)⟩,⟨Z489,(R Z1577 u63 63),Z2878,(R Z6942 u108 108)⟩,⟨(R u71 Z745 71),(R u107 Z1805 107),Z3649,Z7458⟩,⟨(R u84 Z1007 84),Z2077,(R Z4985 u50 50),(R u84 Z1007 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u116 (R u84 Z1015 84) 116),Z2082,(R Z5034 u60 60)⟩,⟨(R u71 Z318 71),(R u121 Z1265 121),(R u116 Z2589 116),(R (R Z5781 u42 42) u60 60)⟩,⟨(R u107 Z523 107),(R u127 Z1588 127),Z2920,Z6973⟩,⟨Z770,Z1822,Z3763,(R Z7508 u108 108)⟩⟩,⟨⟨(R u1 Z38 1),Z1073,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z5325 u26 26) u60 60)⟩,⟨(R u7 Z337 7),(R (R Z1340 u94 94) u122 122),(R u116 (R u84 Z2701 84) 116),(R (R u58 Z6673 58) u108 108)⟩,⟨Z573,(R Z1653 u94 94),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7043 u28 28)⟩,⟨Z803,Z1905,Z4064,(R Z7723 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1126 u94 94),(R u127 (R u107 Z2433 107) 127),(R Z5462 u60 60)⟩,⟨(R u1 Z389 1),(R u84 Z1428 84),(R Z2769 u125 125),Z6818⟩,⟨Z644,Z1706,Z3341,(R Z7211 u108 108)⟩,⟨(R u65 Z854 65),Z1962,(R (R Z4582 u42 42) u60 60),(R Z7823 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1197,Z2500,(R Z5661 u60 60)⟩,⟨Z478,Z1484,(R u127 Z2853 127),(R Z6897 u108 108)⟩,⟨(R (R Z702 u94 94) u110 110),Z1761,Z3589,Z7365⟩,⟨Z915,(R u71 Z2022 71),(R Z4836 u60 60),Z915⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1032,(R u121 Z2119 121),(R Z5052 u60 60)⟩,⟨(R u71 Z322 71),(R u121 Z1274 121),(R Z2611 u122 122),(R (R Z5826 u50 50) u60 60)⟩,⟨(R u107 Z538 107),(R u127 Z1595 127),(R u121 Z2962 121),Z6987⟩,⟨Z785,Z1829,Z3832,(R Z7557 u108 108)⟩⟩,⟨⟨(R u65 Z63 65),Z1077,Z2260,(R (R Z5357 u26 26) u50 50)⟩,⟨(R u7 Z344 7),Z1373,(R u116 (R u84 Z2708 84) 116),(R Z6727 u108 108)⟩,⟨Z583,(R Z1658 u94 94),(R u127 (R u126 Z3293 126) 127),(R Z7064 u108 108)⟩,⟨Z807,Z1920,(R (R Z4308 u26 26) u60 60),(R Z7743 u28 28)⟩⟩,⟨⟨(R Z162 u20 20),(R u7 Z1137 7),(R u107 Z2438 107),(R Z5540 u60 60)⟩,⟨(R u65 Z422 65),Z1433,(R u126 Z2803 126),(R Z6841 u28 28)⟩,⟨Z650,Z1744,Z3382,(R Z7252 u28 28)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z1975 u110 110),(R (R Z4686 u50 50) u60 60),(R (R Z887 u20 20) u50 50)⟩⟩,⟨⟨Z287,Z1210,(R Z2504 u110 110),(R Z5700 u60 60)⟩,⟨Z482,(R (R Z1495 u94 94) u125 125),(R u127 Z2860 127),(R Z6913 u108 108)⟩,⟨(R u7 Z716 7),(R Z1787 u43 43),Z3614,Z7438⟩,⟨(R u84 Z947 84),Z2044,(R Z4883 u50 50),(R u84 Z947 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1054,(R u121 Z2126 121),(R Z5220 u60 60)⟩,⟨(R u71 Z327 71),(R u121 Z1280 121),(R u116 Z2645 116),(R (R Z5858 u50 50) u60 60)⟩,⟨Z548,Z1606,(R u126 Z3201 126),(R Z6995 u28 28)⟩,⟨Z795,Z1845,Z3881,(R Z7623 u108 108)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1098 u30 30) u54 54),(R (R Z2342 u110 110) u125 125),(R (R Z5391 u26 26) u50 50)⟩,⟨(R u71 Z364 71),(R Z1391 u123 123),(R u116 Z2713 116),(R Z6754 u28 28)⟩,⟨Z599,(R u65 Z1692 65),(R u126 Z3304 126),Z7123⟩,⟨Z811,Z1924,(R Z4416 u60 60),(R (R Z7759 u28 28) u108 108)⟩⟩,⟨⟨(R u84 Z187 84),(R u71 Z1163 71),(R u127 (R u107 Z2446 107) 127),(R Z5606 u60 60)⟩,⟨(R u65 Z431 65),(R u84 Z1438 84),(R u126 Z2812 126),Z6851⟩,⟨Z657,Z1752,Z3456,(R Z7283 u108 108)⟩,⟨(R u84 Z901 84),(R u71 Z2007 71),(R Z4745 u50 50),(R u84 Z901 84)⟩⟩,⟨⟨Z291,(R u84 Z1220 84),(R u121 Z2541 121),(R Z5730 u60 60)⟩,⟨Z486,(R Z1499 u125 125),(R u127 Z2868 127),Z6926⟩,⟨(R u71 Z739 71),(R u107 Z1796 107),Z3619,(R (R Z7449 u28 28) u108 108)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2070,(R Z4901 u60 60),(R u116 (R u84 Z1000 84) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1062,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5275 u42 42) u60 60)⟩,⟨(R u71 Z332 71),(R (R Z1336 u94 94) u122 122),Z2655,(R u58 (R Z6309 u28 28) 58)⟩,⟨Z555,Z1638,(R u127 Z3247 127),Z7004⟩,⟨Z799,Z1899,Z4022,(R Z7678 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1114,(R Z2347 u125 125),(R (R Z5405 u26 26) u50 50)⟩,⟨(R u71 Z368 71),(R u84 Z1422 84),Z2752,Z6794⟩,⟨Z629,(R u65 Z1700 65),Z3325,(R Z7192 u28 28)⟩,⟨(R u65 Z847 65),Z1937,(R Z4474 u42 42),(R Z7791 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u71 Z1171 71),Z2472,(R Z5636 u60 60)⟩,⟨Z470,Z1447,(R u126 Z2818 126),Z6864⟩,⟨Z680,Z1757,Z3528,Z7315⟩,⟨(R u84 Z905 84),(R u71 Z2016 71),(R (R Z4797 u26 26) u60 60),(R u84 Z905 84)⟩⟩,⟨⟨Z295,(R u84 Z1225 84),(R u121 Z2548 121),(R (R Z5766 u42 42) u60 60)⟩,⟨Z490,Z1581,(R (R (R Z2900 u52 52) u54 54) u64 64),Z6950⟩,⟨(R u71 Z746 71),(R u107 Z1808 107),Z3735,(R Z7470 u108 108)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2078,(R Z4989 u60 60),(R u116 (R u84 Z1009 84) 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15178 ok15178)
