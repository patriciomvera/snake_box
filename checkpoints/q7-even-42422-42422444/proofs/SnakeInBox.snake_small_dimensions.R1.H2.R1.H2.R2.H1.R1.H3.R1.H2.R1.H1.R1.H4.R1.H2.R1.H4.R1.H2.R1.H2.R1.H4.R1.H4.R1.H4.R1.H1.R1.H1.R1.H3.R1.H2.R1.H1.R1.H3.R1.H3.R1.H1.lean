import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s32980 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195173) (lf 1044936278686892054) (lf 155653)) (node (lf 87046200935750735069642768) (lf 100064887177270) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356211759) (lf 954865381221548060) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 8633977048683239768122) (lf 14832804045) (lf 14832804045))) (node (node (lf 1269899) (lf 3539287) (lf 11006410788) (lf 1269899)) (node (lf 15637733541) (lf 1008922873824018516) (lf 15637733541) (lf 15637733541)) (node (lf 46734412161093) (lf 810742498443296812) (lf 46734412161093) (lf 46734412161093)) (node (lf 15571108004) (lf 8043735289215570313288) (lf 15571108004) (lf 15571108004))) (node (node (lf 7748434236364146507923) (lf 954846692946640920) (lf 130855172161606) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 1008889885857382424) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 6863008549512073887796) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 1053962167089184858) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88520954929289) (lf 954857688331354156) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512780695877238806) (lf 9150503878454858579992) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698586323) (lf 1053941276368257076) (lf 14698586323) (lf 14698586323)) (node (lf 16040845503) (lf 8191102043237306908684) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1335443) (lf 3375413) (lf 6493974574551758274586) (lf 1335443)) (node (lf 2885984291) (lf 102262098051079) (lf 2885984291) (lf 2885984291)) (node (lf 12819325111) (lf 954873077803057180) (lf 12819325111) (lf 12819325111)) (node (lf 123710025162959) (lf 9150548933142830039098) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1302673) (lf 3359079) (lf 96768432144426) (lf 1302673)) (node (lf 1044931881714614408) (lf 1053959969877868630) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 118211393151171) (lf 837764096207568940) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 8634031101774372962380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371656237074) (lf 1116976279800709144) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11215908654132681342992) (lf 6715425574329711493144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 8486340042399976734772) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 82472499068936) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 837768495797583924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 1008889886931681304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14765695186) (lf 8043645207327418089526) (lf 14765695186) (lf 14765695186)) (node (lf 3252619) (lf 828744804740546580) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 828759098794573850) (lf 10000375941)) (node (lf 1315075282931302404) (lf 1116998268757737479) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 106115691389089) (lf 1053958868151468060) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457250336) (lf 9150485886046581620800) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 3288473613) (lf 3449251) (lf 891817192172601406) (lf 3288473613)) (node (lf 6862972516324592599178) (lf 1035951068658057312) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 900814490990870572) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 1117004865827897420) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 30238650343447) (lf 116557561364508) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 7896026202248525037592) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 8265042163909842763828) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 12349145096) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888305586188) (lf 1008905281637974068) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711688377) (lf 1035922479140667420) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631447) (lf 8043735279319965663286) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211535) (lf 91269397528596) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760533807327459983364) (lf 3195211) (lf 93469226123296) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 1117002667811340360) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 1117015860944044060) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181492323) (lf 9150548936441364922432) (lf 7181492323) (lf 7181492323))) (node (node (lf 14027202705) (lf 123154362793995) (lf 14899675230) (lf 14027202705)) (node (lf 95119232770189) (lf 128651921064042) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 8634040091381441675308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 8486484176279750525014) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7895918115861830975622) (lf 136348770959388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 169328347742228) (lf 7527136356769936703512) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085556881) (lf 9150539922645040398388) (lf 123709085556881) (lf 123709085556881)) (node (lf 25233924200) (lf 7010429357724455305228) (lf 25233924200) (lf 25233924200))) (node (node (lf 12819095707) (lf 864791193341919286) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221098) (lf 1116991671687872540) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350171) (lf 8634085132875273601078) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424537) (lf 130851816718356) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 108861718052886) (lf 286739)) (node (lf 123708011454623) (lf 864793392365174842) (lf 123708011454623) (lf 123708011454623)) (node (lf 11732417495893667069982) (lf 1053944574500093980) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034767) (lf 8265060181606887161914) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 127554355527716) (lf 80999653353768227677749252)) (node (lf 15637733513) (lf 1053958868151468043) (lf 15637733513) (lf 15637733513)) (node (lf 43435608825923) (lf 7379517379178834346028) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616103) (lf 9150539933640156676168) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46731190509587) (lf 981868290979348504) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 1116976278524887064) (lf 12819243183) (lf 12819243183)) (node (lf 5436448781) (lf 8264961099116549947444) (lf 5436448781) (lf 5436448781)) (node (lf 16040911055) (lf 1053965465624068192) (lf 16040911055) (lf 16040911055))) (node (node (lf 6789122479188201341064) (lf 1008900883591462956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107957911) (lf 954846691403137048) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 7822257256844736544822) (lf 14430134467) (lf 14430134467)) (node (lf 140753462083774) (lf 855785093665898508) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 872488965) (lf 3522869) (lf 6272631660065350516762) (lf 872488965)) (node (lf 6644097059) (lf 1116994971229945914) (lf 6644097059) (lf 6644097059)) (node (lf 12819292319) (lf 1053952271081603100) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 8634085135074296856634) (lf 15101321375) (lf 15101321375))) (node (node (lf 1433739) (lf 3285391) (lf 1044936280029069354) (lf 1433739)) (node (lf 32438747504683) (lf 1117010364661170262) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 7822284272944942678060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8781695141208057757862) (lf 8265123241897275113548) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 99516071190661) (lf 98965106622492) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 7527082313574408159256) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465414) (lf 7379562419573154644020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1666396739890462770) (lf 828750301493461000) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 981871590588432522) (lf 864790088797028363) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526455) (lf 1053925883205468184) (lf 12953526455) (lf 12953526455)) (node (lf 14765695124) (lf 9150449851752004452406) (lf 14765695124) (lf 14765695124)) (node (lf 3514795) (lf 6272586620770541846548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3440961) (lf 936849887898239002) (lf 1105927)) (node (lf 11611185315) (lf 954873077803057159) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744801) (lf 1035945568885194780) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212065) (lf 8633995066380284166208) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5435957257) (lf 3187075) (lf 1044939579503476798) (lf 5435957257)) (node (lf 8633913991695749628042) (lf 123154362925152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 127557309112518) (lf 8265060173910305767468) (lf 127557309112518) (lf 127557309112518)) (node (lf 2040041) (lf 8265123246295321624660) (lf 2040041) (lf 2040041))) (node (node (lf 84022336846697872777953286) (lf 119856096296988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 819738702581776408) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418185) (lf 9150485879449511854132) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130775) (lf 9127362568) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612447) (lf 1053941277911760948) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 819754091852234780) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951382) (lf 954863184077553718) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 7010555462912068419604) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10268778629) (lf 3178833) (lf 936849888300892192) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 981896874993221643) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6644342851) (lf 1117021358502264860) (lf 6644342851) (lf 6644342851)) (node (lf 7181459491) (lf 9150566950839874437184) (lf 7181459491) (lf 7181459491))) (node (node (lf 1812127763) (lf 774702707851493400) (lf 108864402407486) (lf 1812127763)) (node (lf 103915460010125) (lf 1117021359777448042) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206375243971) (lf 8634058105779951190060) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857655943338) (lf 9150593984532266614870) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1253401) (lf 819749699241558060) (lf 1253401) (lf 1253401)) (node (lf 846777897163571364) (lf 8486367048604578218008) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 941365585509941392) (lf 963869283820683316) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200477880) (lf 5903651734897633214476) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14966841503) (lf 963870384875814966) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 918834384642424860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 1035927977370370102) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 828750302432985110) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 114359276273686) (lf 1204357)) (node (lf 123708011454609) (lf 963872583899070522) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 954868679756480540) (lf 12953575611) (lf 12953575611)) (node (lf 52232909938767) (lf 8265096210403906191418) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112711552835717) (lf 3318163) (lf 936849888703545382) (lf 112711552835717)) (node (lf 12416491657) (lf 116555749425163) (lf 12416491657) (lf 12416491657)) (node (lf 56630687899719) (lf 8486322023603420708908) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 9150548940839411433544) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46731190542357) (lf 1008889888743620632) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 7084324427007554584600) (lf 16040452267) (lf 16040452267)) (node (lf 114362968260748) (lf 9150404814656219037748) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856913457) (lf 9150639029324633423974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 828750302635278472) (lf 94565516541963) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015642841239) (lf 963853890657894424) (lf 105015642841239) (lf 105015642841239)) (node (lf 8043744303020015894674) (lf 8486340043499488362550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105537) (lf 8191210129628363997196) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 7305658335394219212826) (lf 1409392645)) (node (lf 15235063971) (lf 954868679756480519) (lf 15235063971) (lf 15235063971)) (node (lf 175926223028272) (lf 981896874993221660) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 1035930176393625658) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695879) (lf 3391859) (lf 8560199070791429079082) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 1035947770391609434) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 8633941012189639344172) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9150566957436944203852) (lf 1908841) (lf 1908841))) (node (node (lf 810731505810817156) (lf 100064886702108) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106114751766673) (lf 8264952076524132401176) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 8265006135112823734324) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 918833285130780683) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 819749693805658140) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 8486403093894271664182) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 84672327663636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3178821) (lf 891797393312874522) (lf 581639)) (node (lf 1417381) (lf 981894678989979720) (lf 1417381) (lf 1417381)) (node (lf 106115288670369) (lf 1008926169741606940) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345375905) (lf 8265096213702441074752) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9731940489) (lf 83571943604235) (lf 936857586492899398) (lf 9731940489)) (node (lf 3288703019) (lf 1053968763756265483) (lf 3288703019) (lf 3288703019)) (node (lf 1044949476249747592) (lf 7896161321232462676012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960491) (lf 8634085149367948017748) (lf 7449960491) (lf 7449960491))) (node (node (lf 100615582834835) (lf 126453166161948) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 7822257240352062128152) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192721) (lf 918833287546896436) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023607) (lf 114358336749576) (lf 2023607) (lf 2023607))) (node (node (lf 4228112407) (lf 98963563118603) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814563866) (lf 918833285130780700) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 8634040096878999814198) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 936849887495585812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490135177) (lf 3424597) (lf 108862389141536) (lf 13490135177)) (node (lf 15503646887) (lf 1053954472319729740) (lf 15503646887) (lf 15503646887)) (node (lf 6644392003) (lf 7379508371979579588652) (lf 6644392003) (lf 6644392003)) (node (lf 1859747) (lf 9150593972437638709312) (lf 1859747) (lf 1859747))) (node (node (lf 10403094675) (lf 819738704125280280) (lf 13959299140) (lf 10403094675)) (node (lf 846771849111306380) (lf 774702701744455704) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8634004080183119200394) (lf 1008900882047959084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 876621) (lf 9150639020528540401750) (lf 876621) (lf 876621))) (node (node (lf 18143619751945) (lf 837764098019508268) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163456660) (lf 7527172385566955733016) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728595) (lf 8634058110177997701172) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 7010456379322219577356) (lf 1810621) (lf 1810621))) (node (node (lf 35736342732825) (lf 1035927978913873974) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559221) (lf 1008906378532012060) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253801626) (lf 7822284280641524072506) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391773) (lf 91269531746326) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 8560289131788860375062) (lf 1204359)) (node (lf 1008911880453079184) (lf 1008908580441292858) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575599) (lf 1053947873035026460) (lf 12953575599) (lf 12953575599)) (node (lf 12913148743045081579550) (lf 9150539925943575281722) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 918828891447050372) (lf 3440993) (lf 11140628518) (lf 918828891447050372)) (node (lf 15637815433) (lf 1008923973335646294) (lf 15637815433) (lf 15637815433)) (node (lf 118210990497987) (lf 7527109346167288709164) (lf 118210990497987) (lf 118210990497987)) (node (lf 108202919607636519910162470) (lf 1053952271484534856) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 46732801187861) (lf 1053925885017407512) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 8264916047727113371672) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 7822257255745224917044) (lf 5436465227) (lf 5436465227)) (node (lf 7583965233) (lf 8190984947447971807240) (lf 7583965233) (lf 7583965233))) (node (node (lf 50031738724379) (lf 1116987274916986924) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 981868289167409176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681647124) (lf 7379562420672666271798) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162371) (lf 127552744914956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 7010528444612839030810) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 1008911878707740736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691421881) (lf 963886874261880860) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 7822320312737077985344) (lf 1843297) (lf 1843297))) (node (node (lf 7600842271574581133446) (lf 3252619) (lf 11811717168) (lf 7600842271574581133446)) (node (lf 129204227498147) (lf 119854284357643) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874311) (lf 7896107278036934131756) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 8634112166567665778764) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 954862087049461892) (lf 112159246352412) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691421747) (lf 9150395792063801491480) (lf 3691421747) (lf 3691421747)) (node (lf 14966972615) (lf 9150449850652492824628) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 96766150443016) (lf 2023543) (lf 2023543))) (node (node (lf 10477894764999764770828) (lf 963869285364187188) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416622745) (lf 918828887084204060) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856248672278) (lf 7822338321638029361206) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178765) (lf 87970862596116) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3227975) (lf 127553684439066) (lf 1630343)) (node (lf 99517413499013) (lf 1053952273028038728) (lf 99517413499013) (lf 99517413499013)) (node (lf 7121298999747529801888) (lf 1117012562409111580) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746397716005126304) (lf 9150539929242110165056) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10805715081) (lf 109960223064075) (lf 13557497930) (lf 10805715081)) (node (lf 3288702989) (lf 1117019160485757030) (lf 3288702989) (lf 3288702989)) (node (lf 50032947060803) (lf 8634031084182186917932) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076604459) (lf 9150621005030519259220) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118209782161559) (lf 9060614172) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 8633913979596758794264) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 8265096207105371308084) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 5534689831825006821388) (lf 2039929) (lf 2039929))) (node (node (lf 10805829783) (lf 837769595309211702) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559963) (lf 1008905279020367900) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224209946) (lf 8486484158687564480566) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277079) (lf 108861583835156) (lf 3277079) (lf 3277079)))) (node (node (node (lf 221195) (lf 3408215) (lf 93469494558756) (lf 221195)) (node (lf 8486322024707295297670) (lf 1117004866834595916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161633475) (lf 8043591158634331406380) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 7822338331533634011208) (lf 15772442819) (lf 15772442819))) (node (node (lf 12013723795) (lf 864774700399067160) (lf 111063962566726) (lf 12013723795)) (node (lf 4228259887) (lf 864774695634042904) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 9150620983040286703660) (lf 44535388921925) (lf 44535388921925)) (node (lf 630829) (lf 1008926170815397978) (lf 630829) (lf 630829))) (node (node (lf 1261025489527668744) (lf 918828887084204043) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638307581975) (lf 8633977029991542095896) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 1008905280094470196) (lf 5839151171) (lf 5839151171)) (node (lf 17248805055) (lf 828750301761896460) (lf 17248805055) (lf 17248805055))) (node (node (lf 35736342700049) (lf 1053942375476805643) (lf 35736342700049) (lf 35736342700049)) (node (lf 1564735) (lf 1116992771199516700) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 9150449853951027707962) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 891813891356016662) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 1071957876451164182) (lf 286725)) (node (lf 87046201075363972919787536) (lf 1116992772206690358) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356211743) (lf 963872580610506780) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008927827197329612) (lf 900822187572265018) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 1400971) (lf 3359067) (lf 108862657576996) (lf 1400971)) (node (lf 11879637129) (lf 1008922871206674443) (lf 11879637129) (lf 11879637129)) (node (lf 46734143692805) (lf 9150395803058917769260) (lf 46734143692805) (lf 46734143692805)) (node (lf 1851556) (lf 8265096218100487585864) (lf 1851556) (lf 1851556))) (node (node (lf 1220629) (lf 954846693215076376) (lf 122059750096976) (lf 1220629)) (node (lf 7449468967) (lf 1035911484024258584) (lf 7449468967) (lf 7449468967)) (node (lf 5167996941) (lf 7084369478396991160372) (lf 5167996941) (lf 5167996941)) (node (lf 16040943847) (lf 9150639022727563657306) (lf 16040943847) (lf 16040943847))) (node (node (lf 101715631349911) (lf 963864887317676076) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503480342) (lf 8043735262827291246616) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916739) (lf 9150639001836842729524) (lf 14295916739) (lf 14295916739)) (node (lf 140753999085790) (lf 6494019602851450667020) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1597587) (lf 3391797) (lf 828750302701420570) (lf 1597587)) (node (lf 6644080675) (lf 102263641997370) (lf 6644080675) (lf 6644080675)) (node (lf 12819325103) (lf 981894675969933340) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 981886980865081402) (lf 15101321431) (lf 15101321431))) (node (node (lf 1433745) (lf 3457383) (lf 891813892698193962) (lf 1433745)) (node (lf 1044936279761125512) (lf 117656804786262) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 127008023044291) (lf 9150422824656682041388) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 954875278705459276) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 99516071190675) (lf 94567060045852) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 6862999526919656341528) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731147) (lf 8633913994989921583156) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 6272586614173472079880) (lf 811091) (lf 811091))) (node (node (lf 120409073901723) (lf 837768490630152203) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 9150593950447406153752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960574963860) (lf 8486367065097252634678) (lf 120960574963860) (lf 120960574963860)) (node (lf 3293443) (lf 7010438369321756573716) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 96767358402586) (lf 11074117765)) (node (lf 1315079681447600132) (lf 1116998269764829248) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 141300197744825) (lf 116555749425180) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457250336) (lf 7822338327135587500096) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5435957261) (lf 3473785) (lf 909831590682116158) (lf 5435957261)) (node (lf 8633859947400709554314) (lf 1035951066443415563) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9150485875051465343020) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 8634040113371674230868) (lf 16712016103) (lf 16712016103))) (node (node (lf 47832447000599) (lf 117656804573212) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 8264961083723387158552) (lf 3691405347) (lf 3691405347)) (node (lf 53331750412361) (lf 8486403092794760036404) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 999900281473581064) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 1008905281906409524) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184537) (lf 1053936877918584860) (lf 136902151184537) (lf 136902151184537)) (node (lf 122609976533143) (lf 8265096208204882935862) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 6494019607249497178132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 96767761055776) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 1117002668079775816) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602263833815416992) (lf 1053968763756265500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913024067) (lf 8265123235300205346880) (lf 6913024067) (lf 6913024067))) (node (node (lf 7674638256168252833928) (lf 136348502523915) (lf 15570763880) (lf 7674638256168252833928)) (node (lf 103915460059277) (lf 128650377510923) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410416455883) (lf 963864885774172204) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 8634058128869695373398) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7896026202252887867526) (lf 810742499986800684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 7822284261949826400280) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 8043744285419708792884) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 81373255860236) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966579355) (lf 900819990092513334) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221082) (lf 837769590141796380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 1008906379606097974) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490073) (lf 6272586621870053474326) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 8191246163922941165590) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 918836583665713163) (lf 106113677861009) (lf 106113677861009)) (node (lf 11732412989545260630046) (lf 102262098051100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034719) (lf 8633995063081749282874) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 8781442903887011250214) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 1053958870366240852) (lf 12416589989) (lf 12416589989)) (node (lf 56629748359235) (lf 7527091331768779194412) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273252903) (lf 8486466154184659615816) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801122323) (lf 1008889885857349639) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 6641602569237720039448) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 8486322028001467220020) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 9150639026026098540640) (lf 16040911023) (lf 16040911023))) (node (node (lf 720660063086346376) (lf 1035922479140667403) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015777091751) (lf 9150539907251877609496) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 7896044233139708969014) (lf 14430134419) (lf 14430134419)) (node (lf 135255903944894) (lf 891813890684928012) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 7305649328194964455450) (lf 1409359877)) (node (lf 6644129827) (lf 1116994971498381370) (lf 6644129827) (lf 6644129827)) (node (lf 7084410014100092207262) (lf 109958679560220) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245099727) (lf 1008908578629353530) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695883) (lf 3441009) (lf 11409063978) (lf 1695883)) (node (lf 32438613270563) (lf 1008926172358901850) (lf 32438613270563) (lf 32438613270563)) (node (lf 8486466154191170060422) (lf 7896071249239915102252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 8486484170782192386124) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108257235077) (lf 98959536390155) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460911) (lf 7822230218754297856024) (lf 12953460911) (lf 12953460911)) (node (lf 14027448523) (lf 7822284277342989189172) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 87970057289736) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952621706) (lf 864790093830291508) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115288719513) (lf 9150638986443679940632) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 7822320307239519846454) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 6493947549655459119124) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3506497) (lf 12349292570) (lf 73735)) (node (lf 12148056227) (lf 954873081225707592) (lf 12148056227) (lf 12148056227)) (node (lf 106115557171377) (lf 1053959967663112220) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 918839884616663104) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 3288604689) (lf 3219847) (lf 108863999754308) (lf 3288604689)) (node (lf 1417261) (lf 123152819290123) (lf 1417261) (lf 1417261)) (node (lf 114362699792520) (lf 8633995055385167888428) (lf 114362699792520) (lf 114362699792520)) (node (lf 1908937) (lf 981901274516242516) (lf 1908937) (lf 1908937))) (node (node (lf 84023517438318590189256710) (lf 123154362794012) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 9150404799263056248856) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 7822338320538517733428) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 108860778528776) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 1053941278180196404) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 837768490630152220) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108003719927611542) (lf 9150539923744552026166) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178773) (lf 96766955749396) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10268844169) (lf 3244369) (lf 12349341728) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 981896878281670732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033746499) (lf 136347495825436) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 8486511185782886891584) (lf 1892579) (lf 1892579))) (node (node (lf 3422740499) (lf 774702708119928856) (lf 114361960628286) (lf 3422740499)) (node (lf 846773498580123812) (lf 136348502524016) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 129207314784459) (lf 981879284283686956) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207784521898) (lf 8634112172065223917654) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 18143619768341) (lf 819749693805658123) (lf 18143619768341) (lf 18143619768341)) (node (lf 846777897163571348) (lf 8633941001194523066392) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1008921229322190992) (lf 9150548929844295155764) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905708339384) (lf 6125012663782550487052) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1318945) (lf 981884783385329718) (lf 1318945) (lf 1318945)) (node (lf 12953559227) (lf 954863182198259740) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 1053942375879884854) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 87970996813846) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 122055857782806) (lf 1335429)) (node (lf 864779649745617040) (lf 981886982408585274) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691372719) (lf 981890277923356700) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909938719) (lf 8486457139288823463994) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 774698310208405636) (lf 3342687) (lf 12349390886) (lf 774698310208405636)) (node (lf 15637880997) (lf 1117009264881107028) (lf 15637880997) (lf 15637880997)) (node (lf 56630687948871) (lf 8633895976193365557292) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427854647335) (lf 8265123239698251857992) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 46732801155093) (lf 1035911486239457304) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 7379472332187444281368) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769868) (lf 7084387492795500675124) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856716849) (lf 1117019159479058534) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 828750302635262088) (lf 94567329038380) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 100617327796375) (lf 9150548914451132366872) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 8633913996089433210934) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 9395798028) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 8191102050933888303130) (lf 2483134469)) (node (lf 11476983971) (lf 954868679756480523) (lf 11476983971) (lf 11476983971)) (node (lf 175926223028256) (lf 1035940071326973980) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967038159) (lf 1053944574903140410) (lf 14967038159) (lf 14967038159))) (node (node (lf 1433759) (lf 3424627) (lf 101166881472560) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 1053962168632688730) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 864785693971841068) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642343) (lf 8634085144969901506636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 954846693886673028) (lf 102263909990428) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953460881) (lf 8486313005409049673752) (lf 12953460881) (lf 12953460881)) (node (lf 13893198023) (lf 8486367063997741006900) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 91268592222216) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 954862086109429812) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614297241) (lf 837764092583575580) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232641372183) (lf 8633977046484216512566) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 6272613642368306118676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3195205) (lf 10335322138) (lf 1122439)) (node (lf 12148056197) (lf 981894679258415176) (lf 12148056197) (lf 12148056197)) (node (lf 141300197695665) (lf 1035947767908483100) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 8486457142587358347328) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10805715085) (lf 9059926027) (lf 13289062470) (lf 10805715085)) (node (lf 24741897609229) (lf 126452897808486) (lf 24741897609229) (lf 24741897609229)) (node (lf 127557309112456) (lf 8043735273822407524396) (lf 127557309112456) (lf 127557309112456)) (node (lf 7181459531) (lf 1008922872280514644) (lf 7181459531) (lf 7181459531))) (node (node (lf 118207768879251) (lf 128651921014812) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824099) (lf 7896044216647034552344) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 9150503893848021368884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 122054918258696) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375596055) (lf 98965375549492) (lf 6375596055) (lf 6375596055)) (node (lf 1414162721943142426) (lf 954862082686615580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 963870383332311094) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 12349243412) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7379382255801213173892) (lf 3490133) (lf 114359947362336) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 112159246647372) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624729795) (lf 7527082324569524437036) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 1053947873438023744) (lf 15772475619) (lf 15772475619))) (node (node (lf 12013707411) (lf 819738704393715736) (lf 14898937924) (lf 12013707411)) (node (lf 846773498580074636) (lf 810731499300290584) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058124478226456714) (lf 9150593961442522431532) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 876589) (lf 1117010363386036310) (lf 876589) (lf 876589))) (node (node (lf 1261025489527685140) (lf 864785690750451723) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 981883682330198068) (lf 5839167571) (lf 5839167571)) (node (lf 17181671612) (lf 7453178237092054122508) (lf 17181671612) (lf 17181671612))) (node (node (lf 53328528777241) (lf 1035927976698888203) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559213) (lf 1035927976698888220) (lf 12953559213) (lf 12953559213)) (node (lf 990912328639266970) (lf 8043645209526441345082) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 93468555034646) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 8781695096670051434518) (lf 1335431)) (node (lf 8265006124671624741008) (lf 1035930177937129530) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575583) (lf 105560632983580) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195735) (lf 8265105217603160948794) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 81605370723245044590002182) (lf 3490145) (lf 108862791794726) (lf 81605370723245044590002182)) (node (lf 15637880969) (lf 1035945571099918422) (lf 15637880969) (lf 15637880969)) (node (lf 127007083520195) (lf 7822257251347178405932) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214755541699262988326) (lf 9150639012831959007304) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46732801122309) (lf 83571944325144) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416622125) (lf 8633850929201975492632) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 7896044232040197341236) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488242360368) (lf 828743704423596040) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 50031738740763) (lf 819754097288069172) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 9150566928849641881624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531270608053633044) (lf 7527136373262611120182) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 5682272796012252938260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 7305676349792728727578) (lf 4630814725)) (node (lf 1351717) (lf 1035933474257109003) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 981901273039798300) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 8265042170506912530496) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187857) (lf 3375481) (lf 108863462883376) (lf 1187857)) (node (lf 129205167038635) (lf 119856096477274) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453641) (lf 8043681230626878980140) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016103) (lf 1035940071998275660) (lf 16712016103) (lf 16712016103))) (node (node (lf 954862087250813060) (lf 116553869918215) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959857203) (lf 6863008534118911098904) (lf 3959857203) (lf 3959857203)) (node (lf 16040714439) (lf 7527172400960118521908) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 101164197117960) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279039888305635348) (lf 981883683873701940) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711622837) (lf 954857684640038940) (lf 16711622837) (lf 16711622837)) (node (lf 12618104419007622332438) (lf 8633995060882726027318) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195149) (lf 6272631656766815633428) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3260743) (lf 90170691190816) (lf 1122313)) (node (lf 12148121765) (lf 1053952273296474184) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595545776) (lf 1035951066443415580) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564843680) (lf 8043744292016778559552) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 14026940553) (lf 116557292929035) (lf 1044946176573243466) (lf 14026940553)) (node (lf 3020201997) (lf 1117019159478976523) (lf 3020201997) (lf 3020201997)) (node (lf 58829979623499) (lf 954857686519414828) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830516477995) (lf 1053958868554301524) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 118209782145171) (lf 7516422155) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856932) (lf 837753101091291160) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085573321) (lf 8486457135990288580660) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161192) (lf 5682263784414951669772) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12819112095) (lf 837769590141796363) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276715) (lf 1035926877187244060) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 8634058111277509328950) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 111060607123476) (lf 3293463) (lf 3293463)))) (node (node (node (lf 352267) (lf 3424599) (lf 96768029491236) (lf 352267)) (node (lf 11879637157) (lf 963886877550231636) (lf 11879637157) (lf 11879637157)) (node (lf 15235375299) (lf 8264952087519248678956) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 8633995070778330677320) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161207443) (lf 900803497418096664) (lf 114362497499206) (lf 14161207443)) (node (lf 3154468903) (lf 900803493189877784) (lf 3154468903) (lf 3154468903)) (node (lf 5436448843) (lf 1053936878321745964) (lf 5436448843) (lf 5436448843)) (node (lf 1957999) (lf 9150593986731289870426) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 918828891312324652) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579116744491030) (lf 9150485864056349065240) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107586627) (lf 9150593965840568942644) (lf 6107586627) (lf 6107586627)) (node (lf 16577847519) (lf 7010483400919983849484) (lf 16577847519) (lf 16577847519))) (node (node (lf 53330676293657) (lf 1053942377691824182) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356244535) (lf 864793387331960860) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 7527172404258653405242) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 909828289865531414) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 8560145016600784257046) (lf 548869)) (node (lf 106113677910169) (lf 1116992772475125814) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576148527) (lf 981886979388424220) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 9150485882748046737466) (lf 1826911) (lf 1826911))) (node (node (lf 1663115) (lf 3391835) (lf 8781541981979301953572) (lf 1663115)) (node (lf 15637815463) (lf 1035944471588290644) (lf 15637815463) (lf 15637815463)) (node (lf 11953832472922519257092) (lf 6863008545114027376684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1900708) (lf 8634031099575349706824) (lf 1900708) (lf 1900708))) (node (node (lf 29138736029715) (lf 963853892201398296) (lf 127557308317776) (lf 29138736029715)) (node (lf 7449600047) (lf 1053925882802176024) (lf 7449600047) (lf 7449600047)) (node (lf 5436448837) (lf 7822239241346715402292) (lf 5436448837) (lf 5436448837)) (node (lf 16040943823) (lf 1117012562409291866) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520954912905) (lf 981879282806915083) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091763) (lf 8486457120597125791768) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916691) (lf 1116991671688364084) (lf 14295916691) (lf 14295916691)) (node (lf 140753999085758) (lf 93467883945996) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1597603) (lf 3424565) (lf 7010483408616565243930) (lf 1597603)) (node (lf 2886000675) (lf 102262098051083) (lf 2886000675) (lf 2886000675)) (node (lf 12819325087) (lf 1008916274136809500) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162911) (lf 9150566947541339553850) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1695889) (lf 3506535) (lf 909828291207708714) (lf 1695889)) (node (lf 1044936280432230536) (lf 117657073221718) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 127008023109831) (lf 7379562415175108132908) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 9150539935839179931724) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117108257235091) (lf 94560953008139) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161333678096) (lf 7084360455804573614104) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989319) (lf 837768494254080052) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 828747002958528520) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 837768496066019380) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 8634112137980363456536) (lf 12416639157) (lf 12416639157)) (node (lf 14295908500) (lf 8633941017687197483062) (lf 14295908500) (lf 14295908500)) (node (lf 3318163) (lf 82473304375316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 855785094605422618) (lf 11074183301)) (node (lf 11611185315) (lf 1116998270033264704) (lf 11611185315) (lf 11611185315)) (node (lf 106115691323553) (lf 1117009263874179100) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556703776) (lf 8043699256020504772672) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 2214731785) (lf 3506553) (lf 936853188446388286) (lf 2214731785)) (node (lf 8633913991695816810634) (lf 1053965467167572064) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729796874249) (lf 7822338316140471222316) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 963886876006727764) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832446984211) (lf 117657073008668) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282405043) (lf 8486322012608304431128) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 8633977045384704884788) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 104462731952136) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 1035926879402246196) (lf 2214846487) (lf 2214846487)) (node (lf 16711622809) (lf 94565516541980) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553951430) (lf 8486457137089800208438) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260687) (lf 7010528441314304147476) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 855785095008075808) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 954875280248963148) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 126451354222620) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 8634058116775067467840) (lf 6913024035) (lf 6913024035))) (node (node (lf 1543675923) (lf 83571943637016) (lf 1071984267011932264) (lf 1543675923)) (node (lf 103915728511141) (lf 128652189499498) (lf 103915728511141) (lf 103915728511141)) (node (lf 129206509478091) (lf 9150548925446248644652) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139978) (lf 981902374027870294) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7896026205551489900678) (lf 810742494416699403) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 7896071238244798824472) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229322191048) (lf 8486466143189543338036) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754200477928) (lf 5682272791614206427148) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12819095703) (lf 918834388602028086) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 864791188308672540) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 9150593966940080570422) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 828747003898052630) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 8560181045397803286550) (lf 1106053)) (node (lf 123705863905425) (lf 954865384644313146) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691405495) (lf 1116994970222805020) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690001999) (lf 918836586081779770) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 81000834017446539126980612) (lf 3211615) (lf 891813892429758502) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 116555749425159) (lf 11879620745) (lf 11879620745)) (node (lf 47834058006599) (lf 7822239236948668891180) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808365607) (lf 8634040106774604464200) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 15944596496389) (lf 1008889888475185176) (lf 15944596496389) (lf 15944596496389)) (node (lf 11745452199) (lf 6715389545532692463640) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301325) (lf 8633895980591412068404) (lf 121510062301325) (lf 121510062301325)) (node (lf 1076488969238724782) (lf 1117015860944175200) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 828750302635278484) (lf 1053936877918584843) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015777091735) (lf 8265105198911463276568) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 8043618185729653817398) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 12349177868) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 6272640667264605274138) (lf 2483101701)) (node (lf 11476967587) (lf 900825487650652224) (lf 11476967587) (lf 11476967587)) (node (lf 1581121) (lf 1117002666804314140) (lf 1581121) (lf 1581121)) (node (lf 14967070935) (lf 9150593969139103825978) (lf 14967070935) (lf 14967070935))) (node (node (lf 1302663) (lf 3482023) (lf 8781541985277836836906) (lf 1302663)) (node (lf 58827831877675) (lf 1035947770123173978) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489772093574) (lf 8043645201829859950636) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266164902) (lf 8634058123372137234508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136316053) (lf 98965375057948) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460909) (lf 7896017195049270280216) (lf 12953460909) (lf 12953460909)) (node (lf 14027448519) (lf 7896071253637961613364) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 8560009900915381501960) (lf 2023635) (lf 2023635))) (node (node (lf 981886983751221386) (lf 900818890580885556) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136902151184567) (lf 1116976278525575192) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641470535) (lf 8043681236124437119030) (lf 52232641470535) (lf 52232641470535)) (node (lf 3383707) (lf 828747003763834900) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3522881) (lf 104463939911706) (lf 188423)) (node (lf 12148121765) (lf 954873077803057163) (lf 12148121765) (lf 12148121765)) (node (lf 106115557171361) (lf 117655261069340) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025113761) (lf 7896161332227578953792) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 5436088337) (lf 3416479) (lf 114361557975108) (lf 5436088337)) (node (lf 26941055131685) (lf 1117015861950873696) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249747592) (lf 918828889500385324) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016073) (lf 9150566961834990714964) (lf 16712016073) (lf 16712016073))) (node (node (lf 84023517546408279848181766) (lf 126452897726492) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550856883) (lf 7084387477402337886232) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192777) (lf 8265060178308352278580) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023655) (lf 8191246156226359771144) (lf 2023655) (lf 2023655))) (node (node (lf 4228112411) (lf 98963563118599) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629418) (lf 864790088797028380) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568553853078) (lf 8043744286519220420662) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195157) (lf 855785094202769428) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110511187435657) (lf 3375445) (lf 1044936279357980704) (lf 110511187435657)) (node (lf 12282290339) (lf 1035940071326973963) (lf 12282290339) (lf 12282290339)) (node (lf 5570617411) (lf 6715425585324827770924) (lf 5570617411) (lf 5570617411)) (node (lf 1925347) (lf 8634085138372831739968) (lf 1925347) (lf 1925347))) (node (node (lf 5570224147) (lf 810731504870522904) (lf 13288128580) (lf 5570224147)) (node (lf 792728653582860428) (lf 136347495825419) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314768067) (lf 9150566939844758159404) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 1035945569556414550) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 13745439023113) (lf 819749699509993516) (lf 13745439023113) (lf 13745439023113)) (node (lf 828761849185206420) (lf 864774698855563288) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008921229322158224) (lf 8265123228703135580212) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105565) (lf 6272586616372495335436) (lf 2105565) (lf 2105565))) (node (node (lf 53328528793629) (lf 981884783653765174) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685107381) (lf 963870381587218460) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 9150639002936354357302) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 90170020102166) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 127553416003606) (lf 1597573)) (node (lf 1008894837821472912) (lf 981886979388424203) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691372703) (lf 1008911876090232860) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 8634031091878768312378) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 918813498284261508) (lf 3375457) (lf 999900283486847014) (lf 918813498284261508)) (node (lf 15637717129) (lf 1117009265149542484) (lf 15637717129) (lf 15637717129)) (node (lf 98530627489893313900199942) (lf 819749697698054188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 9150566955237920948296) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 29139004465157) (lf 1035911484024225803) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452263) (lf 7822194189957278826520) (lf 16040452263) (lf 16040452263)) (node (lf 120960038027404) (lf 7379535397975390371892) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584161873) (lf 1117021358502314090) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269787) (lf 1116987274648551468) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 8265123213309972791320) (lf 105015642742935) (lf 105015642742935)) (node (lf 46734814781461) (lf 837769593765707830) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018049) (lf 108861046964236) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 6494019610548032061466) (lf 4630618117)) (node (lf 12013887651) (lf 963875882433953856) (lf 12013887651) (lf 12013887651)) (node (lf 1441187619047604256) (lf 1053954470104891420) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967038111) (lf 9150639005135377612858) (lf 14967038111) (lf 14967038111))) (node (node (lf 1695903) (lf 3473779) (lf 891813893100847152) (lf 1695903)) (node (lf 102816082665643) (lf 1053962166686400523) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259987013) (lf 9150449846254446313516) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 1008918474234003532) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 954862087250813074) (lf 105562444922908) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 864788446912544912) (lf 8633886957998994522136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972619) (lf 8633941016587685855284) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 8191102041038283653128) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 954862082686615563) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 864785690750451740) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 900819988549009462) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260681) (lf 828750302298767380) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3227973) (lf 7453376403172240179226) (lf 1237127)) (node (lf 1482917) (lf 1008916276754251848) (lf 1482917) (lf 1482917)) (node (lf 141300197695649) (lf 1053962166686400540) (lf 141300197695649) (lf 141300197695649)) (node (lf 1013431976714698912) (lf 8634031095177303195712) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11879456909) (lf 98965106622475) (lf 999907981276201030) (lf 11879456909)) (node (lf 26941055082509) (lf 126451354222603) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 8265096202707324796972) (lf 1663051) (lf 1663051)) (node (lf 7181459499) (lf 9150593983432754987092) (lf 7181459499) (lf 7181459499))) (node (node (lf 100615985504407) (lf 128649974218763) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824083) (lf 8043618169236979400728) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 7896161325630509187124) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 127552476479496) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858207) (lf 1116991672695062580) (lf 6375858207) (lf 6375858207)) (node (lf 11584834533905444192282) (lf 963869282075574300) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224275530) (lf 9150548930943806783542) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 104463537258516) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3539285) (lf 122056528871456) (lf 1138699)) (node (lf 127005875298467) (lf 112157702848523) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161600707) (lf 7822230229749414133804) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 9150639008433912496192) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161191059) (lf 837753102634795032) (lf 15570108484) (lf 14161191059)) (node (lf 3288719403) (lf 819738698689249304) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478159274122) (lf 8634112148975479734316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 925773) (lf 8486511200076538052698) (lf 925773) (lf 925773))) (node (node (lf 1261021641035644936) (lf 864785695783780396) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638307680295) (lf 8265042148516679974936) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603027) (lf 9150566944242804670516) (lf 6107603027) (lf 6107603027)) (node (lf 17249001695) (lf 84671790792716) (lf 17249001695) (lf 17249001695))) (node (node (lf 53328528777233) (lf 1053942375476805639) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058221) (lf 1053942375476805660) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 8265006138411358617658) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 828759098526138390) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 6051252716781923729434) (lf 1597575)) (node (lf 1008911880453030032) (lf 1035930175722176523) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015911309487) (lf 1116998268757737500) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195727) (lf 8634040099078023069754) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1187979) (lf 3514795) (lf 114360350015526) (lf 1187979)) (node (lf 828759099600830600) (lf 1035945568885194763) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 118211393167559) (lf 8264979109117012951084) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777095) (lf 1117002666804641864) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83417800140907063963435012) (lf 83570400100363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416605713) (lf 774702706307989528) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376005711) (lf 8043618184630142189620) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 81372987424776) (lf 974947) (lf 974947))) (node (node (lf 50031738707987) (lf 819754091852234763) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 8486511163792654336024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531270608053633044) (lf 7822284278442500816950) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 5903633724897170210836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 93468823470106) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 1053947873035026443) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691421857) (lf 1008922871206674460) (lf 106115691421857) (lf 106115691421857)) (node (lf 193520556818512) (lf 8633977051981774651456) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1140957193) (lf 3408249) (lf 114361021104176) (lf 1140957193)) (node (lf 129205167055019) (lf 1117012563415990362) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259986953) (lf 8265042159511796252716) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 1053954470507790412) (lf 15638257865) (lf 15638257865))) (node (node (lf 1237015) (lf 116557292929052) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 7527091320773662916632) (lf 3557187619) (lf 3557187619)) (node (lf 16040845519) (lf 7822320306140008218676) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 891813890416492552) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305635340) (lf 981883680853491723) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 136901614280857) (lf 963864884028997660) (lf 136901614280857) (lf 136901614280857)) (node (lf 12618104422856248573974) (lf 918834387058524214) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244301) (lf 90169885884436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852209157) (lf 3293511) (lf 828753601639006240) (lf 40133852209157)) (node (lf 11611185285) (lf 109960223391816) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545760) (lf 1053965465221333020) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214430625952) (lf 8634040102376557953088) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 11879587985) (lf 117656804573195) (lf 13960151120) (lf 11879587985)) (node (lf 103915728511147) (lf 1117019160754192486) (lf 103915728511147) (lf 103915728511147)) (node (lf 50033081278531) (lf 9150539918246993887276) (lf 50033081278531) (lf 50033081278531)) (node (lf 13355938164155175485482) (lf 9150639019429028773972) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 118209782210711) (lf 9329049628) (lf 118209782210711) (lf 118209782210711)) (node (lf 169328347856916) (lf 9150422813661565763608) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085556937) (lf 8634031088580233429044) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161192) (lf 6272559594774731063308) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14966595743) (lf 837769595577647158) (lf 14966595743) (lf 14966595743)) (node (lf 105015911211163) (lf 1053941275965161500) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 981884781841825846) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 114359142055956) (lf 3326231) (lf 3326231)))) (node (node (node (lf 614411) (lf 3473751) (lf 891813892295540772) (lf 614411)) (node (lf 12416508069) (lf 981901276059746388) (lf 12416508069) (lf 12416508069)) (node (lf 1017928978064261315) (lf 8486313016404165951532) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15638225061) (lf 918844282663174216) (lf 15638225061) (lf 15638225061))) (node (node (lf 12013756563) (lf 918817895927611416) (lf 122059079008326) (lf 12013756563)) (node (lf 4228243499) (lf 954846689523630104) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 9150638997438796218412) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 8634112174264247173210) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84122774184073) (lf 954857688062918700) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 8633995044390051610648) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586579) (lf 8634112153373526245428) (lf 6107586579) (lf 6107586579)) (node (lf 16577847487) (lf 87970325725196) (lf 16577847487) (lf 16577847487))) (node (node (lf 53330676293649) (lf 100064618741814) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244527) (lf 900822184887795740) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 7822320309438543102010) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 936849887629803542) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286727) (lf 3309861) (lf 10066886678) (lf 286727)) (node (lf 123705863954585) (lf 864793387331960843) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732417495893935505438) (lf 1008908577555300380) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034775) (lf 7822338323837052616762) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1155085) (lf 3440987) (lf 114360215797796) (lf 1155085)) (node (lf 15637880999) (lf 1035944469373550603) (lf 15637880999) (lf 15637880999)) (node (lf 1630279) (lf 7084369473998944649260) (lf 1630279) (lf 1630279)) (node (lf 57731273482279) (lf 954873079682203720) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 29139004465171) (lf 981868290710913048) (lf 130855843250256) (lf 29139004465171)) (node (lf 11879702699) (lf 83570400133144) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 7896026217641687826484) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 1035951067114553440) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715631349909) (lf 981879286095626284) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107957927) (lf 8634031073187070640152) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698602707) (lf 7084387493895012302902) (lf 14698602707) (lf 14698602707)) (node (lf 140753998954686) (lf 96766418878476) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 87971265249306) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 102263910432826) (lf 3422871587) (lf 3422871587)) (node (lf 12819292335) (lf 1035937872303685660) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 8486511182484352008250) (lf 15101321423) (lf 15101321423))) (node (node (lf 1302667) (lf 3391851) (lf 12349423658) (lf 1302667)) (node (lf 1400875) (lf 1117010364392734806) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 7527136367765052981292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 963882477960216652) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136283283) (lf 94567328481308) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 7379508360984463310872) (lf 11879702701) (lf 11879702701)) (node (lf 7449731143) (lf 9150422829054728552500) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 84671522357256) (lf 679987) (lf 679987))) (node (node (lf 837756402512576650) (lf 864790093561856052) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 101717107974297) (lf 1035911484695953432) (lf 101717107974297) (lf 101717107974297)) (node (lf 120960574963860) (lf 864791191529979958) (lf 120960574963860) (lf 120960574963860)) (node (lf 3449251) (lf 6051225691885624573972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 738671712145571973) (lf 3408193) (lf 891813891624452122) (lf 738671712145571973)) (node (lf 1351843) (lf 918844284206678088) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 981902372551442460) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212113) (lf 8265060184905422045248) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 3288473609) (lf 3539321) (lf 12752191550) (lf 3288473609)) (node (lf 8633913990596238000266) (lf 1053965465221333003) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101532530700077023240) (lf 8043699245025388494892) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16712016073) (lf 9150548947436481200212) (lf 16712016073) (lf 16712016073))) (node (node (lf 47832447049751) (lf 119855827861532) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550840499) (lf 8633895965198249279512) (lf 12550840499) (lf 12550840499)) (node (lf 53331750395977) (lf 900818889037381684) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 8191210127429340741640) (lf 2040055) (lf 2040055))) (node (node (lf 4228128799) (lf 1035926877187244043) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433594008) (lf 1116987273641295900) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 999917328870719638) (lf 8634031089679745056822) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293455) (lf 93468420816916) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205143287027277830) (lf 3359055) (lf 891813892027105312) (lf 9740205143287027277830)) (node (lf 10846928735012479320070) (lf 954875276826345483) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033730115) (lf 128650377510940) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 981890279399964736) (lf 7181459523) (lf 7181459523))) (node (node (lf 1812111379) (lf 83572212072472) (lf 12751241278) (lf 1812111379)) (node (lf 103915728511117) (lf 1117021358502264843) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410282221763) (lf 8265123224305089069100) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139946) (lf 9150566962934502342742) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7896026205551422750854) (lf 810742500255236140) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 8043645190834743672856) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265082710607389065360) (lf 8634040095779488186420) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315186360) (lf 82472767504396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14966579351) (lf 954863185621057590) (lf 14966579351) (lf 14966579351)) (node (lf 846779546229620890) (lf 900819985864507420) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 8634112154473037873206) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 7305604289999667413014) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 8781541974282720559126) (lf 1138821)) (node (lf 123708011454617) (lf 954865381221548043) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405471) (lf 900825483422728220) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001951) (lf 7896161328929044070458) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 112711552868493) (lf 3277151) (lf 909828290939273254) (lf 112711552868493)) (node (lf 15637815461) (lf 116557293158484) (lf 15637815461) (lf 15637815461)) (node (lf 56630151028807) (lf 7896026213243641315372) (lf 56630151028807) (lf 56630151028807)) (node (lf 56631493189671) (lf 963880278936961096) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 29139004497941) (lf 1008889885857349643) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 6862963498122637312024) (lf 12819226795) (lf 12819226795)) (node (lf 120960239378634) (lf 819754095744565300) (lf 120960239378634) (lf 120960239378634)) (node (lf 7584210993) (lf 1053968764158951526) (lf 7584210993) (lf 7584210993))) (node (node (lf 828746454143238280) (lf 1053936880133685292) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669463) (lf 8634040080386325397528) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569875) (lf 8264979114614571089974) (lf 14698569875) (lf 14698569875)) (node (lf 2105569) (lf 104463000387596) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 828753601236353050) (lf 4630585349)) (node (lf 12013838499) (lf 900825487919087680) (lf 12013838499) (lf 12013838499)) (node (lf 35738356162593) (lf 963882476215304220) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 8634112156672061128762) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433735) (lf 3359091) (lf 111062083518506) (lf 1433735)) (node (lf 58827831861283) (lf 1035947767908483083) (lf 58827831861283) (lf 58827831861283)) (node (lf 8486466157489704943750) (lf 8265006130714777223212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 981896876469731404) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283269) (lf 100064618266652) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 8043591147639215128600) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 8043645206227906461748) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 90169080578056) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 918833289090400308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639129) (lf 810742494416699420) (lf 12416639129) (lf 12416639129)) (node (lf 52232641470487) (lf 8265042165009354391606) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178761) (lf 7010456383720266088468) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3547567) (lf 8191210137324945391642) (lf 319495)) (node (lf 11611185285) (lf 963880280480464968) (lf 11611185285) (lf 11611185285)) (node (lf 106115557105825) (lf 1117010363385823260) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709890896033) (lf 8043735284817523802176) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5436219409) (lf 3383707) (lf 1507396) (lf 5436219409)) (node (lf 26941055131661) (lf 1117015862219309152) (lf 26941055131661) (lf 26941055131661)) (node (lf 127556839325832) (lf 9150503889449974857772) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 8486511196778003169364) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546408279781031942) (lf 126450682527755) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 7527109335172172431384) (lf 12282388643) (lf 12282388643)) (node (lf 53331750363153) (lf 8633995059783214399540) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023639) (lf 111059801817096) (lf 2023639) (lf 2023639))) (node (node (lf 6375596059) (lf 98965107114036) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814629402) (lf 900818886352863260) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076798001593970114710) (lf 8486466144289054965814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227925) (lf 891813891221798932) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13490069641) (lf 3391829) (lf 10737975328) (lf 13490069641)) (node (lf 12282355879) (lf 1053954470104891403) (lf 12282355879) (lf 12282355879)) (node (lf 6644359235) (lf 7084360466799689891884) (lf 6644359235) (lf 6644359235)) (node (lf 1859779) (lf 1008911877164236864) (lf 1859779) (lf 1859779))) (node (node (lf 10134659219) (lf 810731505138958360) (lf 1071965570347876420) (lf 10134659219)) (node (lf 846773498580123788) (lf 136348770959472) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8043708269824413548682) (lf 8634085127377715462188) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 925803) (lf 1053959968065929302) (lf 925803) (lf 925803))) (node (node (lf 18143619768329) (lf 837764092583575559) (lf 18143619768329) (lf 18143619768329)) (node (lf 846776247694688404) (lf 9150449835259330035736) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008921229187940496) (lf 8486484157588052852788) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105533) (lf 828747003226963980) (lf 2105533) (lf 2105533))) (node (node (lf 53330676293663) (lf 1008906381149601846) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685107373) (lf 981884780365135900) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 1116992771199991862) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 130851950936086) (lf 1138823)) (node (lf 1008911880453079192) (lf 1008908580172857402) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575607) (lf 1035933474257109020) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393488019486) (lf 954865383100809274) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 918828891648401546) (lf 3408225) (lf 1044936279760633894) (lf 918828891648401546)) (node (lf 15637881009) (lf 981902375571374166) (lf 15637881009) (lf 15637881009)) (node (lf 98531217785703672605851654) (lf 9150404810258172526636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 9150593976835685220424) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46731190509573) (lf 1053925882802143243) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040583343) (lf 8043555118842196099096) (lf 16040583343) (lf 16040583343)) (node (lf 120960239378572) (lf 7527109350565335220276) (lf 120960239378572) (lf 120960239378572)) (node (lf 7584161841) (lf 76974940848136) (lf 7584161841) (lf 7584161841))) (node (node (lf 50029859676187) (lf 1116987273641295883) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802505322647) (lf 8634058094784834912280) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681647172) (lf 9150422830154240180278) (lf 186922681647172) (lf 186922681647172)) (node (lf 17248821441) (lf 8191264172823892541452) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 828755800259641370) (lf 2483200005)) (node (lf 15235113123) (lf 981890281211904064) (lf 15235113123) (lf 15235113123)) (node (lf 175926222913568) (lf 112157702848540) (lf 175926222913568) (lf 175926222913568)) (node (lf 8265145767599913156766) (lf 1116994970223247418) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695919) (lf 3506547) (lf 12349472816) (lf 1695919)) (node (lf 102815948431523) (lf 1053962168901124186) (lf 102815948431523) (lf 102815948431523)) (node (lf 40136939708425) (lf 7822320301741961707564) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 9150593979034708475980) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822230218758660702340) (lf 109960223064092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 810731503327019032) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 864790092018352180) (lf 16040714443) (lf 16040714443)) (node (lf 135255098540210) (lf 828759097586614280) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888187405) (lf 954862086377865268) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288703129) (lf 900814488306286620) (lf 106115288703129) (lf 106115288703129)) (node (lf 12618104422856248672326) (lf 9150485880549023481910) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293449) (lf 7010483405318030360596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3211591) (lf 108861986488346) (lf 1368199)) (node (lf 1351813) (lf 1035937874518523976) (lf 1351813) (lf 1351813)) (node (lf 141300197630113) (lf 119854284357660) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564941984) (lf 954868681635692608) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14026940557) (lf 102263641554955) (lf 1071965575314260038) (lf 14026940557)) (node (lf 3288703013) (lf 126453166243942) (lf 3288703013) (lf 3288703013)) (node (lf 50033081294923) (lf 8486457131592242069548) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 1035944470044786772) (lf 7181262891) (lf 7181262891))) (node (node (lf 118208171548823) (lf 128652189450268) (lf 118208171548823) (lf 118208171548823)) (node (lf 6863008549520194945170) (lf 8486340027006813945880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 8043735278220454035508) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577650871) (lf 8781650052977196253192) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805829787) (lf 1116991672963498036) (lf 10805829787) (lf 10805829787)) (node (lf 105016045559979) (lf 981883680853491740) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275482) (lf 8265123229802647207990) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 9932668948) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3359063) (lf 127554087092256) (lf 106507)) (node (lf 127005875364007) (lf 112159515082828) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235342531) (lf 7896017206044386557996) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1116998268758130752) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403111059) (lf 837753102903230488) (lf 15972810820) (lf 10403111059)) (node (lf 3288719399) (lf 837753097467166744) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 1035922479812231212) (lf 1679437) (lf 1679437)) (node (lf 925741) (lf 8634085152666482901082) (lf 925741) (lf 925741))) (node (node (lf 1261025489527685128) (lf 900814492534374444) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 30239992635415) (lf 8486403077401597247512) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 8634085131775761973300) (lf 6107619411) (lf 6107619411)) (node (lf 17248936159) (lf 6272613637970259607564) (lf 17248936159) (lf 17248936159))) (node (node (lf 53330676293661) (lf 1053942377423388726) (lf 53330676293661) (lf 53330676293661)) (node (lf 864795044787683500) (lf 100063074762780) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15101305051) (lf 864793390553235514) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 96767089967126) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 6272613645666841002010) (lf 1204363)) (node (lf 2617548835) (lf 1053944574500093963) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309471) (lf 918844280247222300) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321435) (lf 963872582355566650) (lf 15101321435) (lf 15101321435))) (node (node (lf 1187975) (lf 3539297) (lf 122056931524646) (lf 1187975)) (node (lf 1044936280432230564) (lf 1053959967663112203) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 127008023060679) (lf 8633913990591875072044) (lf 127008023060679) (lf 127008023060679)) (node (lf 127008828350631) (lf 8265096220299510841420) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 83418980732527781374738436) (lf 1116976279532273688) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 9150359763266782461976) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 8264979113515059462196) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 828744803935240200) (lf 974931) (lf 974931))) (node (node (lf 85232590831888008332066826) (lf 819754097556504628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 8634085116382599184408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 186922681532436) (lf 7896071254737473241142) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227907) (lf 6272568606372032331796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 8560054946807259938842) (lf 10000343173)) (node (lf 1315079681447600162) (lf 105560632983563) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 106115691389105) (lf 1035944469373550620) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818464) (lf 900825486107148352) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 2214731789) (lf 3424633) (lf 127555160834096) (lf 2214731789)) (node (lf 129205167022243) (lf 1117012563684425818) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729796874309) (lf 8633977040986658373676) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908967) (lf 9150639015030982262860) (lf 1908967) (lf 1908967))) (node (node (lf 30238247673875) (lf 116553869918219) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187603) (lf 7822239225953552613400) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 8043681235024925491252) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 936849886690279432) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279038238836817932) (lf 981883684142137396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526425) (lf 981879282806915100) (lf 12953526425) (lf 12953526425)) (node (lf 122609976631495) (lf 7896161326730020814902) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 6272640663966070390804) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9739988966106397196292) (lf 3457353) (lf 91270202834976) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 109960491827272) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595480224) (lf 123152819290140) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859683) (lf 963875880890449984) (lf 1859683) (lf 1859683))) (node (node (lf 14027071633) (lf 119855827861515) (lf 1071971072872398928) (lf 14027071633)) (node (lf 103915460059301) (lf 128650377510919) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829979639883) (lf 8265105209906579554348) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 1117009263874408532) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6715326495144419672198) (lf 136348502523932) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387137825643986964) (lf 7379562404179991855128) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 114912724066449) (lf 954862084565925940) (lf 114912724066449) (lf 114912724066449)) (node (lf 25233924214) (lf 828743704692031500) (lf 25233924214) (lf 25233924214))) (node (node (lf 10671579287) (lf 864791193073483830) (lf 10671579287) (lf 10671579287)) (node (lf 102816351084699) (lf 98963563118620) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 9150566945342316298294) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408153) (lf 127553281785876) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155211) (lf 3490135) (lf 12349374500) (lf 1155211)) (node (lf 11208532105) (lf 1008922871206674439) (lf 11208532105) (lf 11208532105)) (node (lf 46734143692867) (lf 8633886968994110799916) (lf 46734143692867) (lf 46734143692867)) (node (lf 1900770) (lf 9150503904843137646664) (lf 1900770) (lf 1900770))) (node (node (lf 14161240211) (lf 918817896196046872) (lf 127556637229126) (lf 14161240211)) (node (lf 7449468971) (lf 981868287690506264) (lf 7449468971) (lf 7449468971)) (node (lf 5167996997) (lf 1116987273641852972) (lf 5167996997) (lf 5167996997)) (node (lf 61030076833871) (lf 1035947768579670106) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 101715094462613) (lf 954857684640038923) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578646) (lf 918817894384107544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430150867) (lf 1035926877858742324) (lf 14430150867) (lf 14430150867)) (node (lf 16577716415) (lf 90169349013516) (lf 16577716415) (lf 16577716415))) (node (node (lf 87045020344130017658339344) (lf 100063074762763) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244511) (lf 918836583665713180) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 8265042167208377647162) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 12349259798) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p32980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ba277c08509dd026603f809889e30214278427980ae09e2164c08305910b0604182c08587020c16151238106448a163c083058d12a602c84a882bf01540af416580aa05920b3c05502cd01ce0298072812b01fc04a409380fe024a04bc07f012d058e02a816282c301540b05119810244620d4c0810351069e04081a6835b02040d644ab80b212aa256c0590959129e02c84a6a27f11cc89f510d80ae4432919c78f0ee548c618b91faa45f01540ec818302bd203e90b805e82f7076402a817b101d48b633c8026a3d7031c8f5521188aa1dca8f1c7490ec920568f18814a397073402783792421423e420840a895f01642574ffb81be15a2420c891108120363b6877108b5118618081cd0796472c205880d117220f222cc4610ede1162432d08f06f23fea004c1d10011204642188648fcf23243f347a380161e8c408522b8cae15b23e2c49f0b9509a6027826881371f1404d522981c2489e29780b88f871f0c046432b865602e23e8c8a90fa121861d7839a8f83026c3e088cb10c113ce04284f2a44b037410a481f8136207c0a544f5810a13d2911c37900114886014808c800b031c292868b0009487e43485548f931f2404d4005897a012c00247bf8f7e026a8e6d1cd04d122c646688b10e514876025921c80cf012c033521d805a017a8f3c16f018a0bdc00451d580964742004c04b23ce224440882670012000c8ea51e780961edc3ed91e6907f22a441f47e98fae1fa28ebc00b0136475c3ce4855917221523e1c7c30135486e3e0809aa433483421b5217a3e607fa90ac04b017a022403092138f661ef2908c0e90291483e2bb86070bad0ac603d82b0906b233441a520d917e2122905d209166a35740888bdca41348240878113188148265c3811916091e8e44887a2a40f15d48de47a98f5221ca8cac56f0c7d221646688849067465441948bf918222fa3e3c7c7013521be466886ea40b05ac1ae520386760d72422c431108a20ca900d1ab06b547fe19d835aa3fb20cc46788bb0eb947ee29880b88f4303443d051f980aa07941c6815ea3e30cec8f851f78566026c8eb88149027232440951f5917220328f9c7f90f6722e43d951eb809e47aa8f8c35b23160f3a8f7c8cf106547b68d5875ca3d700ac02f51e9867646b68d6875c8f77232c3dd51c7a38e0c8a42cc8cb10291f0e3df88c90f711e8603f803d01251e6e3e1809a800b026c3df87c30f361e843d78859000a018a42ec811112221728f3c05f000205228f2c7bb23c7232c40d51e1810a477e29580b88faf22e43eb481f8fae22e43e147a58f4a207a002c005092d1f4e46487d2a3bb013401680c502de474602f91c5813647143d747eb91521faa404d1d11011476e0e58148a3b3232440451d791961f020d5c0810355203e077815e8fb31f64454880ea3ab052402f91d38fa6474646487ae8f9b232c3e642c581060b1289ec0852279473e3d28810914f233445351cd9022026c3d287c6858b0c3c16251cb844a099a8e4c321238f026c40c91c591921efa8e1c6ef19fd06be04081aea383153435c9158906318042d047ab8f5620c28c5d18b106546fe2a6863ca37b16648ddc8730ebe1ea63d488c4a373082c05c51b780d606428dac1f30c7d46ce39d86b70eb546c60cc81baa35f21cc19d87a9104e0d728b9d173106546b61ae91ab917a208e466882290ef22f43af47a7917e1e9c42484308f5b21dc3d688bb0ebd46a62b98598a34f1d0424885b6a34b040c1ae51a38e4e0d728d0c231004d21163d68844a33f21c42cc519d91361ea48cdc84b086546662ba85d6a32f07ec21951958f5a2114219519388660dfc8c8c8451057233c415518f83ee10ca8c6c5770bad46161f69184904b209421987a71091462e4678820a30b0ee48c2518986720d728c3c07109a146161a3812d06d5460e2fd8772a303050c1bf517f87821da2459c8b30e5145f63f98871918221c2441c883119e1fba8bdc7470f091f8e3d487e2a2f321b48bbc8cf110545d64419173919e22ea8b8c7a7105e0dfa8b7c86d22db233c43b516b87c60f941a982c2a2d31fcc8b3c8c11049459611b83110585458e3a281430b71458618782c0a2bf0c34161515d8c02143a8adc5fb09d6143a8acc75b22af18f42b7c8bf118222622b2c565014a15ba8aac5730b2d454e1f183e7010608b418782c285bf08b416f82c0a2a310441f145cd88e617328a7c0850a6611cc27a44b99ea212e47a5514d87de0f9a3b5c7470ed5452e3c8914987e61dca8a3c0a5016a08528a2c8a90fb1450e1f6834706d1450605580b1004d08c611782310e6d44fe02c8533094d44f629a84f4a27733fc1f78e368a2717fc28951398e561cc42e4513783ba18da89ac5ff0a2d087604f80ad0431085e10e80a1042d44ce65a83ef1bf144c63a38768a25f1934896c52f0ad944ae22780dd06691736042853309dd171e2e6872d0b8d1946328864f0ee5192e32586470ee544a612a8684a24f077410982150f2e19243b9512584be092c013512384660b02890c5ff0ee5447e39a872d075e09c41cf511d89b6176a2adc55b0ac602e288dc73d0ebd446607f81a8a22f1cfc3af51158b06161401351138ebe1c841ad5111a2221bcc12a8d80a223094412a8c80a21f0d041fd83cca21b08cc1868278a217181c884c5770ba93ade2a4854d1d6d) (ReplayFast.packedGroup 6 0x5642e44a6d866e0d7251dc07109a528768cf88868eeb225c44c886f117e166438f875e87ab0f543c88a3b0f1e2b0c3ba88390fea4a424c5c4eb0a2920ee952835c8eef19c433780268eeb0f543c78ac30eee231444d883b0eea2abc3028ad50c7a14fc2a58a6d22b64a8a3bbc3d50f1a2b6c41d8775155e18b488d8a9c8eeb0f5441d87750eee2b5403c807b25321bdc377898b15a219b439b86e7066e0aec950483b943a22f441d4a1d87aa1e3c561879114761fc494849f389d2009a41dc83b155e4a641ea878d15b62b543b7911713e61d4494e873725662874210878b07c21b8495152b380f201ec1e992a58e421d7a94ec07900f60cdc1a692a0a5330f543c78ac30f2228ec03c807d0ae2176c44587f7252120ee1ea878d15b61e3c5618791147620ec56892990b0e2a7439e929d0fe64a4294ec3d50f1a4a2456d529987aa2b543b6929d0bd9253e2c085ec90771bbc56a43d5a54a2b544a7888b10760f5456185ff0dee262c3b9807900f60fbc1fa9298a56307ac32b52af87de1dca955c73d0ebe2a1e9068432938f0c5c386494f95aa0f54561894f138e2abc9558a86a55b04640df52ab95aa0f54561861f0dee1bbc4c58ad109d61dcc2f885ed07de497439681e10f0d4a8e3778ad0a53b13ac543c6f514d9271e1ea8ac3129e01e403e92850bb62a1c2b885a0929f01e403e85f70bfa271a1eac07900fa4a8c1ea883911124a721eac94f254601e403e83d514764a3c3f79177253b2b5437a8a6d0bf618044e3caaf250a2a1a48ac3f908650f5695183d500f201f494e87870c0a24543f791770bb22abc2fd92a4922b1dc403c8077037e06f40f581f308ba24541db89c702322a1c30092a594da1bd456a52a3a54a28744a7807900f61dcc951898b07ea452c4e38a3b06764a3c1e992a9a3de1fba952c77307de4a92953c2bb0dcd4a964c592a38dee2b52950c3d314394a7e3368680a53b01e403d83f907a2104450e529b85760f8294cca1d138e4a5e19d83d2a52b08b41615293865a116a947c07900ee115a1eac74715b61d444f9807900ee0f5451d9117117a1fc4947529180f201dc947c94f08af07dc0de43d58e9e2a743a38adb0ea21ce4397807907aa115c557928da41e4a24443445793e62a7403e928d143a0fac8a883e10ee6178c0d181a5221a17e44a78167150e15cc22b875f117a21bc2cc8111023224541db89c6a51b01e403d834125160f4a1eac74715b61d444f9873900f201ec1fc8411143a0d041ea928b906e4a2645f875ea50f14dc38652858aea176a941c74f0f15148e03e85230f7d4a0603f80d3017149fe3b8850ea4fb17ec2f948679126219a93dd13509e5489e0ee80df244d49e63e987b8811306dc04452778ce61b9201ac0c10a0200d43e15275a17642e625b90b8a4e700f404a5271861614c4386526f8102189c30f80b924db00640d4462b8c5649ae2c385eca4d3077c07b81a6a4cf179c88c465b8cb61db432a526583a20de40a452638b0e17dc30d85eca4c303c492fc1d7034d49760d381ab01fe17b2916c67b2459496e34788b0a3971d443c150c38c46194a432c47708ea1cda404c4bd0d16019440482688fb30de48e587d904cd0146028826888af2194861444f88ae113c3b952598a5a12a292bc57f0b4149562ba85d4a4a7087c90e880904cd49463958766a49f0d141b4524d8a7212ba925c05503ca02e2924c44b0ee5491e3a7878f0c461e1a909d213011549160f3815ea4871c143c152418cda19fa91fc7910f0948f6300877290bb0884159885d048148ee2bf8830a46303bc0b3439783ca01549184391872e0e4439b52398a72170c256523786760f32910c6010b45487e29684a68743034c1d0521583d6062a221c4430ee51fa63df921e833f052c3f4819ea39b473421551e78cda1baa3d9c7b300c547763a38764a3a710ac3a791cd862e1e0a467c52d095d23363a7878291970794464c0ef02bd154e4348552918321fc39448b98f66017a407c1c3036200ac40748b781be085245ac05f23a6476a459c78d226122be3c7874f0c461e0a456c82b104121764018816874319442b6439987321cbc1d0405190ba01423e1c0770f8522a602791cc800b0bdc00248a3838a4772230c04f08c1228603b9214913b07148f3449780ee4882031c04b00c5017e025805e80cb012c032406180960182133c04f04cd023603b808c856701ec159419f80f2067a0d0c079034101460288496811301dc04444e180fa138224ac051092909ae027826a829f01340a7414b809a052a0a6c04d029905260268148811701dc045487b918222ca427c8c110f520be460882e8fc323043f047f1919a1fc2005c8b90015200e45c88028f9f22e43e747bf91921efa3ccc8c90f312136427884c9077213c41d4829909e20a23fbc84f0fed1f9642787e49137227444d4889913a222243fc89d10fd21ce44e88728feb22743fa4893915a228a42fc8ad10bd1e7e467879e8a53233c2944891919e2282421c8431125201e4488806911f22a444747fb91521fea3cec8cb0f39214e46588529003232c4004729916e1ca2433c8b50e511e7e45787288a53219c294400b8f3e002a3cec79d00151e663cc800a901f0314025880ea3b703a402691daa46b1d243b45165810645928afc08322bd4586041916085bf020c16f512f81be)) (q (ReplayFast.packedGroup 6 0x60c9918961140a0d044f08949157d411619682ec9f5f1e443c34f758c0a175a0c1c7ab02f6282400f80a702be059c054842b1eea060c1e289609eeb4c7c4b0808113c22afc0cc90448307060c0bf8fae8f5705ec504801f014e057c0b387ab1eea40963c68f89878a48d27baca0507f629123d5c791014e007c0b3815f02f61eac57789350dee266249ac3f300fe020c812482f8dee2bba3d5c3c3246905ee504801f014e059c3d5817b105e24d47ba81991f122784821c6f715753e264f089869eeb029c00f8167105e0fe4054809d00fe020c04092471f120cd410c9043207a3dd481382cf085e25d27c4c0a7003e0fe40af8f89077e4ca24c9c0850106264c37b91e715c948be3b8876d101a060c22f519380fe020c0408f6d203e06dc7d449358f5605ec1fc8a09010601fc3b882f105de0a2c995482f8ee201fc041893107f6464c49a417b8f5620bc0bd877100fe020c8c9d193204a249a8c9c6f712b922b68f3895682f7007c053815f115a05fc0bd932ca09b021404186ef0dea479c5384f8f83322ada4f0c08501024c6a456c7ab105e28244f0904d0ee2007c053815f027a021403f8083077e464c222832d22e21bac399836b1f1e22b499f81b1036a3de28c9c771010a01fc04182ef23ce45c64c98ae50dee263a4c9c6ef0de6264a826c77100fe020c998896d204b0cb417749e1803e029c0af8f8913c13e3e4e986f712cd3e263b8876d02fe05ec22e49e1803e3ebc917807f01023e22417c7ab141220bc7c789e09f6f09341784f8f8ee201fc041933112da0bbc1788319047610c4423882323fe09344cf482f8f561dc4504813d00fe020c1a0873f1f1e24d41bf882d105e20d4424910f08620c6416882ef124d3e3e05380a90856282400f815f02ce0274042807f1f1e3edc93182191f5e05fc98e808120893ebe03f80811ef63eba7dbd31920493e3e39f8341129304f48b847ab814e007c0b39335141204f499987ab13da25241a08f8f07f24cea7c7cf8f1f6e4d1c99c4fb780fe020c1e58f85036a3f1a7c7c07f209a3f540da8f8e9ef74c847db81b51ef54136040904ca04b28244a489ed0e7e0d0409e80a9014e01fc2158a3707f6464c1bf9321079e20d441647ab814e007c0b39333141202a499e842b0f56491c053809d04324d0a3d5c73f068204f4812893507f61eaa812c01f03324d1499c4faf9f5e409299ec01f2666282409e807f01024d04917931526794d1e00f9345a45e4ca299ed33d12614d069998a0926824d0e498819926714d06053801f02be04f41df933ca67301fc04093391f614cf699e83f926554cfe03f808120463dbc0db8faca67b0d0499dc73f0f570dfc3af87ab118d45c60cc83cf22e220da99cd027036e3dd2999c0a7003e28240af813d0152040c0bf817b26660fe42158791267204b499d88ad265a24b299dd331229625b299cc01f001e4a8409c53378c46195a998c08501061bcc998531982f6007c053815f02fe059c4f68949263228da99ac0850102161c2f95333814e007c0af817f26562822998d1e713f522b639f834106ba22b41bf532b8106020482590a70796431a8c9c73f06820fec8c94a09941224ca992c7a90b313f361ae8829118e445a504ca091f9a1e445048fcd26564c944b892dd87e64b72997c77108c54cb603f808120963e340d9906aa65728240bd932980fe020498a532792e24c9637b8a26a6471d243ca87689413007c053815f077e28227d7cfaf036e3dc2990c1b103663d82504ca09014e02a4215801f02ce491c50c81f71f9a057c0bf81830102409c03f8f7d036a3ee298fc7490f1a1da27e6ca0913ba007c0538167015210ac7e69318a637161c31685f49f9b029c00f8167015210ac04e924704313e268228f89036a3f3298cc07f26324c741fd931aa63b3e240d99064a637491c50c81f720d54c660409023208a07dc1fd924714314c5e3a78786a62b3f4c82581b51f191c7638e87230b6d08de41182db06c108d611a82370e6d4c4e027821f0f314c46074881ea61f17ec96a530d80fa14843df423d843e08f2985c1db01714c2606e930783ba02e2982d0cf09824372981c53b09594c0611682c08613419c85a90c103b60c24222842aa5ff10cc889c8471092208c45f9112a5fb1e3c329500f80aa403a97dd2ef017202041f352f9950e445a807c0590b8d3fbe29d87828707403480786891fdd0dee1bd872107054bde0228136a5eb188c2e452f3861210aa978c8b90f794bbe041830f01714bb607280e91eb54bae4238432903f013440f52e98f1e1e0a40ac7550e6d0ac617a8321102a0ac28f2c08d23ca0c8a973c1df01ee059a972c53909594b2e29992caa5c707841ee830f08554b868b38848a5bf10341a683e0a5bb0cb423152db849a0da296cc5fd0ee54b5e2fe85a0a5ab161c2f7413b81e2069a09ac13b002204d2969d2b30b414b462c085a0a59f0c4416f52cd8f2a0f0c3b452cb88e612a2964c6c90ec94b1e3998682a58b17e42c085a6a587096c1b752c1876e0dc295fc159257b1d5c2e752bb8eae0e7295cc57f0b494ade1f8825506e14ad63cb8652a5671cc433f52a38afe168a950c3f10ee54a761a2836ca53320dc8b39202a5231d5c0ac839ca33f0aec8a64adb8c0a17ba56ac871106d2b4633686e4958717ec27585ec955f225c31e4a9d8eae) (ReplayFast.packedGroup 6 0x27f438486f11b7a17fc55f81db0cad2afe2ff842b01722a8610885610cb129ce4f68993248e22bc18b83f90c461cec2148aa10bfe3d743848a730de23aba539c5ff155229cc39086f31dda1dc436783c90de2066453b83cf017220e43fa8abf0cb6035c07082ef05e609241644abf8bfe2aa42fe8ee503d608340dd8111157d3d763788eba9543264c45786230f1e2a84552c5310ca52a864c9924708521b3c4f688af062e188c3c78aa1154a01fc378851514ed2a963c78993248e188c457831708522a943298993248e22bc18b8a730172188c3c78f5b81be195a539c6f114e53bb63788ccc9dcb1bc47514abf8de22dfa554c6f1186d2a963298561201e02e2550c08509ea13cc00e80b90ac21964940927a93db0f244c986230e7217dc2c389ed25a92a566f487031bd529c629b86df08f613c24f6c62313bb49a42e449938f1e1cec39e873f0e72374c5518aa51dda264c772861f0f0e1e0c21384290e121c0c05c8eef0bee1cf43788ea70ac2194a4c9c73b0e7a3bb439f8dd30e421c7c53883f9084e10a421089dd0c0a264c70f49dd954a2a8c3c787390f061c244f6499393ba0f3c4c9883894e31cf439c873b1dda2a94551878f0f0e1e1431486270e1627b638180b91dde1bc475385611dde17443798ce3011e49ec28949dd833231324dfc3eb25bd26de4728901023223b24cfc99f1252044c49e499f8222043c4d949939112175a441c5d7110606f24c7c3eb0ee5261e3a6878293031cec3ad497b8afe25c63ab873692db1e5c8a448cf899e233c26949678e960ec43b449458e3e1c8493149418ea2105c7d749358b0219342f79261258924ce0ed92ee926319b48f392cf0dc90aa633582a886970d2c093836e8f2b1e543b3492780fe020c7db4371849a0dc2007c00f264d246639586ea905f04448d442a98d7a19fa007c2a9001e20bc4cc400f8f2a003c8984911841e118a484c55d0cb9240e038819089b3021404191e68553264c007896d055226041a0873f09b123fe7da8fad03663d7a456c5f7157d136604280830ebe22f4456897b09b222c432f86eb131e1b4c36a90a489b3021404085710aea49f44c342a9801e26dc4c38081124e06648254183917a208c901400f8782060c00784d9126a0aa44b648eb822623ca154c3b512ce0efc47583410552249a456c085010622b247bc11911e70d74477c829118e1d7a473c7750c7d22b637891e7131d1366007807f010625c4196825105d90aae19c810f06b9003e1e08183001e0aac4ee44d78afe1d4c3e242ab877e0ed447b89a5067224cc154c10f1f9905ee2fe92a2801f0ed41df817b014e027400f800f02620aa42288441089a085415584d709b23d6c48185fd2421136600f800f026201fc0cc83cb115a3d841678fc889af029c04e8215089a1104228801f001e04c4041808109ae267c479810f1f5206644f685f72421135e00f800f026201fc041808109ae06647c188ad1eba0b5426c48ad920626dc484810f137d13664a08fc51f760de413e8fbe89af3db47f1903520720de416a902d04fa40a2155c93111ce029c04e8215010a020c92389450286135c0418ff285530efc1da817b010a020c15482ab09af0ab445642ab803e003c09880831f8e239c041906102d63fca154c01f077e003c1da813102f6021403f808301022aa415682a91eb63dc47b28f6902d6479c48c42a9877e0ed4154801f001e04c455482ad00fe0f2c7bd843f08720aac0428081266a17cc2f889b71eee2a842b88605151627ec98e89188557007c007813115520ab4042808323ce2a52154c01f001e04c455482ab05520ab40bd808500fe020c04084d7079629c40cc8f7b0dd21bac3c087310bea410a26bc01f001e04c4554808500fe01d40408f5b120617f43008f711ee63d947b492ed009a07140b5891111fe23bc0fa811509ae26dc48444d789ae13648eb4f71859e0b4c0db9021051640727adc07f01023d6c16782d31f560a2c7d34f6b9eca3dac1bc8f7094e32a542fd86f914e13e0e03f80831f0606d47e14f77810a020c04085f30be21cc437687910f02117a7acc8bd104647fa55fc0850102187c2f84aa98106464c55481b3036a3eca554d19300fe020c7ae81b11eed2a567c7895694131ac434049e18aea16624dbc085010217e4504494193c22a542208fa2920725044db88ef0232240a4dbc111021e26da4a0c8e7125a044c4a04a959f363d640d98f9c93c33e7c1e58f9a8f571d148c04183945628143d5896103322afc99085f9152a060c1a0811906ba209c43991a913c22aa2990ca2b0f5625840cc8abf140a0d040428081266a17c42f98aa90c0a15c42c08a95263a24841db89d702320d7498fc82710e646a298ec745028604442dc916f0b314c662ba811324c71664822c35d15bb20a443a47ab8f562582504c5810be5252603f808305e11eae3d5894900fe007c007808301020efc1da89210262275c0878f5b1f4e0b4c7d4494980fe007c007808301020efc14583b5124204c44eb810f1eb63eac1678fa88f57266403f8083208a26641f9807f01060a2c1774183876a275a0bdc0a7003e057c0c183bf0306029c504817b0f561e4400f816713c21d3c9918961140a2afc1a08199079e20e444489490e3e1d0c2eb8add0c0a1e0c3818ae90dde2bba4a4ca090f5605ec053801f02ce))) (q (q (ReplayFast.packedGroup 6 0x1ed43fd8201066a0fbc173813b1f3206cc82c46a9a19e0a5c87a4647a1e6191c878452786ce080c25d92b11f661e3c919852721ba0d9432e4527a5623ecc1b38203246612dc3c780af015a015c02a86890cae41bc8679007213242e4062816f038a227417b922306e6439c21c842b0f020f641eb90f720a642ac293869100f2089445446898c9a0d94870420386ce080c02c8523a1f6130487642039f660d9c9a5878f00b2015c02a86470c9a434c804909b20e203140b781c5040643fc3b9852321760bdc91190e90f021aa488086890e222b4a291c05908960a2c841802d00b2015c84d80af013e017c3d88801066a087c165824084070d9c02a805920123ecc9a5864d20e205bc06290d322de43b4017805f00aa0164804864d20e207140b780c500ae426c05880af015a027c024801d0f5e1ed43fd820104060a5c85d82f7085e43a43c0861f24de440482b8523036643e47ca850b09dd49de3819276a697016487e534980b24cfc14b90ba86cf016402983671e96014c9a3cf5109663d221b2c187003200341b2813086cf014c7a084b10162027c1b385689037200440d51c985aa471a1b3cfb325623edc3268647015e02b402c805700aa014c0248019001a13dc1b38f4b1e423ccc7958f2f1e92071401d84b51eaa0a5c79c82f70196192c1b291f51e2e142c9a38f4f02620b2c4b683ef00fa147c1d791c9085610bc7a251f585ee087c16a91f4a68f027c0068092a3eb1f0c046848f0f7a47d4134436785260d9c00c800d02724acc96b531185f64c427c1c7511f051c7638e869491df23bc9015345815a027c0c38214a68722f44119188a683016402b909aa67f43ec26290fea56301649588fd8a67b12ec7ee52b1a66612dc7eb422983664ac2113c229044e1e7a99cc75b266b1e7c45d533380a63c72998c05300aa48528b7c6391f6745bc7d984b10162027c029856d1ea14cb63358680a6571cc439585ca8d2700640068132827f257c0fb8a4281d70bdc024921b0f8e38c43ce91cf0d261a3c07580ed04ce1e7c09f88bb0eb6247a990c30124454bb614b90bc9f674c84976916f096202c404f80571f6615b484e8293210e00b410f8297217a031c17b932900be494c3d78fc923b209a2994c055202202b404f816902de085483953278ea63f0a990d16f096202c404f8059264215b487d5321897a45bc25880b1013e15b488246ad90460d82354c6ad0e561aa2976d16f096202c404f92eca5e33ffc0b7906aa5db15b486e52dfa2ae1d82866c4b721994b3e2588f60a56300a4978808aa4f71d843d49154a4db1c9c39085b6a4c701647ec521182de3e928c9c57f2441464627586e4a2df4644260916f00b243b28c8d16f2303014c02c8f4aa2df12cc25d80531e91441e220821aa1d746543b050d583964c42852c0ad24d941863a78fc28307060c3b05043815a027c0b4821b028140e68108f3ca0532094901476b87621daa429c48510a61ec27d5c573234d050602a80531f5504fe0a0813f23ad408625d84c121951e563a583ad0f2940763a3878d25913fce90e87af04ca1efa7e4c05900aa404487d83790d2243ac3c091069f8b3fb4797816f20b53f0e02c80550afe172a7dfc3c111653eee1e288b29f6f014c7a94fb38162027c2b691029f5f014c7a04fab9f423eac78d805500a63eb60b58f1e9f5701547d080531e513e867d5816f02e23e827d5cfb502da3fa27d4c0b1013e460c2b34fa780b243527d1c82306b93e7e4fb86ef13f93e761ae916711313e6e20883eb08bd26de47691ff11e9267e4cf89b69f1f226c3214f8380ae0154210834d07453dee12d8f77a58e0da27b9c05700aa0d141cf4f7180b2015c7b4c66b0d553d963a088c1234d22562b991a70c7a45b444a4f618162027c2b64f5f80ae015420b83989ddb15cc75e916f22c53af608991a89c630bdc454486ba32210ca431c3ef07c51ece3d9886a807b00f4068807290ab21544314df7a28212a256bc53b09512a5633986ec94e71d443c248178016205c159430583aa0c14205414f839603a40a74a27809a074c3e34a2388f61cda315c5fb09c618aa0cfc1cb01d206c40b5819e9403011434149ed950e1d824c9c73b0e7e1c7c3c78993248e22bc31183f9062e27b45398ad724ae28047188a27144636546fb8e170e121c0c21480b91c661bc470685610cb207ac1068c0b1d7a2d6a500c993248e1cfc2108bf713261cfc39d9247115e27b43118a7315ae495c2108dc90f1e0c5c500842513fa37a438480b91b4e0fe438f8a951b7a158432c81eb041a2d2475ec1110866166475dc87110912a5645786f115292b5e2ff8ad708422a5467dc6f11b792b5e7188e0d0e061bc47194a73928210446ca49ed8e763af46328993248e22bc18b873b1d7a2b5c39f8a73152a10a45698f0f0e0a02e44f68eff07f2188c3c787210e3e06641e78837107221c43fa88890bb613547af8cfb1dda3aea7afc73b0e3e17f42ff8ed71ec23aea75ec993248e1cfc39d88af14e62a5421489ed07f21c8438f87090e063c046338199079e20dc41c88710fea22242ed8f5f0bfa17fc76d8ebd1ec313fc2cb4f5f89aa491c457831715c22b9405c86230f1e33ec75e8eed8ac21964940851299f7140c95881bc957f3af437c8cfa94e70f244c99247115e0c5c311878f0e761cfc5398de91402) (ReplayFast.packedGroup 6 0x1afc56047dd80ba022c0b6802b097a12ec081805500a62a644828761031623140f5864f9136191230ac4330a370fe43c3448f878a2a9a045c05d01ca00ac081805500a6193c30a8f2b031607143ee851b091e123428f8f51122624140a58f4f264e1f5448087bb1e92120401c88fd0116142c78b47dd8c9e014c02e810300aa18540c588d11e5606cc01584b111721f747aa84b51e9122e60299347005522d63c7865c8fbb071402b80531e660394058809f00920a5c79c82f70196026c40f87fb0b663edc2b680af015a027c0298639040206c49378f268c2b00ac02993470c9e00ac02e84b10162027c30a856c8d2710dc322889b1095185607280ad013e014c00c800d0c7219348078f5303a614942d985230fba210c4a186150ba206a479381b50ba63c5c7a7850b0129193e02981b300560174056809f02d205ac7958f4909663d4410981031152193c2d48692915302b404f82148fcf01547ff452383a616cc0a5402b80b200ac86941cf80b20154804414983a60522015c02b2302017402c81cf0a451eb618f84368d27083c1da899e839f4b3c326864f05ce1eb402c84b1015e02b402b8055009249d40639009213605b407291eb05ee1ebc3e987e724ca43a47b086510c9a1a4c87e9057039e01e48ed87bf02960dcc308842b07920682451c28b0d010b7605e82dc8f5b016414b8688805700ac02c907085bb0744990402b8056016416e4303a3d60bdc8e241c38e7a1eb42db402b896202c404f805900aa00ac0e281c303923f9c80590a50c3e15b2015c4b10162027c015856c85d30c0c17d90ac8057460402e8171018a00ac17488b90ff10ba631c918100ba05c4062820100ba460417481b700b23e52174c1b1015a027c00c800d012a142c17488a30352027c00680950a1617fc049810300aa014c32585ed031616a439a92c3133d228e02c905685d3027c0068093036205c4062802b015a016402b80550092006417182e907de069c82a902b207641448188fe708ce487407288a30f61022e0db808a914701ec112879c811702fc04547638eae0e8a388d00f154d1a4e056801907b2069a32ac67f0acf1cc42d3452786f22272245c2d50119114e335867e877b114c92443b7855a443a184cf1b1f9e12ec7e842298e6a1cbc2e7405d80ba06ce02c805301d724d47a0405d80ba006400680eb0bfa4ac409c83b9026503ae958805d096203ac058809f0ace1db43b88fa9214a143430084f70a7e06cc302900f00aa014c00c800d268a1a4c09c8169077a0edc11483090b663c841d0c4b7200d0c2654c8a7b12862a9c51a877505cb07dc322422980b2014c7a590711f2a415c062822881d701740d9805911520b9407582dd8a464602075c60501d64d141b38605201e015c02a852709764274808907302de017c97640eb8032003432d85fd030e04ca02ec1b30c0a403c02b805500a60b7418488a905ca01748c0852506ce3ce47a88f211e66033c17b85b311ba0a4c5138f2f239e087c13383791e8a4bf4056809f0a4e061c883405d9152017402c933f2682181402a90fb2176402428e82f70526420c075934520e218ec47088a281d702b404f86530caa1e5c0c3821280bb22a4302900f00ae01542928203097a12ec84e9011217a0a4c0e985b3018e017c84388dd02d2017410f93291c62194c245876301d50c2602a88b50e2212dc80381b305ba22d44c192cf0e2212dc25e8ad30c0a403c1d08fdf217e0c2402f865102de41da1d0c1b30e220b7445a8983259e12dc5698605201e02b404f83a11f96017c0b4816f05ce084c7dc43a183a612c425b8605201e02c404f8049061215a427b90b9018e017c02e816f052641bc84083a123ea3e4a569c05721311c460d98983259e181402c87111fb1017e292804903a616cc46e8001818e0bdc3df881f0f5e000402f4983916a016449ad0d3096e433a45ac0531e824b3c0d9860526661c46184923288971cc434143658dee260a184c76f06ca195a173c7970ee6113432b42dd80a60b7478e82dd24c612f47ef82971fa50b9602c9333267a3f6216ec1b30e220b7422588a885bb1dbc18c8605096202c405780ad013e016402b8055126a2b4c2b6865703d6113c895821305ba0fbc17282e702d2498478f8ff9211a41f48518f8b208e00b410f82fb017a22d43ec837306113c7e02b80550a4a3ffc8498f8d214e412c0e985b300ee02f49884ad38ede181425880b1013e2b4a49ac76f0c0a12c4058809f126a2b4e1b2922a926b1dbc302900f096202c4057809f00b201540298019001a3cf478f85b30ada195c895894307ea0fbc09c893524c2284454b81991e491c460d980530e223d0445484b10162027c02c856d21a622a4302900f00aa014c7ff85b30ca206449788904915301647d790d309764372388c71108950d9e10183668e231dcc25880b1013e1e3c2b64689a1da130c87f4647896e12f487a45278c0a403c02a80531e563d44790863b0b662a62225c319052e0d9c101934886cf016402984b91ea9080e25d84bd220906ce8b792b11f660d9c10184bb096e12f432385270366441414b90dc836712ec25b8647097a1e3c057809f00aa014c00c800d0ee61a240d9819108960cd41f881308897006400683f5026106ce05780ad013e0154225828b052e422483b9015005a03140b781c500be)) (q (ReplayFast.packedGroup 6 0x1a029e0c7530e6d466e3fa919aa77f01142d353bd8aee33423d3c7a70eb94eee1a683e8a77315d49dbc5731dcd4d8e9b1875aa76b044c2cc53b3867222c443b53b182264c129d7c02105854eb60698092a00f104480353a789221adc9d353ab834610942f7872d0f0d4e9e9d3875ea753224445d53a79186224c34a53a583d624529d1c3390e861e7a9d0c73b1a154e7e5db86f31851448e89191a8a73b044c57d536ba6d6445a900c33924021d7a9cdc08703814e668228ebca72f06540dd5395828621d43f28172a72707dc0f88b30a72309c4430538f8e8e1e0a04cc04301314e361078656a7170ce41ad4a2388f2288a9c4c537017110361f5834d081a0f8a9c3c65f0e6d4e1608c9304a707010c04a537f86724dfa9c0c31905d54c164a29304a6ff08ec1ad537d8b1e06942f7537b8e5e415a9bcc08705e5441e08c9106a6ef10849bac7510f0d1a963a986a4a6e711cc29984f0a6e309441755007a00e1e1a9b7c3e103c206a29b6c02b14a94dae19c9200a6d32a443778a88a28311e407f914109e94d9e300852b0b42160c2c084f4a6cb1d3c39b5363917a221488553618a5615b28b7c3f322dd1ab6356875e8e1f1c3c21851aba3561d829afc6ad0eb54d7627a852b0a2d4d6e0fb8b048adf18fc2b7875aa6b30ea41cc535783ee4d562a68644a6a707dc9a8c3fb25f14d3e3c69088a6971bbc9a5534d80562982516c02b14594d2e0158a58955f22145575349a64e3b7a9a3c6ef1e094d162af80b8a68716240135219a4321d7a903c113240d4d060ac85c6a67f208c393835aa67b11ec27a533388424cca99cc7910f054cde330873b26714cce3a8878a8d5f1d34357532988f619fa993c6ef1db94c8e3598980a6431ae43ad52b18cd64ac298ec1df01ee06a2988c6b10ec14c163af92fd917a208c4379080a5e31c9c2cc52ed84761a0a96fc517259f037c2b652b18d7e1a9293ac23b24e748043b0526f904a4622933c6bf0cfd4276208909ca4cb07dc0e052638d9242f285cc32d21711ab635688bca45704649155249804e0d54797c58b0e6d080e1018f2ea47f04640898af8a45707dc911d189243b4b8421b520d87b61e1a8fac43723d748343ae51658ae645928eed3051e81476e8b38886a39f044490351518ae645427c9cf93032142763c8909ca39719142b78760a38b4a5c8c591fea37b191438c8436a303124434a517b823246a28b7c32d05e516d608c81f70b6a46a28b2c11922a1457e35f8680a2a31cf48de4ebb9d7646a2895d343222d448e43a910790524622881c25d0d05440663581191dbd43e60eb80b8a1ef1bbc71550f38226046458050e78dde3bca72fc6ef1cbd43961288682a1b71bbc69b50bf805626b285ec2510d0942ee1288680a173094417950ab805624da525c02b149542960fb81baa14707ec579430d8d961a12119c233061a0b2284ec7890f0e1d347c55099823207dc7dc50898e8e1e1a843c1f71ced420e19782f2a103468c2cc507d819e471a839c58715393cce0f1926e8fb30c043ec46898e7a3cca245c0330915191e3238688931717ec4c5423d805a08f2837c573263941663c79336811300c4044480f82e2203a450c0291141125e05e8496a0af0fac8a84fc98f223f227d9c3471f650d9e1878366a0ab1e348ee492787ea249a829c3c3264541460f192668dc31b848b250478f1a45ea81dc30d224540c603c807b252d40ae29e8311017140468b4835ca00f1cbc1f04ff983d60cb422f47a98f52446a7f3c34d07353f4620887849f93105c5394fb387da0f827d7c74f247d3ea639986aa9f331cd41cf4f95868e0fb41f14f9382ca48c40c94f8b8a6e0c44371870c9ef71d3c2c3862d0b893d8631692d49ea71e3c3c34f4f808a04e236cd0db21ca1b648544f4599b21bdc76d4f338ae616ea5bbc5fd0b4512e65bd86b316ed080e10184b89e5f3d54101c203267d3c9e10f830104cd3c7e068927282fb00fc077817d026538c62c085ee95a7078c09d49838d3a2b5a49ac23322bd244e07f85eb035d22e68e5842a91470fd47bd47dd8cf213a437243a180f203a40e591d680bb08544b682128057015402e802b074201540298f208d531ef440182408b2f15d42cb45b590de225c32245238c9e231225ec7a70ec1123e2e88636891b0a5c451436787ae0b7a181c1c50196207a0d9c0af013e0efc19a408b937212444e2405d80ba03940d9802b00ae022c25d816d06060d9c84e8297217a031c8f582f70f5e1f4c8ec8293210e494c10f82690a463f248814303891e0174045816d0056040c02a80530b6a062c3ee88b90606188c482430380ba022c0b6802b00a6040c02a85b50316234425e84b700ae012424690990d5241bc85c80c5038a0c0a45cc02b096e43ca3eec6050b66403c48245b5891e1934807805d011605b401584bd096e015c84c90f30d52017c85c448f80ba022c0b6802b036616d43ee86050b66403c24789048fbb00ac2da87dd011601740b684bb01ca06cc081805700aa014c80e891f031607ac321889f109a4b3c1b3909d077e290c14b90bd23d61ebc3e9926508651f7680e8acc8b6b12c4058809f0ada0174045816d005612f425d81b300b201541b385b50b8e181496f890d00ae42741d786bf13de3f2456045b58056022c25d8367097a1f7424885b30b6a1d6c462889b0c7a) (q (ReplayFast.packedGroup 6 0x53bc6d2874d1bce1ce439694e703d61e3c359875d117a231c411884d0f5a324c3b992af07ea2fd46c98d0d2406040c08c8b771b8d2a1e543875ca72f10f49cb54ef8e8e37b41078bf50e72539c3c794ed968e263c9508d931a1a53ae19d94e9821e23caa73c5ff29cb36eca70c6f51bd54e5e5fa820f168e08440f589fb13ee1044a6d8d930c4e5384396874f272e3742a71c4e30bd94e5e96c8dc7022245f48d48ddb10ea17dc2f787f7272d4b663c792d8a9c327dc4fd821129b6189c3c793391bd614c4a6f8652a2fb15d4088859922fa46c2a6fc5ff0dea36eaa6ec45b26130c2c98454db8836106405c54d98c3e1962a03c3eb280d535e0388159031d5356a6a8f150dea3afaa6ac6ef0de23b02a69cfd31e8205b47ff54d180fe021428a4647810202142f944b58c8e3d2425a8f54a4b34b2c92c850ea99f056c2e585390b9153360ad839ea9970e7413e83a29e5f52a479754c982a20e7aa63c72d0e5e04029fac75504e24fd2a62c66f0cfd09ee1cc827b0d02530e399872b073951363028656a1431d543554fad8b1211f27d0c75728990e3e1c787368c37186c96a4f1b9f423ca47d68f1a994f1bc4653507b8b06169a83cc6f90de639227c3c08101060f9a7bfcf7f21423e1c169907a9eff3dfc16682d51f093dfe7bf82cf20f125c62c38970860f0c1c18586e683bf077c0b054c1845a0b1a1b5c34706d552fe0ef80f702bd4846a5d8fb924223c72a5ec0e5029552eea5d8f2102e23faaa5dc16b02da3caaa5cc30f059152bea578c8288f311e42774825904a0d6aa5bc055004d14e629c84a8896b12d47a553b7a90a4edc76654b58eaa52a439b54b3873e52c607d8736a95f349c1568d829e5f1d5c79754a9869e52a2a56c1e7032152ae05a84a8a9530d440134001809e0002a53c5470c8952963ab858b06a21cdaa51c1590731528639a839aa57b1e040f3839882bb057495e549f81e603d439b549d86a20e6aa4dc68f0f3d52663be8736a92f19b487254958b1a13c2922c5cb248a17120bac4b702e925de0158976a92708ec14e549184da0e7aa47c79725414c464629310a91b050c7ff548b87f24be2a3cc79328f1460637e9180a913104492350c38f1e430a9dec5752779521e26a85daa90b15d42bb8ec6a80b108ca0283e0a90715842ac80b889371d54138867509361aaaa40c10323514ece39f93b2a8ff07ec795816d1fd5512ea2588208e531d1419c8728a71f15dc9c785d699970d7466585b8a8fb050c2489008a8f70ce4089835c8d831b048f1543d863e50f2a3cc6cd0ec951de1d98768a8eb465c970d2e106b951ce41187dea8e31e34823853d21114e3e9c785b8a8df18cc24e85c6a8db14d431b546b8a6e288c27a53458aae4d12a34c6070c7d519e43284aea08b044c822546586724c62a18c73d2861518e63f86f71b0151863639054a8bf3bbc37b8ce0a8bb07ec9aa528d8e7a4a323e0c7c109c1515e05b831128ad516e29e8636a8b31b1c8f154578f223ebc31b8788a8ab03ec0b154538e9a1e12a28c58926c9513e0158a5ca89b162439b544ba2ee175aa24c5770c0e458a3b3c3c50ecd4e660899398a2d710448b5544789024552a22c53f0c0a18f2a21c11313c121463cc8851090951062eb943f8c0a1e1aa1ec1fb086d50ee3a79400a82b1754a0a85daa3771cfc8dd53d1a7a21be43788c92a7a336ec3798c8aa37746ec2cb5157a2ae1d7a3b1c1590ec520563358814999333249e8543984ae1a127a2cf450dde1bcc66d53358e76198499a9322a86f1cfc39d8dc4a86b0ce439f837ca8673bec2ba8ed49def1bbc77b54318cc21bf49d3542f805623eaa16c053032150aea0583e0a16f3b4c3778ed092c7258c37b89ce80133ffc8498f41216e3f4c863830106f205b40638008a8530efc0c854278dde2eb2a12c671048e1a0aa11c54b0a9a34ea557d20f0c0e2abaa10c57722c550560ca9414a83f1bdc63f541d88ba0a2c22f541b8d72350aa0ccd810d7235126a0cd410d7235e2a0bc3e307ca020ca0554158c0a4deaa09c08101060f92a08c53d226d503e2bf9364a81b029431b540b86a60d5401354098e7e1cf46cf516b87ca0f8c041872f22d54dee9bd9400a80f104422e535da6ba14528b5c791082245ac1f2940586221e12a01c3e10dc21cdaa00c79108221e1a9ffc6cb0cfd4ff61a986710e6d4fee35c8760999b1c7c2ed4abf957e1bc437986ef1999468e8d185d699d333a478086f319d533a63778ce8a3874f8437991c2a7f30a3c34153f78de61bbc64a53f18eaa09c433586bf0d4d46962b8872723494e463aa9390a7bb4fc49ee4df78ce219ac6fb52678cd6499a664c6f30de233229fac6ab0d4e14ec25353f3820623ca8d2d1a50b4d4fc637986ef19e14fbe1fc8788a7db0d3421083e2a7d70d3421083e0a7d3211c21b53e79ce64f9637b8cb0a7c71bdc63352d18bf24b42665c82310f12afe55f86f50dee332a9f0cf150dee33f29efc5b7271f213c443509d8f1a4e3a803c3eb213a1e448034ce98dee33a28d5d1ab06c14f7667786f71e114f6e0208092a7b31ac433f53d783ee18fa9eacc9305562c6a9e9c1f303754f4675986f919dd4f3e02080d501254f361f383e3061e0b0a9e5c5470c7947d60fb91f4a7931ccc1f053c7a32a1d7a808c339021e40440df53c5820646229e1c671048e) (ReplayFast.packedGroup 6 0x1a44347868b135a1d6c45e88bb14f20dd6365837494f316c41bb879e87071d444cd874d138a1ce402c805700aa29e43bd877f153216f41c1887f26212a6602c814306f223b41df90c094f3016402a900b1f4e050c1df88ec839f073c3a389d4839f2a643a781cf0e8e1d445018ac1154e2a4c39c805900ae29e484d4ac1954e2a4c02a8019001a247c09b814302263e9253cc57300b20efc53c91a910da21d48b688290b760de48609203082228a2062c0c503fe47cc0304a998e8e1d3c5538a990e9a2b642d9849114c22aae56c805700aa3fc434586cb20292a663a781cf0e8e2a9c00b875114062a4c54c88971dda0ce431f8ac110ea20a41ae81eb123e01540298aaa958307ac776891f00aa014c8d48aab820627ba54cc86f235229e608c895e93df0efc0c449c18a7e132a0e7c747039d15ae058809f00b2014c418856b09a1073e3a78aa713820ea450183bf123e050c00b80550e9a2b644f781cf202e015c02a86911fe127be3c883a914060efc48f81430e5a1dec4f78607157a28e62fc89890bdd27be02a901293831cb4418875114061d3456c8aeb002e02c404f805900ae015453c856b0a9643448488ffd06f21a44862877d21bd26260568019131e069a486d1952365124e08c859e802f124c54c874f121a270494d8acd14722b0456486b30e76262439880170eba27bc45e8a818672208c874498989262a6402c80550b952436564890d09262a6402c80550e9e172c39a92db0dee262252ac74f00b201544a5c58714a924362498a990e9e4a6c5668a3915821cec1dc890d09262a6402c80551f862a0455585cf0c5a252a562d2c706dd2aae2498a990772243494d8acd14722b0439d858712972aac8e7894a942f1d5c50b401789262a643ab929b159a28e4560873b00b2015c02a800d002e006c99585cb1f861cd42c38a81208a2aac1d783a5121a481c4e04a558c5a173a51cc49315321d4c0158a550d8a3dc250bc3a51ee5124e2498ac10d7e22a63a68f709013016402b908d0b664252249d29b159a202450b89ef1152124c4e0833914724cdc9208ac48927124c50b89ef028624344048f2d80ae014c1dc8255054522a694d88a9159928e62b9857715024b445554a1794724a6c56683af121a446c45e882307520e944e0809f015a086c404849300a62b243598f2d2406285a796c16d02d63cb251cc80925362b3439e805700aa014c152839906320fe47af8a3915921acc3d348e186761e7a404c02b101122a63598ac890131b2c52a4375a0361df43bd900520320dd42d688b08927016402a90090fce22a41dc89c1075e27bc19c83bf14724a6c0b4802b14aa4db4566873d11c201540298f2124024cec479821f005a100c20081031012062c80a81eb0d8a486456080c709263fca454c7e700aa24344548feb280e0ed451c81f11295285e7c18a16a80f24340298055115248449f4c00d003204c29b6c05500ae3fc2992c5f90ee54a6e82a86cd26d94876992875aa143016402b80550eaa428439983a2a2ff0fbc94d50e9a5da0d6a86ac5670d051e8e10f87a31e4d42e61f990b8916b05ac45a449b8f22501a245c6c5093502fe060848a811302fc044461b8bee186a1b5c3ed06d542262fe92568e971d2c3c994769fe7013c7f950458eae52cc1cf8fa1296d22d60e294bc911701e486a4331a43a480a11bc2d9046e4fa2194c331065202e2325d4e71116192c45a4d938bfa19724fdc78f0bee5362455cebd0676411238dc1f122f9192e3c794e11b7615746d995051ba253b43a3871b1156213c32589fb0c0a187c6ed87650aee469ca6f49fb8e8e1e0c18b90888c971e3ca708dbb29da27dc4fd94830c5245fc6d2864b21111c6e38d917f1b4a192e32594e11b7615842ac85ff11161e3c4fd89f70cae187c3148ddb0172108c6c981ab17ea07c40cc90268e3745fc6d294ed0e8e53846dd855d1b6654146e88deb0ac2156429f888b0f1e27ec4fb8785269e1bec31480b90eca1c2c3588de7095a1c6c2489071085e43a28bfd4ed0e8e1e3c8bf54ed8c9637b4a708dbb1bd615746d986b92a0a3744a7688bd104617fc3c786f70ee6324c1fa92af1a1a2fd46c9810f24055416a708dbb0bfe222c82c54fb807e01caa76c73d0eb5537e3618de6a5b70fd496d51758e9a1c2c3c2464b91161e3c6f5864b29be195a325cdeb29f637b4a7686f51b7615746d986b90dee324c8ba864aa9f753ec1e28b46aa0715dc0cc85d6aa0308ec15382eca9ff1e3c92388af20b2106c20c85310ee202e40708462a9fb124486954fba26237b46f594fb0d621acc2298de6a9f737aca6f91311bda37ac37b8c93246645d6445878f0ee20fbc32b905917ea364c302861f1ba2376c39e857703321d748ba85d6a9f3046490151318f1e44c2a77c3f50ee553b6445878f29ce197243bc73d10ed4e5e0ed83170ca62a9606f91fa911753bc4458f5303b61e3c3c18317272e539c4fd89f729da2d1c1068aa5017153b60b4821301be194a9cbd4ef11164e5c7a9488ba9ce1e3c3118dd1203a37b439e888b1b4a083ca768bf4911737ac80e8ded0c46374439e861f1bb615dc30294e703d61e3c5fa888b0bae06646c986f7255e324a445c887111622fc426875d0e2e10daa7bd1b129eb45a490154f38f0a0c44a0283e501fa06a2a78c21129b553be6f587471bda))))) (q (q (q (ReplayFast.packedGroup 6 0x14600b87390ebe231444d802b00a201540298067217e278c19c88f30206485431f4141918e2134462889b03fa190c045c0cf086d019e00b87390ebe231444d805900a6270431e40658e9e2412028c7510e72005c00d875f118a226c04f80ad0436014447c93d711c901463ac83c7003200340988140803b20d41bd401b80a2022c0e7874f002e02c40568791003618dc3bf801d0e721d443af88c5113622f4411872d013e0034032927d0bf613ac8a58093038a18fc03389f70de625a2033c067231107164a986f3124501963af88c51136027c00680950c7a18fc345833911e6019c49c854b12b100762f089888037073c00b808b0e9e0144032801b0e721d7c462889b0e5a02b400c81a70bde17e431f81eb0e721d443af88bd10de00744f485ad125e23dc4f3401d86720064006813900aa014c47989ef133d006e39c87510ebe22f4442809f001a006c1f98093003a27a44f589d9125e06be0cc920e803b00ac39c875f118a226c31f863d019a02b400c81af117645b4216833926d623cc01b801d07f2071c0338947128615dc2dc916306f20dd2033c05700aa06c40db8f6a803b0ce439c874d0ea21d7c45d882b06fe23cc9b5802b015a00640d788c5113622f441a8823085a014c00e92050c7a0334033877d1f223d1c82781b505b6228200dc7390e9a1d443af88c5113622ec41588bd106a208c216801b07f21df431e863f019a00740338885106a1ce439589e913b215dc885833b246e22c426a86db054e1bb44fb4067805645b44158885106a208c024833906fa0dfc0338a9b143615dc885920f240647fc91b85b7044e11ac28f803705f60e82033c26302de0714442882300ce1ebc3da87d30ff607fc8c481b1241e52f2131c05900a63d343488f56803b10b40298a9713d6284c19c920306f60dfc407814304c63d0a00dc01b015e099416087910f121ce43a687510ebe231444d88bb22da22f441180b10c7e07ac22e83bf0e1a007450888f513b25084509401d8e5602c400e92030ee61bac2778601133d09963c887390ebe231444d826486eb015c0298f35206601840d8921684cb3fe431f4065815a00649bd80650351098e1df890680cb4dec3c8875100a2022c00b81cf0e9e1ce42e885510bf217ec2f1875f117a2314411883510de226c1ba863d00ca098c4f480ed1285019631f893d03da0192131c00d013e02548d49155023224e428384f91f2d019631e863f019a003404f809500ae014c131893d13ce29948da9189036e15049b58f811fe63c62028c08b002e073c3a7805108da099439c874d0ebe22f441186070e560194556837514360e0e97691fe86eb1d443a689f10aa217e44a68a8501db04648c440658e721d443af88bd106a208c2d785b30c0e11b43c8860501da098c343838306ea279c5068339028a480c8ff803700c90e0e411872d070629f490181030b491a1e056801926f606a441187510e7215442fc89e7127a0ce40a29189022a01922a8c791131d098e46f88db206217e44c788d681db21bc8d480ed023224bc469811b0e720ce4032c02b02d201640298049077e202479e826300ca22c43d786630f3109960b487510e9a005c39c872d00ae015402988dd153627a4015875f117a2314411886f11361a1c53d83bf154603b4132864503d6062424d810324062842132c1d3029645143da851d0aa2207c13280671e6103b607680e50b311a1e9e285a488db1d4439c872d0ebe22f4411886f08da15f434388f1125e16b4a744687801a00640989189133e17e42d3457d93d224144a18495867253a2236c7510e721cbc05680190352415c1c1833b08da2414237d4e9128511b630389eb080f181c0a18906870728443038a1286f70cec1e740518116073c3a780510ea227a40158a4f06721d3454d87910c0a10b439c805900aa1d7c99d88bd118622ec1fc8823112620ac3c483810df6099413183830d1e0dec34386cb20190e0e0ea802b11ba0124391837b0a4a11b424a885710b620fc44784070c32480c8ff857d006e1e721bdc7390d2a1acc55140518ea21d34302808b002e073c39c86070c1a0e0c4f88aad0672446c99d88bb10560e04028857306f62a12028c30122da00ac2dd82270f3e11bc0284383802e181c0e7808b0e720e0c3af88bb105645b42dd868d06720e04347c68f27651a3639c87510ebe22ec8b685bb117a21bc02b805513d616b47f8873929351a2e4fe854b13c916b63c88751067627641f5892f0ee617e48bd89e68707016402a85ad20110dee3c883758e5a28e2045c0170e9e1cb44dc87910116181430389bb06ea15cc51c89b286eb1d3c4dc808b039e42fc30287910e721d7c45e88c31176224c415838306ea1d444cd874d138a1ce41c0837b0e4a0fe43c486fb0d2e1acc4e74375a2da1ce42dd875113361d344e280550d221a3c345837487071ce43a689c50ea2266c3af88bb0c0a01642d9814311da0e0c1bb83bf15321df43cf868d21ad0e0e0a188ed077e2022045c1cf0e9e016402b808b21361d3c0e7808b0ea2266c4dc87390ebe22ec41583830e4e16c41c043838e72073c00b874f13721d444cd875f118a226c45d916d117a21bc02a805322c623b41c189b3235218fc08181eb13dd0e0e3a781cf011602c40568057213e4b4431b408b8ea2266c3a689c513721ce402a83830116) (ReplayFast.packedGroup 6 0x79c42dc0fb02cd215e1a083ce907f078c0d3481f83ce0592407c07b00f23db2158c221059a0ac20efcc5b160607ec60b40f781ee077a404c0d904351fee0b281630142004403945338a6611cc25747b58cd6457a3d4c04d009e0e023b5c03d05391c46275927c8ddb17dc30f85ee82ff05fc36dc0ef02c51b360f281648d23044c7d1468fa2d246c2346c5f91ec11a2e107862329fe196a343c1590321178e3d491548bc314642aa43bb8f26478a1b4c3bb04aa17841b4876f24a21a022f0c7330d0117461f6836e8b67040c5bb45b18cea128c35545af8a6a13ba2d6c6010a2d15f643386948ad70c6415245418ada139428a4471882a1162237c66d22bd11262c585ca887f1e4c3b2440780aa505c07b80268743075c04080df23bd0c86224843d0ee5073e365866d2175071e33686e6828b0eac7af401d803a211a09bc5f91c61046e0f5844500cb50fc31f4005800a019401586cb149d01960328005120a015402993e929a50196002890500ca2a9c4dc801b00ae015408d8137028a0e8c850833715361cec2374145800a019455389b913d21cfc2be4137954e26e402b8053087e105c4f4873f039e480208dc017000a24140328aa7137228d41e38f8314220cec09b810311de51d439d811a826f241404f80ad04360154029921082370fe48508a9a80cb00140159461149d001680e8065080e0ce43a2802b000a4d3447d94e9126d001600b80650036016402980050286247c88d88c51136046c0a286cb07421344a2294008237005c032814306e602b404f821b078e23e483581f711c903168498379218d001603283730056027c02b805500a600347908ff11ffe0f1c216800505260a5c7f68ff7005a0bdc06380630f6e1e9419082cb05aa024c7b3400580ca0dcc02a8fff078e1e4402b8ff100a63c8402c9009080e0ce400d8017202a03143c3901307f210fc3078ff72676238c00240c580b2014c268853f00ca0dcc02a8fff078e10b4790840706721d140158017016202b400c800d0c0a18dc238813715823e9499d854112024f1c08d8119038e03122a0d211223607ac7c788c488e316042b5440780ca1d141b9801b016202b402a90bf11da050c7ff946113aa0f1c88d88bb105645b42a086050c6e458c2b992d11365088e98f9202828b01940a281470f22005c88d88c5113622ec8b6882b117a221441a882311da0ce44688745003602c405680490c6e101c4838787280215dc88583f911ea26dc31e863f116216dc28f8471286a48dc2d68223019a0bec01b91d68a831e443c3940107f226841a0837e88ab0fe4a1f4065816202b404f80650c6e407422a821b0a8223c47c183a08a8301540298019001a4844968813688ab0194302901d002e04fc4788a032236231444d91b5125d0e86476891f074223d209fc3a91ebd019609f806508a911b6366876a80cb005c056809f0a8201944cd8941134e086c0fd846c8a83006c2a09401128227622a0c0ad013e01540298019001a086c098921088db016402a85ae80cb005c032801b015a027c02c805500a611b42a0821b297616b452181fb0b5f3fac2d990708b5b1cf4477454180aa014c3c889410f0e280c220873d297623ba236d34f07f211b41e083b113bd11b619d8017015a027c02a8053085a51d410d947e88ab005c09f8607005623b447888fb120e3e0c47a83a128c2247a1d0c33b0e7a446c47788bd0206208c96291ff120208ec2b983759162098e32f8682828323a437b891a827f005c056809f203a04fc48f88ed11e2446c4a08f83117a231c10d88f911ea208c426814123fe015c02a8fb7213e404c83a889d24a60ff4218413f803602b404f805521c23edc809816f20ea086c22a84410f0d00c68c491690375006e00d803106ea40744ea83a104c6407439c874d15b21d445018339203a005c02b8055027e08747f5863f20be16c492d889684c700c480e801b04c50e86018901d0e9e2a9a1bac0310c0a0dd43a3871086eb1d1c018934d0e9a0dd42d98aaa86eb006c0188263802e016409f821d20e1019602c805521a616cc7ff4031803600c44d3872b0ea2277c028d2ed26d500c60288605002e1ce439580310ebe22f4411875100ca181c0ff81c5a5da4e2a032c1c500a2005c018802b04c601943a887390ebe231444d805500a627ac528833911e6040c0c5801700b2014c0f5826593821912032c9070c0e0192131c7510e72005c018875f118e21343ac801b00ae014c0b481fb086e0c641e390430206524c35641c58062005c0e285f90bf61ce43af88c51136098c0fb93850c8a29942a58a8e84c700ac39593ff126d07160e2801703f607dc472801700621ce40e281f704c60ce447981032661098e3a8892e83ff016402a85c713d107160e28050839f08ec15041c58e72005c3af88c7109a10dc462889b0c8a1c6439c80170ebe231c4268437118a226c32280cf009210cc17c81d50a3a1cb430288bd0fe207142f7819500561fa44ac850908ad071694788d28063014430280170e72012446a8751217e266c2589117117a231446387f1113621343a789b90c1e181c30689bb038a0fe420083fb134224a40fb86452432033c90d87bb039e065422b90a5006207fc27b87e90f5a02320ffc9af0a96273a0e7c72f0e5a17bc3b883e2838b463c49440518ea20142033c3af0731)) (q (ReplayFast.packedGroup 6 0x1ccc33f498b821e044c608422d8cda4284846898b045a010c170909a91231b2c894471d8e9a189c384878288bb1d048b688910e39116e3c8845d08b6277c3c245279faa3f2c7d28f1d1f72149c7e044a790ca129a90bc013004204ca80bd017170b2e14088811916652e165c2810f1ab5025e0698096a42b145c2fd84f50a2148163a68786a39b47343c342b1819610bc1e582b0a3a3012c17b91d0a40303d49a151b7841646da209c3af04de104ca5151fb8cfe4904337935ca3e71ddc12d8682a3db03c40d451e381e2075c0d451df81a646fe0208094a303043c0b9947323113bfe43284aa9dfb009416082c706221f7277ac8552465097e12f85d09dc70fec0f88a869dc319fca1c8776874f0fc4960436d868a0e9c094836c9b9b07c40878330955b373439d8ef5155a1cfc9f88dd69d5707c44f64dcd8e7e1cf455688af1b9a1cec9f88ee09bb31d840b987e3118918963b787710c492ace1fa92c295630fd41268952955b2ac48c08aad15663bda55bc417248d2ace55985ff0dde1bd47564ab38f1e1c24385873d0e7e1bbc55b8ab31dc6376c3119247085223e405c4ab1955a1cec77e86ef23012ab639e873b0e7e1c0c383870515623bfc6ec8ef5155a3b84311878f248e10a405c91bf0dea3aac2ff8652a37f1cec2b086f51d5546064c98ef8a2e718d40ae51698046005409851638222044c5ec515fa2be04440898bdea2bf310c0878d5ea2b3456461d810f1aad4566088811317ad45360428057062a4e2287bc0850a6a4c1a874c55d2269437e5d686f517013d2e0f1946c927b1cb439a839c90330a1422c47b991fe13047a547af9afa1acc6c045498f721ebc40c8497127a152419148f791ee41aa86bc5fb29dd4326395867ea18b43dc714487789da1b92348c3390d2221da860c2bb0dd5428627586eaa13f0964097836ea137024c05180d722b60b0a84bc76d0a1e425628a909181ae024a5d7c2510f69178618b930a8ba30d1c2e8402f805e13042f04807a11625b42b647b7843e00b45d78241100e1eda846c66d0d0511de4c184770d05422e2b485ff0ad9413e0e4930c81c3038482750758dbe41c627a84f10bf617ba82fc77b0e6d1a8e164886305851a7e34f86a30e6d24d6431893507d10e3e1a880fb071d413e18591faa09b1e3c32b5047846a0b22270c53b095d119e28c846709c1411618a853b0e19206e40d8240a08703e4a58501b83ce05825d7c0c900c50b361668322962b4a641bd48ff91fe3d2425d90f091ff12cc25b8f50836b06d447f4af187de406a545ce59183a046469c47b38f662a2c5dd8113175d2a2e087811118e91ece58a8af102322c2a2f0c0c90f661782402c957151604644e547d18fa2201281fc0410271178627c85e0a0670bf43f4501ba29a07841f0465b840e196a80cc2070cad405e5818c3f02262f6a50ec575143a1752809c0db29f540369508134a01707dc8d850098afe4f02802c5771ee93fe626c91711fe71ac485e4feb84aa1ed253bd04d14ee1bc45724fc3810a020c04083e507d21dc439a85f2908b0c7c4224fb78aea04442cc4fa9a22e45cc8874fa78c0253427cbc23b0f693e468268a769f1f17f42d44f818c0a25027bcc60720dd3dc61f58f86952b02140418a949edb2bbc37784d915d13dae1f983eb001d3d6e0418081069a45327abc0a9014e003c2154f4d8e5e3ea27a3c083010210849dd47558eda478a355c7550d553cd604180811e693ce61f992928d5709c4355873307353cd61f583e48beb161c2fa4f31804a008c1ab4f2f8c02435278cc0230b1a49f441f85ec9ddb023c1f782f31d07038428b4e31804e0694a0b461d89c618742f64b198cda008c15d8355254e479c8a68537034a13ba56cc2f101aa0252569c67104921a0a566c3f5049a0baa466c62d11990a0e14181889593098414e4ac196422cfc08c8af495571cfc8f6938a91a7142c06b88d2954f0aec4df4aa59d0604646124625840e189432b4a878e7e2a1a0c5c18b0536063254dcc4502262f8254cc3af29ad2a5e106865c950b425c8008379219129f60ee81d726f529e62089471269e411c1f5879114f10f7e1ef9051280529e6a6e849a94cb19cc38186e694870fec8878431054e4e0251cc79107e6105c9494a358822116a50dd27d15a617b2509c23505851a9624f87030d8a1a92151c6c5054528363358ba10d7e1bdc85d8b1893ef036410a49ef82064a8a4f5cf2f004d277e29e9308939f1d3c31a8786938b1d3438186a693831e1c30291be936f1ad48c049af867a0d7217fc2ff05f60bd484549a78afe26263ab81590b9525a639e860722b121562fb81a88d531dc4177448588ce138442a8484836f15fc54e41b5836e06d4354495981e203d42f74953874a493a4a6c08306222a920dbc1b70d51251e5b486b316d9250e39694a090a701ec03c903e8a0300bc233850110a624f605e806292731c3429e87868a5b0c4416444ad8a5a12b2422d10f07f62112497c79129b61e1a491c6010b51241e39385ba91f33d6c32946a99ef206c47b741b5836a408a05fc03305aa1aa405f48f79e8205bc7ff48e39fee05bc79c414b81d2052a46fd49f02612376950813091b708d416048d783c20f7492e48d58bfa195a469c52b0ad1018601480609143330c37b8e9c90cf05ec3cb85fd0326195c0c585a30756) (q (ReplayFast.packedGroup 6 0x46459c514182062a62898ce170d66384a81ac31905d940b693c808ca03f0fec42b4e479c8e120471d4fe39d421bbc75146d18da20aca791d035203e40b47f1889d1e4543b634f83a2a1a353d498350bd82322be284fc66d0d9242ea843c1fb03e2301a837d06f1802044c57b506f8232043c5a85053a08a385a7cccf9902cd411660581191a4940e63778e289fdf1bbc5fb4f999812046470a4d818b0e18b46c04e6d87ea440c46f43ad9e321bbc1d68f0a973f0eb47368c5d03e22e7a7a5cba116da07dc5834f199e1a421c6354c0f95f6303c0fd8c249dff443413c8315038d37de3a492c89bb30bd442e4d838c5a161c3b883ef1b034b543a789dc95b7065456d4d7d8e5e1cd48234d778c663fba119c7330e5e1cd411a82330a5a1a9a6b8c0fd0359359e3778e8e9abb049409580269a9f1bdc6734d45877e46da59ac4e71e31219e107886689f302cc59a446789f2119a69ac79726191a8635090449a470fd484f461d8bee187251cc3a91471271633989c49a1b19b49ff4061817a01822d8c7530b61272e2ff89ca8e3b1e3c38e480f80ee203a1b4c6c906d131fe21194f297bb0d44a594b778e7a4e9a59ac41928ad24262ff8908955f0fac8b54aa18cde37da53cc6312755272e3cb8aa08bd717ac8a045e98bd23d2a4e4c0452341072e96881348297072c0a54987808a04c2223c0c1239110ee21d84470ee523fe3968f988f7323fc3dc90ec929f40e486846c38e561ccc77f43bb8bfe157428743ad875a07cc0fd8c18875b4d6c5b541679b024d3c1d68d3502ce35dc1dd81f717b90eee0b38d77075a34d41dd8d830d862604462889b0c8a1cec38c92188d2707dc34946c387764e346c1462b8c5a17e47bd9373129d0eee3c683bb28310f0e1fd874a8777059c6bb83ad1a6a2f740fb8d8107761b0c6a2854d0c8a227c42693811392272c1e1883115a6248c3988a0122290f0e0b383ad042e2cd469a8d7717ba07dc6ae813502223ee21ddc6c90e8e1d9a1d6d4190776360c3158d6702ce35dc4e489cb130e17ec3008bdd1ae235743038aaf1a4629e41d683c31a1a41bc59a4aaf8c56359c0b38d770776360c6c08199155e1534a308d4487772ddc1dd4987930e36021ddc62b1ace1cf40b38d771b0235c42bb93711a9e4e341dd8969117a231429f88851136442c907946909aa45746ae8bdd036248725bbcd8126e2353c2fd898690a30efc24d46658cca2142416c3a908b51f160a18dd88d8317ec8a5445b8f22116a315cbdd1b024d0c5bb8d5d0e9e1e440b38d771b0231fc44b88bd0f8a18144a0878328021e1c6868d23083220b46c19053166a07cc322917d0a9a35c46a2862b0d821c323e2cc7f117a225c3a781671aee36048da863d166a15348298d451b060eec991873f1afa343420b83ab02b21f1263fcb771aba1d3c3c88d811392272c41a886f110a1bdc63f83f3229617ec6b885751f6e2cd485e86050c6a18cc2eb83290332348c20894f32372117a85ec791128250043c38d0d1a460fe492d4b779b0250643008987a296507a416c73f077515be302856e8f5f465488d47698d8a134a361cd810dee1b2c85e8c7e87774c849918d45055235f213ac2750471059e3d78d8302ce3514416947882cf1ebc6c1876907760f140b38b3487771ebc1dd8d8282cf1ebc6c1876907623434258882d087e1b0c0b34769905a1ebc6c187930ed10eee36483ba90b70f14898482d8f5e1d1c6c141679a8a35f44c38d6702ce4b94a3e474b86821eaa0b3cd670f5e360c4c381e716ee35742b9813d26da34d43a58d0d10b6059c3a280f91b021ebc6c187930dee1bd463f8d4f0bfe4abc691834107f60dfc416924f0e8e4e1a3a5cbdd0f5e360c4c381e716ee35746b38573027a18143a58b3502c204441a880fb235221b48b685b90e8220546be4b778bfa50e43a5816101de03ec5bb543990b648c42d14ee18d963b82a1ac26f04e21c32a10c5ff24651ebea3189870c3e35c43118d670aee1cf43c78d810c0a1ebc3ae88bd110a175c37a8d4f0bfe4abc691819917b950669b88d4e8f5f2ebc3d754178d9642f24c3c78f130d501e12893e98d061cc441853c184e24d629d2c11124394db66c086f718fe4db44b6538da8320aa43d753898bfe4aba9c0c7ad18fd4dc637a8d80a69f35f437b8baf18fd47ae1fd885703624be24c3d371130e34d46c086f712da31fa4c3d3710cae07ac6c08987269e1e1c9028d830ea21ebc37b8d0d246631fc1f78a8707f6348a4c3d3710ca6195c47c89c913964e244c3909d1b05261e4e589c926e223e432b865327121e0c39c898727021ebc8f553898a6217829c0d371274a195a9b8cd8126db17fc9a1c6f51a9d4cc692385e1115d4c460889150a61b17f49c647b98f7243ea985c3f3065a4dc2984c313221a0f82983c11903754b3607c8356a3ef01ec8fb52c3875e0e9409a52c18cd64f02954cf3110c94a9e2e580ef248946060a19180a5370cec1af47958d921e52189c31304f14a660cc81f107f646c49548856a5271b2494f525b8332215a929c7472599116e22d8786a4a3104422d9400927b0fe442b47c5927a1f12231c20b08c528d63c883eb1469493e1a088b0a0e718b483952378c5a01362c38ac2809701340258176a13739645b183b3876648d2231c33308c53c5e2b9873d243905be0b78f1693bf) (ReplayFast.packedGroup 6 0x7dc0cc801d07fa1ae40e491ff104e208c3fa889b108e115ca538437018247920e4c1f7033200741fe83f906761dbc0e4875f0e3e1ce4100889700c9080641a888507a61e8c2ed41c983ee0cec45e88c5118e1fc441a889b109a115c1e994a7086e088405f40cb83ee0cec3b09273117a231c11d87f1106a213422b83d3086e021c81a40898ee2040c95182b30a76360c04480cb1d92066461e40cb8a761dc408192a3154a360c159833b023231442ba80cb24e608ec846868318ba19ac99b8c5a81971adc5d78c5a811314ec3b8810308d24a8c5528d8302d20acc09085ab0ede02241fc80cb02322fc462887570aea1e1c30285d7110e459c45f91ff0ec246cc11d86b10809032e15985ab1b0614ec23481690ee2040c9518aa501120ff41fc812107de1dbc61e8dc3022a041c3ab89cf14e606ac3fc81eb085e05641d794a305064102044c2cb06f6007441b8839106a22fc3fa8889108e1d7c8d984310e3e2ab406585d70bb607242908617111a210c3dd87fd011208049568baf1d9d1fe61658d830a763b2453f8a83187a06643b787870c0a205c19d81bd010e216421b8847104620d444287f890b30c643b787870c0a14ec61e8d831d9206641f78859252e471441b8839047622fc44482ed0bae0c442b8871f208e1d7438187170d6e3c1a42cc319054e0bb411d91ff104220a48bb88c70bae1c7c3ae87171da5205e19d87f30fde459c8bb91ef0ff347fc2eb85d907a615ec36b8221102d1e8e36b885c89bf0c643028c211b063a040cc833b010e137c3208897104620d48ff950107a5137e38c8e86818707dc423884b0fe2221444d84570bb21904061925a803b007421944698f46044c23481fb09be0acc16587f90e761d7c90c88bd118e20d44269031232e0ff41ff81fb0e761d7c46287e30096226c322863f019e147438c91c68ff3040c3b892a30fab2ebc61f47a389be0acc19d81031b060fd43b88aff15f64a8c57e87a30f9b2ebc80b47a38aea1adc93993370476423458244df820604842348119021e137c0fb83f50ee21dbc3d18baf02064a8c5c247a382061adc8d9890d13da231430283f91136529c3e691930f462cfa3e6cb3d0f471d5c3c344df8ee24a8c5b9446985660cec090853b1b061dbc2348b431216243c5ca8b7516021d5c0cc8115020e28345ce873b0d6e46cc93988bd118620d4442889306f60fe43c38a730c0a1bec2eb87230af61e8c34b44698a7643cc0818771021e4a8c61e4405a65a316a159c1030ee24a8c15942fb87de0fd429d8d1f179634540fb8d25059b153435c91ca85670fd41f7905307ea0fbc159812117c60fd41f789a513421bbc37a8f991a2e19b4a528683220609244f9893085670acc1f7811907ea414c12886ef211a3022159c3ef20de1dc41f983f5045604845f1810320a60fbc600853b1c2207dc54c8baf1bfa384c2a6852326450486166877107e60fbc1fa8121045614ec3b782fb02320acc68f42fb9b060fbc1fa8c0505f62f2a166c77107de048408182cd25463002166c77107e60fbc1fa81210456040c29d876f25463844159c1f706e6445c97c88c507f2226c4e7874f27ae18148e6422b82062fec6898119254637c2090c73f1b060fd41f9834102420acc166822b09621d7c37786f5117a22ec437882b09be1ea40848119022e34bc4d485750b2e0aa492784690cca34ca115c3f307ea14ec09082cd0566360c1a0873f0ebe1bbc45e88bb118a20d4437882b11361ea426f81090232045c6988d2f135234a40cc85750b2e47042a6885707a6493c23486090c161914202822b03ea475a26fc3f507e62f3460c837da6d60c0e33692ec859b0acc1f9812102060fd43b892a30e7e1d7c45e83411a56208c1ad86ef0476423472a42b39b060fcc09083f505660b346098bcd05f715d49b593b30476098a166c1191a6d0ace1f981211cae08963b889ee82d7306c69b810f16d904861a0873f0b560b2c1fd87f9222e4be499d88bd1176231c0b580e5116a20d4442882b109a1f543ed910f10ae0df421888590f9a1e9403d81b1033e0bec11280cb06060acc26f85d50dde15d4166936b02411fe62d583fb0682445c97c933b117a231c0b581c901ca22d441a884d0fae443c42b84310ff201ec17a81b1033e032c1818609040114ee1f783f30ee21dbc29d90598e9e188c3c3905903b64732312c07f05d914ee8e4862502b21d5c3b8876f0c461e1c45790c320b2109c47c900f153a171c89c894d0a7647849ad5035854e40d29b8c6ef0de235429b6cd7523622f829adc6eb223e1c329a7c6ef02cd2e0e0cc8b82a68738cc3788e0ca64308ec99653178e661cc40ad8100a61b1dc406c805ca2b3003400c805322b14b5629c932aa54b1bbc72a4e438dea390a93cc19921a30464868509b8332512c9014d879b0e03b46894d01a13634e47348a8b23292f8e6808be3023236228acc139031d093e31191d2848b09141278026970745645c18119165d0ac67dc8fb11faa3ef47e382b11f95496e28485190f85468e0dd87f30fde459c8bb91a2a43b23e41098656a3930fcc3b8876f0c4623e432b82132373076c4e751b783d651328d7d20303e21a3a41dc433108e212441188bf107546864f0819910da21cc8f788c5254a0f3a8cad1af13c145ae3029316953745ac54d8111021e35828b5cb8b1612)))) (q (q (ReplayFast.packedGroup 6 0x2c29d8d8307ea0fbc1f987710ede039c0258d1f1a26347406592571a31041e3c3889b020d032e0fb89e10eea4f5c43a8605109a1d3c30a404b8a76360c1fa800b019635b40ae8d59009621b44f0404b8ee20fd46c1853b00160fcc073804b019634c40ae8d6d1ab215d40cc917723de4a142eb901f09aa18146848115117a1fc40df80870a0614546a64115822a2a742c589c3002e3b8208acd410ec103fe8cd91b081971dc492b80e71b060fd41f981151a5e07dc0058d570eea19143a780ff0195045602580e707ea0fcc00583ef0ede066408a81f70296057469589e122f246620aec57f0ee216820a5c1f70c0a1d3c3c383f9234234ac2bf81b70b92055c8e94115833246c43f987ef0fee1fd443891ef113e212c4f081151a5618fc30281b71a061d3c49e87868097039c29d8d8307ea0fcc00583ef0ede012c5918b2f16622c940cc81f7214a1fdc3fa889f1096045621983f90e9e1e1c083c60527ad012e07383f507e614ec1f7876f0096347c6899087020e212444c8433236a0fe48b5410787de14ec1fa804b07e6344c8438d831a3a002c45f87e110e21d7c0b989e105f61cec09e8d1909ae3482025c0e70a76360c1fa83f300161dbc0258d311ada07c494c8199236234243f987ef0fea1d5c45f9177109610cc21b83f90f0e18142eb871f0eba1c5c6bc404b81ce002c0f9804b1b060fd41f98d2f0e9e032c07381070d261c5c6b9410787ea360c07fc7151ae5012e0f9819923621fcc3f787f7117e1f848bb91ef113e1d7c3b0804b02f246d4322871f0e421c5426280c90c1618242ed83cf07a601f427d903281cf360c1fa8bd70a762f641f78bcb07e62f342d582cb01ce2f241fd8341222e4be499d88bd118a231c0fd81fd106a226c426910f10ae10c417a814b11161f6c30487a50c7a151419140e781ce1d5c1fa853b17b20fcc5e6800b0ee2032c07f87750c8a1c545ef40e787ea14ec5ec83f3179a07ac0fd8af302b20ebc0738903179d039e1fa877101ce03fe92b8bd281cf0fd46c18bd70016278443988c523662ebc5ed400b822a1d5c29d83f500160fcc0738ff9138626ac49681f70195039e08a8757044a14ec6c183f500160acc1f783f302ba03fc07382170392041c5c1902703e607dc592410787ea0fcc5e68af3179e07ec06586b70f99039e0ae80e703d60802073c11507de360c07f83f500160fcc159810301ce0ebc825931503320b8c69782af214e0f2c4f640ff835a03fc0118106855f34fc35b8baf1add039e00583f50a7604543ab83f3179a2f3c5ec80e7019508061f78d83022a0ebc0f6815900160fd40ae90bf02060624034825106ea1a0a0f6cd7103560784948415d83da0fd429d800b044a05740e481150eae0fcc6958b2b03f6032c1008baf1ab508061fa86b31abd07b61fa853b001608940ae81c9022a1d5c1f981ed164a2bcc0fb80cb07ea08045d78b3284030fd43598b3683db002c1fa853b044a05740e481150eae0fcc0888bcd03f6032c5d78bdb0d66457a0e4cd5922c62cc20aed141022904863928694822b002c09083f517920fcc29d8d031a1207dc3a780cb175e342c3598d0e820f1d5c6b881ab263a02d40f1815d03c243b4254400b82061dc4951800a80cb0dec1e983f9085e50fc2ec400b87e601940e482b300163954336820080170acc032853b1b060fcc0e48e511c9e30441e684690af61c7c0908d9d0eae1dbc9458199020e04545188a3306760dec1e983f905fa0abca1f800b0bb220f444288970c7e07b420444698e3e0fcc608819906760fbc26a84691caa4a2c36b83d288d3479c498929f054e1ac48fe9296879b0fcc03281c90566360c7278c1103320cec1e68200885f135415386d723ce3952202c4550bad0f3632f866d1caa0f34335873b1ca50f3643d8837110e0f4c36b85da84031a0c33f823b03df1ac40f741c987e6360c0328119182615d4159833b039208ec34286b10d0642343358c19266e305a0e4c3f300ca046415991ff1052231c3b0875f03921cec1548c1683df3d643b04065a82e01920c5cee51db5030e62186ef211a3102044c897108e07ec061919680cb019408c80891b06040c23482b3067604843a781ef17de308c0739273019608ec0f58d8302b2080462a818b253d08066c1820086eb4c5c3bb42018dde315a0f7c065023242ac08182b3067604842ba81c90ec249cc45e823b10de165c0f7848106ea1ed410043758ec208ec45e873b06e90a0e3ff82408403360c1f7877117e62544619908d0d061cc4337867124b24d748b9809103564c5c01341efa11a1a0c614866b266e309a0e4c0e718561acc5d78c2681cf1ae435b8baf18c901963b881032546019461080e70d72310a073c0890ec2231c42688c5113622f441a82b3067649cc01b88bb1b061dc40818469254604840328beb0eae24fc610893b187605a416580cb03de07f40e483f906f60f3421880e704420bd408f87cb10261e643df86d109ba18242a184890a5107263ab876f1382310a065c761118a226c3b789ed0187115431f40658112360c3b88103254604843b781f701863704740875701961d844f688c507f2226c03240cb8d723b2a061c2b3011207dc08381150ee2040c95181210ede0b2c0cc801d07f20ff41ff80cb039236ac5268a490eae1e1c30280c3102e10dc26f84568393) (ReplayFast.packedGroup 6 0x185e311900e8c2b016402b86730e061aba2f2c6630cc9167615f83e68af70fac208941324a1154e39e873f13d11526a6d845a88c70efc231453b80a601540c745298dca1bac18888da8a430c3c6be451b8a3637ec2a58e028a37151c2a68e0c83f307e490c80c702f1142630086548a071b1c3b2876d25a5020604090f889bf001c17944dd8dde3a6a26bc5e50a6a11e2066c63b019912261f783e0888f1d5c2e5932b0e6a111a234d1150b4d111e7d089ea885f35742d243cf879e18da204c737080b163c2c6802687ff37bc73b83fb1c6d0f3e3c78784879b2aa463343cb8cba077432943758f1e3d4c9cb865686e33d3c341432383e6303217ec3f506e10bee81d82c507350bd60d2858f02010b8e041902a819b1464066904f0aa50b3e05080b50ad90ace7ac875a855f10441f583e084574b5489c4201872a0c4a0f6ccb9162632246389181176d06b67b18fc7059e3f2a0aed15f160e046459b414d8b02163c09940cb83ca057a061c2bb038d03063a8861f1ea502ee2bb86071ec9012e37783228017012c6354007a4c6001c0058c6b000e498c005804b84a21bbc8468c68801714ec0038d8324c603040d683ef001638b43b8804b24ae3b52025cefb03321dbc2c9811929f2030c41088271bca45dc8f787f50eae012a005c251211a002c00392631b0600769a38f028017007406081f7000e498c1f782cb0332002c4378897282e3814322854d2275002e00581ad0232278200ec1ad0016046406081f7000e360c93183ef260e1fcc8b3887113c253e4712400b818207dc0038d8324c606b41f7815d1d9a38640cc80cb07de360c003926317160fcc0608e1900160ebc0f6815906e606b429d85ab0ede0b2c00e90231fca0ffc1fe91b90432036406980df029a02ec1978f251ede41243e9904100521522005c00b1b95032e08780ca83eb04d410b9098839b085c7dc40c1835a001c29d8d8307de0fcc3b8876f018237d47318c151ce2066492b8e5128b253e408c85751042209c8bb87f510e64a14956859d09aa021c28a8e46818303046c183f3000e498c73440c1800e0fcc0608e7707e6001c06086ef292e39d2060c0c107e61dc492b81cd213e4a920e6c77107e6030492b8e56818306b40038d8307ea0fbc1f982cb039a030489981991839030616583f307de0fd40d6876f0ee203047c4923f232903062d5822b13c221d443787e5112e07d45a69465018107d61d982ae839b1dbc0e692350aea164c8998c1d14822a2c08a89e106f64a5c436887505fa45dc3fb88290bae4a14983929b0c12182c36b81f5044247da0e6c5930b561dc43b781cd0fbe225c1008373018205a41d98d012265030615988750fee20a491f920306c22fec0608b4c8567510c85e89e08403164c157833b232a4c641008a8a855f2fec1158d87044b2b744f0420182320f1457c41cd8aea164c41a886f110a27842eb8a8b045618143a4851b06f507260f9917c835b06b43b78df6835b14ec6c183f5000e0fbc1f98771035a36146938be11aea066469c8d7b03ee072444b86410a7e152c6a9923b1ac215d444180870a2d07266938be11aea066469c8d7b03ee1fc4442936d2332040c9518d60835b0fd41f9853b0c0a1dbc0038d831aea35ec3a7878707f22f8469c81f725d60fd41f78d2717c2066441a8885079e0f4439382a70bb6135436b91e702cd052e0f181aa822b20dc43889e0819753d480540c3a312462c80f40658c0a1c64320404b86f642941fc8efb28665102005c3fb1066407a003c0650ede360c005804b000e030c0659203104247bc8bb833b11de1c7c39c8aad033210141e740cba406208c42388271136463c47793d707f21ce4a1f40c38096002c00392031052231c061815d260a46cc3ea40c38ee2495c025800b000e019490188270fea032c6c180c320160452061c00b00964c1412880c2822b1dbc98292031046211c413889b187607dc8c7833107f21d3c3c386050c821c6476540659b060fcc025800700161dc43b79257260a480c41091ef22ee0cec7278c11022a06643ab8064822b480c4138873067627847e68d9c819714ec1f980cb1c760fcc29d80070096002c1548e6b0e760cec1f991ad0d6639ba065c04b000e0cec0058d830196052c0cc8114829714eca0b8c248197012c0058007240620848f79177067614ec3b8876f079e407c1fc814b01962fc492b87570f0e30f430291988297012c00580070676360c08acaad11e5039e0ac83af2575032e025800b000e480c41091ef06760f3c1fc88270fea45dc3b781bf010e032c281916b0bb1032e025800b000e480c41091ef06760f3c1fc91770a76360c3b8876f24ae032c74f85750e9e5102065c77123f6145435884d5199a46b2003c3ef0a76001ca4b90c4800f032c0ae800b00960fbc98280071801032e0ae83ef0096002c1f993051be103060f9817902e606ec0e08645019200b40a785092059001e0fb8007006710dc90c88470e423e8a003c1f710760fe43b78033000e1ab41b08739020e209a003c71703ee20ec17c80c10ebe1c841ae88270fea226c0dd81c1251e4f5c32281cd0a3a14242238007017d030645e88c50fe2208c44d81c1135e191428480be806707dc41d82f907de0b2c3b091ab117a23143f8889b037607049eb8645039a00cc060851d0e32142451087c28097)) (q (ReplayFast.packedGroup 6 0x15c3b244cf84b60bca21ac7970bfa4a8209cc435027104fe36584d0827304e42678603269a05ec029800110ce17f430a8001005650bc85f8a4f0bca04fc4f145e58e7a00ac2f24615a91e0002301c139099e17f400087970032003432e820f11b9133e267934d005600041d489e30e7e0efca1783b5217e179624a89368a7708ec9b544cf8272418426780010a764adc00244cfa69a04e4000805700a600ac14e823b099e26b47af856ba6d6278a267c0ad013e0154029812d042a23dc47d4139a69a1494267805700a61d9400c800d02711496000802b14960efc1d483b5285e278c4d6873f0d22481c5278a5514a1133e02a8053031e016402a805329a61ee447d43c58c2a3e7a1b5c5530eb5087602a80530032003409c81890009086e7948f430c763cfa0ffc00100aa014c10781908367050c19c8cca8217180c3b94049a38e1be43f440018056000402486bf0d96295a024c8a90002014c02c802b099e295a000c00100921b2c364934c8093016402984cf0091017e19c93988093000482a934c80030124000873b00be1acc3ae88c7109a1954a1781b302160a2c12881ff12ed06ce0008293036600ac9f4821c83670124a1780ad013e01540298019001a084c0d941ff8cc60154029831f11c61eb20d9c1332421017e015805900a6190452e404980020ebc000802b036601241e28a608093017c0d990bf005629744f1805900ae012410d86b3155608ec085d29f26950126000802b0366278c02f90bf067207fc5258a5d0e7e236402486b105261afc3ae8aab235a295c45e88bb006e042c437836b14a229545278573266e423452c436b8aea165c9d186f50bc907fe0d98001005629744f1805900ae0ee485f81ff04760a4c55586b30437086c52b41ff800200ac0d989e314ba0ee485f83390e7e0dac0158a5d00ae014c35886b3054207fc52b436b805646b40818f2f043b1bd452341b383660004149813a84371d347b441b38002015c02986cb0542505c0d941ff975e06ca0e9c6f7132904ee0298059099d03fe3c7945280bf0ee4000c71f00b2014c3d180ff0002132c2ae891b0dea23f2000c7a3000203fc480906111661e8c07f891f002e241488d88c511361cf433188e503ee017c9eb40ff81fe02b404f805500a608640c840ff80ae015409d80ff11fe4b5a07fc1d301fe04ec0ff805300aa064429d81032112154c10e41ff8a7604b42fe9257137104ee07f81d3000229ec33981fe81ff014c02a819103d614ec081866303a602b402b836b043604b449487e70a4a266c1cc88ff1f060fe409d89a10dda03fc4dd452583d6198ca458692843700044d9866513ce1c540f5871f0cc602bc05683f908562a1c1f686b104350dae0e9873d00a601540c8853b0206087633181eb00ae015410e83990ea20fe41cf8433066e4b8210ec21d0e3e0dac21ac05900a6132a1b5c71f0aba27f437a89e4843b198c0f5856a83a70004459805500a62a4c29d8191025a07ac4ea821d03a6280c1b583f90da10dae0818663116649bc50141d392be04b44ea8103015a015c02a88ff1f0604ec51486ed24061a3c55e400191661e9400089d515d61bdc451899480031e943d18663015a015c02a80190002005c0e988ed06d60fe41cc88f107f623d41f68ef51f290dae00b8593015a015c02a80530032003430b890522364aac45e88c7106a21bc426813311ca0dac47a81a7086246a40d88f25203e40bc44e8fe483a7000400b85930a76040c0e9915103ff14ec3e5805300aa064433180ad00b2006421a83f90a4a171c0ff83fb14221e3c7a98789240a3e547d9872d10aa47b47c585ec8a4b0fe433180af013e14944f483fb14223ccc7ca452587f2491a21ac1eb0e3e198c02c8053086a1ac426744358866212445f875d150e154c31181fe84370164029865109a1074e2c986650f9500063d287a30002074c0f587750cca23b20e9c639015a027c0e9821b20d5074e02a805700020e641fc86390f4a198c0e984351ee61ce402f93c6886b4aac4dc40018c721f3400081d30aa6017c3e9426587f610ca02fc7a30cc6016402b805500a608747f4906720ba3ca402f921883a7016402a85c70a76181408188e680031f3413286390cc61e8c056809f00b2015c02a805311a2086c4788fe920ce4174794873f222e0de49e388c70a4a074c426800108691f3633187a303d607dc3ba88e484cb1e943d180af015a0154029911b0ae622f44378599020609940f5818911da23c41b58fff08561a4a132d11b118a226c38f805900a609923d2c05500a61e94081818f0f991f4e2a993c68f9b0d642c9899e8f4b4c143d247cb80aa45623d2c8b30f460d642c9805522b2247a2b5c05700a615aa3d1c169015a027c02a8053042623da062c0c51ffd1e6602a805329a51dd602a942c8e3f1dd4056809f0426198c459871f0eea07ac02a805707320fe49a68053031e040c332883b217d1dd602a80530ee91c7e02a80530e3e1dd60c888f7285d1c7e056809f042600ac4f181eb00aa014c0c7871f11664d3439f86630032003409c921900ae014c18c876584aa0a7238fc10311664d3439f866300ae014c09690bf0ad70ce48d692230d6215aa38ac0550da33ffc349d0c700ae0de4849467380aa015c47f80590c464afa332c7511ee5198e516865580b2014c320c6cb099d) (q (ReplayFast.packedGroup 6 0x24ce2ae83bb2482453c264492f8ab21962468c66f0ce22342496c7330e561a4407783a292533c3c3798cf6888719ac50444398872110a227c44f0cb121ae07780f110d5247e33694a4882b1a4433f4155875610540aa839892371d5ca6741df83be07c40fb8b9c922307dca53490f97821be4619490b8f661bcc90549059e823f4c0b8906a92074acc41849018d621a1247fcff90d625314284867f0ce21dd2115c66f045523f63a884290c521e1a47dc1f1243123d62b988e091e74f5c22a918e80931d7c463884d118a226c0fd91b50c8a4864219851d019e075417c804891e317dc3b945cf8afe173a477c20f1b2517d693485f48da311e436848ed884e02e220ec41d083e02e2474c00705e1234609788d091cf18042d086758c02160c3ba85a88b4719dc39886750eea168a472d24b0321236e0f480b88d0f3fe446d455387523fe4358815900e2104c6a28687040a02e424e93410aa6461a471c9410a7a3f2246ec41712823f2422c882d0a7a0c2c05c48db82b20ebc0388687041a51bc3b248d98c460dd246bc577213523460938026916b0844416c3a906661162268c78f10ba134441640ad8bee02b2459c35129910dd63c783748e131c2c38480b89073105c41c48a9a22610c21b6c3eb0359094e129836c913f271481d8a64913b03c40994883877e220a015c20f005522662ff865c911b17f44b6488b865a1dac8b74889823246b2441c797122121ee1a681e703c621ae49a83a290cf4c741d143df88220fac3a889411f920f7c4df485d8c5240622d9c5710b6521660fd935090ab07cc8c0485186aa4912424cd770b8920f61df8f3890731d441d5845a906724e43c2454988c61522416ca9701710dd61ba8782902f07c43d64005800a0e62409c327065e02e2403c74d0e061e2a3fec1d902c91fe605280b504251f9e31980b88fcb105c7ab86628fc31e1ca0887848fbf238c83141b38e8a06ca3edc74706ea42723a5c3fb03f621ac3a547d589d649da3e9d4ab11911f3637b8b12888b11149ce47cba42e0dba3d2c4110f225004a2d878486570ccc19547a3a0a206a41aa94028f33083c42840538c3e014a234d46b0a210006000846885c70004171408180020202223c001088d15260008548881300042044405800210122bdc0010af50dd60008374885f0004217477780022722122c00104891dd60008d5c8ecb0004998445b8002116a38fc00123e51c5600090f68e23000490040e1800203822f0c0010bc11b4600094b48d270004718469180021dda347c00124910cae000832a8d170004497467380022532332c00128550ca600083288cc70004a6d4655800253c2320c0010d150e8600083a08c77000477046178002520a30ac0012951180e00093448bcb0004a054593800224ca2b7c00125dd15ae00092fa8ab7000494045538002489a292c0012451135e00091248173000405c44d18002156a013c001004d11e6000911488a3108492344458232044459344358cf251421eec34707724b6a1e2c6f51cfd039e1a6842101cd0f06a3488990e7a4a221d8c6f719850e9e30f86ed292a17c21b5c1f1021e40a21b2c1951ec10b7e92e85f0835b1d440d642dd87f20dea152c73b22ad0876164852d061e1e120ffc1991f6e2b5442b41ed8dee32ea0e9c3b1116506b6000841710590696396847909ae490a0d1c2bb279243020a2c35502a60bd20a0c3b9228504ee09d83dd0e2104ee27587810dd1046e5618731023504e608185d0823717ec27590a111ae17c2058cca5162607b40f88bb6815f000491640ad8002187c4568375013f187c974405988461c1c3c240578bf6263a02acd3b1cf2046460f405387d64dec0d281a31de900ae1df84588037187c82640198c5a172200bd19d0c89001682181608003000400283c111660012006c661136d00160008005065a005c0a0800100360ed402a805311ee005c00c800d003600041da8799026602b404f84350429006e00d86f70de62b8433693ff289d006e0068019002e04c40028001065a23a4000805500a6534c2289210802f02bc00b8059027200ac3588005000201540298297065a0a3c05881ad118a226c02b8189074e006c08d4057820606b445e8823001a027c04981690002015c02a8053027604b40a2855303fe074c20890c721263d047ff82dd1f1907fe8f4896283a727648c489a081630014015828f00020cb414b80af00b204e435881ad118a226c45e886f0b2600040e98103074e02c20e9d1a903a502be05781fe83a70d9455141ad800205141b54059800201540298059041e50a202cc001077e016209dca8f0dee25f202cc017027200ac358805900aa04ec0d687750b8e07ac2b741ad942e1cfc39d83c513e104ee83087ca805700ac09cc00500022bac19681d280570014796800100b2015c02a8053077e50a40ff844500360e6409d8f690056513c4f18a570d662a1208dc791023502c600087910036005c08d821c800b001409d800509a2000402b805305420a9411d83a900564d342b590be815f0efc0004005800a1b2c9a640058272001400080b1013e1b2c1df81ff0ad900162688139000202c4057809f00ae01540298019001a04c4002899f0d9614942b6908b100e534c14e8797012623a43b9898f05be06b2002c019001a04c48308f8f000913460298001076a) (ReplayFast.packedGroup 6 0xfbc0d146c78d8e43224f1c5fb166923f63c788fc8a430f6c29049d98b0648824eac0c723a1272e0598c7e892b1cfc24a447b88f641d2349cfc30d2527263b7900c938f17ec50d4407a826101a38fc9270e3d1996a098664801b1d0400649c58d7e4c849b54105806e20ac19c87a90209270e7f58759078e0c044e0c6bf21c526ee5f881fb15e926de8518bd8935f35443d68c72935b340c6878c6d1642205c5e4497da7aa2f0a483c3ef25b123ee1f792329017059c8958da5168e23ec5fa479d811e420a32dc01501224d721cbc09105e30bcc17883270591093e923871d0f1e188c7ab824f20b2028432d83972115199e30b865882db05b480a46638bee17fc75645798f1e41622b5c143120e1eaa221c425084615aa1c0cfaf0c66198a1a4c41110650c06221897d0d6626b2082c1051056050c3d58381043e0c04134880b0f3a199c2bc879e8497092c1a449ad8552505c2d846a78e9a1a9a4bec04f12fa37ac22186f3282e32524bec6b10d0a08ec9b591108a931e443a7854892ef1bc472549638aba28ea4afc1430d11251e3af9219117a0c643f8939b05e50ede5fb8c67178a306c1db8c0a8d4f1c2c353493f8e9a02b249ec34107a524ee3c88411240924de0ca81bc926715cc626492d925a1bcc5e2492d9e8a1bcc08c912b1929220e4968dc88b8f0fcc19688828ac707cc322449fa48e271c45743978ac6127c9238623115e0e5c2e3492da70a2fda467c8cf0b064b5a480cea70de23bba475c19301de064246ec4790b4120260f2878684b3096409485d08f9729f491247a38e7e4e82361c73b0d850bd61aa82f48da3083405c434986921f2a361c73d0e7e373a2a9c1530455110e7f984450d6e110c2d84509984e1acc61544e1809e36c43598db4899b36cc3798c88899324f476b44b999121bdc6da44b58b0a135a0f1c1e30f45122e88b88c7109a231444d873f231e07dc2008403243219142a78543238d110e5d784430889118692386231396198a222c9370dde1bdc65f444388861ae411d804f22224dac6f5839d8de6325217fc5971ae50ab6379816684ff04e48d44219855a3ea20a8c73f067223aa027c6b124820544a0b804f0d6208642848abe8433240412b8ff927b21a443378733009e054412382ff04321d4435880ef119e09fc148839e85ff19ac24586d082a326b40278901048e3fe412b8479106225da027c6b124821ac489489ad0ea23fe4027890104a2095c123815105fe109c1ce8abf0f1e1d447fc86c3077618eca358023082b44f43c1439d8c3e027c2fb8405250e17b217fc751009e3d4c30f890102a209443588933157d0546480823b009e05444d68751073a02b420a842105fd105602787510432054405689ad073a240411d878f0f0a20cc18882ff069a4eec07b94ca85ff26bc3ac86ad0ebe22f441191ff226224fc08986b90971013e4d682190ea224041288257082a109c214804f05220e142668444819b1cf439d8d64809f1054210890104a20b142148427135a054425a8219214e111455f84b11ff21ac427b86030c76437426984c900460a3413f880909c214cc926909320d60bfc86c90e1009e0332222c415120226b40a884b507f2154c4d744159202094455f8901082a0a4410c89ad1ff21ac4222863b0046233a222c7511202095c36194cb1ff2054420a827d11ba26b41288219135e111405180b3016e15b40b0802301264852222c21901ee26b41288373252a11147ea8fc71f8211847d846c38d62277a20ac901043226b43a88ff90d6210544ef863b0736008c13f88ce882b1d440a889010d8626b420a48dda5ee24b4a4f46c3a5ee527c07794c2896b1d447fc8791082e20cc1d480a30166085446e4415935e11147e9439d8432264c39e873b0d723a2a0a8c4b506a21d441d78151073a10a4459826f135a1054480825704a201c410c84cd957e3fe435884cc896b10547fc863a882b0ebc4d687511ff21ac44d7890104ae12d44598414896b095c11d89ad04320ebc7fc86b104fe4f643618691096a0544a61818f03220fe420b810303d64bfc9828e3889df071c8f3870509dd24a6a4f813291530ca410883f308bd1c5e07d839c83173f8c37a818a89a313443138374843324ec10c890104aa258a343d37102cd16c64af892884331ac44db8219247649044d54553847609443434219936e505c10c893b0b62154c1fc8417120208ec343c68727623d12343c94711521c5c4a845539ff2154c0ad863a8aa71d44358868513be532a10cc15900e20ebc0c885530d0e1ac426980df12fa10a410c4977929a1adc3598976929b25347ae8f0e93731d441d1826f1065246e2c5891a888b0d6480b86b70d66111474349b78d621a1433f85b10e6219bc7fc891b127126ce316926a935f26bc359941a935f351c35b8d7e935b1ac422949aba82e2afa4bbc9771d31269696b86851343160c4cfc5851271266e37c8d50932b1bcc64044cd8c0613324bec3af1ff21ac433f863b02a2530a4bbc6f11cf91336266853328ce1444052809292a709544a9496382ce1bbc888495f8dde1bdc67a495197521bcc58e494d8dde1bd475c493f96b6385c9038e2289b735440b384db1ae524f69c28c6492771ac492049379d321bcc66045b18d6219ac13885b1294a24da49cc257048e009a49bcff90d621ed49e18257004d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec45a3404b8dfe012c0bc8feb027212e418086c3101616c43ad88c311260e7209cc30102f23fac361875b1186224c45e886f00961bfc01988b1027205fc1bb8b45105e1c021bbc573266e0cdca408ab282f3012c01987590dfe0f1c18090e30d7e05e40bfc6ef1ba505e618087611186224c45881390e021fec8b28b20827336ac6df8dc528623722025c6ff02f205fc7f5804b027211120a8c5730e7e0dda09cd117117645b437786f30b622544671849112bd012e0bf817902a2228c8949117118e21341fa8255117a20d4521886f0e7e0a6c14b8287009604e43778b910b36313209cc1430dde46a409c8b5a82ff05e40198759078e04d47e986ef02b905e601986ff060223440bf817902860c140b8829305360a5c1438f4500970d641658acd009620760b1816525ce1b3407c802101661a8a025cfed1fee3fc479082f7047a031c401881d0095234601986ff0eb20f1c3778b89060a3b1237fc8910dfd233e3778cfa8ff74c447f746ff8eb20f1c180869b8d96438a2cdc111099b07c44a3417f8dde3b120bcc6ef17110546180875902a205fc2668d991b3e50243ad88c3112605e46d1417f8eb20c040bf84cd9fd60f1c4e0417f9cbe00cca0483010eb6054445d916d1186224c0bf8b6316d22d7c2b983778cc24cdc248869b06ee1a220bfc03328120c043ad88bb117a05448b688c3112621bc0a1817f105e1a242668c1682eb05d42cd44cd892213320bfce531cae003471c4171a02a05940bf87fb03b23f7c7aa817120ed0c1618287fb291905460a886d98dde369a0a8c9c311220c040198759078e1b2c36c90010dfe39345b281511a591bfe0a186fe8db3058c0b292e70d9a207c07c8021004603ec05980b50d4641c438686d8902f1bbc4bb46ff96c62c945b6857306724cd45b44305a91a059436d81d9120900ce37f80330962499c36183010eb6231c42686cb119e505c18289f913ea2d1c6d28de1192607ec3d6804917e90c1601994170eb20c0493386cb119e1bfc40b821711a20c140f886f31619205e3798c868dff00cc93383010d96505c467881712c61bfc3798891195e2ed4588885518dd258e3ac86cb119e085c4488685078e08ec836936b11f74e4c4db48d1a0da44a41e34817860200cc365875924ce233c10b9417173e41b440b83c6919f233c342829121c522c63778db4873b00341ce480b991e1bdc6e9476b99261bdc6f546ff8de632aa2b5cb1b0dee2ea2058c0b104aa1742266c6ef1c7d07e637a8e7a820b0bac179910d0ed502c67758ba5078638ba019d2670d860c043ad88c311262344058810503f200cc6cc8da31b3e05e60068da6806700cc05884cd24ce1b0c180875b1186224c01988d10eb20f1c0588105117a07e437888c7109a208c45d89ad11f619849e88601234a22c44708337067a05e45a0800d169105e636183010eb6231c42688c50fc622f441187f103e23aac087843707f20d840bc8319017e08ec02d81b9053a065449a8d950dee32120fcc759078e1b0c180875b118a1f8c4618893117a208c0b38de7168e36946e88db3021e53a40f8849106c2202c0bc87250d3608ec18c805b159104165fa870117cd02c601988d124ce1b0c180875b117a208c08281f90de202c42b586f318dd15ae9b5912b092a08ec0818f2f16c1077e6968d33001a34da058d2670d860c043ad88bd104600cc468810503f21d641e388c3112602c410b906b03be07dc0f88b8d16ea00345d040b1a4ce1b0c180875b117a208c01988d103f215ac37980b08ad717f4082803311a2499c36183010eb622f441181f906021d6c37888c3112615ac2d8866113ca2cdc0068b2c8ad71d6c463884d117645b44618893117a208c15581f10ad61bfc4b187ad1ad212440a187c5020616ec2b8922092c731dc0068c808dff35fc3d68c7c8ad7231c42688bd10460aac0f889ae83f3059c4be936b225608ec0818f2f0df2258a082d2670d860c043ad88bb006623443ac83c70ad6041446189e7042e41ac60786ff03f23d2a4f3c033273e17f493386c306021d6c45d875911a20f1c2b58033020a198446186ff17be279645e8823117646949d1410587aa2f6c6248b0326d60414895456b985215ac4ddc217173e41aa325c6831f4e192a468c033102f0954391d171157e1a0c325c8d11e5d16f66708b8f102e3bba2b5d16d10562c146318c4b028612442de85bb0ad6181439183f916ee1bec32548fb99222d1440b8de88e032fdc5f6800d17e51bfe449800d0dee2ef2325c78f0f110c164dd8be480671d64128834b078e00cc10b93e920d62e7c3778f4b26e207e40f886f1092a366a0fccc1b03f6317a019c34b04a2499c36183010eb623143f188bb22da192c47d80330cc21bbc6da8da71a1e2fdc6e98b4913fe12449d38eab29d607c4a74810f24da1bfc182870102e607e44208a2680671d641e382511a162d145f98da3021e53ac0f894e902f200cc6c8833700b60c641f78ad326120a7247dc5fd06021d6c45e88230dde23ec19c89e5234a4cda4f2cba7092a319247dcd3717be2cdc77188fb1a49192e0b3864b2256040c79789630dea2ea424a8c6692c72df424a8c34869709441fa834b0e3e1a0c3998d2290f71b2c4b1422b8cd608aa20fc41f10f521763c7885c91b31d3c46c47e588221f9223dc73108f523be3cb88ee8347) (ReplayFast.packedGroup 6 0x9fc14fc6ef125909fe39f875d117a22ec3f886ef020a0b2c39f882b06721ea45d79417099219849d1827f270a24ca13fcc431da6122c7434269826e08669b886ef0de2062c9c28c36826f00cc09b81df26e1051e9eb8adb214904de39f83010eba22f44118aab231208ec0818f2f026e09a433087b5129904de39f80c706021d7445e88232312040c555823b1e5e0c04555873f0eba22f44119189006e22ec41583390f52231c42688c511361fc437786f30de2240461b8eb5028e4f5c8fa918f03ee181430686070802191475780cf026e1f0c49b411f95561cfc3ae88bd1046462401b8339117620ac41a821907f6407c7d4837f01d2088412087d1023d051e201814706fd09ae1fd901f03622a1a134d1890b664eca11ecfa715a6239a0efcfa71062509433a4171a352040c0b8417f8a66132a063c0ab018e397a0bac1230e3d031e0ba873f06021d6c45e8033018e21bc3778e572352040c0bf40c7806604b41a586f3018e25d4325819f93b212d4910417f87720bf20bac175060205e439f875b1186224c0bf8d291a6e077c37b8baf18dd05fe39f875b117a208c8c4938b020608ec797881682eb0c040ba8179a1b61cfc3ae88bd10461bbc60d80ed1cad05d640b86cb120505c69638ab2827319ac804410595964a3c4ad40b18e5a3d4a019c3010eb200cc05881711b4a2d1c3b088c7109a37ac5fa81f10f5a10dc6498319000e04141e38deb1b4a0c043b088c7109a07c43d68c93175e379c39d8251000e0d2c09c8dc6820b2ebc12882eb221a0414365829e82e302c49fb8175016200cc0038171049a1b6437786f116922fdc4c98dbd03e2192c4a381111b9105d60ba80b127ed05d605880330602001c0ba8feb049a1b643b088c511360d2c0bc86ef1692378c6f48dc903f61cec09c417995ea2fc45fb945d282e22c20bacbaf0066001c05882510db21bbc6878b4917ee378c6f4810f03f61cec4a34171860200cc0588171000e0b2c3ac83c704a22ebc34d81050632438c83f8299050a3d04849802d043e09043ff91d904d63c9c39d87a682e31b64058c03306021cfc058875b117a231c411884d02e208f40cf81671fd605d4457849f0c461e3c29887f90cb217fc55f417582fe0c0439f875b118e213445e886f173e05e40ba85710b3209a43d68b1b274a2f0a134cba90222319a0bfc57f211205d6180873f0eb6231c42688c511362e7c9a8843307f205fc3d68175178609a4677417f9e1205fc6338269a7ae0d1c7d9860526ca1b84941419f92fa46240cf87ad020648240bd8b9e847b05c405883010e7e1d6c463884d117a20d40198007047a3fac126826904fe290c1828365181238545ac91cf24661bd4331436586021cfc3ad88c7109a1744003849f248e508405283f9237e10c418c84ce860b3b6c5d4859b18cd09fe39f8b9f26a209fc6048e1502722d6213fc3010e7e1d6c463884d0ba210dc219831907f2133c7ca8041113909a61a5823d806602c4180873f0eb622f44118759078e059c8c48103241205ec4dd419f97520aac633417f975238cc42c8f0882f32e1c66c8edb287a3b420bacc9f16b250f47144171816239cc9f280b116d60c0439f875b117a208c60c82ab02ce3fac4378033049a05c472a91cf022239942cf8587282e1a0c71e87330e5619bc2408ab31c9217ec92c92a682e30934739864b0dea39220b5c19f06fd04e6088894681631cfc01983010eb622f43f88139016205ac39f86ef0de63d144a88abf178a473c0f8811119d206ec2fd836482d704e405540b1816209543918139806602c4894800704aa1b2c4518683052e1cc4399872b0456133c55992a7008203bc55040c78de6329a058c033018e0c0439f875b117a208c05883010e7e1d6c45e88230dde1bcc37881391901031e06383010e7e1d6c45e882300660944003816b0dde1cfc0ae918917be133459b415d82ba457c5c4416b8602031c01982510dde4224003873f0eb622f441186f102722f7c47d9371128e040c8c94139a312040c8c98c37021e2dfa063c3010e7e1d6c45e88230dde34dc0b5918881631bcc7a286ef12a251ec64040ab8dde1bcc659406391b202ac24f404b8c6a1f9a019c0330096018c6e38b471ba24c445fa406382723fac361804b06021d6c463884d00c602c472e85bd189502c6031813906023fac361804b0eb622f443780331e8a031c2b5857304aa0c04361875b118a1f8c45d916d105622f4437814307861a24448830502e20a5c0bc849102ea040c0584179997e380474c85d1063e1b6c7fb40c796d620bc60c4063827209541808feb0d86012c3ad88c7109a22f441a83f500c62e3c72e8a431c3a174408184cd1895018e019804b02723fac18086c30eb622ec415825502fe0fd4463884d117a21bc41a941700c62dac521817880c715cc16583010eb622ec8b6835902861a241828171052e0a6c1438acd103a3c847f68ff71fe2031c01682f7044e08f43ff880123b21ec4134849100c505fe1808b871caa3b0c1e18e150ba2040c3e281f1188105e613f8b588273012c01981670272012c0b381790eb20f1c01983010e7e1d6c45e882302fe0ddca3d856a86ef2e1c1828ec282ff012c0b383010e7e1d6c45e8823271608ec18641798096059c019813906022ebc361875b117a208c0258167006648248c441399b8e)) (q (ReplayFast.packedGroup 6 0xce40848aab0eba46b411d88bd02063cbc41181410dee3d140768c6682832f0c08c8cd8821300dc55f4069806e02ac084873f00660c0409b875d117a231c41a884d06fe0504714806919dd050639f83010eba231c42681410dee319c0fb93511c65050664f8175178504de01b80ab27cd04a664f86f71c650426055803702ce1cfc180875d067246b408188bd10464e2c11d810902521be416b86f7026e3cbc63380ed23ea3b4209bc301199247d461a412997864e1409b8cd8821332c460c93851caa3cbc83c406987f6443c1688430806f00cc01b804787ea04a201bc109059602ac39f80330602059c19c823d028246b4023803706ca3e6201bc73f0eba231c42688bd106a2aac19c91ad006e0fec8878dd90861011e39f80ab060205043ae88c7109a22f43f88167155608ec19c91ad0066042411e804702323b448c791f507f20fec18c8e1507de0bcc043819f08ad011e39f80ab060205043ae88bb105622f441a8167155608ec19c91ad0066042411e8c41008e30241fd901f26a201a40a2816a808f02ac019810902ce08f4620833906021cfc8d6880502062aac11d8069028a312c0238c54828300cc055810902ce08f419c873f060230644448e54821302ac39f8033060204243ae88bd118e20d4426815107ea096c52182590282382a12cc0ab0e7e0424180875d117a054441a83f5118e213412d8a430dea38cc01983dd02a1006e2fb801a8033161c3a780188433040c7c74151860202ac0b3873f0eba22f4411821902a203b40c5415181561cfc180875d117a208c0b3821902a21bd4633424f8e32191210cc0ab0602059c0b8caab04761cfc3ae88bd10464624081813682a330d40768ea080d315cc034412da21613ec4b441098156392437a8e72818f3cbc569825d000102ae0638109025a02ac2ff917111b102ae01981090e7e02ac180875d118e213445e883502a20dfc37986ef076e32840ba8cf082a30424063812d24761bbc379829f1901018e12780628213031c019800702520c0401980c7015604b40a8923b000e04243778171043235e45ef93531a49086639f875d118e213445e883510462aac8c4823b148641120b8c73f0eba231c4268171188605d470b41098dde086439f875d118e2134462889b117a21bc3f888bb09ee16ac08282591af227345ef93d703ee10cc21b864508061004067851d0f921fa442186190aea27848dd8117021211fc8eb866906861e7a12cc73f0eba22f44118aab231203b411d810312ba05140238c56828b15d4034c2632765011e3a785870bf605144d993fd09ce009c0488069008d086691d80070dde1cfc3ae88c7109a22f43f88ed31886357c0fb8aab231e47d411d83f906320bcc04381bd033f0654963886282eb07dc13241718e7e1d74463884d117a20d46ac8e1104fe2aaa055c0ab0066031c0b88007025305ec094817482f7096c56241798bf636020b8c0c7025a0c0491d817882a3001ca10412d957e031c019873f0602001c40b875d117a231c41a884d025a249c12d8a430dde1bc4706825906961742096c73f06021d7445e8823018e04b40a8873f06021d7445e882302e205ea0a8c6ef0de205449b84171820646249b8412d957e205c88b88c7109a22f441a80c70e7e00cc003812d04b6290c37786f102e2067c0fb894702061744706419f828238220b8c14117fd04b610c80c7102e445c45e88c51136231c42688230de21bbc9b88eb5186e462408192a30eda1d3c479411f825a248a063c17104d2067c08f873f018e0c043ae88bd10de20d40198abf0bfe1bcc3778f4522e2338c5e291a9020647ac65083ed068e050412f877322a6425c0ca92e709aa0bf417a84e709ad0e768f591a882e309a40cf811f018e00cc39f83010eba22f441a83f5118e213412d8a4310de05c4a10818a82e3096c0b881410dde387a17ec73f06021d7445e88851e8a4a146744269833e047c063830100660bf41ce873f0eba231444d88bd0fe21bbc37983c3091609a40fb93d7251e4d444f692190c8a14744b78403080241f2134c6f319be09a464e448b8de62ecc5de82698ae609a21e1cc9b17764d4c66a439d8066047c1bfc25502810d2e09186910d050bf639f875d118e213445e886f106a0fd412d8a4307ba1bbc70b8e1f02e3096c0b8427f8476290a134c73f1f521b54927419f823e00cc0cf812d1f1d067e08f8033025a09a43258fa7033d09a6063811f069609a437986f119922ee49a98c9884d300cc8c2811e82a3062c0768c36826f112c2d2411f823e0c1413f8269023e00cc09b8baf0e7e0c043ae88c31126054443d86ef05f905466aa8d5f1ab60034a0b8d3c823f09a413f8137018e0c040198aab0476047c1bb8f450f6a4e140a8437785520eec2ae90e90a661e84265411f823e4e1443d8baf02a31bbc39f875d117645b44618893189a30ac0a88c64823f05a443d8baf023e0d961f79420823f1cfc3ae88bd104646244618893106a047c8f590531c2637f40068e0e85fb1cfc3ae88bb22da230c4498d691a8e05446bf411f823e300213fc137018e0c04134827f05fa0c16377899485fb13dc16586ef0e7e1d74462889b117a21bc3f889cd17be35e46b48d5f13a207dc9eb91a922aa4d444f692190c8a0f0428e860f0072042420080cf01361f0c3f581a108ad09fe09b80c70602) (ReplayFast.packedGroup 6 0x2cc2148832877313641d243b5814250321d6c5310a5e1e221d3c5e9200d095653e8791111a4c948a382550f4a1d3438643a58e0e1c1405c42658e8a09921cfc39f1d461be466d439f8dee1bd4662437f8df21bdc706436f8aca43721b4c23504390d2e3c8841922e90bee1e99285054e0b0e26a91e6853f325437c8dbc84971d3438192770496452a144c6bd074d09fe081800084f336e437a8dc884cb2304a244001a58a000212fc01b0c3602b212ac7910882451c89b8788849b13ac498424b8bbe4ce20ffc27f08bd07863589241060105d60918ccf0dea33fa0b7c6f5198d053627c930082671c0c1a5400384aa1ed41b48002806f185c289400382660fb44a98002802f161c9b2400382660fb412a837f1122000c1b7868280070ed4099825522860dfc1f6834704f207fc262942102ea224401b82d106b2092c132829f0956005c00190d70bf60e7c1798091113a1a4c0a687790bdd000e0018c1d16de36a47308e711cb23de473440038596085c08184f726924ee42cc8875109a0eb482d800302de200c048803f0f7a3df424b8f2a82df227448a83e2802f0b441bf821702ea00dc1f6824b04aa450c44881ff068e4f340f0889d0bf60e7c2a387b9008214fc28a816f09c615b405182c307c23dfc1fc801683ff0954562417584aa192a099c133006e0ed40ba417b8922097a099c1330e9e07fc1fa8279049a0ee41d2889102f6192c1da921705e20dbc048892884030c649bc413383fe0fd413c9421049a0ee41d2803705a222440bd864b04ca485c14f84ab076a0bc4048803d0266080407a89c70a161ee2100c2890dde39d46348e351e063b7438d8baa83ff095410082790c960ee41d2803705a2174417d81ff09710bee2ff857884030ee416883a5006e080414482fb0b490e7e14b912885f71bdc17d420184f20ee432583a5006e0b442ff82010f1e02b430f801b0e5a48740eb85ee840308040ffc6f7192e328c5e38cdd196a2c7c67683fb03fd0d167638ed909223a2219ac6eb0dca1c1c9804279876a00dc1b494d483c3485c0f0411f84f20c4c08f42fb992e16cc67942c182fa2dba144ce37175a39dc6f78ef30e963c32129c2c122c202cc05b8707079e1e2a100c3ff09b906462c585c123f21e1a0becb5d07f62d2a091c6f90dee3b0201bc03705a22ac40c840379fd60954321864b11220ed41cf89530ee21dbc1a283a522864a74168875107360bec8948683284a534419a88330e6219bc0be9259051208043288037138e19741298123004d197610b88f70cba3dfc46987b90889197658e86ef163519469ae80412122024c28780a52679190e1da8abe873f0b440c8c3b5006502be0578191004d0d2e1a58083015e21dc013439b8ea2109c137839a82fb0e7c0be829c890b15342424037818223f430f80370bee109c94382de82ff05fc287461b8e5a498437645d18c5a1d3c6c080190eda20248e645bd87f21db43c341bb83e206ea2d9cca3163e1d2c67244cd899a16cc0fd8c6083c34f340f091ec8b672dbc2668c1c83c302cc16181e0802f2c7c67981fb002d05be5b7816f1969169637b8cb487cf509c5d541e187c207841f3459f8dee3b7a26ece3718d637bc5d68edf03fe3c1216ac4dd1d3905be0b78fc505aa1f7a264c4c91611166e1e582130cb915f6a568f928a974d8428a45478f42404c28b45418ee2150428b4335a79e3a0c19a42d3975a090e37b8b1e847f0b4c67e4003847e000c12144fb8cf2064677e84be80d701ac106819089af1bdc67944cf95b20baa1cec6eb073a1b921eeceb707b913360f981f11ce113265d181f716dd1316a5f88cb07c512be25784ca89870a0487144bf89d21baa25ccc6b1dbe3c1471b8bad03923c3225ac8650b95127e2a686428917008c48d43f187e2172223fd08d157d05b67ef816d1ea9100e9658ad715a10dbe39887330e5619bc115836f0fa64a9a1f8c0b5119105be7b3816f1ef90d0e1a183f1097e13047aa43f19ea2130c88243dd9d3a39fc2a58e96878744fc9818ad0876f180428a43b584aa42321d3d13f0d3a2b421cec31105810d2e37386e9010a02ba1a1d0f521e213147a443158ca222da17ed0b5216612dc79b42d187e209541da8f76853f008c00a813284ff028c059821484d3198437e857c84b3253c12c90cd1e7d09967488c2d1d123a5c5bd8db703e620bc088939484bf2e4c77481f3189d096e2a38ec084b340842598f3a833f0c2c386416b828605aa0bac8a3238505ae8018ffd0e263fd20a8c7510159051636589a4826f1a4430a897a81af4ea43ae40019e5e3e9c300907b26ba010c0008ad300c7024c05280d709ea4572023c8fd0ea217dc023861f013e0b7c29b84f1074e008c0d340478842030201bc751013d00ce0318037026e00cc023876a826f00dc0318bf502ce00cc09b81df270a371a09bc063006e539208fc3150f0904267d38f2f0d0604940958690815747fc6c64063806e00cc031804727ed018e01b86ef1a1e00dc03186ef110501a60cc840a80c700dc9fb8033047a233c01bc033015600dc0348145026e04240a8837f023e17fc031873f06021d7445e886f106a1bdc7a28c671c660e747774151823e1cfc180875d118e213445e886f106a2f0c66c837f193e0fec80f8433032a06640d88ce92352186c6704145806e02ac39f830102ce))) (q (q (ReplayFast.packedGroup 6 0xfbc08d866d01860aec88184bf0cca17948cf8af122325262261c797224110ae05180a108551026350828121190ed606d80d10a2109ee1da912c828b0ea40a2827a86df0944445427b8ea2105c2f48940828b09ec1b78135028a0ea4204436f84f604d41d4827106de013c3db84c286df00143ca83a90f6e0a8612d836e84f70ea413d8fd307520a843d448079e5e00b213dc00504f5130e261802c84f70ea413d48058eda4cba401d0950ac920063f592d68ff7185c047913484eb0adc13a47f98a9a22521cbc66d0d2219f41cb47eb8e62440c23c47e7846208d23bac9a709321dd2380c7570e011f7e30388948e2f1c5c39b47dd8bfa2372021c09300861a123e9c2950d0511d69728533095611d42f647d199061bdc6c244098d961d447e4841711c618ec0f389df27860044a4e84090cda50d23e2c043275918de8da8c6a88e304241e6427ba5a2079e4718941082e1c6c31b913703ce09ec23847c38d7e19aca6293f48f7b13ec2fcc939211905564a084170ea2055435f85f88f6f160c9f4899f10611ece33691908f630a141ee47a98f661bdc0ae479f87de4fb23b5cc6902323b723a9ccdd02322f1a150c3f30541152e2a585648e4706646ba437b83320dea2fcd3c10d56170c2fc470186a253321d2cfc9082e1c0441683a48dc32e2c76a81f3188918de4a088e3082e3f2489b86e10c6d1c7e8b489d88e37238c31b89408e0318c44a046e190324af22acc4e50ab2143a0aac27102aa3f2420b86e10e111b1e1a6917e899f010c84843dd8ea21b1a12dc3dd1e1a096c74e4235846a133a37fc34d084245fa002c797156e105c47188fd116a001405c46e9882e238c47e832b005511fe0d8920e8827104c20b88e30f22273c195847f01711b86105882c8db712749a044af814a157c25746d981b6145a36ac75702b2447c97a461d8bfe191c30e80b88d8f10847f346258106189234dc9e11ac518be31794e28d271f7437382bf004d1a1e2ff896c8cf32f0c1dc8cd88cef1e5c1f591208347336c1dc8bc4823713ac86081a30e62046a33ac023035115a62b4857c8cd31e3c3214663800e0fda24bc49705e119763c7875109a2028c321c8fd0ea20e943c18a730c4e23b2320c60507f2201a151c27100e20a8a22dcf1f0995001620b8751128217e47e483a90e0e09bc22d80048bf30ea413893c1293a406a2b4c07101b615a213ac67704e911ee29b847a8b671dc44e444bf8cf212fa2c1c5831061140e3638502889f1e5c2274549877e152204ec09d1151154e3008eec881b0d5443543df8cd6154a09dc3df0819046e09d811a822b046408a447f8416116220fc8e312821d441f98aa71eb626fc20f8839056a0ca42d982f281ff1c0c07f446f862e117a225cf3114450f360168baf005a11bc55f404980924afa0ddc63310250126025842704de528a016d08d005a1d44321847f00060f8c3b088bd0fe22afc343894d0e76112c2fc86830e660124320866308420fbc3b688630cd243540ca86ef02060f345bf81bb1c9501263b088c511361bd4378865d079a3c247398adf15c62ea425880488bf3112c84683e30ec200b43a8864308fe1a0c39886710cde19d47c886630eea17e233ac6f50de22b942174663918e2134462889b0cc61bbc1e68e4b11e63ad2225c44b0c85190633a8641079919d633a86ef268653ac5bf467596fa53ac70544978082125a334cb9f16fa392461a810f128d198e463884d118a226c7598e4911e630d232ec6f50de23a647848b9f294d112e22592d68c9715fc217424fa3ea07dc12745958b2a2382321c00307c642340c5868705ef0ee417b83cc8c831bbc61a461b875e438a2fcc76d21a912ee25d87b6869f527c1b84275869e09d223fc02d147211fa2f4d49d20360e622e8c3a905391706316894088b70ea43958733082e0e6c4194181875611640c093588543105c3a8845a853f0a8414f45478dee32721fac00301910bfe17f8d5e819303244cd8c80877304644a292fd0eb50c96316943a85ef1bbc37a8c3485431bdc37a8c8a84ab336c0768bc481931bd437b8c72805b151c216800307c611fc165916f26162ebc1968f1f221a0a7415083bf0d96095409a83f50aca42341dc815d1e3a3f747e08fcb1f7a0324016821f05ee206c19245b38f22104422f914714fa156a1fac2550a8e11fc8b78f1f065a2ebc985910d053a0efc1f9800307c60fd42d9815d13261d6c45e882310de13e48c4835d25e2372227ccd5f13c235ca12ac54708fe45bc78f832d175e4c2c886829d111a42341df832d175e4c2c1f9914b0f2217e427c82552616452c2fc84f9284a0b222d9c54708fe45bc78f832d175e4c2c886908d07c6000c14e83bf07731d8445e882307710956208883308be1d3c12a43b98dde1bd41dc45a58dea2d3a2bcd489001e19021dcc167186a36ec1558b7c840b081410583b88ad710441f587910cda126c246845e8a8f4234019440581f24d9207ec4eb2322428415c8027080a49f456180fd20bd144e31480b88a17217430b44e3a0fe424c86e87b71e8113763a9868e898b2edc64480ed18e112e675786f919d5125e26791bf01460b221ffc86710c50fd63cb88f087db4fdc3b543e38d624a7c180437f86fe326437a8ca087c32544377856a858f180c28b41918ea2250c0c883a284a7094c16340b38ea2) (ReplayFast.packedGroup 6 0x22f446287f11136051c839815c80d334dc5ef81f7139a27446b9811706e6013c3b089ed117a231446387f11136213417293d7086e14fc28e80cf0c160be428b87c7010e210403481bc822f35cc69b8bdf03ee357c4e889d31a1e00cc39f911726a24be49e39219239e22f44628d2503aa1004302860910de226c0619241211a13e417281170a7e033c8ea851705260a543e2821a84cf1e440198d370f1e35e45ef822d03ee35cc1e08241a47635a2083c1f713da1d841fc8107118906be59b92531b0a48ec6b4873d0c02452c6408791247a23fc084898f17be1d6c69288bd110a1bcc0d78167049a35ca110c66b14ca4c0434140e581ca16ea06bc73b01ae1a5a10fd0b7043e525c66a421f8dee3b4a10ed4bf103e51542f741ff8bfe0f320c2c61f013e0c5c7a9417b8f223f420aac381105902f69c183cc807f00fc0c280030261018603080bd24250516001814502c903d609a813101ea1682074c25107990176a6289390d0900ee1288685175e4394395866d00760fcc985912103fe0ad41a4403b81d2439433686710e56087412881550212017432f86c90d62505c5d7803b0df6087c3c388330c0a0c9c17582d5000e05ea10fc66d175e0c5c38680b50a6e14c493f822082f70dbc0bd82b10e82087c34a403b81d2439433686710e560874128815502122ebc364805d06de505c00187850f060fe430281e904421dc400382d50076090476e86fd1dbd09061588fab0ae621e4440886f109a1664545870f07310886338872b04a225241cb82eb052e0a1445992f2807743943378baf282e1cac3c185390c0a03a43368671043a09440aa810900ba1b241b7865f0d620b2c3b9800705aa05ec8779085215a00ec11082410ffe476410f86950d321d0c1748266843f229443f82b11f564d220bdc36f09220ac2074c05d0d924394336825102aa04240748003074903a61f782510f3a4394399872b0cda2ebca028833088619c42108313084a017436492af0bf63e1c0aa866f282e0b2c0bd91ed04de12ac91880e905360a5c179850d0f720b52074d04b219e41fc86990931ffe01e4074803b08ca087c989828284df1cac398804b109105ee7e982510cde505c5d782cb05360a5c17980910a1a1a441ef84ab0825055602e90e50ce219b439587330d9209445d7800302f60fbc957923d0bf604d454d8fd3050e0a5c1e3815507fd05ee3648baf00ba4394337866d282e09440bd85ff24b24fa413742b1a1ce3bc2137c003026a2a6c16a8fd31fae3f6414d84b71e3905ee00186c9175e01741b790e50cde19b43989417042e09bc3b8800724b2168409a8a9b05aa3ee40bd8fd884df017487286710cda1cac3648251000648f409a8a9b1fa60a5c10e82ea83ff19c4336832d261652e4164883d03fd017602e800721ca19b43958733175e09bca02883308221084019426f84a20174003894921ca19c4336872b072e087498582eb00660a5c142870080bb09449f48baf282e439433784ab0ce219b4395873304a20b2c1768033016601741938299052e0a1441983dd07f20e441c988b880bb00cc059800302aa29cc4dc883301460c44137839b05d6122443092c30ee249a402e84bb056105560598421084e0554a5c88b905d61c3429b853124fd0bb6336872b0e622ebc1f9914b261644842fd83691396204c20787a482ab18940f48421084e52e417682eb011e055405c853524fd0e4635882cb06320cb41938299052e0a1407585bf0e7a1d74463884d086228bc292839085c715bc17183ce89770574223c6ef2415104e7de8fdd1fb23c7425d8fc088131bbc77843a587321bbc3b58166873344046c24393a4e20e4612c84e2840307dc42687f7086e080493242d78fe61fd48b3884b05ae0d821b7cf130dee33e437794971e210b0e30080c685430c0c08a41f9854e0b0c2ed41e78a6e14420b0c6ef03f1055629788da814f0ab4585402d860a059a012ca391a1a1e5433684d9010a0ea400181ad014e05143ab891f02aa1ef401689390b12009429440a7814e136404283a91f92079c10283a4814f13641d48412804b06b426c87bd0c761e5404283a902aa00b449c932905020ea420b83990752000c26c814502aa19b41c88024805b00b41504025923e19b43ab83a9000606b42c48fa1004a0e4c053836f211a0a3c4c3880d0b4e1ea47e940a78cda4ca485d8528804b0054920866d09b2122c3ab83a9014e009420b8447073211cc20486e4814f009c30a9490810b105c55b808509b21ba2042c3a900060514041801f010a029c0b094c30dd5210e3a98c82835b0fac1a68f71035920b63a7933890331afc44f42d785ae10da405cc2b1016407474e8819079a39f437c82511981206680e8e9d105a3a1c1dc901d1d3a20b402788191b6920b680e8e9d03c2180480e8e9d105a423411d923b0b5216fc081873d26bd20b652f8445103b2b4c3f588309037268439b48199d0e046480e912b1d39205e20883eb292e1e14a008813033e028c893845e9027525c4194089822602242f4c82310de17a2405c0031a8d202608781f329ed17a61ae8727276916fe2df8e8f0dee525c65c45bf9ace3a320a4c385078d03960728148845f08bc96644a78b7e129a256d38b1b5d045619d8199095a045426a83d3054e479a256c11903324a6c8ed9284823744fc256850e8187)) (q (ReplayFast.packedGroup 6 0x2eaa0d8c4f7079905de00180a6829f000c55580a7832e2cdc05387910dee00ec58540a7832e2cdc59281b71672053c0538b2727f622ec463916d109a06f459581b1166605dc25e843707f207ac47d85ff0f1e491c596944d1f5505de59b8b25269e05dc84641b1832e2cdc59281b71672029c0de934f16562c9c9fd88c7109a22f4442886f15e619ac93b87d509aa2cbc94289e103621a0c0bb8436837b499c0cb8b37014e1c7c3008b27164a49643778167211a49040bb828f052a0a4c17e41b7966e1bbc37b8167213e2c2a063d23d0c0239b4063419d80760fda0cdc7911f35065e59486f5166d05de18f82511615029ea0b8d0d014d053e35c86b3164e0aa4599412b8ffa1b3422f411d9d36124477840e580063522046c73d0565022e16d835e80d304440878d04806b27344e8808d1abe03046b98575008e349403486cf025634dc0db8d7901ca22f446288c70fe221bc44287e31136213417f84f9006a065c0e1808b023a18242ea85190c7904760ce819b00721e6c3df87c90f9e1f5c4348811023a06f40fd910b0c8a4d440a785050aaa13040bb408b83fa022c32241c380d204ac84681e1008e34dc69283fd097a0c6c1288c80837b174c233863c832f01a4060808d036e04ac6bc80e5117a42344428835117e011c69b866d1a4a35cc6af89d3032e407c942928d066e343c26a8d69086a247c1228334806b06649eb81f708ae4a14304860b086610dc1fe82d9006906de4c9878f008e04ac69b80690cda34940468d5f018235cc4e9875f117a20d4437888505fe13e40f0908d17be066413592851a1e135427f864311fa0cd46a880a30ff504ae0db88bf008e01a409581471afe07844c041b7808e349403480251a1e0d040608d73011a357c0cb819917bd065e443883705f5051e1a5822082571e441f98773025609440ff412b87e61e440238d25018235cc0468d5f13a635e45ef8199039203949468b37117a35a441c8835110a1d3c687919908aa215a034c30102ce011c692808d1abe03046b9857526e201a45ef819902561d7445e8835110a4a142eb86d70da618141e8924f07f24dd4687412b860a011c69280c11ae602346af89d30e7a1cfc4c98d691a1e35e40a38007039220e459b4047808e04ac04dd49702cd011e0f0819717be04ac0b3808d1abe03046b98761117a22ec463886f109a13e47db815d036e34dc06485ff211a49048b6808d1abe03046b9857513a6264c04d88d9086635a41bb83f9008e351c07f8293050235fc8498491044e1f6434441b7832e1e5c1f591210191065e5ef812b02ce02346af80c11ae615d46bc80e5117a23144378885113603244f080690f520784920908d032e34dc1f58411282a13545688205051e117a0cbc0c11ae64f5c08386070e9e35a2095c12b032e0c140d7c7910075065e04686cf06021d8445e88850256357c0608d730aea136ca0a412b8256051e3678301006634dc6bc937117be1d44034810682570c141f7942126e1043633690c10492097458c84ed004d0306060810d0799030611680c10066059c2fd914b0609030618081670bf62f7c18280c11af201a43a8914b020e34da060c16706021d8418288c7109a17ec4b68d370182026c48a4117845e1722086c2510191023604680c901d20236086811702ce1804182896d0119018e00086010256160c11e806326b9045e000816717be09046bc810303c218044e9873d0eb622f446287f10de6226c6408ad30fd6045c6b98147229634da08bc73d03c225a49b1853f09aa4572086c1e117be08b46b9810d1af21d84462889b247635a4a34811703ee34da08bc8c5113608b46b98bdf28d207cc0d7410d845a35cc84681e117be180491d808d1ad2264c3cb898f0aee1d743b98d25117a24c40cc8885290d02360468d36808f22144378d5f0ae6043408b8d51288e202ca308d851a1a35440b3911d1ae6011c00d820f0065045e4e985ff022e1f6c6c241178bfe1e3c4e9865710ba0dd4329820f0c2e1d4469b80330e0e343c9f792f8813702346af8bdf00d2274c0f581f71af217fc46c89931ad215cc3af88bd10de22148d481b101350436302861f0bae35ca04dc01b0cae3dd46b9408d97be01a44e98601011a35e48448d69013607ac0f88b371b26217448485830036195c4738561243e185c6a38d730c0a15dc0e184911afe1c242d182730d5d026e04d872d1061026e0468d79211235a44c98bdf00d213dc4e689d10ebe486445e88c7110a213421983f905f21e1c302861f1ae615dc88485d70386147c2358199032e48f469283ef19020c1418e87c0811b2f7c0fb8241085a01a488d83c10f5e231c6b98605109a16042198ac307f24dd4019406989ee27344e8876d0f1e1e446bc8d3700d2099c1b9804f0ec222f446288c70fe2226c4268bdf03ee4f5c4f68645086e18140ea82f90a3a033c3e3809b2436210444787bb081602343038d730b022b0c13f8146811b18140fb8d690c3206dc8d88199166e043422b82d9011903963b09117009e343a034c78f1abe1e4469b8d790eda13dc4e689d117be07dc03481171ad21cf4988911b0ae6178c3d79219117a22ec46288c70c1a183c437916d113621342cc82e5086614fc06782f922b6026c3f48033228a12cc1b980e4822f1db43c8878f1af201a45ef8d370b0e48dc18080330ec2) (q (ReplayFast.packedGroup 6 0x180402280910a2e4efc2a9854a803f422416d8217026e09fc346801f2112505c0ad82ea803f422416d8217026e09fc3a78003282e007c077873311be00f42f2871f05d500f60019089026e09fc00f80ef0d1a0b6c10b9023282e3ed409c803d019606d408782c101f106d63918d2681f304dc832842b23260252065c27f16122fe460e8c0d1e360fec07c80cb20c904e619b81b517c22fe460e8c0d07f62094832823b0a4223a200fc21700fe007c0da896081df15fc9b2868d211204dc001941702720bb438f860121121d3ca0b80010d2203bc9ae92590b9e023c89e86330ada4572176c2db042e09fc175c56504b641a200fc01f026108d619685d0845708d424b415b8c02196a09bc2eb000e25ec33782ed04a22524115815b026e1a1495c8041052e137a115c2eb12f6505c11542eda82e0bac4bd8671292e001c2bf825112920bb4008805d05f6169c02082f10f62137a17dc1d3292e1db4300815129a90bb6003825112920bac4bd866f0afe4b042458136846b004c11a42eb8e664392022c0070afe0244910804505e10b9e54d8fb485b7133426442a5a69e078a090c5b1054a4f72085c66f1f5900b601684d914ee1364a68877122e209444a4402d861a091c016406d912604841ad402d80065184173806d153200b49ff406d85ce0b6c21484270842105c3a88003008a1c441758159153a262400c804b093201b430a87370cfa134c30187790cc6042a175c2e728c2000c01694a525ed0b9e3a8800324764ae42bf804504621dd4098891f13550b6e3a882db0e621ccc335866f0cda0b9c92b92b90eda1ddc0ad89b885cf0b9c16d9461000600b63369417005a470c174cf4527620f82173c2db0e661d440ac94ca85cb39dc786926518d50b6ea52863a83cb1cd4428415f8e9e1e442c385c10c5a00644668f7b28021e1ca5f81e5093212742fa930f02be13c436f8404859715342b142c985960b22034cac100d22fac0898bc885ab113489342cba2d204d425485390afe0fc2164c28502690b1e3a88f528587480c02942b18e3e1942151c2932481084e2208212850b15fc95342838dde3c0a139c6f7196d053e23f9468825b2d6c0a7812d213e09ca13fc003078d053e3778b58825b2d7400180a7050604b459d83390e7e09fc9f98922825b04b45ae814f060219b45ad83010d721acc0bb86a516ad053e5ae83cd04760a0c0a78b3a85072d6c2d28b5d025a000c0538af70dee2c3c3778b59123e19b488193850262248c5a8412d96ba04b43c78b5b0dee0544587412d96ba000c053812d04ff2d449c28af684e72c3c37b8b5a825b2d4c5ae911b117a208c00180a704d608ec139804f16ba09ac11d8053223622f4442882306c2040c49192c5169e04b45aa4273814e4e2c59d40f581ea16a20bbc80b02ee09bc5bd86f50dee2dc45898afb030e2de43368273270a2dca139d10306b2089c30080f484df061c5bc909f0f9909ae9f483cc810308948c4406189b20202014c02900c1099e15487c284bf17fc2ac4241875e0a8a04ec7970139089e7d382c284433e9c3db421d8bf618ba0f1c0351b09052e0f1814a80930ebc024421ba9a20b1a0c8c735032108062c484b483ff2adc2bc41fd86c64b1a04ec0a1013907ee08c85750332426c22a8b1483af0eac87141cb840221d20e4c10f27a506763aa92a2830f1bbc40541859d0a4e14614417b8476040c3da880682a3094401d83cc828f1bdc644410d8772087a06ec2bb2615026e6bc80dd0dde026a07ec78d0075037606e8c7a81e71c0c3a6817b028d037637b8d78816b00940b340b193c603f2056c34701e61ccc39a876d0b420dc204fd34f00690206086908c80a738ac81c8d0d00a6087c6ff901d1c5a38ac35c80031a3e0ee46034053a03a38b46ff80031a3e014c6c7873f0102389c35b875b117a208c9bf93c5100d020600189c51a3d014e9338e271c56020470d805314321bbc7149497123e1ef2040d01d1c5a013c39d875b1186224c6ff800d1c5219b434182510a8d014e37a8e08803724fc00d403f92720a7200dc01b00a6097c02980030bee187c4ac803f0f1e29e4056872d0bda1bb40e5865311f2061c1d084230f1202048a692d11e9e0a72029c15100a5020606e861f0f1e17dc7a987890e5a0c2c2f685370101014e029861f0f1e17dc04f85f10bda075c3968787239a0f64478409f80a6187c3c780b1213a027c3c4872d03b61bb497181c7006602d410681850c3a53520c2c0030f1e02dc211925f004613c40ce9420816b187c05880530f1e1e240ed80b501b2084a05ac0530c3e1e3c0588789013e1cb4376909d00060f1c97181c7006622bc97394d307cd02c630f878f0bee14dc05a88f9010322b430f80810bc202c437640b59f1614dc3c781850e0e0c5c396872f0dda02d4244925f004600ec27840b58a6e061430f87070e561e3c2fb80b509e2194c4568ffb004618ea05ac00300a622b430f85f709ce50841fb937d12721a0a029c61f0f1e17dc32980b50c3e006c2fb805304120b7c3c788ad0caa1e2410880b90e0e3d4c39686ed24be008c278801124c20c2c8a689410eca083c10e855d05ce01cc00441c38386142427084951a85070e35986b7101502d630f80530bee02d40e189fb0a560b7a0e1c78f016a187c02985f705be14dc1908788837b08dc0e041b78dde) (ReplayFast.packedGroup 6 0x276403a8601133e169a05bc5db130902d60818f2e80ef20d40338075016e01dc05a8a6701aa030c50740d5a062042a05ac0b700fa01e4442928500ee20d403380750cda000c06a9103016903560018067136229a481880f8816b030c05880b480ef052408286f7000601e43f8807701a905264bf86f7152104160ad80790fe201dc0824139a11a019a05bc0b701de01e43f880770df2000c4b28105a55a2492078c3cd012103bea4b8066816f019c37c949712fd019e0488057085a00cc03c807b000603c445e883500ce0fe421081530dde0f44512406780ce0f5407888bd114e20d43f880030122015c216803301de054c37780b70df629cc3c7810481df03c445e87f100ae04e437b86ef131a0fbc0779233158e4a3c4aa41398006015c57186f3034e26441f792d9020902de03e807b0375019e07888bd00ce024402b842d006605240da834d102a02dc0c88139123a1bbc48b4191838a0d343a893ed126a1a8c3b783a30322008480d92048273024402b842d00660d3440a8571110a01e403e81c90c0a179c2ee81388393024402b842d00661fc400182c700ae01e408286ef02ce25540e48ac6838b0d349f583e90ede414490241b581220c0402b842d006601f403d81b5102a4fc43da86bf04ae091c29690b10bd6214a05bc8150cd61d4405b870b04ee1a9c357878b0d7a129a0dac1b50d7e08ca0dac09100ae10b40198351060201d403e807b036a0e1c3da86bf12723d3423990b0836b0244180807b036905260488057085a00cc3a8800306021d6403d8421084e071440a9047029206d635f90a880cf024402b842d0066019c0da8815038b024402b842d006610a421081c5058a2b4ca5c41c580f201f403d90af122640f20dac09100ae10b4019806700f60e1429090a680cf024402b842d0066019c35f83af0d55069e03c8077152203564e892ad12b5019e04880d500ae10b4019807d00ce069c1c489df0d7a44fc86c40678122015c216803304e2019a0d3c09100ae10b49c8803281ab03c445e809100ae10b4019875102b203541a684210ec6069c0da862d12961a8499941b5910a01e403e8139250a4da20d3c9a70afe1a7a06ac09100ae10b4019815901e222f403b807b0cd6035409b86832476530404c8f8481ab024402b842d006619aca528751000602d4316894b12e2129433f869d250610a42138521034e0352078c09106021d82056c76103c2024202bc091015a03c44ff873f00ae1d7a078c09100ae499c99183d4815b024410a805781e2015c05640b5910a20d403c807d016a071481881b4838b221441a8a0f206202d2056c003038a22f441187f1015a27444ff809100f201dc9c591890476040c1e68f2f12b64ab454840ad804a274457186f3132208ac11d895b00f201dc95683611522040c11380ac84570fac04883cd0986107a0e2ca25000622f441a9031006a02420ddc6610db906d69428a14816b01e403e81b480af22f407880b500ae1bbc001914b01de0374336883500f201ec0dd899d127a268a077c885038a2ad42fd80ee838b01e403e92850bb615dc5448013153d06ee41a9031104607144ed40578dde015c37b898c80af1bdc4b5866d0d0622f4442882300f201f411d8057130a4a144bf86f512f21e4430092a12716259202bc0570dea25e202bc66d0f66428418893010f22015a0dac9b5250a26f205ac0b501e1054e0b39031143d02d600186ef016a22f441a903102a6009450f415380ea0db2078ca3f037608ac45e8835036a28fc00181530dfe03c2115c091036a08560278760836b28fc0da81bb8dee25ca0dac091292e00ca0adc00312c9055e303910b0aee1d0424893de812340740484153935240c45034139956a1bbc55c410b800626d207cc061141502b63788a7481232bb404880ad292e2b9a06ac42900ea02e41b9807900f6203c81b855b01a203541c6838b1e4503c63778a3c81df1bd4537407f80fe2592056c6ef15d9024637b899680ff1bdc4e8403da51e24aa00fc2c30135004ea4b901d000f04dc003801300661e4491e80e8802742240018137000e007c00980cb007a275c5678a45140a2584a09833903ee0fe4412823b129100f600f8013007a239c315807f065e1d3c003857f0122055c2d0876d1396012c42480b881231d3c2bf85c90c6a06ea03fc01f002600f4473862b0e9e001c2bf809100fe03bc2e48635015a012a077c74f000e055c0a98027015a012c05c84a10b8902b621182b5008901fe00f807f002600f407788e70c560294279803d0122054c013874f000e1a4408582ef281e4ae42e180ad241903be2bf801f0e9e172c009803d014601fc2d0842f0eda1aa410084a307b620ca069c25109bd032e3a780070f2250ec208862d0c6a18cca0989cb0652012c105819a80ff01fc00f8013007a032c3a7941701a6008c1ef868e81a701fc01e80cb0d224392065c07f01230054325403d8e9e15fc9fe4013803e1d3c003857f007a004c91d87e6807b024401e807f0e9e001c2bf88e72572094411540918e9e15fc1b4876d0b4100f612888e8803f007c844832d007a066c53e821501a642e2022c6650cea0f9201ec01f0f221d3c2bf83692615007e8449417026e09fc10b82db05d604dc13f9089042e0b6c00f803d000601140989192808b03c48c9403da112505c2bf801305d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c3ad88bd1176208c0348f45054a16c4094823b04c6047a094c6f30dde09549fb411f82520764a2f408d8eb622f443787591e8a0a9408f84930de64f8a03dc66d0d060454358879100c2006c9688003047608b4686807b011a04ac01286bf02661b0c159413382a20322095c00300a604cc68c8d1b1a2a04ac68b4133955604cc1dc8e0e82671cf43ad88bd118a21bc44d917b1bfa381c6c48f8127950236358808d026607bc6008c0317fa12042f14133979e2f4c5ea812b890249ea046cbff185e02345e8411583c2490408a407b8f220fac208807b0ad504563c8815100c20454342411f8eb23d1415284930cf21bbc5e241158006075c088c23b00d31d64152936b07d9018603482510f22000c08880610b821d3c4668f7b003218b40af92a9297e17d44c1847b0cfd01869688061000604d40a28fd300d208ec00183a905263f7c18080f303f1044603092d103ea1dc4001813500d21e4419284111f8604ec7ea8fd305160a4413e8257048e5074149812b022a3f0418a8fdf05ea3e941a183010c7604cc1bc84e080c34b44001815d088e000c96880690476051408f815d0496018480b873b0d661bd408882b3027d04460cb8bd10222352a0fad2d10006452c3d4800322960514034823b0f2207d4180804f01e6263c6c081f98d861ab406441f58006452c0a28069047646ac064414580064b44034823b0f2217ec8a59183012a263c1268301121605148d58c751e2e31da0a2c003055a0c048d5411f80061ea2068c003026a116414d828703e901a61e685fb0f224b448c194d10d061cc439586710cd6087404a80d10f0e18c40a286830cd61ccc846914b0f2201a41de844d1372000c341866b0ce21cac3428135023e0a6c0fac7a90a4d01a6341872b0f2219ac3388003026a530c08f80c500d23f4a068d14b082e10e421d83130fca0a7406886d883db0a3c22c41d98e8223d20e7c1351fa501ee102807a839b046404040058dd200120e4c1bb1cae000c69586ef0dee395465486ff1be20cec0e48e59042a22f4411830306b507260e981bb9cae390c72b81bb038a03f472c41c58066525c72b81bb8dee32a20dbc0030c723eec5b1821f182234ac0b4898b03e604d40e640cd8e420d6c066418b8fd6092413a417985ee062a09fce0707722ffa060d1ff06fd02f61a794d2812f0efc0ff40458f221d3c1f5943b155e104419289cb0c6a06a49d78044812b0c940bc403d807a275202ac03d238d00a600d802900aa000c9688029075212c4038813f012a3d0486c8f8d0a02433a04ad03f23be23aa02ac1031f7e0ea400190dd04b606dc02781830182508c04d402980364b447df83a90006071404a802921ba3f4c12d84fd009e0f3402a90e3052a4772014c08702d212c4038818f24d206ec7a09315005102560e284d500360ea405e80711532063c0c98f8d041607640389383012e025422d8241046a0cb400a924d072a48bc16f41c580360ea40e481c5017b0ea405e8f1f1f1902f67df83a90326082c86e8f8d017a096a0e4c01b25a23efc1d48003039243747e990d904b64dcc02783cd21c60a5407590cf0a0e01520e4c3a9038b01c486c813fa6e604fa0ddc4fd21b906de28d805283133c6c0c48076836b189c17141a7841e34d4477852f0ad1066e8f79177033207e494b41919de61bdc672417d8fd616820adc119044a0d7a07cc6f7162d03c607880f8822b29f40cd410ba70a3b2a07cc0f9282e202a07cc10b101503c608a80f101f203a4a0b8a5318464e1440e8e8081574e2c05541538f1e423434183cd0e661cac33783bb28d610520a4c78f02a104e60fb91bc81e303c474a8115039e03c414140b78d961d441a68421299602dc98e83e8816f0c4405b411583da042e6868ce8820b1bdc67640f9800603c469f8d0d054903c60789461000634fc3c6874718461b244b38767087e36b413788551d2503c63c694611bee16fa077c1130bd1035618886e3142502de920929481070c3c041859311c902d67818c691c6a540c77840ad8ef61b92048c6f51d61023e08c82232352365c883887480ff4dac14f407b80f61e2203ec29f1556032203dcad10bbe1dca03cd31f06c101160d581a90022011203bc3e70006029c03c812d211a08ec03b8a9b2536209c4398b0917162eb408a91a917362e4c37a9237170101de86f807716de18048a582d280f301e486f4077975a06dc86f80771736000c0538079025a2eb4584819900f647c40be86f70ea22c7c33682a12206237c1138b8a80f72c2403c812d00ee2e6c00180a7085a08ec03d82db24f253dc05a8b8a80f701e4096823b00fa05f43a88b0900ee2e6c00180a7085a1e3c03d81fb07ee48f45c5407d80ee2e6c58481990006029c58a81031e5e2a6a03dc9210cd2023c2b0913480f32eb449080c3048501de2168003014e006c5d192d1171607d45844075826a085c16d82e680cf110410b40578dee078a01ec091007a22f4056403d800600f403e807e807b019c03e80770fe2015c0018907007a026a033c003016e01f403b883500ce015c03a807900f6268c80f83d3133a0cdc3a8866d0d06440c39b824908f102de03e800300fd01f603b8885104601e403e80ef01aa03c411d836106b6040c39392c5016e1be42ed8a68816f01e403e80b681e303c406ac077104604e411d83610206) (ReplayFast.packedGroup 6 0x33fa046c74729a901863a3872b21ca05d201fc74700e61d3c9db803f0e9a0dbc3a887390e564ffc0468e890b7e3a6c07880611d2e198430383390e520994439887f00ee46a42dc86830cfe040c09e82950526063a046c7470e9e00fc3a6836f0ea21ce404693b70d6a024c7748de51e16124419c8268812710242a686ef1dba1f7c781408d9e2a3c346f78ef31e0a198419c80ba80e71d1c3a6836f0e9e1cac03993ff07863bcc782880b1e1a1244395860702ae135405690fc80e71d1c3a7874d0e5601cc10f8ec71d9a181c9ff8e89068a0f0c2a690fd04f643ea039c7470e9e00fc3a880731baa3b9c0e68c4e80e7525c3a3874d06de1cac9ff8073020a181c3fc83b080e71d1ca4b84d680c34ffc6db40438e561cb48c8877b158500fe39590e50e8e000c3e840379bda3bc43b59122805f1bd4752402983c61bd46a940178f2205440018029006e00fc00b88e3082e3f241d494351286528c418875905d20a9200bc03f014200a4007801700471e4489085ff08c2188c923843d125d005e0398029002e008c050803700860294030915d0666028c0018791012602cc04683b524fe118c48581351e3a3f747e58fdb1fc21c4c017409380061c3408887b4811b0c04046873b0b61010e0148073002e008c01b80a1001e00fc0aa80a7012a010c28887a10126004400a825713061a0c3989245077e096422240a78a6e0182021d4c50086079c90a4095a7fe1b2c399804308d101ce014803f0142003c01180170f2201cc0aa85310fca15b434589cf061a1b2c02580e1099e47ec3b8880d012a152416a4073814e01cc00b8023014200dc052806101be0ccc014855f01520a4c33f40a984ae201440140a78d0601ce0118791006e0294051866b0e1a1e0c302853f024100fe05080370052005c03980a7047600fa053c003015202f2039c03700461e4420b8267014e01cc41940bd8602000c08f80b39f2e00fa053c037002e1e4405340a98f6a1a0c08486010562201a053c0b30e35028601b8023002e1e441f5841128022abc0a58784806f009426c866d0046005c3c8803707d610442bd94010f0a052c82b835501424ffc02e8293077e11dc0f240a1805219dc2088023002e1e443f0856a806f00dc84640858772165c62b40698e7e1ceca1b87a307722fca01bc247005213ec26c8037133e00dc00b802909f602142c880fb004619b412981c700060d3c03483bf040a0632042c029006e13ec26c858b127100de01484fb01e619b401180030e6e0d5c11793ff0806112401480230cda136400b879104a6071c38380850f0219fc05087e10f8a00da042c023005219b4001873706ae527c910822f066a139426c868b1a8a01a633680f30d8608ec001802303c219fc08a8293017a04a405340298046005c3c88003079a00a40348abf0cda0cd40d2844b0b9a08c439b84ef0b5e08bc114825280d301a455b8267082e008c3c8808500e702a40024069957e005c1e68029029a008c001866d066a13bc012844a80530f34011879108221e14a00857b07d6005c0a582a3155d008e0118069079a00a4395867f05260a3c3c88459100a1dfc32b40238052083c3a78751041205941088069079a08ec39c872b0e5e005c0018257020201cc062802322d206a482b81e10cfe0a4ca69819702530acc09640c580d200a410780c50bfa0f3412b800301e9031603483cd04ae091c014820f0e9e1d4410481650e56005c00181350cfe0314149828f1469040639593fe818b003c0d594c7004d01a601487510e9e1cac3968791224201a4104820f087a11340624037842208242ff8617006e1c5495a40c582ca000c33f8683052a4b5c1408135018a534c5a486f7161901a63a88791005244847b5872b00d219fc34180a1852607b2034c5ff0f22106420d877f0ccd00a60348029014210643be81c726024232050c003005201a43a8874d0e9e1cac00b80a102020f3419a814d048e13bc0e38eff00464ca410280d1022a0a4c8b4816300110406050802900d21cac9ff92410d06034414983350f8a203427292de814300a4034872b02020284094868105220a3422c412985360a6422c41158fa64902080c017079a0cd40a684ef265203441498458814301a439580a108b203469fc924081431cac9ff80a10f2203441d6856c81a31d3c03483bf0e5a20c43c8872b091a117c050875101a2058c00880930a8103463a780690e9a0f0c1df87910e56123422f85b30006034408a868081431e443958069091a117c1df802909b21d443a7872f0e5a005c05081ab02ca20c42d9810101a20172014c06909b21cbc82b874f074e2b443828029002e4c74157874d000615ac1df8a7d1a1a27dc33991e30786423408ac293040605dc0e1816c8053126c51a80290f9503068d486ad0d3501a63a8872b00064bb4034409d8f0e14f43c24095861611ba042c085106501ee38e834b082224ec79a809d0a250186001844b09e900a61df802914fa126a014c3bf065628d200cc0c10191005e3c880030052170419288cd003218b42fa8095079a29c41178016805304543658028807f000c034402980f60454358879100c24b4400d800302a20efc35f803f079a15941478a350052047a01fc061077e1e440a892d1000617eca68898f13c6047c3a888e3082e3f24a1a819f0302527401f411f8eb2)) (q (ReplayFast.packedGroup 6 0x2134462889b060201a40869385039207dc9eb918f086e19140ea82f90a9e150c2a68a8d1db61bcc02a4069860201a46338c41260a1bdc5d7814080d31bbc3798baf0345015e1a9859c80a30f3411d800300fe032201fc25921d6202c37b8cbc805f0f3411d80188057024c017878f002e0524001802b22420fdc9bb8605007e099c10a88bb22da013c02886f700ae01a46388c7d1f5631da049c78f005200bc00b8149000600ac89083f708421e1400d80b702a501a61dc8bc1177a3eac5db405780a21bdc377802f0f1e005c0a48003005644841fb93770c0a00fc1338215117645b400d8cd919a6335c6688d0d277a469c1394051805e1e3c00b8149000600ac89083f726ee181401f8267042a22ec8b6801b006a014437980571d963b5c76d8ec51a1a15dc8d3880a80af000c01a802f0f1e005c0a4802b22420fdc9bb86051e8e00fc1338215117645b42ff93b100ae2c1c6328c67189a19747d5880a80af000c01a802f009e0ee2028ccdb19c645945e2403f8006005c0a4802b005e11441fb9420805f00ac030878f2242005c0a4800307ee00a402c866d09b217fc00d802f132600d401f8787248e181431486170ebe22f40288a811bb901463af88bd110a014426a850e80a349548848ec4807f0184686880b00561e3c89080170292000c1fb803f00520164336834f04be13642ff8759084a0f5c05c8617097e071c20187810cb2083406c827f02ba0c22017c02b00c21e3c89080170292000c1fb802f007f29941eb80fe805f01846868003029200bc13981e1007301a43ae88bd0dee208c262402f80c2423400186b902921d6411d803f04761ae400180690eba22f441180610cda00ac26c85ff02922364017938b012500ae015814907e900ae1e6823b029200e410a88bd10460d840158119073d00ae0018149079a08ec01c8215117a208c1ad872506c200a43c7802b08421e1437d834d08a2013c13387a9121e035c13088608073052405283cc805705241e6802b009e0292015c3cd0476000c01588bd042a028a015c3cd0476208c00c4029807200a40a4802b00060144064402980061d1c015802900a3000c3a3874d0e561d3c01c878f00a200ac0f1908d007600be37b924127fe045414983c301d631c2015c751005e00ac028805706fa024e982811917621bdc5fb40578072015c04940a5847601fa051caab053d024e0158751079a08ec128807e805701448468747005609440ba402b8e564ffc01c80510e8e1d3c00d802f0e9a1cac1e1802b00ee044c846823b06c2209c920811510e60a4c4f080eb01e100ae01c85ff00a213643c7802b0ef61c143838093014a1962049c0390bfe0144015870709b2142a015c039284201443c787510e9e1cac373802b24821a0c08a829306ce1e24326857c805700e43c7803b0e9e1d1c0c8805115a2135439586e7054e00e43c7803b0e8e1d341b7802f00361d440498307057a0c3c01587890c0a028c6ef8f0519da39a44228e2481474954443884f0145024e0288ad109ca136401c8093014b081c368409380a22b4426a80390f1e00ec2ff874700361d341b7802f0cb2181404980a39f56228204ac6f71015024e43c888524aa02360828f0480a31d440288061802e00ca028c7470e9a0dbc0288f150cc21d1c01c801b0e9e3bcc00181e3005e1d341b793b70ea237bc9d1886d073246a202bc78f0075014601c86f7011a1bbc3c78747007633f2017c74700a23b7c01786f719b9014600b87470e564f64001802f0ea200cc181803f807e010e02b8c74807f2aac6e486f7191900be01c878f02a21d1c01c878f1dbe00ec0174039807e1d4401c80510e721d7c45e882300860f3411d938b04f1010e3a8803f002e00cc02880390e721d7c45e8823038a087c3a7872b008601846e48303271501869ec875f118a226c03091570c8a07dc61c86071875018626c86f70e321e9c8fa8bbb17d6030c1fd8c0080a300fc00b874700721ce43af88c511361d440e2821f00661d3c0018d5503c61bd46a580431aae181c9eb8bd28073014401c80610dea000c39586f721ca31ca030c039007e0f3411d873900a21d7c45e886f00c2166408c875126d61bd45f44061879a08ec99f88bc80a300fc01c8751002e00cc3a387390e56000c0f1875f117a2a04a4b829e807300fc3a8803900a215d43a387390e56000c0f1875f117a21bc2cc811915022fda028c751002e00cc02187470e56000c0f180511bb900e60308751007e005c019804309ee1b3c001874f0e721cac0f086830eb608ec45e886f110a024c04a91a922aa00e405189692216151424240a38ea200fc00b803324821d343a7872b01e212c41e180a1822a0a4c075409583c21d6c45e882300662f5415984d927161bdc6c580c3191d024e462889b117a221443788350066136400193850182024c0a786f71a0e34b463b91eb0186346a049c00301e24d5c6974061807e1ce43af88bd1046000c01f80170ea200cc3a6874f0e56026c9ff92410d0604541e1823b052603ac256403f8e8e1d443a6874f0e561cb401f8061043a010c04980950dde17ec323836f1e163bc49ff8e9b08ea04742a687f90d6a43fc87d86050ada4b3c2f685ef0d06036c27392e712720a4c4ac8188812b024c01f806100861d1c9934093807e018402187471e2a1d1c39586f321ca) (q (ReplayFast.packedGroup 6 0x7400b8003005a34bc6098df301e215340198e690e8e1e3401a81b729f2046441382230dde21cc44d8e5b1cca1664165863d0cda42342b88b670c0a4d941d98116806b005c07880331cd21e343a38a370dde1bdc37a8e65195a3914336823d018d00ce00b80031a5e002435c86f703061bd46568103044e3912016c01f000600b45eb81f701e20b3480e8d74805b007400f802d180a0cec078803318b2002435c818302f649ca019c01d003e00b460287470f1a3eec4b38aff17de02243a586f51876311c91d8c30805b07dc078854d059a00cc322889710461bbc3c686c91f76259c055823b253e00b41558dda8067389437b8ced0dea3ac4021854d03ee480c3278826803f007477c801f172a353c7dd82511df611c4004401f802e398c001809b18a2014c0198dd7021e373400f831f1052339c46386f5042a3aa407e8efa80670fec1b58b9501e201747dd8efa805b4a4c5cb401da03a00b400b805700660072016c003005a015c0348ddd1e0a00d40234069802e000c0348d2f1cd236849c281bb03c205c2034c0f100d2375c6ef81f7059901a60788069000635d404d873f0d721d740fb854d0a4501a6078805d292e041202ec0090d7205c2016c057002e315c0168c590066016ea4b805a805b315c0168c57213e016a02bc05700ba4074782405d80ae10840e986ef1e061b1c082405b8dee2efa02bc017042a22f4462889b001203c402b879f0dfe065402d806900ba01ce3778e6480d3085445e88c51136002407880570dfe1e7c0ca8ef700b501760788215118a226c2a686ef0c8a07dc62a405b8fe2005c7338ef918ae42944888103044e3aba02bc0f10ea2002410a88c51136005c02780571cce3be46758c570de607dc488863f0c8a041c7808eaf0c0a14fc3b78069266645747c593ea80af03c410a88c51136005c37b8cad19ce4d5c5df402d8dde315200bcfbf002e00b2024c10f022630ea016c02d1e0a1bbc0128f02805b00b400b8fbf0092041202ac0290af5012e1df81a680933efc00b802d035e0242021c1030232089c766403f8dee05ba01cc17117dd00b67df8f05005a377462b8035806a14ec1f1403582e2042a016c0031ae500ae33d8021057e0d4c02b90a126dd00660048ede802b4074015844500560064001880b0dde296c0b08c29002a2074742402b812a00ac33684d9005a006410a88bd104600243a8868304760d6c19b881a805b000c33690e518e100ae405802b292e051a015c0191016000c33686830cfe08ec12886b115561bdc638401981ca30b400c81871d3619b40158e9700363a541508e89211216fc2bb819b10420e0a015c1871d3619b400c83c91016298c37b8cc300561bd473f9103016100ae015880b1c821bdc66181f7030e3a6c00c8e95054253dc7448103044e0f1200cce05101600641d8402b90160ec40158e9710161bd43438e7e8057202c1e281871d36037470287910c720fcc1688d49185a1b0491e8e9500e607ec74440199016298c37786f51d36030c73f40098012018410a88c7109a231444d802d0056005c00c821f039200d43778c4103ee1eb466c941726aa3a1201ac21f06023b6c76b8c43151a1bcc39d81f7231e336c8fa941705f2202c486864503aa14740678054803300240308301005a000c00c8039006a319c63293b1260a198458383af02f21bcc5e2941702a2202c3b6803f189a046ca7e403f98ca1cec0018035042a22f443788bb01ce41cc6058595010900e600c802b00121bbc62e800900c2000c01682151186006404f93b10dde2c141d7895718c6231444d885f06024c1408181790dee2f0ca0b825102a230a43b7854d0f3a19140f5819300b6131c243849118961a0c39880488033002400180150602000c1dc8034802b4e149a740098cda1a0c001802d0012085445e803f00320054336809310de208c26c80290476091c12880af073a247c27580cd018200e45ee83af0f51006641183cd0476094400c403f805219b4004834d0842136401c83dd07460e3c02e8293211900e6336908d050219fa00ac66d25da005c0e4802b043e002410a88c7109a231444d87590006005401c81e302722f4a01cc21f042a231444d88bd1046013c8ff835b1c2e3004390824e802b002410a88bd10461d6426c866d0052000c210834d0dfe010c1b087a9075e218438b805d050241fa004c66d0006002401681e1211a19fc6868115292e0a4c01c8335259603aa004d4250cda19fc358800909b219b40148003002a525c049868f097e423411d807c802b1b2c358802d0012479c2998003292e005401cc80b007209ca004c02d00060aec0048d0d248200fc02582731015012e01680091a1a49041e18014807f0f0c01f8015101500fe35883c30072005633680a12119002633693ff09b219b4014802d0576024c347843507b6162492086b1057a3bfc015800909d211cc06a878b079a159404c86050096034408a829301c607ac01f4009800600b43368029069e002421a83370d6249d48464009857619b40018015086a16241ed80c9212e423423e80d1022a1e1c1499239001100b6014866b005a1c0c54a8a6515a20aa49588473227e01fc15f84dd0127095c341407f805a2ebc40c406993da1904875402d8eb2000c152802b00c2099c016806910161bbc0c240698056005c0308215118e) (ReplayFast.packedGroup 6 0x1760048e3680a300246cb404b80123862023c009145501160048c96807700246f740398012303201bc00919c900be0048be0803b0024627401b80122fe2003c00918890006004800302ce000473a80071c6a018476e801b008a04ec01b401b8012000473a80071c6a10443c880610052027400d8baf102d006e00480011cea001c71a80611dba0fac001816715d2032c41c8036800f0024003801b0026470a00dc009000e1d3c0008e750f22000c0b38c691dba01440048011000239d436094d4802300248e1400780123c54004805d0012001c0018167006e3b72003c009000e01dc0008e7515d220e41f991c2800f0024001816706760f240038f0b000239d4634810f10120d7400688270fea226c9e981950022250430291b4802300240038f0b000239d43c88c690006059c6f688551de21d3c466862d26364c3c29b844b09e1001e00480011cea1e44001816718d2006c0068011003a01dc0878361104245dc01790890bfa001c71a80b5236e53da003c009000d00be004800302ce31a400e80770022043c1b0882710e6000473a8edd005e20bc71a94891de10076004801b000239d43c8801d12da17f4014802f007238d200ec0090036000473a800302ce2ba400280971bda0ce400e806300950076004801100360034001816718d2056c76e4011801231a400d800d000239d4001816715d208ec008803b1c6a06640238005012e3bc40348edd0ed600a48d4886d22ee47bc16e801c80d304240254047801200ec71a80011cea25b42fe802e8077002400880010f3239d201cc03900f60d22008c009000239d403b80111c6a0fac26194d480230024001816718d2043c00d800d000239d40cc9203005e208441385fd23de1fd48a59297047e06fa000c0090006059c01d800108420d340388863032a31a40378f0b03ee004476e876b260e1fcc8b3887121010046004807100760004210834d09120ad43a8804710661db457482b702f90006004803b00023c2c003c78f1e2a1bd40348ebe80030024634800302ce00043b581f7000e013c67e40078012000c0b38c6900021dac6f68edd01da209c3fa9265010e48ac18c80d3006d0006004800302ce37b419c803b18d201bc78581f700e2001c7788f1525a2003430386f51d7e0044000801502063e7424f407180124f82037c0090f1e00eca6a800900d34e248e1403b801201a4785878f238600eca6a4069801238d4001816718d207dc0308edd0ed600a4a7c927921a2088c411800d032a3bc44238f610c5a16f4219406180123c5402ec6f504423afa02bc00929a900be004801b001a1e3c001816718d2015c76e401d8012491c7a990051de1002602e802f003a0d3400483cd048e095c7a384210ea211e4a6587370cda19bc3488407081a1dc42b3401d803a0022017c009003a00241108215117a208c01780e900bb0884004402f800600ba026c04d0019016e2f6800c80b307c408781bc80af00a40fd405183f60032027c23705ae4992024c1191629011e7ad834d03162052021c23b039501063dc84cb002900fe00d8629036900e61f789ca8057006c00640118022180401c806129a2030c300801100720184a68803f0ede00ac47380030c02168407a87311402248a01fc0110072018430085a10e5a1cd402c803f076e086c21287850f0e1b8c82883e8807f18042d085850e62248ca68923b008242443d086930e0605fa01ccd0d282e470a01ac32300a500ce26a83b6805b18dc78640118c0248eca688033009e34340088071075e4b4449181250c3616842c1802d11ce4d74362872d0e621cd413693db02fe21841228557010608e2008c0030c0200d400880f4806b000c49186011a1a04c402085ad26ce1452019cd0d282e11b48e1402da47601bc2af8769095d007600e82510442014200fc289078500768468060802f17ec006c01d001a007c42d80170119007e00e878f003e005c78286f500763ac2006c017001a01dc5cc802d162e1bbc84f8b96805b003437b8b98802f002400b9407002e00741e6825d049200b437a8abb0fb900b600e8a6b1001005e00b803f0971005e00681df01f22e62006c0f1001a007c00b80351cd207c4019810f1e0a00b411d83611046211c3d6825119d900b600f80351e0a00b49f48090806b0034019810f003a18e4556803503e21ab441d92190ebe1254a7594e904760be445e88c5067a0cfc0d887f10fc605cc05f81d10372068484787ec806b007431c8aad002e399c356823b0d0619b403940338006007c6ba802d001a005c69781f10066040c00e8639155a005c0018d2f0ebe231c4268d730f5a31e411380e88067000c00680171a5e07c400e8639003e35d4556875f117a1fc490c81c105b2052463c402d803e000c01680091ae900b6006801f002e00247348ecd03e203bc4238f050f5a33b4a4b8282801b007c001801d0c722f5c62c8aad001a00b40248f970d5900b600e9089003e316401686b918ad00b6006801f18b2099c019400d803e00b46238c5918a6007431c8aad0ebe230c4498c57001a016c62a4033800600e45eb402d805a422400e402d803e31640018bd700924c1461d401f803a1e4c3a392c8803b005c001801d003e00b47338d7318ae388c0fb901d1e0a4e147658033047609aa019c33b23fe209441483fb118e08546ee402d803e)))) (q (q (ReplayFast.packedGroup 6 0x4e2400980ce800f000c05580090056001403b8029000e015c001801b0136198ca10401b80ae17fc015878f000607ec00e86632465001e02581c9235e001a004c009003600bc029401b8012001404c806300ae004c06180e08013015c03b802d022600a4004801b280215443028017288621b443a9177105246640ca8a6d20ad006e0018135042e03247dc4009805a01dc07788970226001402b802f01360174004801b0dde18fc41380010c0a21cc4f0804c805f000c03b802d0226001402b91952406209c3fa8873276a15c4019800100221bbc027809f0cc601d40668087005d00ce00b866d01e64234010851505c2479a016c00500ee015c10f80190142034c03d80070dde0004061804b1012005606b804c800b001400a821f00ae16ac03b8029000602ac09a80b5000e3f4c7dc8855042e019c226807d0f2225043b981dd0066005a00ac005000604d403b8ebd10ea20a443788970226017c1b0823b002a018c016808d007607cc3028fb91282085a00ac6ef0029006e089805d06c21bbc11d8015a11a0002005c67700ad001600a85ab005602a402b85ff0f1e01dc01480030cae226430286290ac200fc0558135039e3ee4002827f00ca006c00581f121360252032c78f08423d1c032834d277619a407b89b8803700ac2d5801a800b015c2ff878f000a195a00ac06900ae17fc3c78029000602ac09a81cf00d644bc7ee80151e3a0364002859a802b00547eb406b8f1e3d4c47c81db042501a63c780570bfe157432986050056000c055806b00d20062035ca1d09aa0eea034c5ab00ae17fc2ae878f0796242437b923300f64c3406f40658f1e1d3438e87090172108c3c2404f802e452a019c09d091d004e0198047002602cc039808d009e024c03280d500c50196039806501461dc446c4065a84202c2027c033009e00ec0098019008e02cc040808480b3005c079850e809f00cc0238359002603140d6803300e600cc023804f01460234049806500ee07c416b805880cb0d343ab8159075e1b5403592bb0402107431086f30db64d042018000809f02340498063015a013a019c6f701c200cc1a6866d1f42247c03485f8806700cc03280470106025c00986f7011201ec05b807100de07dc018819501020032032c047010600cc052876d012e004c01486f7011201ec05b8071231207dc91588271046226c423843307f201943c34097812e1bdc03488d8814b1bdc03740978bfe015a041c083008e004c04286f700f60204022408581ae50ea041c04700261bdc05b4013a476020c00980ae81074ae404290250a061d24041857f025e049c1428aa103fa1cda042c085204a140c3a4808305921b240ce40858d76114a041c1d3247604dc057407f811a0a8400c405780ae525c057403981d603c407a402f84a20bcc14b8684800b3efc00283a9005e00ec34380338dee0112017c02b1f7e181403b80030c4600cc01780970e8a050c9c781990cee0212019c5ff0f2e263c063807f006600e404d407f803a00e62bb81b28067031c8c4882122ee426c0cc80a92022176404380328037006c37b808d00ba235c04f401b8112018446b8036800b00147df8797007217fc00d8f3908b207ac32686770a1e011c03f80f3002101fe063807f01121bdc046407fa9ee014603086f700b9006e01c80051f7e01dc00180c707f207a4343802b0c4628d420b84190f0205947ab861700a2036c00d835c80a3078c04b816b0105006e410882b23de006c3d5809b06f6007200dc01b06f60142023c003017500e67df80af0f2e4b743249148800b499c002832d1f7e02ba002cfbf000601dc2ff86770876491c002802f003a00e44558221000d00162ff843b248e3efc002809f0dde034400040058bfe10ec33b8003065a3efc0158077018e1e5c02380a5010a00140cc8083068202f443691a9044201fa05ec0850aee45dc8f7918d0bb60f4c30284d5054e02f448c8786808f19dc2ff8101008e0014028805f0442012a080c02b0aee10ec06387972406426c41086050f12113c0cd9270818f3efc10c80030156171c06386f70189016e297848e804303cc00b839d01ea016c010883e81fb1e3c7a988d50051003607280d700190056260801481f7120c00a40f989220052006c5ef001903d62f9800c81e713ac00640f189da0032075c58d001903a62c7800c81cb161c006403f8c4600fa068c66d01a1038e33681148187136406140bb8176525c15240e18dde000206fc2a902fd037604481f700dd036e19d833900a1035e316800c81ab07dc0274035a2ce0d8411d91390d0500260048034805b002401640d38012167a047c009011d033e004819080eb002403a4077801201da066c00905c9032600482da818f002442140c580120e62060c00906dd02fe0048f6c817b0024a5740bb80121f4205bc0090ea502d600486e08167002488040b18012048a057c00902e902b60048f188157002454d400b8012002a054c0092909029e004913a814b00244eb40a380122bba050c0091d8d027e0048ef281370024710409980123ba204bc0091ad502560048df88127002473b409180123182046c00918d502260048bc6810b002469340838012344203fc0091ac101f60048dca80f7002466e4073801233fa038c00919e501be0048cb480d300244cc406380123c32030c0091945) (ReplayFast.packedGroup 4 0xa4c007845d0b6e2084036887c801f000c05d800502d2001c04f80190c26184486590b521263cf407d803c8017002c00780f30cda005c3418059099e1452007c00700c6027c303866d1a1a19fc0719267003e030402080f9059e016c87e400b89b2001c00c80c30006023402e800f0175001e3778001292e011c37b80af0dde0004003802500f600141df8089003601540478036800f1bdc03d80070dde00040058719000602ec03780af0112006c2da80ce8017011c37b806f00f6001c00580510026037405b80cf1d7610da005c6f700de001c06e80b70661001e37780010dee002c0578071011201ec02380b7000e006c06785730b3221d441494f901da0144022842101fd006e044866d00260184150801581ca0082003c6f7001601c402380150026001a00ac0c10dee1bbc00080af008e02dc1ac807b0cda033c014800500560d3c1bb83c301f202047e783af0089003e00782a1002d003e336910329f20a8441080f323de1bac15382b9252e065401c80f501d2009a005c6ef292e0002003c0570dde000400a8007043e02441508052801300a402b801701ae03944ee800c800f015c2ff80bf11b1001602b8009000e1a1c0058005156e003c01140058012001c005802b0f1e0014014809b014207ec00e400780121e3c0028057000e)) (q (ReplayFast.packedGroup 3 0x4c039801100ba19b419d80150aea06640cd87ef1042022c0df400b800602ec003808d00320004014804f0f22001406581fb00b90006007800b00021bcc0038019013e01cc031808d0036029c00e8093000602ec06291a9008601e200ec007003200043798073147200ec00180bb018a448a00dc007013e001c00c800301760314111400f80160004379800700e602341b2805d0056001c00c800300521e3c0fd80ba801719b4341800b0bfe00a43c79233001e1b9c1b38784801f000c05d8005005219b4341823b0cfe1ac40038019013e002c01585ff0ae6136437d87030e0e0a0406084d10e8203e400f80e301a2) (q (ReplayFast.packedGroup 2 0x2400580030166024c046800106ca018c0568005001a06543cf808100750036852803123461fcc01d860502b200d2004c0010016001c00180b3011a005c004805d06ca02b40068005032a00c4073803a80130f24004400b800e0004009801100ba19b403f80148007001c04680190002000c05d80c50016) (ReplayFast.packedGroup 1 0x40740018001280e015a001c0af0442000602b8047000e000c0468019016600242ba800100ba066493c909b009207ac056860507f203f2000c0070032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32980 : (runProg 6 (evenMask 217) (s32980,get4 s32980 0) p32980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h98 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32980 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7255 u28 28),(R u1 Z5 1)⟩,⟨Z780,(R Z4360 u120 120),Z780,Z780⟩,⟨Z1558,(R Z4969 u78 78),Z1558,Z1558⟩,⟨(R u126 Z2391 126),Z5528,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3724,(R (R (R Z7542 u44 44) u98 98) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1000 84),Z4562,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1723,(R Z5205 u120 120),Z1723,Z1723⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z5664,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨Z436,Z4010,(R (R Z7829 u44 44) u108 108),Z436⟩,⟨(R u7 Z1146 7),(R Z4744 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,Z5313,Z1931,Z1931⟩,⟨Z2838,(R Z5832 u120 120),Z2838,Z2838⟩⟩,⟨⟨Z577,Z4216,Z577,Z577⟩,⟨(R Z1365 u28 28),Z4857,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2115 121),(R Z5412 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3257 127),Z6968,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,Z7296,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4409 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1592 127),(R Z4992 u78 78),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2432,Z5557,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z320 71),Z3784,(R (R Z7639 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u84 Z1019 84),Z4608,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1802,(R Z5232 u120 120),Z1802,Z1802⟩,⟨Z2658,Z5713,Z2658,Z2658⟩⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,⟨(R Z1203 u20 20),Z4784,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),Z5335,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R (R Z6760 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,Z4258,Z625,Z625⟩,⟨Z1392,(R Z4886 u120 120),Z1392,Z1392⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),Z5435,(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨Z3322,(R Z7043 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R Z7343 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z4461,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1638,(R Z5017 u78 78),Z1638,Z1638⟩,⟨(R (R Z2478 u46 46) u64 64),Z5596,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z3861,(R Z7734 u28 28),(R u7 Z337 7)⟩,⟨Z1070,Z4654,Z1070,Z1070⟩,⟨Z1831,(R Z5255 u120 120),Z1831,Z1831⟩,⟨Z2700,(R Z5750 u120 120),Z2700,Z2700⟩⟩,⟨⟨Z499,(R Z4084 u78 78),Z499,Z499⟩,⟨(R u57 Z1248 57),Z4804,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,Z5356,Z2032,Z2032⟩,⟨(R u57 Z3032 57),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4286,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),(R Z4932 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2228,Z5465,Z2228,Z2228⟩,⟨Z3384,(R (R Z7103 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z163,Z3663,(R (R Z7430 u44 44) u108 108),Z163⟩,⟨Z917,Z4506,Z917,Z917⟩,⟨Z1657,(R Z5040 u78 78),Z1657,Z1657⟩,⟨(R u57 Z2518 57),Z5623,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z370 71),Z3947,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 Z370 71)⟩,⟨Z1108,(R Z4710 u120 120),Z1108,Z1108⟩,⟨Z1894,Z5281,Z1894,Z1894⟩,⟨Z2758,Z5791,Z2758,Z2758⟩⟩,⟨⟨Z541,(R Z4116 u78 78),Z541,Z541⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4827,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2071,Z5380,Z2071,Z2071⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6892,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4320,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1495 u125 125),(R Z4950 u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2325,Z5490,Z2325,Z2325⟩,⟨Z3434,(R (R Z7169 u44 44) u108 108),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R (R Z7274 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z794,Z4372,Z794,Z794⟩,⟨(R Z1578 u63 63),(R Z4975 u78 78),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2403,Z5535,Z2403,Z2403⟩⟩,⟨⟨Z268,Z3739,(R (R Z7562 u44 44) u108 108),Z268⟩,⟨(R u84 Z1006 84),Z4575,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1766,Z5210,Z1766,Z1766⟩,⟨Z2620,Z5670,Z2620,Z2620⟩⟩,⟨⟨Z447,Z4020,Z447,Z447⟩,⟨(R u71 Z1163 71),(R Z4749 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u54 Z1940 54),Z5320,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u127 Z2868 127),(R Z5847 u120 120),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z593,Z4226,Z593,Z593⟩,⟨Z1370,(R Z4865 u120 120),Z1370,Z1370⟩,⟨(R u121 Z2123 121),Z5421,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z6992 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,Z7308,(R u1 Z36 1)⟩,⟨(R u1 Z827 1),Z4414,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u127 Z1598 127),(R Z4998 u78 78),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2437 127),Z5568,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3823,(R Z7650 u28 28),(R u71 Z325 71)⟩,⟨Z1025,Z4616,Z1025,Z1025⟩,⟨Z1814,Z5237,Z1814,Z1814⟩,⟨Z2662,Z5725,Z2662,Z2662⟩⟩,⟨⟨Z480,(R Z4058 u78 78),Z480,Z480⟩,⟨Z1210,Z4788,Z1210,Z1210⟩,⟨Z1998,Z5340,Z1998,Z1998⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6783 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z647 u78 78),Z4263,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 Z1425 84),(R Z4898 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),Z5441,(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨Z3337,Z7056,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7357 u28 28),Z88⟩,⟨(R u114 Z897 114),Z4473,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1642,(R Z5024 u78 78),Z1642,Z1642⟩,⟨Z2484,Z5604,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z341 7),Z3866,(R Z7739 u28 28),(R u7 Z341 7)⟩,⟨Z1075,(R Z4662 u120 120),Z1075,Z1075⟩,⟨(R (R Z1865 u98 98) u108 108),Z5261,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z5761,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z514,(R Z4092 u78 78),Z514,Z514⟩,⟨(R u121 Z1270 121),(R Z4810 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2042,Z5361,Z2042,Z2042⟩,⟨(R u121 Z3047 121),(R (R (R Z6859 u44 44) u98 98) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4298,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1447,(R Z4937 u78 78),Z1447,Z1447⟩,⟨(R Z2238 u108 108),(R Z5470 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3390,Z7119,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3689,(R Z7448 u28 28),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),Z4523,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1669 1),(R Z5052 u78 78),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2525 57),Z5630,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3982,(R (R Z7778 u44 44) u108 108),(R u1 Z398 1)⟩,⟨Z1119,Z4716,Z1119,Z1119⟩,⟨Z1903,Z5288,Z1903,Z1903⟩,⟨(R (R Z2769 u118 118) u125 125),Z5800,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z546,Z4194,Z546,Z546⟩,⟨(R Z1336 u122 122),Z4833,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2079 u120 120),(R Z5387 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6917,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z751 71),Z4334,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1499 u125 125),(R Z4955 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,(R Z5500 u120 120),Z2336,Z2336⟩,⟨Z3445,(R Z7192 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7283 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z804,Z4386,Z804,Z804⟩,⟨(R u127 Z1583 127),(R Z4981 u78 78),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2412,Z5544,Z2412,Z2412⟩⟩,⟨⟨Z292,Z3756,(R Z7592 u28 28),Z292⟩,⟨(R u84 Z1010 84),(R Z4579 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1773,Z5217,Z1773,Z1773⟩,⟨Z2632,Z5678,Z2632,Z2632⟩⟩,⟨⟨Z453,Z4024,Z453,Z453⟩,⟨(R u71 Z1171 71),Z4771,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5325,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2885,Z5864,Z2885,Z2885⟩⟩,⟨⟨(R Z597 u108 108),(R Z4243 u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1379,(R Z4873 u120 120),Z1379,Z1379⟩,⟨Z2131,Z5426,Z2131,Z2131⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7006,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,Z7325,(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z4429,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5004 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),(R Z5578 u120 120),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3835,Z7676,(R u71 Z329 71)⟩,⟨Z1044,Z4632,Z1044,Z1044⟩,⟨Z1818,Z5243,Z1818,Z1818⟩,⟨Z2666,Z5730,Z2666,Z2666⟩⟩,⟨⟨(R Z487 u78 78),(R Z4064 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1222,Z4792,Z1222,Z1222⟩,⟨(R u71 Z2013 71),Z5345,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,Z4271,Z653,Z653⟩,⟨(R u84 Z1429 84),(R Z4922 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2204,Z5449,Z2204,Z2204⟩,⟨Z3352,(R (R Z7064 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R Z7370 u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4482,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1649,(R Z5029 u78 78),Z1649,Z1649⟩,⟨Z2500,Z5610,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z361 71),Z3895,(R Z7749 u28 28),(R u71 Z361 71)⟩,⟨(R u54 Z1080 54),Z4695,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1869 u108 108),Z5268,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u54 Z2723 54),Z5770,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z522,(R Z4104 u78 78),Z522,Z522⟩,⟨(R u121 Z1277 121),Z4816,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2050,(R Z5370 u120 120),Z2050,Z2050⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z6874 u44 44) u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4303 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4941 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,Z5477,Z2295,Z2295⟩,⟨Z3417,(R Z7132 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3710,(R (R Z7470 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z952 84),Z4540,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1678 1),Z5196,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5636,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3990,(R (R (R Z7808 u44 44) u98 98) u108 108),(R u65 Z418 65)⟩,⟨(R Z1127 u118 118),(R Z4734 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1920,(R Z5295 u120 120),Z1920,Z1920⟩,⟨(R u62 (R u54 Z2780 54) 62),Z5812,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z557,Z4200,Z557,Z557⟩,⟨(R Z1340 u122 122),Z4838,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2083,Z5393,Z2083,Z2083⟩,⟨(R u126 Z3209 126),Z6923,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z770,Z4350,Z770,Z770⟩,⟨(R u126 Z1539 126),(R Z4959 u78 78),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2345 u125 125),Z5511,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3452,(R (R Z7223 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7290,(R u65 Z25 65)⟩,⟨(R Z808 u78 78),Z4396,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u127 Z1588 127),(R Z4987 u78 78),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2427 u63 63),Z5549,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R Z298 u78 78),Z3760,(R (R (R Z7608 u44 44) u98 98) u108 108),(R Z298 u78 78)⟩,⟨(R u84 Z1015 84),Z4594,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1793,Z5224,Z1793,Z1793⟩,⟨Z2636,(R Z5702 u120 120),Z2636,Z2636⟩⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,⟨Z1182,Z4777,Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z5330,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 Z2894 54),Z6728,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z609,Z4248,Z609,Z609⟩,⟨Z1388,(R Z4880 u120 120),Z1388,Z1388⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5431,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3317,(R (R Z7032 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7334,(R u1 Z44 1)⟩,⟨Z859,Z4442,Z859,Z859⟩,⟨Z1633,(R Z5012 u78 78),Z1633,Z1633⟩,⟨Z2454,Z5588,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z333 71),Z3854,(R (R (R Z7708 u44 44) u98 98) u108 108),(R u71 Z333 71)⟩,⟨Z1056,(R Z4639 u120 120),Z1056,Z1056⟩,⟨Z1824,Z5249,Z1824,Z1824⟩,⟨Z2683,Z5743,Z2683,Z2683⟩⟩,⟨⟨(R Z491 u78 78),(R Z4078 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 Z1239 57),Z4797,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2021 71),Z5350,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R (R Z6835 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z673 u30 30),Z4278,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1434 84),(R Z4926 u78 78),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2212 u44 44),Z5454,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3372,(R (R Z7078 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,(R (R Z7393 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z4498,Z907,Z907⟩,⟨Z1653,(R Z5034 u78 78),Z1653,Z1653⟩,⟨Z2504,Z5615,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z365 71),Z3927,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z365 71)⟩,⟨(R u54 Z1092 54),Z4702,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1876,Z5273,Z1876,Z1876⟩,⟨Z2735,Z5781,Z2735,Z2735⟩⟩,⟨⟨Z529,(R (R Z4110 u78 78) u120 120),Z529,Z529⟩,⟨Z1288,Z4822,Z1288,Z1288⟩,⟨Z2058,Z5375,Z2058,Z2058⟩,⟨Z3071,Z6884,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z736 71),Z4314,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1476,(R Z4945 u78 78),Z1476,Z1476⟩,⟨(R (R Z2319 u46 46) u61 61),Z5483,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3427,(R (R Z7154 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,(R (R Z7508 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z4546,Z969,Z969⟩,⟨(R u65 Z1703 65),Z5200,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z5653,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3998,(R (R Z7819 u44 44) u108 108),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),(R Z4738 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,Z5305,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5820 u120 120),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4211,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1358,Z4845,Z1358,Z1358⟩,⟨(R u57 Z2097 57),(R Z5400 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3247 127),(R Z6936 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z775,Z4355,Z775,Z775⟩,⟨Z1553,(R Z4964 u78 78),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z5519,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R Z7250 u28 28),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R Z7256 u28 28),(R u1 Z6 1)⟩,⟨Z783,Z4362,Z783,Z783⟩,⟨Z1559,(R Z4970 u78 78),Z1559,Z1559⟩,⟨(R Z2396 u78 78),(R Z5529 u120 120),(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3733,(R (R Z7548 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),Z4563,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1727,Z5206,Z1727,Z1727⟩,⟨(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),Z5665,(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122)⟩⟩,⟨⟨Z440,Z4012,(R (R Z7843 u44 44) u108 108),Z440⟩,⟨(R u7 Z1148 7),(R Z4746 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1934 54),Z5314,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u127 Z2862 127),Z5833,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z578,Z4218,Z578,Z578⟩,⟨(R Z1366 u28 28),Z4860,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2117 121),Z5413,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6971,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R Z7297 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z821 1),(R Z4410 u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u127 Z1594 127),(R Z4994 u78 78),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2433 127),(R Z5563 u120 120),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3789,(R Z7645 u28 28),(R u71 Z321 71)⟩,⟨(R u84 Z1020 84),(R Z4610 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1805,Z5233,Z1805,Z1805⟩,⟨Z2659,(R Z5714 u120 120),Z2659,Z2659⟩⟩,⟨⟨Z469,(R Z4054 u78 78),Z469,Z469⟩,⟨(R Z1205 u20 20),Z4785,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1993 7),Z5336,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6767,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z641,Z4259,Z641,Z641⟩,⟨Z1393,Z4887,Z1393,Z1393⟩,⟨(R (R Z2185 u108 108) u122 122),Z5438,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3325,Z7044,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R (R Z7349 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R (R Z890 u20 20) u50 50),Z4462,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1639,(R (R Z5018 u78 78) u120 120),Z1639,Z1639⟩,⟨(R (R Z2479 u44 44) u64 64),Z5598,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3862,(R Z7735 u28 28),(R u7 Z338 7)⟩,⟨Z1072,Z4655,Z1072,Z1072⟩,⟨Z1834,Z5256,Z1834,Z1834⟩,⟨(R u84 Z2701 84),Z5757,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z503,(R Z4086 u78 78),Z503,Z503⟩,⟨(R u57 Z1250 57),Z4806,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2035,Z5358,Z2035,Z2035⟩,⟨(R u57 Z3033 57),(R Z6845 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4288,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1439,(R Z4933 u78 78),Z1439,Z1439⟩,⟨Z2233,Z5466,Z2233,Z2233⟩,⟨Z3385,Z7107,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,(R (R Z7440 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z932,Z4508,Z932,Z932⟩,⟨Z1658,(R Z5047 u78 78),Z1658,Z1658⟩,⟨(R u57 Z2521 57),Z5625,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z386,Z3967,(R (R (R Z7764 u28 28) u44 44) u108 108),Z386⟩,⟨Z1110,(R Z4711 u120 120),Z1110,Z1110⟩,⟨Z1899,(R Z5282 u120 120),Z1899,Z1899⟩,⟨Z2761,Z5792,Z2761,Z2761⟩⟩,⟨⟨Z543,Z4190,Z543,Z543⟩,⟨Z1322,Z4828,Z1322,Z1322⟩,⟨Z2074,Z5382,Z2074,Z2074⟩,⟨Z3115,(R (R Z6897 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z746 71),Z4322,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1496 u125 125),(R Z4952 u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,(R Z5491 u120 120),Z2330,Z2330⟩,⟨Z3437,Z7176,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7275,(R u1 Z18 1)⟩,⟨Z801,Z4379,Z801,Z801⟩,⟨(R Z1579 u63 63),(R (R Z4976 u78 78) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2405,Z5538,Z2405,Z2405⟩⟩,⟨⟨Z269,Z3741,Z7587,Z269⟩,⟨(R u84 Z1007 84),Z4576,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1768,Z5211,Z1768,Z1768⟩,⟨Z2623,Z5675,Z2623,Z2623⟩⟩,⟨⟨Z450,Z4021,Z450,Z450⟩,⟨(R u71 Z1165 71),Z4768,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,Z5322,Z1954,Z1954⟩,⟨(R u127 Z2869 127),Z5848,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z594 u108 108),Z4235,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1372,Z4866,Z1372,Z1372⟩,⟨(R u121 Z2125 121),Z5422,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6994 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7313,(R u1 Z37 1)⟩,⟨(R u1 Z830 1),Z4416,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1600,(R (R Z4999 u78 78) u120 120),Z1600,Z1600⟩,⟨Z2438,(R Z5569 u120 120),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z326 71),Z3828,(R (R (R Z7663 u44 44) u98 98) u108 108),(R u71 Z326 71)⟩,⟨Z1028,Z4622,Z1028,Z1028⟩,⟨Z1815,Z5238,Z1815,Z1815⟩,⟨Z2663,Z5727,Z2663,Z2663⟩⟩,⟨⟨Z481,(R Z4059 u78 78),Z481,Z481⟩,⟨(R u84 Z1213 84),Z4789,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2007 71),Z5342,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R (R Z6789 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4264,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1426,Z4899,Z1426,Z1426⟩,⟨Z2189,Z5444,Z2189,Z2189⟩,⟨Z3339,Z7057,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3618,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z899 114),Z4474,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1643,(R Z5025 u78 78),Z1643,Z1643⟩,⟨Z2488,(R Z5605 u120 120),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z342 7),Z3868,(R (R Z7741 u28 28) u98 98),(R u7 Z342 7)⟩,⟨Z1076,(R Z4663 u120 120),Z1076,Z1076⟩,⟨(R (R Z1866 u98 98) u108 108),Z5264,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u114 (R u84 Z2708 84) 114),(R Z5765 u120 120),(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨Z515,(R Z4094 u78 78),Z515,Z515⟩,⟨(R u121 Z1271 121),Z4811,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,Z5363,Z2044,Z2044⟩,⟨(R u121 Z3048 121),(R (R Z6865 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4300,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,(R Z4938 u78 78),Z1461,Z1461⟩,⟨(R Z2239 u108 108),Z5471,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3412,(R (R Z7124 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3691,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u84 Z184 84)⟩,⟨(R Z941 u20 20),Z4524,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1672 1),(R (R Z5054 u78 78) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5633,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u1 Z401 1),Z3984,(R (R Z7787 u44 44) u108 108),(R u1 Z401 1)⟩,⟨(R Z1124 u118 118),(R Z4722 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1905,(R Z5289 u120 120),Z1905,Z1905⟩,⟨(R (R Z2770 u118 118) u125 125),Z5807,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z547,Z4195,Z547,Z547⟩,⟨(R Z1337 u122 122),Z4834,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2080 u120 120),Z5388,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6919,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z758,Z4338,Z758,Z758⟩,⟨(R u126 Z1530 126),(R Z4956 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,(R Z5503 u120 120),Z2339,Z2339⟩,⟨Z3446,(R (R Z7198 u44 44) u108 108),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R Z7287 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R Z805 u78 78),Z4390,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1584,(R Z4983 u78 78),Z1584,Z1584⟩,⟨Z2414,Z5546,Z2414,Z2414⟩⟩,⟨⟨(R Z294 u78 78),Z3757,(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z294 u78 78)⟩,⟨(R u84 Z1011 84),Z4582,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1782,Z5218,Z1782,Z1782⟩,⟨Z2633,Z5680,Z2633,Z2633⟩⟩,⟨⟨Z456,Z4030,Z456,Z456⟩,⟨(R u71 Z1172 71),Z4772,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1974 u118 118),Z5327,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2888,(R Z5866 u120 120),Z2888,Z2888⟩⟩,⟨⟨(R Z598 u108 108),(R Z4244 u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1381,Z4874,Z1381,Z1381⟩,⟨Z2136,Z5427,Z2136,Z2136⟩,⟨(R u126 Z3302 126),(R (R (R Z7012 u44 44) u98 98) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7329,(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z4431,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5007 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2444 127),(R Z5581 u120 120),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z330 71),Z3837,(R (R Z7689 u28 28) u98 98),(R u71 Z330 71)⟩,⟨Z1046,Z4634,Z1046,Z1046⟩,⟨Z1819,(R Z5244 u120 120),Z1819,Z1819⟩,⟨Z2671,Z5734,Z2671,Z2671⟩⟩,⟨⟨(R Z488 u78 78),(R Z4068 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u84 Z1225 84),Z4794,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2016 71),Z5347,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R (R Z6814 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,Z4274,Z654,Z654⟩,⟨Z1430,(R Z4923 u78 78),Z1430,Z1430⟩,⟨Z2207,Z5450,Z2207,Z2207⟩,⟨Z3353,Z7070,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,(R (R (R Z7373 u44 44) u98 98) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),Z4484,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1650,(R Z5031 u78 78),Z1650,Z1650⟩,⟨(R Z2501 u108 108),Z5612,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3899 u78 78),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z362 71)⟩,⟨Z1082,(R Z4698 u120 120),Z1082,Z1082⟩,⟨(R (R Z1870 u98 98) u108 108),Z5269,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u54 Z2725 54),(R Z5771 u120 120),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z523,(R Z4106 u78 78),Z523,Z523⟩,⟨(R u121 Z1279 121),Z4817,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,Z5371,Z2052,Z2052⟩,⟨(R u121 Z3058 121),(R (R Z6878 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4304 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4942 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,(R Z5478 u120 120),Z2310,Z2310⟩,⟨Z3422,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z189,Z3713,(R (R Z7479 u44 44) u108 108),Z189⟩,⟨Z956,(R Z4542 u120 120),Z956,Z956⟩,⟨(R u65 Z1698 65),Z5197,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),(R Z5647 u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3992,(R (R (R Z7812 u44 44) u98 98) u108 108),(R u65 Z421 65)⟩,⟨(R Z1128 u118 118),(R Z4735 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1921,Z5296,Z1921,Z1921⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5814 u120 120),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4203,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1341,Z4839,Z1341,Z1341⟩,⟨(R u57 Z2086 57),(R Z5394 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z6926,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z771,Z4351,Z771,Z771⟩,⟨(R u126 Z1541 126),(R Z4961 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u125 125),Z5513,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,(R (R Z7234 u44 44) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,Z7292,(R u65 Z26 65)⟩,⟨Z809,Z4402,Z809,Z809⟩,⟨(R u127 Z1589 127),(R (R Z4988 u78 78) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2428,Z5552,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z317 7),Z3762,(R (R Z7614 u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R u84 Z1016 84),Z4602,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1794,Z5225,Z1794,Z1794⟩,⟨Z2637,Z5703,Z2637,Z2637⟩⟩,⟨⟨Z460,(R Z4038 u120 120),Z460,Z460⟩,⟨Z1184,Z4780,Z1184,Z1184⟩,⟨(R u7 Z1984 7),Z5331,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2903 u64 64),(R Z6738 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z615,Z4254,Z615,Z615⟩,⟨Z1389,Z4881,Z1389,Z1389⟩,⟨(R (R Z2160 u44 44) u58 58),Z5432,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3318,Z7037,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7336,(R u1 Z45 1)⟩,⟨Z864,Z4451,Z864,Z864⟩,⟨Z1634,(R Z5013 u78 78),Z1634,Z1634⟩,⟨Z2463,Z5591,Z2463,Z2463⟩⟩,⟨⟨Z334,Z3858,(R (R Z7714 u44 44) u108 108),Z334⟩,⟨Z1058,(R Z4640 u120 120),Z1058,Z1058⟩,⟨Z1825,Z5250,Z1825,Z1825⟩,⟨(R u114 Z2694 114),(R Z5744 u120 120),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4081 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u57 Z1242 57),Z4799,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2022 71),Z5352,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R (R Z6840 u28 28) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4282,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R Z4927 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2213 u44 44),Z5460,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3373,Z7083,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R (R Z7407 u44 44) u108 108),Z141⟩,⟨(R u114 Z908 114),Z4500,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1654,(R Z5037 u78 78),Z1654,Z1654⟩,⟨(R Z2505 u108 108),Z5617,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 Z367 71),Z3935,(R Z7757 u28 28),(R u71 Z367 71)⟩,⟨(R u54 Z1095 54),Z4703,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1879,(R Z5274 u120 120),Z1879,Z1879⟩,⟨Z2738,(R Z5783 u120 120),Z2738,Z2738⟩⟩,⟨⟨Z535,(R (R Z4111 u78 78) u120 120),Z535,Z535⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4823 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2061,Z5377,Z2061,Z2061⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6885,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4315,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1484,(R Z4947 u78 78),Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),Z5484,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,(R (R Z7159 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,(R (R Z7518 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),Z4554,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1704 65),Z5201,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z5659,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4002,(R (R Z7823 u44 44) u108 108),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),(R Z4739 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1927 54),(R Z5307 u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2825,Z5821,Z2825,Z2825⟩⟩,⟨⟨Z573,Z4212,Z573,Z573⟩,⟨(R Z1362 u28 28),Z4847,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2100 57),Z5401,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3254 127),Z6937,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z777,Z4356,Z777,Z777⟩,⟨Z1554,(R Z4966 u78 78),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z5521,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,(R Z7251 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,Z7263,(R u1 Z7 1)⟩,⟨Z790,Z4364,Z790,Z790⟩,⟨Z1564,(R Z4971 u78 78),Z1564,Z1564⟩,⟨Z2401,Z5530,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3735,Z7551,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1003 84),Z4570,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1735 u50 50),Z5208,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),Z5668,(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122)⟩⟩,⟨⟨Z443,Z4014,(R (R Z7844 u44 44) u108 108),Z443⟩,⟨(R u7 Z1149 7),(R Z4747 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1936 54),Z5317,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u127 Z2865 127),(R Z5835 u120 120),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z583,Z4223,Z583,Z583⟩,⟨Z1368,Z4863,Z1368,Z1368⟩,⟨(R u121 Z2119 121),(R Z5415 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z6978 u44 44) u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7298,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4411 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1595 127),(R Z4995 u78 78),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2434,Z5564,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z322 71),Z3791,(R Z7646 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1021 84),(R Z4612 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1808,Z5235,Z1808,Z1808⟩,⟨Z2660,Z5715,Z2660,Z2660⟩⟩,⟨⟨Z470,(R Z4055 u78 78),Z470,Z470⟩,⟨(R Z1207 u20 20),Z4786,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5337 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z6769 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z644,Z4260,Z644,Z644⟩,⟨(R u84 Z1422 84),Z4894,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z5439,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨Z3326,(R (R Z7049 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R Z7353 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z4464,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1640,(R Z5019 u78 78),Z1640,Z1640⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5600,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3863,(R Z7736 u28 28),(R u7 Z339 7)⟩,⟨Z1073,Z4658,Z1073,Z1073⟩,⟨Z1837,Z5258,Z1837,Z1837⟩,⟨(R u84 Z2702 84),(R Z5758 u120 120),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z509,(R Z4088 u78 78),Z509,Z509⟩,⟨(R u121 Z1265 121),Z4808,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2038,Z5359,Z2038,Z2038⟩,⟨(R u57 Z3034 57),(R (R Z6852 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4294,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1440 84),(R (R Z4934 u78 78) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2236 u108 108),Z5468,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3386,Z7109,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3670,(R Z7444 u28 28),(R Z165 u20 20)⟩,⟨Z935,Z4514,Z935,Z935⟩,⟨(R u1 Z1663 1),(R (R Z5048 u78 78) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z5628,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3974 u78 78),(R Z7768 u28 28),(R u1 Z389 1)⟩,⟨Z1113,(R Z4712 u120 120),Z1113,Z1113⟩,⟨Z1900,Z5283,Z1900,Z1900⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5793 u120 120),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z544,Z4191,Z544,Z544⟩,⟨Z1326,Z4829,Z1326,Z1326⟩,⟨(R Z2077 u120 120),Z5385,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6901,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z748 71),Z4326,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1497 u125 125),(R Z4953 u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z5492,Z2332,Z2332⟩,⟨Z3439,(R Z7178 u28 28),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z7276,(R u65 Z19 65)⟩,⟨Z802,Z4382,Z802,Z802⟩,⟨Z1580,(R Z4977 u78 78),Z1580,Z1580⟩,⟨Z2406,(R Z5539 u120 120),Z2406,Z2406⟩⟩,⟨⟨Z270,Z3752,(R Z7590 u28 28),Z270⟩,⟨(R u84 Z1008 84),(R Z4577 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1770,Z5212,Z1770,Z1770⟩,⟨Z2626,Z5676,Z2626,Z2626⟩⟩,⟨⟨Z451,Z4022,Z451,Z451⟩,⟨(R u71 Z1167 71),Z4769,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1965,Z5323,Z1965,Z1965⟩,⟨(R Z2874 u120 120),(R Z5850 u120 120),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z595 u108 108),Z4239,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1373,Z4869,Z1373,Z1373⟩,⟨(R u121 Z2126 121),Z5423,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z7320,(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z4422,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1606,(R Z5000 u78 78),Z1606,Z1606⟩,⟨(R u127 Z2439 127),Z5570,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3830,Z7672,(R u71 Z327 71)⟩,⟨Z1032,Z4630,Z1032,Z1032⟩,⟨Z1816,Z5239,Z1816,Z1816⟩,⟨Z2664,Z5728,Z2664,Z2664⟩⟩,⟨⟨Z482,(R Z4060 u78 78),Z482,Z482⟩,⟨(R u84 Z1219 84),Z4790,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2010 71),Z5343,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z6791,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4266,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1427,(R Z4901 u120 120),Z1427,Z1427⟩,⟨Z2200,Z5446,Z2200,Z2200⟩,⟨Z3341,(R Z7058 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,(R (R Z7366 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z4475,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1644,(R (R Z5026 u78 78) u120 120),Z1644,Z1644⟩,⟨Z2489,Z5608,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z343 7),Z3875,(R (R Z7743 u28 28) u98 98),(R u7 Z343 7)⟩,⟨Z1077,Z4666,Z1077,Z1077⟩,⟨(R Z1867 u98 98),(R Z5265 u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u84 Z2712 84),Z5766,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z518,(R Z4102 u78 78),Z518,Z518⟩,⟨(R u121 Z1274 121),Z4813,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2047,Z5366,Z2047,Z2047⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6866,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4301 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4939 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2240 u108 108),Z5473,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3413,(R Z7128 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z185,Z3707,(R Z7451 u28 28),Z185⟩,⟨(R u84 Z945 84),Z4535,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1674 1),Z5193,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z5634,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u1 Z402 1),Z3986,(R (R (R Z7799 u44 44) u98 98) u108 108),(R u1 Z402 1)⟩,⟨(R Z1125 u118 118),(R Z4723 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1914,Z5290,Z1914,Z1914⟩,⟨(R Z2771 u125 125),(R Z5808 u120 120),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z548,Z4196,Z548,Z548⟩,⟨(R Z1338 u122 122),(R Z4835 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2081 u120 120),Z5390,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3202 126),Z6920,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z762,Z4340,Z762,Z762⟩,⟨(R u126 Z1533 126),(R Z4957 u78 78),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2342 u125 125),Z5504,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,(R (R Z7211 u44 44) u108 108),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R (R Z7288 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z806 u78 78),Z4391,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1585,(R Z4984 u78 78),Z1585,Z1585⟩,⟨Z2423,Z5547,Z2423,Z2423⟩⟩,⟨⟨(R Z295 u78 78),Z3758,(R Z7594 u28 28),(R Z295 u78 78)⟩,⟨(R u84 Z1012 84),Z4584,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1787,(R Z5219 u120 120),Z1787,Z1787⟩,⟨Z2634,Z5685,Z2634,Z2634⟩⟩,⟨⟨Z457,Z4031,Z457,Z457⟩,⟨(R u71 Z1174 71),Z4774,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5328,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u54 Z2890 54),(R Z5869 u120 120),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨Z1384,Z4876,Z1384,Z1384⟩,⟨Z2145,(R Z5428 u120 120),Z2145,Z2145⟩,⟨(R u126 Z3303 126),(R (R Z7018 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7332,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z4434,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5008 u78 78),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2446 127),Z5582,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3839,(R Z7690 u28 28),(R u71 Z331 71)⟩,⟨Z1051,Z4635,Z1051,Z1051⟩,⟨Z1821,Z5245,Z1821,Z1821⟩,⟨Z2672,(R Z5735 u120 120),Z2672,Z2672⟩⟩,⟨⟨(R Z489 u78 78),(R Z4072 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1232 u120 120),Z4795,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2018 71),Z5348,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z6815,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4275,Z657,Z657⟩,⟨(R u84 Z1431 84),(R Z4924 u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2209,(R Z5451 u120 120),Z2209,Z2209⟩,⟨Z3355,(R Z7072 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,Z7377,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4486,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1651,(R Z5032 u78 78),Z1651,Z1651⟩,⟨(R Z2502 u108 108),Z5613,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 Z363 71),Z3911,(R Z7751 u28 28),(R u71 Z363 71)⟩,⟨Z1088,(R Z4699 u120 120),Z1088,Z1088⟩,⟨Z1871,Z5270,Z1871,Z1871⟩,⟨(R u54 Z2726 54),Z5772,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z525,(R Z4107 u78 78),Z525,Z525⟩,⟨(R u121 Z1280 121),Z4818,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,Z5373,Z2053,Z2053⟩,⟨(R u121 Z3059 121),(R (R Z6879 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4306,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1473 u61 61),(R Z4943 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5479,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,(R (R Z7141 u44 44) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z194,Z3715,(R (R Z7483 u44 44) u108 108),Z194⟩,⟨Z958,(R Z4543 u120 120),Z958,Z958⟩,⟨(R u65 Z1700 65),Z5198,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z5648,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3994,(R (R (R Z7813 u44 44) u98 98) u108 108),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R Z4736 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1923,Z5303,Z1923,Z1923⟩,⟨(R u62 (R u54 Z2786 54) 62),Z5818,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4204,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1352,Z4842,Z1352,Z1352⟩,⟨(R u57 Z2089 57),Z5395,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3243 127),(R (R Z6928 u44 44) u108 108),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z773,Z4353,Z773,Z773⟩,⟨(R u126 Z1544 126),(R Z4962 u78 78),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2347 u125 125),Z5514,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,(R Z7238 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,Z7293,(R u65 Z27 65)⟩,⟨(R Z810 u78 78),Z4403,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1590,(R Z4989 u78 78),Z1590,Z1590⟩,⟨Z2429,Z5555,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z318 71),Z3763,(R (R Z7623 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u84 Z1017 84),Z4603,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1796,Z5228,Z1796,Z1796⟩,⟨Z2645,(R Z5705 u120 120),Z2645,Z2645⟩⟩,⟨⟨Z461,(R Z4039 u120 120),Z461,Z461⟩,⟨Z1196,(R Z4781 u120 120),Z1196,Z1196⟩,⟨(R u7 Z1986 7),Z5332,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R (R Z6744 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z618,Z4255,Z618,Z618⟩,⟨Z1390,Z4884,Z1390,Z1390⟩,⟨(R (R Z2161 u46 46) u58 58),Z5433,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,Z7038,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,(R (R Z7339 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),Z4455,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1635,(R Z5014 u78 78),Z1635,Z1635⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5594,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R (R Z7723 u44 44) u108 108),(R u7 Z335 7)⟩,⟨Z1064,Z4642,Z1064,Z1064⟩,⟨Z1828,Z5251,Z1828,Z1828⟩,⟨(R u114 Z2695 114),(R Z5747 u120 120),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z493,(R Z4082 u78 78),Z493,Z493⟩,⟨(R u57 Z1244 57),Z4802,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2023 71),Z5353,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),(R Z6841 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4283,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1436,(R Z4928 u78 78),Z1436,Z1436⟩,⟨(R Z2214 u44 44),(R Z5461 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3375,(R (R Z7091 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z156,Z3649,(R Z7413 u28 28),Z156⟩,⟨(R u114 Z909 114),(R Z4502 u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1655,(R Z5038 u78 78),Z1655,Z1655⟩,⟨(R Z2506 u108 108),Z5621,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z368 71),Z3939,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z368 71)⟩,⟨Z1104,Z4704,Z1104,Z1104⟩,⟨Z1882,Z5275,Z1882,Z1882⟩,⟨(R Z2745 u61 61),Z5784,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z538,(R (R Z4112 u78 78) u120 120),Z538,Z538⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4824,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2067,Z5378,Z2067,Z2067⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6889,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4316,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1487,(R Z4948 u78 78),Z1487,Z1487⟩,⟨(R Z2321 u61 61),(R Z5485 u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R (R Z7163 u44 44) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3721,(R Z7524 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),Z4558,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1706 u98 98),Z5203,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u114 Z2590 114),(R Z5660 u120 120),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u65 Z430 65),Z4006,(R (R Z7827 u44 44) u108 108),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),(R Z4741 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z5308,Z1928,Z1928⟩,⟨Z2826,Z5828,Z2826,Z2826⟩⟩,⟨⟨Z574,Z4214,Z574,Z574⟩,⟨(R Z1363 u28 28),Z4855,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2102 57),Z5408,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3255 127),(R (R Z6942 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z778,(R Z4358 u120 120),Z778,Z778⟩,⟨Z1555,(R Z4967 u78 78),Z1555,Z1555⟩,⟨(R u126 Z2386 126),Z5522,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,(R Z7252 u28 28),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R (R (R Z7268 u44 44) u98 98) u108 108),(R u1 Z10 1)⟩,⟨Z791,Z4371,Z791,Z791⟩,⟨(R Z1577 u63 63),(R Z4972 u78 78),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2402,Z5532,Z2402,Z2402⟩⟩,⟨⟨Z247,Z3737,(R (R Z7557 u44 44) u108 108),Z247⟩,⟨(R u84 Z1005 84),Z4571,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1765,Z5209,Z1765,Z1765⟩,⟨Z2617,(R Z5669 u120 120),Z2617,Z2617⟩⟩,⟨⟨Z446,Z4018,(R (R Z7845 u44 44) u108 108),Z446⟩,⟨(R u71 Z1158 71),(R (R Z4748 u78 78) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,Z5318,Z1937,Z1937⟩,⟨(R u127 Z2866 127),(R Z5844 u120 120),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z584,Z4224,Z584,Z584⟩,⟨Z1369,Z4864,Z1369,Z1369⟩,⟨(R u121 Z2121 121),Z5418,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z6988 u44 44) u108 108),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,(R (R Z7303 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R Z4412 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u127 Z1597 127),(R Z4997 u78 78),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2435 127),Z5567,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3803,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u71 Z324 71)⟩,⟨Z1023,Z4614,Z1023,Z1023⟩,⟨Z1813,Z5236,Z1813,Z1813⟩,⟨Z2661,(R Z5722 u120 120),Z2661,Z2661⟩⟩,⟨⟨Z476,(R Z4056 u78 78),Z476,Z476⟩,⟨(R u84 Z1209 84),Z4787,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1996 7),Z5338,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R (R Z6775 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4262,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1423,(R Z4895 u120 120),Z1423,Z1423⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z5440 u120 120),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3333,Z7054,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3615,(R Z7355 u28 28),(R Z87 u98 98)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4470,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1641,(R Z5021 u78 78),Z1641,Z1641⟩,⟨Z2482,Z5601,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z340 7),Z3864,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1074,Z4659,Z1074,Z1074⟩,⟨(R Z1843 u44 44),Z5260,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u114 Z2706 114),Z5759,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z512,(R Z4090 u78 78),Z512,Z512⟩,⟨(R u121 Z1268 121),Z4809,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2041,(R Z5360 u120 120),Z2041,Z2041⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6853,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4295,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1443,(R Z4935 u78 78),Z1443,Z1443⟩,⟨(R Z2237 u108 108),Z5469,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3388,(R (R Z7114 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3680,(R Z7446 u28 28),(R Z166 u20 20)⟩,⟨(R Z938 u20 20),Z4515,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1666 1),(R (R Z5051 u78 78) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),(R Z5629 u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3976 u78 78),(R (R (R Z7772 u44 44) u98 98) u108 108),(R u1 Z392 1)⟩,⟨Z1116,Z4715,Z1116,Z1116⟩,⟨Z1902,Z5285,Z1902,Z1902⟩,⟨(R (R Z2767 u118 118) u125 125),Z5794,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z545,Z4192,Z545,Z545⟩,⟨Z1328,Z4830,Z1328,Z1328⟩,⟨Z2078,Z5386,Z2078,Z2078⟩,⟨(R Z3119 u122 122),(R (R Z6913 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z749 71),Z4330,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1498 u125 125),(R Z4954 u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,Z5499,Z2334,Z2334⟩,⟨Z3441,Z7181,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7277,(R u65 Z20 65)⟩,⟨Z803,Z4383,Z803,Z803⟩,⟨Z1582,(R Z4979 u78 78),Z1582,Z1582⟩,⟨Z2408,Z5542,Z2408,Z2408⟩⟩,⟨⟨Z289,Z3754,(R Z7591 u28 28),Z289⟩,⟨(R u84 Z1009 84),(R Z4578 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1771,Z5213,Z1771,Z1771⟩,⟨Z2629,(R Z5677 u120 120),Z2629,Z2629⟩⟩,⟨⟨Z452,Z4023,Z452,Z452⟩,⟨(R u71 Z1169 71),Z4770,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z5324 u120 120),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u54 Z2882 54),(R Z5863 u120 120),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R Z596 u108 108),Z4240,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1377,Z4872,Z1377,Z1377⟩,⟨(R u121 Z2128 121),Z5424,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7005 u44 44) u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7322 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),Z4424,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1614,(R Z5003 u78 78),Z1614,Z1614⟩,⟨(R u127 Z2441 127),Z5577,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3833,(R (R Z7674 u44 44) u108 108),(R u71 Z328 71)⟩,⟨Z1041,Z4631,Z1041,Z1041⟩,⟨Z1817,Z5240,Z1817,Z1817⟩,⟨Z2665,(R Z5729 u120 120),Z2665,Z2665⟩⟩,⟨⟨Z486,(R Z4062 u78 78),Z486,Z486⟩,⟨(R u84 Z1220 84),Z4791,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2012 71),Z5344,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R (R Z6802 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z651,Z4270,Z651,Z651⟩,⟨(R u84 Z1428 84),(R Z4921 u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2202,Z5447,Z2202,Z2202⟩,⟨Z3351,Z7059,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,Z7367,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z4478,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1646,(R Z5027 u78 78),Z1646,Z1646⟩,⟨Z2495,Z5609,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R (R (R (R Z7744 u28 28) u44 44) u98 98) u108 108),(R u7 Z344 7)⟩,⟨Z1079,Z4668,Z1079,Z1079⟩,⟨(R (R Z1868 u98 98) u108 108),Z5266,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2719,Z5769,Z2719,Z2719⟩⟩,⟨⟨Z519,(R Z4103 u78 78),Z519,Z519⟩,⟨(R u121 Z1276 121),Z4815,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2048,Z5369,Z2048,Z2048⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z6870 u44 44) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4302 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4940 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2241,Z5476,Z2241,Z2241⟩,⟨Z3415,(R Z7130 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3708,(R (R (R Z7464 u44 44) u98 98) u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),Z4539,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1675 1),Z5195,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z5635 u120 120),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3988,(R Z7802 u98 98),(R u65 Z415 65)⟩,⟨(R Z1126 u118 118),(R Z4724 u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1919,Z5294,Z1919,Z1919⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z5811 u120 120),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z551,Z4197,Z551,Z551⟩,⟨(R Z1339 u122 122),Z4836,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2082 u120 120),Z5392,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3203 126),(R Z6922 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z768,Z4342,Z768,Z768⟩,⟨(R u126 Z1535 126),(R Z4958 u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2344 u125 125),(R Z5506 u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3451,Z7220,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R (R Z7289 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R Z807 u78 78),Z4394,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u127 Z1586 127),(R Z4986 u78 78),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2426 u63 63),(R Z5548 u120 120),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R Z297 u78 78),Z3759,(R Z7595 u28 28),(R Z297 u78 78)⟩,⟨(R u84 Z1014 84),Z4590,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1788,Z5220,Z1788,Z1788⟩,⟨Z2635,Z5691,Z2635,Z2635⟩⟩,⟨⟨Z458,Z4035,Z458,Z458⟩,⟨(R u71 Z1175 71),Z4776,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5329,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u54 Z2891 54),(R (R Z6727 u44 44) u108 108),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z603,Z4247,Z603,Z603⟩,⟨Z1386,Z4879,Z1386,Z1386⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5429,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z7024,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7333 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z4440,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5009 u78 78) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2449,(R Z5584 u120 120),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z332 71),Z3840,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z332 71)⟩,⟨Z1054,Z4636,Z1054,Z1054⟩,⟨Z1822,Z5248,Z1822,Z1822⟩,⟨Z2674,Z5736,Z2674,Z2674⟩⟩,⟨⟨Z490,(R Z4074 u78 78),Z490,Z490⟩,⟨Z1235,(R Z4796 u120 120),Z1235,Z1235⟩,⟨(R u71 Z2019 71),(R Z5349 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6829 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z663,Z4276,Z663,Z663⟩,⟨Z1432,(R Z4925 u78 78),Z1432,Z1432⟩,⟨(R Z2210 u44 44),Z5452,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3357,Z7073,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,(R (R Z7379 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4494,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1652,(R (R Z5033 u78 78) u120 120),Z1652,Z1652⟩,⟨(R Z2503 u108 108),(R Z5614 u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 Z364 71),Z3919,(R Z7753 u28 28),(R u71 Z364 71)⟩,⟨(R u54 Z1089 54),(R Z4700 u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1873,Z5272,Z1873,Z1873⟩,⟨(R u54 Z2729 54),(R Z5780 u120 120),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z526,(R Z4108 u78 78),Z526,Z526⟩,⟨Z1282,Z4821,Z1282,Z1282⟩,⟨Z2057,Z5374,Z2057,Z2057⟩,⟨(R u121 Z3060 121),Z6882,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4308,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1475,(R Z4944 u78 78),Z1475,Z1475⟩,⟨(R (R Z2318 u46 46) u61 61),Z5481,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,(R (R (R Z7148 u44 44) u98 98) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,(R (R Z7484 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,(R Z4544 u120 120),Z961,Z961⟩,⟨(R u65 Z1701 65),Z5199,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z5650 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3996,(R (R (R Z7814 u44 44) u98 98) u108 108),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R Z4737 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R Z5304 u120 120),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2787 54) 62),Z5819,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4206,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1355,Z4844,Z1355,Z1355⟩,⟨(R u57 Z2095 57),Z5399,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3245 127),Z6934,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z774,Z4354,Z774,Z774⟩,⟨(R Z1547 u78 78),(R (R Z4963 u78 78) u120 120),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u126 Z2377 126),(R Z5518 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,(R (R Z7244 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,Z7295,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z4407,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1591,(R Z4991 u78 78),Z1591,Z1591⟩,⟨(R u127 Z2430 127),(R Z5556 u120 120),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3764,(R (R Z7627 u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u84 Z1018 84),Z4607,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1799,Z5231,Z1799,Z1799⟩,⟨Z2655,Z5710,Z2655,Z2655⟩⟩,⟨⟨Z462,Z4042,Z462,Z462⟩,⟨Z1197,Z4782,Z1197,Z1197⟩,⟨(R u7 Z1990 7),Z5333,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6754 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z621,Z4256,Z621,Z621⟩,⟨Z1391,Z4885,Z1391,Z1391⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5434,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3321,Z7041,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,Z7341,(R u65 Z63 65)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z4459 u120 120),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1637,(R Z5016 u78 78),Z1637,Z1637⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5595 u120 120),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3860,(R (R Z7728 u44 44) u108 108),(R u7 Z336 7)⟩,⟨Z1067,Z4644,Z1067,Z1067⟩,⟨Z1830,Z5254,Z1830,Z1830⟩,⟨(R u114 (R u84 Z2696 84) 114),Z5748,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z496,(R Z4083 u78 78),Z496,Z496⟩,⟨(R u57 Z1245 57),Z4803,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2030,Z5355,Z2030,Z2030⟩,⟨(R u57 Z3022 57),(R Z6843 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4284,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1437 84),(R Z4929 u78 78),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2226,Z5464,Z2226,Z2226⟩,⟨Z3382,Z7095,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3656,(R (R Z7419 u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R u114 Z910 114),(R Z4504 u120 120),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1656,(R (R Z5039 u78 78) u120 120),Z1656,Z1656⟩,⟨Z2507,(R Z5622 u120 120),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z369 71),Z3943,(R Z7762 u28 28),(R u71 Z369 71)⟩,⟨Z1107,(R Z4709 u120 120),Z1107,Z1107⟩,⟨Z1885,Z5278,Z1885,Z1885⟩,⟨Z2757,(R Z5786 u120 120),Z2757,Z2757⟩⟩,⟨⟨Z540,(R Z4114 u78 78),Z540,Z540⟩,⟨(R (R Z1312 u28 28) u58 58),Z4826,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2069,(R Z5379 u120 120),Z2069,Z2069⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6891 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4318,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1490,(R (R Z4949 u78 78) u120 120),Z1490,Z1490⟩,⟨Z2323,Z5486,Z2323,Z2323⟩,⟨Z3433,(R (R Z7168 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3722,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),Z4561,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1714,Z5204,Z1714,Z1714⟩,⟨(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),Z5661,(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4008,(R (R Z7828 u44 44) u108 108),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),(R Z4743 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u54 Z1930 54),(R Z5310 u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2837,(R Z5829 u120 120),Z2837,Z2837⟩⟩,⟨⟨Z575,Z4215,Z575,Z575⟩,⟨(R Z1364 u28 28),(R Z4856 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2112 121),(R Z5409 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 Z3256 127),(R (R Z6955 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z779,(R Z4359 u120 120),Z779,Z779⟩,⟨Z1556,(R Z4968 u78 78),Z1556,Z1556⟩,⟨(R u126 Z2388 126),Z5525,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3488,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32980 ok32980)
