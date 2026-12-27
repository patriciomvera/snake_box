import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s26806 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123159664394326) (lf 155653) (lf 155653)) (node (lf 10994736881380117200906) (lf 9371981916323250487348) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48933972254741) (lf 792708308187611144) (lf 48933972254741) (lf 48933972254741)) (lf 3514795)) (node (node (lf 253969) (lf 8412535038512355262492) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 954865383637680186) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 7969786154746709934100) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 85231410240267290920763402) (lf 8855247895680004816936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 8486466160781729382484) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 8781505950983259668512) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 99517145063587) (lf 981879284820557868) (lf 99517145063587) (lf 99517145063587)) (node (lf 128657491853515) (lf 1144037459111116896) (lf 128657491853515) (lf 128657491853515)) (node (lf 1657386792661942320) (lf 7453367415764194721854) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 98967589650476))) (node (node (node (lf 4630585349) (lf 128657893703776) (lf 4630585349) (lf 4630585349)) (node (lf 11879686285) (lf 8265060179407863906358) (lf 11879686285) (lf 11879686285)) (node (lf 52232775721031) (lf 7453178237092054122508) (lf 52232775721031) (lf 52232775721031)) (lf 3178773)) (node (node (lf 1543675923) (lf 8265060165114212745244) (lf 1543675923) (lf 1543675923)) (node (lf 434217) (lf 1026922977675739194) (lf 434217) (lf 434217)) (node (lf 139652943790294) (lf 7453223278585886048278) (lf 139652943790294) (lf 139652943790294)) (lf 3244363)) (node (node (lf 51129505521677) (lf 8634040089182418419752) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377182403) (lf 8855464092651374805076) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243881) (lf 7231916400593078714404) (lf 62129454243881) (lf 62129454243881)) (lf 3441021)) (node (node (lf 10846928731713944436742) (lf 8633895980591412068404) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082829) (lf 1080992561483350122) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 8191327260602071187536) (lf 1007667) (lf 1007667)) (lf 119858847760436))) (node (node (node (lf 13221798021) (lf 17046683768) (lf 13221798021) (lf 13221798021)) (node (lf 3288702993) (lf 9371909859828724056118) (lf 3288702993) (lf 3288702993)) (node (lf 1777753) (lf 7969786150348663422988) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 46731190509587) (lf 8634040082585348653084) (lf 46731190509587) (lf 46731190509587)) (node (lf 1532077) (lf 8855392030659290234956) (lf 1532077) (lf 1532077)) (node (lf 123709555343520) (lf 7969732114849716273178) (lf 123709555343520) (lf 123709555343520)) (lf 3318163)) (node (node (lf 6375596059) (lf 1080956277599633448) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854511622) (lf 8486511197877514797142) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 130857656139978) (lf 909818391173873702) (lf 130857656139978) (lf 130857656139978)) (lf 1035953265466703879)) (node (node (lf 57727112241189) (lf 8043735278220454035508) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 87969185464352) (lf 1712209) (lf 1712209)) (lf 8523800679) (lf 128655075131446))) (node (node (node (lf 1155085) (lf 774704905868115996) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1053942376416755766) (lf 12148170899) (lf 12148170899)) (node (lf 104576584816600607743361050) (lf 7010456383720266088468) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309867)) (node (node (lf 954862087519248516) (lf 1026906485001322524) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 139650796044470) (lf 8855446073854818779212) (lf 139650796044470) (lf 139650796044470)) (node (lf 8634112179769926238370) (lf 8191327230915257237530) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178857)) (node (node (lf 12013838499) (lf 8412553061706957799468) (lf 12013838499) (lf 12013838499)) (node (lf 118761216065732) (lf 9371954915616207143002) (lf 118761216065732) (lf 118761216065732)) (node (lf 16175194347) (lf 8781559999676346351658) (lf 16175194347) (lf 16175194347)) (lf 139648446742556)) (node (node (lf 7046766601) (lf 8486484157588052852788) (lf 7046766601) (lf 7046766601)) (node (lf 6107619411) (lf 5903651732698609958920) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902529118) (lf 123158993305676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131955757547606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 9372026952319524274228) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 8191264170624869285896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3260681)) (node (node (lf 9961593097067841011718) (lf 819740902141902876) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 7986405415) (lf 8265123232001670463546) (lf 7986405415) (lf 7986405415)) (node (lf 53332690034719) (lf 855765300040679444) (lf 53332690034719) (lf 53332690034719)) (lf 3375425)) (node (node (lf 120409073885339) (lf 837761897721184296) (lf 120409073885339) (lf 120409073885339)) (node (lf 8338874188302428700867) (lf 8412697198885266473044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 7969903254934091546656) (lf 131407143526567) (lf 131407143526567)) (lf 3252619)) (node (node (lf 125905692598437) (lf 8855473077860397006892) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388921925) (lf 9371981942711529554020) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 891817186803892286) (lf 132507124760752) (lf 132507124760752)) (lf 117659287601196))) (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (node (lf 1450151) (lf 7896161326730020814902) (lf 1450151) (lf 1450151)) (node (lf 119311441748167) (lf 7010483400919983849484) (lf 119311441748167) (lf 119311441748167)) (lf 3326229)) (node (node (lf 10134659219) (lf 8855355975473992138780) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058061565992) (lf 1035930176930496570) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332689952801) (lf 7453340372176197894166) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 10478164982626875768844) (lf 981877085797302312) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15369674949) (lf 8855473099850629562452) (lf 15369674949) (lf 15369674949)) (node (lf 66527500738601) (lf 8781442902787499622436) (lf 66527500738601) (lf 66527500738601)) (lf 3359103)) (node (node (lf 11342766243) (lf 837768494790950964) (lf 11342766243) (lf 11342766243)) (node (lf 936861435992506508) (lf 909801899371872264) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859795) (lf 128654940913716))) (node (node (node (lf 319495) (lf 8264898035527627112476) (lf 319495) (lf 319495)) (node (lf 11216124826914660876304) (lf 8486511180285328752694) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769429) (lf 7969849200743446724620) (lf 66526963769429) (lf 66526963769429)) (lf 3309861)) (node (node (lf 10182981046450943836164) (lf 8855419025868775440412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1417373) (lf 8486466156383682871372) (lf 1417373) (lf 1417373)) (node (lf 7181492323) (lf 7969759136447480545306) (lf 7181492323) (lf 7181492323)) (lf 3490145)) (node (node (lf 2214830097) (lf 7896017206044386557996) (lf 2214830097) (lf 2214830097)) (node (lf 127008023044291) (lf 8486529212276024311894) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071985919098699946) (lf 7969786166841337839658) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 98966515908636)) (node (node (lf 2751782921) (lf 8634031088580233429044) (lf 2751782921) (lf 2751782921)) (node (lf 12396644407632502292496) (lf 96765278486576) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986798647) (lf 116560715481146))) (node (node (node (lf 81000833945388945089052676) (lf 7896017197248293535772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 8043699252721969889338) (lf 12550824099) (lf 12550824099)) (node (lf 122060489179290) (lf 6125039689778361270292) (lf 122060489179290) (lf 122060489179290)) (lf 3522861)) (node (node (lf 10256777044238822162438) (lf 1035913684256079900) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 401441) (lf 8855464088253328293964) (lf 401441) (lf 401441)) (node (lf 13134604255219359170596) (lf 7969732118148251156512) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3441003)) (node (node (lf 15235113123) (lf 8043699245025388494892) (lf 15235113123) (lf 15235113123)) (node (lf 118761216065672) (lf 9371981937213971415130) (lf 118761216065672) (lf 118761216065672)) (node (lf 140203773485287) (lf 7969849220534656024624) (lf 140203773485287) (lf 140203773485287)) (lf 102265856147496)) (node (node (lf 97318121808009) (lf 8412724202890844700724) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430150867) (lf 6125057697579801018376) (lf 14430150867) (lf 14430150867)) (lf 140203773386943) (lf 13691191372)))) (node (node (node (node (lf 1335443) (lf 125358956118106) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8043618185729653817398) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 7010429357724455305228) (lf 119311307415701) (lf 119311307415701)) (lf 3244301)) (node (node (lf 5435957261) (lf 8264979100320919928860) (lf 5435957261) (lf 5435957261)) (node (lf 104465887019174) (lf 9371927876426256826426) (lf 104465887019174) (lf 104465887019174)) (node (lf 123710025195735) (lf 8191327227616722354196) (lf 123710025195735) (lf 123710025195735)) (lf 3457347)) (node (node (lf 119859250954395) (lf 7896161319033439420456) (lf 119859250954395) (lf 119859250954395)) (node (lf 55531042086981) (lf 8412724220483030745172) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387704486) (lf 972865487422292000) (lf 130857387704486) (lf 130857387704486)) (lf 3449251)) (node (node (lf 125906229502117) (lf 1080958476622889004) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132727140421) (lf 9372026978707803340900) (lf 51132727140421) (lf 51132727140421)) (node (lf 958563) (lf 8781560010671462629438) (lf 958563) (lf 958563)) (lf 128654404042796))) (node (node (node (lf 10000343173) (lf 128658296356966) (lf 10000343173) (lf 10000343173)) (node (lf 1564843) (lf 8486457137089800208438) (lf 1564843) (lf 1564843)) (node (lf 122609976631495) (lf 720652913172807692) (lf 122609976631495) (lf 122609976631495)) (lf 3293463)) (node (node (lf 10403111059) (lf 8265096193911231774748) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 9371999934020294885434) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944728738600452128) (lf 6272613645666841002010) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424597)) (node (node (lf 10805813389) (lf 1008898683561574440) (lf 10805813389) (lf 10805813389)) (node (lf 117111747289221) (lf 1053958869091172436) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 7453277330577507614758) (lf 1925227) (lf 1925227)) (lf 3506559)) (node (node (lf 15503532199) (lf 8265060178308352278580) (lf 15503532199) (lf 15503532199)) (node (lf 5436465227) (lf 855760903269236748) (lf 5436465227) (lf 5436465227)) (lf 991349) (lf 102266795671606))) (node (node (node (lf 1188972292462395396) (lf 6641602571436743295004) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131953275011240) (lf 8486529194683838267446) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101272277) (lf 7674755338759085572108) (lf 15101272277) (lf 15101272277)) (lf 3260711)) (node (node (lf 99516339626117) (lf 8486511165991677591580) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523341883) (lf 8486484170782192386124) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 8191147086930162090010) (lf 15772459235) (lf 15772459235)) (lf 3424613)) (node (node (lf 15033704604) (lf 9371756731943835041836) (lf 15033704604) (lf 15033704604)) (node (lf 13356277897) (lf 1035945570093285462) (lf 13356277897) (lf 13356277897)) (node (lf 69826572574823) (lf 855777394668585002) (lf 69826572574823) (lf 69826572574823)) (lf 116558702215196)) (node (node (lf 26940786647049) (lf 8265105214304626065460) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948557) (lf 118755511042136) (lf 16174948557) (lf 16174948557)) (lf 1040507) (lf 125356808634426))) (node (node (node (lf 112711552835717) (lf 8633886960198017777692) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187605) (lf 8855355991966666555450) (lf 3557187605) (lf 3557187605)) (node (lf 6241869901) (lf 7453205263087864905748) (lf 6241869901) (lf 6241869901)) (lf 3424565)) (node (node (lf 14362534034) (lf 1080949680529866780) (lf 14362534034) (lf 14362534034)) (node (lf 5033730115) (lf 1035940072535146572) (lf 5033730115) (lf 5033730115)) (node (lf 15369781444) (lf 7453250305681208459296) (lf 15369781444) (lf 15369781444)) (lf 3342703)) (node (node (lf 55528894275619) (lf 8265096202707324796972) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 1144034160576233562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144046262788374758) (lf 7453376415266868084784) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 119858042454056)) (node (node (lf 92919873962120) (lf 9371954894725486215220) (lf 92919873962120) (lf 92919873962120)) (node (lf 14698602707) (lf 7453223270889304653832) (lf 14698602707) (lf 14698602707)) (lf 140203706269886) (lf 123159530176596)))) (node (node (node (node (lf 1089541) (lf 14630715482) (lf 1089541) (lf 1089541)) (node (lf 1351106279510409228) (lf 837769594302578742) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 117112082825364) (lf 7453160222693544607756) (lf 117112082825364) (lf 117112082825364)) (lf 3162383)) (node (node (lf 3288604689) (lf 837755300651417628) (lf 3288604689) (lf 3288604689)) (node (lf 855784546461073558) (lf 9371954898024021098554) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160269373654) (lf 7453178242589612261398) (lf 123160269373654) (lf 123160269373654)) (lf 3211591)) (node (node (lf 18143888236565) (lf 8855392010868080934952) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 1008922872817385556) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243941) (lf 747687705076613156) (lf 62129454243941) (lf 62129454243941)) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 8043600170231632674868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249052440094493458444) (lf 9371999958209550696550) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 974931) (lf 999903577860980798) (lf 974931) (lf 974931)) (lf 102266661453876))) (node (node (node (lf 11074117765) (lf 131957099724906) (lf 11074117765) (lf 11074117765)) (node (lf 1958079) (lf 8265105215404137693238) (lf 1958079) (lf 1958079)) (node (lf 999917878962176198) (lf 7453250294686092181516) (lf 999917878962176198) (lf 999917878962176198)) (lf 3277083)) (node (node (lf 14161240211) (lf 8855392004271011168284) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 8265096220299510841420) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958062288) (lf 7453205266386399789082) (lf 123709958062288) (lf 123709958062288)) (lf 3359067)) (node (node (lf 2214846487) (lf 9371972902526925963304) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1144030862041350228) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575352874) (lf 7453376409769309945894) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 1035927976698888199)) (node (node (lf 1384489) (lf 8855355988668131672116) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 855771897982861344) (lf 7449731147) (lf 7449731147)) (lf 8523817079) (lf 119858981978166))) (node (node (node (lf 106507) (lf 7822194192156302082076) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 9371972910223507357750) (lf 3959873587) (lf 3959873587)) (node (lf 51133398212635) (lf 972854492306014220) (lf 51133398212635) (lf 51133398212635)) (lf 3162411)) (node (node (lf 810733704834072708) (lf 9371954881531346681884) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819325111) (lf 9371927886321861476428) (lf 12819325111) (lf 12819325111)) (node (lf 15504007363) (lf 855768598575562778) (lf 15504007363) (lf 15504007363)) (lf 3359079)) (node (node (lf 2617548835) (lf 8486322023603420708908) (lf 2617548835) (lf 2617548835)) (node (lf 14564335813) (lf 1144031961552978006) (lf 14564335813) (lf 14564335813)) (node (lf 69826438291535) (lf 7674755355251759988778) (lf 69826438291535) (lf 69826438291535)) (lf 126454307012636)) (node (node (lf 57727112224777) (lf 8855401024664405458996) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (lf 1007709) (lf 12483231802))) (node (node (node (lf 112161729912964) (lf 7527091322972686172188) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170901) (lf 8265096210403906191418) (lf 12148170901) (lf 12148170901)) (node (lf 6510321693) (lf 7453232284685629177876) (lf 6510321693) (lf 6510321693)) (lf 3277113)) (node (node (lf 32437673631771) (lf 774711502937882664) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 1144026463994839116) (lf 13624713411) (lf 13624713411)) (node (lf 15369535652) (lf 792721502327144480) (lf 15369535652) (lf 15369535652)) (lf 3457393)) (node (node (lf 88253503491431971867082756) (lf 8855392013067104190508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129207314784459) (lf 1035951067651424352) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856716849) (lf 909823888732012592) (lf 62129856716849) (lf 62129856716849)) (lf 128654135607336)) (node (node (lf 58827831877675) (lf 9371972909123995729972) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 747672311913824264) (lf 14698569875) (lf 14698569875)) (lf 3252619) (lf 131955623329876))))) (node (node (node (node (node (lf 286725) (lf 125358687682646) (lf 286725) (lf 286725)) (node (lf 15771984035) (lf 1053941276905127988) (lf 15771984035) (lf 15771984035)) (node (lf 102762974726248130400632900) (lf 7453340364479616499720) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178761)) (node (node (lf 647185) (lf 8486322014807327686684) (lf 647185) (lf 647185)) (node (lf 4228309031) (lf 9371900854828492554298) (lf 4228309031) (lf 4228309031)) (node (lf 53332690034775) (lf 792714905257377812) (lf 53332690034775) (lf 53332690034775)) (lf 3522875)) (node (node (lf 85232590831888008332066826) (lf 7822257249148155150376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 8855401042256591503444) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 7969876233336327274528) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473779)) (node (node (lf 125905424130211) (lf 8486529189186280128556) (lf 125905424130211) (lf 125905424130211)) (node (lf 1053962173263995074) (lf 8634112179761805312100) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1657386792259289136) (lf 7969876249829001691198) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 100067101294636))) (node (node (node (lf 1409392645) (lf 131956428636256) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 8412634131997808754742) (lf 11611185293) (lf 11611185293)) (node (lf 52232641372183) (lf 7969687071156861091852) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)) (node (node (lf 1812111379) (lf 8412634117704157593628) (lf 1812111379) (lf 1812111379)) (node (lf 991285) (lf 9371972912422530613306) (lf 991285) (lf 991285)) (node (lf 1843297) (lf 7453232285785140805654) (lf 1843297) (lf 1843297)) (lf 3440973)) (node (node (lf 10478164982626875818004) (lf 8855401018067335692328) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14295867589) (lf 1026937271326900308) (lf 14295867589) (lf 14295867589)) (node (lf 66527500754985) (lf 7453277329477995986980) (lf 66527500754985) (lf 66527500754985)) (lf 3473789)) (node (node (lf 10847144904496058220550) (lf 9371765743541136310324) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724033677) (lf 9372026982006338224234) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 8781650096957661364312) (lf 811091) (lf 811091)) (lf 123157382692916))) (node (node (node (lf 7231862348606289805445) (lf 7527028272577902870556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583703085) (lf 8486484158687564480566) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348821) (lf 792710507210866700) (lf 53332287348821) (lf 53332287348821)) (lf 3211553)) (node (node (lf 46731190509573) (lf 8265123215508996046876) (lf 46731190509573) (lf 46731190509573)) (node (lf 1532061) (lf 954875279242330188) (lf 1532061) (lf 1532061)) (node (lf 1859683) (lf 7453232287984164061210) (lf 1859683) (lf 1859683)) (lf 3375457)) (node (node (lf 4228112407) (lf 9372026945722454507560) (lf 4228112407) (lf 4228112407)) (node (lf 14430036163) (lf 8855446079352376918102) (lf 14430036163) (lf 14430036163)) (node (lf 130857656139946) (lf 8781559997477323096102) (lf 130857656139946) (lf 130857656139946)) (lf 131949449314311)) (node (node (lf 3288670247) (lf 8265096207105371308084) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 909820591069544490) (lf 62128917192783) (lf 62128917192783)) (lf 8523800663) (lf 131953610063926))) (node (node (node (lf 42333143932933) (lf 9371720694350722990108) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550856883) (lf 9371999931821271629878) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 7305604288900155785236) (lf 122610245066955) (lf 122610245066955)) (lf 3375405)) (node (node (lf 1237015) (lf 9371972895929856196636) (lf 1237015) (lf 1237015)) (node (lf 516145) (lf 1008918474770874444) (lf 516145) (lf 516145)) (node (lf 1876069) (lf 972862188887408666) (lf 1876069) (lf 1876069)) (lf 3342697)) (node (node (lf 15235063971) (lf 8633913990591875072044) (lf 15235063971) (lf 15235063971)) (node (lf 972891882010476680) (lf 1026940569861783642) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 140203907735783) (lf 8191327239711350259754) (lf 140203907735783) (lf 140203907735783)) (lf 94569274638376)) (node (node (lf 89464347790445215167578120) (lf 8634058110177997701172) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 5839151171) (lf 7453178234893030866952) (lf 5839151171) (lf 5839151171)) (lf 14093884496544902529086) (lf 125358016593996)))) (node (node (node (node (lf 1204357) (lf 14362280022) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 1144013269855305780) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400518164) (lf 8781559980984648679432) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3293449)) (node (node (lf 1140957193) (lf 9371765730346996776988) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 8412697184591615311930) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 7969876226739257507860) (lf 69825498701911) (lf 69825498701911)) (lf 3408193)) (node (node (lf 120409073868947) (lf 7822338313941447966760) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 8855419056655101018196) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 8191264183819008819232) (lf 127008828350631) (lf 127008828350631)) (lf 3375481)) (node (node (lf 99517145063557) (lf 1035922480349102124) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388921869) (lf 1053967665184194660) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124760752) (lf 7674755366246876266558) (lf 132507124760752) (lf 132507124760752)) (lf 123156845821996))) (node (node (node (lf 4630683653) (lf 131956697071716) (lf 4630683653) (lf 4630683653)) (node (lf 1564849) (lf 8043735279319965663286) (lf 1564849) (lf 1564849)) (node (lf 119311441748119) (lf 7305631306099873546252) (lf 119311441748119) (lf 119311441748119)) (lf 3162391)) (node (node (lf 10403094675) (lf 918820093944234012) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 9371981919621785370682) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 855766399552307222) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 88521223397525) (lf 8412724196293774934056) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295801989) (lf 1035944470581657684) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642281) (lf 7453340379872779288612) (lf 66528037642281) (lf 66528037642281)) (lf 3383707)) (node (node (lf 100616656707747) (lf 7822338320538517733428) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968260748) (lf 909801899774525448) (lf 114362968260748) (lf 114362968260748)) (lf 1859763) (lf 131953475846196))) (node (node (node (lf 581639) (lf 8412471988117571960860) (lf 581639) (lf 581639)) (node (lf 11879686313) (lf 8634085132875273601078) (lf 11879686313) (lf 11879686313)) (node (lf 123709622509781) (lf 855760901994168332) (lf 123709622509781) (lf 123709622509781)) (lf 3162407)) (node (node (lf 99516339626131) (lf 981870488727535644) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 8855401037858544992332) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 8781415875692177211418) (lf 6913024067) (lf 6913024067)) (lf 3514795)) (node (node (lf 6509830173) (lf 8412526040109193527340) (lf 6509830173) (lf 6509830173)) (node (lf 126458200121538) (lf 8855464093750886432854) (lf 126458200121538) (lf 126458200121538)) (node (lf 1957999) (lf 792726999885283370) (lf 1957999) (lf 1957999)) (lf 100066027552796)) (node (node (lf 7046766631) (lf 8855392017465150701620) (lf 7046766631) (lf 7046766631)) (node (lf 12396716465226540220432) (lf 909831586185822270) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147481) (lf 117660227125306))) (node (node (node (lf 81000834017446539126980612) (lf 8043591149838238384156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 8412634134196832010298) (lf 12550824083) (lf 12550824083)) (node (lf 120410617757850) (lf 6493974571253223391252) (lf 120410617757850) (lf 120410617757850)) (lf 3178801)) (node (node (lf 84023517546408279781031942) (lf 9371981903129110954012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926021586976) (lf 1026932873280389196) (lf 175926021586976) (lf 175926021586976)) (node (lf 13134604253569890156580) (lf 7453232291282698944544) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457387)) (node (node (lf 8338730055520019054755) (lf 918828890037256236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118761216049288) (lf 1053962167626055770) (lf 118761216049288) (lf 118761216049288)) (node (lf 16040943847) (lf 855780693203468336) (lf 16040943847) (lf 16040943847)) (lf 112161460944936)) (node (node (lf 792726454291169416) (lf 8634085131775761973300) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14698586323) (lf 6272631650169745866760) (lf 14698586323) (lf 14698586323)) (lf 17114710238) (lf 139651667968076)))) (node (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458404) (lf 8264979114614571089974) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 118761551708356) (lf 7305577262904345001996) (lf 118761551708356) (lf 118761551708356)) (lf 3260685)) (node (node (lf 2214731785) (lf 8412553052910864777244) (lf 2214731785) (lf 2214731785)) (node (lf 104465887019158) (lf 8412724206189379584058) (lf 104465887019158) (lf 104465887019158)) (node (lf 140202833862875) (lf 972858890352525332) (lf 140202833862875) (lf 140202833862875)) (lf 3178821)) (node (node (lf 981886983818403986) (lf 8265096200508301541416) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042021381) (lf 8486511196778003169364) (lf 55531042021381) (lf 55531042021381)) (node (lf 127008761233574) (lf 8781623044573571514400) (lf 127008761233574) (lf 127008761233574)) (lf 3473785)) (node (node (lf 125905692565637) (lf 1144008871808794668) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 1144039658134372452) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 936853183077679166) (lf 958547) (lf 958547)) (lf 131952938975276))) (node (node (node (lf 11074084997) (lf 131956831289446) (lf 11074084997) (lf 11074084997)) (node (lf 1958059) (lf 8634031089679745056822) (lf 1958059) (lf 1958059)) (node (lf 122609976631447) (lf 7969732107153134878732) (lf 122609976631447) (lf 122609976631447)) (lf 3162395)) (node (node (lf 12013723795) (lf 8412670146501176623132) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 1080966173204283450) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944727638820388896) (lf 6493974574551758274586) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490133)) (node (node (lf 10537312397) (lf 8486529186987256873000) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311429) (lf 9371999948313946046548) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 792724800862027814) (lf 61030076604459) (lf 61030076604459)) (lf 15435874315)) (node (node (lf 127005875314855) (lf 8412634130898297126964) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465223) (lf 882782501033508876) (lf 5436465223) (lf 5436465223)) (lf 958565) (lf 112162400469046))) (node (node (node (lf 1188972292932182022) (lf 6715389547731715719196) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1466419) (lf 8634103147273783115830) (lf 1466419) (lf 1466419)) (node (lf 123159866687700) (lf 909804097522712588) (lf 123159866687700) (lf 123159866687700)) (lf 3309863)) (node (node (lf 117108525670533) (lf 8634085118581622439964) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341879) (lf 8634058123372137234508) (lf 8523341879) (lf 8523341879)) (node (lf 15369789635) (lf 792718203792261146) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 1835169) (lf 6863008545114027376684) (lf 1835169) (lf 1835169)) (node (lf 14564335815) (lf 9371981935014948159574) (lf 14564335815) (lf 14564335815)) (node (lf 62129856897103) (lf 8781505956480817807402) (lf 62129856897103) (lf 62129856897103)) (lf 119857237147676)) (node (node (lf 57727649128485) (lf 8412679166894570913844) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353741) (lf 1071978764957499486) (lf 132506252353741) (lf 132506252353741)) (lf 1007723) (lf 126456320278586))) (node (node (node (lf 112711552966797) (lf 810733702887145500) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557072917) (lf 9371864826031473524794) (lf 3557072917) (lf 3557072917)) (node (lf 6241869853) (lf 7969714097152671875092) (lf 6241869853) (lf 6241869853)) (lf 3473717)) (node (node (lf 117659959222418) (lf 1144000075715772444) (lf 117659959222418) (lf 117659959222418)) (node (lf 5033746499) (lf 9371981929517390020684) (lf 5033746499) (lf 5033746499)) (node (lf 15369781412) (lf 7969759139746015428640) (lf 15369781412) (lf 15369781412)) (lf 3375473)) (node (node (lf 55528357437477) (lf 8412670155297269645356) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 8486529217773582450784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 7674755358550294872112) (lf 1974385) (lf 1974385)) (lf 123156577386536)) (node (node (lf 96768366002312) (lf 8486529193584326639668) (lf 96768366002312) (lf 96768366002312)) (node (lf 14430134467) (lf 738665112659066888) (lf 14430134467) (lf 14430134467)) (lf 140203706269886) (lf 125358553464916)))) (node (node (node (node (lf 872488965) (lf 139652607492186) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 9371783759039157452854) (lf 11611234445) (lf 11611234445)) (node (lf 118761551593620) (lf 6125012663782550487052) (lf 118761551593620) (lf 118761551593620)) (lf 3211535)) (node (node (lf 5436088337) (lf 9371783744745506291740) (lf 5436088337) (lf 5436088337)) (node (lf 450613) (lf 8486529196882861523002) (lf 450613) (lf 450613)) (node (lf 1144037465621479638) (lf 7969687076654419230742) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293511)) (node (node (lf 18143888236557) (lf 954855488033030184) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 9371954912317672259668) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 7453250307880231714852) (lf 66527500755045) (lf 66527500755045)) (lf 3375485)) (node (node (lf 8412526037914533249156) (lf 8264961099116549947444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249052438445024641036) (lf 1080990362460094566) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 974899) (lf 972885278631592004) (lf 974899) (lf 974899)) (lf 112162266251316))) (node (node (node (lf 13221601413) (lf 15704457322) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 8486466144289054965814) (lf 1450033) (lf 1450033)) (node (lf 999917878962176150) (lf 7969759128750899150860) (lf 999917878962176150) (lf 999917878962176150)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 954848890963263516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 8412670172889455689804) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958062240) (lf 7969714100451206758426) (lf 123709958062240) (lf 123709958062240)) (lf 3391835)) (node (node (lf 6375612447) (lf 8855473075661373751336) (lf 6375612447) (lf 6375612447)) (node (lf 56630151012419) (lf 8486484176279750525014) (lf 56630151012419) (lf 56630151012419)) (node (lf 13355992207350703931434) (lf 7674755353052736733222) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 1026937269984591883)) (node (node (lf 26940786663461) (lf 918833288083767348) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 855771898385514528) (lf 6375989319) (lf 6375989319)) (lf 8121147495) (lf 123157516910646))) (node (node (node (lf 221195) (lf 8043555121041219354652) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 8855473083357955145782) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608357357961290) (lf 7453160227091591118868) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195179)) (node (node (lf 954848892909928580) (lf 8486529180390187106332) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551866551) (lf 8412724216084984234060) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007331) (lf 7969885237237047148570) (lf 15504007331) (lf 15504007331)) (lf 3408231)) (node (node (lf 2885984291) (lf 8633895976193365557292) (lf 2885984291) (lf 2885984291)) (node (lf 14027366537) (lf 8486511200076538052698) (lf 14027366537) (lf 14027366537)) (node (lf 13503521126143666995278) (lf 7969903260431649685546) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 128653330300956)) (node (node (lf 3288670217) (lf 963869284357554228) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 7453115184498247565320) (lf 5839167571) (lf 5839167571)) (lf 208915397509212) (lf 139650460008506))) (node (node (node (lf 112161730035853) (lf 7822239228152575868956) (lf 112161730035853) (lf 112161730035853)) (node (lf 99517816152213) (lf 8486457139288823463994) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820749) (lf 7453250299084138692628) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 32437539397651) (lf 6715425583125804515368) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 8043744303011894837332) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 7453340377673756033056) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 954857687056285740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314768067) (lf 9371981940512506298464) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454063665) (lf 8781560002974881234992) (lf 62129454063665) (lf 62129454063665)) (lf 131952670539816)) (node (node (lf 10994520700901422022666) (lf 8634112153373526245428) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8043744303020015894674) (lf 6494019600652427411464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293443) (lf 14228062292))))) (node (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (node (lf 15772115115) (lf 9371999930721760002100) (lf 15772115115) (lf 15772115115)) (node (lf 102762974726248130400632852) (lf 855758702970912776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211529)) (node (node (lf 253959) (lf 8633895967397272535068) (lf 253959) (lf 253959)) (node (lf 4228309015) (lf 8265105217603160948794) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034767) (lf 7453340371076686266388) (lf 53332690034767) (lf 53332690034767)) (lf 3277119)) (node (node (lf 85232590957989897477251082) (lf 7896044225443127574568) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 9371909876321398472788) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 7453376406470775062560) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506547)) (node (node (lf 125906229436579) (lf 1026915281094344748) (lf 125906229436579) (lf 125906229436579)) (node (lf 128657491845314) (lf 8855473108646722584676) (lf 128657491845314) (lf 128657491845314)) (node (lf 16175186128) (lf 882809987549134910) (lf 16175186128) (lf 16175186128)) (lf 112161729380396))) (node (node (node (lf 2483134469) (lf 15033368672) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 8486421108292781178934) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 6125039685380314759180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227925)) (node (node (lf 1812127763) (lf 8486421093999130017820) (lf 1812127763) (lf 1812127763)) (node (lf 8120606761) (lf 8634112156672061128762) (lf 8120606761) (lf 8120606761)) (node (lf 53332690018385) (lf 7453250300183650320406) (lf 53332690018385) (lf 53332690018385)) (lf 3457357)) (node (node (lf 10478164982626875817996) (lf 963862687287787560) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369609413) (lf 9371972926716181774420) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 7969786163542802956324) (lf 66528037642341) (lf 66528037642341)) (lf 3506557)) (node (node (lf 10847144912192706764806) (lf 8264979113515059462196) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114362968260804) (lf 1144042956669255786) (lf 114362968260804) (lf 114362968260804)) (node (lf 679987) (lf 1071975465952804952) (lf 679987) (lf 679987)) (lf 125356405981236))) (node (node (node (lf 73735) (lf 7822176177757792567324) (lf 73735) (lf 73735)) (node (lf 62125695672337) (lf 981884782378696758) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882133) (lf 8781442889593360089100) (lf 66526426882133) (lf 66526426882133)) (lf 3277089)) (node (node (lf 46732801187861) (lf 8412697168098940895260) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482925) (lf 9371900864724097204300) (lf 1482925) (lf 1482925)) (node (lf 6913040483) (lf 7969741122048971030554) (lf 6913040483) (lf 6913040483)) (lf 3408225)) (node (node (lf 1318945) (lf 1144006672785539112) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 1008923972329013334) (lf 15503777987) (lf 15503777987)) (node (lf 130857655943338) (lf 972868785957175334) (lf 130857655943338) (lf 130857655943338)) (lf 92369446043676)) (node (node (lf 26940786663433) (lf 8412670159695316156468) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 909820591472197674) (lf 62128917192781) (lf 62128917192781)) (lf 8523800631) (lf 12214796342))) (node (node (node (lf 42334217805837) (lf 7527082315773431414812) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 1144014369366933558) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244874) (lf 7453178241490100633620) (lf 122060489244874) (lf 122060489244874)) (lf 3391789)) (node (node (lf 10256632915856606773254) (lf 8634112140179386712092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516129) (lf 9371954907919625748556) (lf 516129) (lf 516129)) (node (lf 57731139018789) (lf 8781623041275036631066) (lf 57731139018789) (lf 57731139018789)) (lf 3359083)) (node (node (lf 15235080355) (lf 837764096744439852) (lf 15235080355) (lf 15235080355)) (node (lf 114362498449544) (lf 9371972930014716657754) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175194343) (lf 972870984980430890) (lf 16175194343) (lf 16175194343)) (lf 98967321215016)) (node (node (lf 97318121824421) (lf 8855419039062914973748) (lf 97318121824421) (lf 97318121824421)) (node (lf 5839151123) (lf 7969687068957837836296) (lf 5839151123) (lf 5839151123)) (lf 14093884496544902398014) (lf 126457528238156)))) (node (node (node (node (lf 1335429) (lf 139652339056726) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 7527109351664846848054) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 8191327221019652587528) (lf 119311307530389) (lf 119311307530389)) (lf 3178765)) (node (node (lf 2214731789) (lf 7822257242551085383708) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 8634058113476532584506) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701855) (lf 7969885233938512265236) (lf 69825498701855) (lf 69825498701855)) (lf 3522881)) (node (node (lf 102265051635858) (lf 7896125290236420390952) (lf 102265051635858) (lf 102265051635858)) (node (lf 46734412128323) (lf 981901275053113428) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143297191) (lf 909815092638990368) (lf 131407143297191) (lf 131407143297191)) (lf 3408249)) (node (node (lf 125906229469349) (lf 9371981911925203976236) (lf 125906229469349) (lf 125906229469349)) (node (lf 51132458688581) (lf 9371999957110039068772) (lf 51132458688581) (lf 51132458688581)) (node (lf 16174940336) (lf 8191264200311683235902) (lf 16174940336) (lf 16174940336)) (lf 125355869110316))) (node (node (node (lf 4630814725) (lf 15301804132) (lf 4630814725) (lf 4630814725)) (node (lf 1958065) (lf 8265096208204882935862) (lf 1958065) (lf 1958065)) (node (lf 122610110881943) (lf 7453205258689818394636) (lf 122610110881943) (lf 122610110881943)) (lf 3227927)) (node (node (lf 12013707411) (lf 9371864809538799108124) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 8855491099955487916090) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517712) (lf 8191327228716233981974) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375445)) (node (node (lf 86322065875085) (lf 8486511172588747358248) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 9371981933915436531796) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040680) (lf 855774096133701668) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408255)) (node (node (lf 127004935774371) (lf 7896125296833490157620) (lf 127004935774371) (lf 127004935774371)) (node (lf 112713499443340) (lf 720652914045222924) (lf 112713499443340) (lf 112713499443340)) (lf 1728691) (lf 12080578612))) (node (node (node (lf 9740061023700435124228) (lf 8633832917002489233436) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174686377) (lf 1008906380142968886) (lf 16174686377) (lf 16174686377)) (node (lf 14564384981) (lf 7453367388276404027404) (lf 14564384981) (lf 14564384981)) (lf 3211559)) (node (node (lf 117108525670547) (lf 9371927859933582409756) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341815) (lf 8265123241897275113548) (lf 4228341815) (lf 4228341815)) (node (lf 7181459491) (lf 7453277323980437848090) (lf 7181459491) (lf 7181459491)) (lf 3375461)) (node (node (lf 10625756950164884652048) (lf 8633886968994110799916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027382981) (lf 1026938370838528086) (lf 14027382981) (lf 14027382981)) (node (lf 62129856929895) (lf 8781442906086034505770) (lf 62129856929895) (lf 62129856929895)) (lf 102265050841116)) (node (node (lf 57727112241161) (lf 954862085102796852) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078755344) (lf 909831586588475454) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 8121032793) (lf 119859250413626))) (node (node (node (lf 95118293049477) (lf 8264952078723155656732) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 8486421110491804434490) (lf 1482805) (lf 1482805)) (node (lf 6510321755) (lf 7010483405318030360596) (lf 6510321755) (lf 6510321755)) (lf 3211569)) (node (node (lf 118209782145171) (lf 1053928082765594652) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 8634112166567665778764) (lf 1597507) (lf 1597507)) (node (lf 13134604255219358924836) (lf 7969741125347505913888) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3539307)) (node (node (lf 1351717) (lf 7896161321232462676012) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9371999951612480929882) (lf 1663051) (lf 1663051)) (node (lf 17114718443) (lf 7453367408067613327408) (lf 17114718443) (lf 17114718443)) (lf 116559507521576)) (node (node (lf 96768366002340) (lf 8855446060660679245876) (lf 96768366002340) (lf 96768366002340)) (node (lf 14295916739) (lf 6493992579054663139336) (lf 14295916739) (lf 14295916739)) (lf 17114710206) (lf 117661971955796)))) (node (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458380) (lf 8412553067204515938358) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 118761551708308) (lf 7453151215494289850380) (lf 118761551708308) (lf 118761551708308)) (lf 3293453)) (node (node (lf 3288473609) (lf 8486340029205837201436) (lf 3288473609) (lf 3288473609)) (node (lf 100617260679318) (lf 8855446063959214129210) (lf 100617260679318) (lf 100617260679318)) (node (lf 140202833862871) (lf 8781623037976501747732) (lf 140202833862871) (lf 140202833862871)) (lf 3227973)) (node (node (lf 119859250946194) (lf 8486457129393218813992) (lf 119859250946194) (lf 119859250946194)) (node (lf 11953868503918561476612) (lf 8634085149367948017748) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130857387475110) (lf 6494001601647080685604) (lf 130857387475110) (lf 130857387475110)) (lf 3506553)) (node (node (lf 125906229436549) (lf 7527091336166825705524) (lf 125906229436549) (lf 125906229436549)) (node (lf 51132727140365) (lf 8855491124144743727206) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007735) (lf 8191327250706466537534) (lf 1007735) (lf 1007735)) (lf 11543707692))) (node (node (node (lf 13221568645) (lf 15436021862) (lf 13221568645) (lf 13221568645)) (node (lf 1564839) (lf 954863184614424630) (lf 1564839) (lf 1564839)) (node (lf 118211661586583) (lf 738667311682322444) (lf 118211661586583) (lf 118211661586583)) (lf 3195163)) (node (node (lf 14161207443) (lf 8486457122796149047324) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 1144016568390189114) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025179297) (lf 7010483408616565243930) (lf 123710025179297) (lf 123710025179297)) (lf 3359063)) (node (node (lf 720662262378037388) (lf 8855464068462118993960) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182341) (lf 1080980466855444564) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355992209000575549514) (lf 7453340380972290916390) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 983047)) (node (node (lf 127005875298467) (lf 8486421107193269551156) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 76974069186572) (lf 7449747535) (lf 7449747535)) (lf 958549) (lf 116560447045686))) (node (node (node (lf 11342520453) (lf 6862963500321660567580) (lf 11342520453) (lf 11342520453)) (node (lf 3691421747) (lf 8855464076158700388406) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 8781559983183671934988) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 117110136348821) (lf 8855446047466539712540) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823216705591) (lf 8855419052257054507084) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 7453340374375221149722) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 15033704604) (lf 7822239236948668891180) (lf 15033704604) (lf 15033704604)) (node (lf 14027382921) (lf 1053959968602800214) (lf 14027382921) (lf 14027382921)) (node (lf 69826438324327) (lf 7453367404769078444074) (lf 69826438324327) (lf 69826438324327)) (lf 123155772080156)) (node (node (lf 2751766537) (lf 8486466143189543338036) (lf 2751766537) (lf 2751766537)) (node (lf 16175079633) (lf 6051162634893771505672) (lf 16175079633) (lf 16175079633)) (lf 1007707) (lf 128655343566906))) (node (node (node (lf 94568470126724) (lf 9371756723147742019612) (lf 94568470126724) (lf 94568470126724)) (node (lf 11363716796102272647188) (lf 7896161328929044070458) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321749) (lf 7453223277486374420500) (lf 6510321749) (lf 6510321749)) (lf 3506485)) (node (node (lf 14362787991) (lf 7822194198753371848744) (lf 14362787991) (lf 14362787991)) (node (lf 97322144410151951708749891) (lf 1053954471044661324) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 125909249589412) (lf 7453277327278972731424) (lf 125909249589412) (lf 125909249589412)) (lf 3408241)) (node (node (lf 55528894341157) (lf 8486457131592242069548) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1026943868396666976) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913489) (lf 7969903263730184568880) (lf 62129856913489) (lf 62129856913489)) (lf 125355600674856)) (node (node (lf 96768365985928) (lf 8634103146174271488052) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430134419) (lf 6494001586253917896712) (lf 14430134419) (lf 14430134419)) (lf 3162371) (lf 126458065109076)))) (node (node (node (node (lf 1409359877) (lf 125359358771296) (lf 1409359877) (lf 1409359877)) (node (lf 11879686309) (lf 7822338321638029361206) (lf 11879686309) (lf 11879686309)) (node (lf 1761367) (lf 7010456379322219577356) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 5436219409) (lf 7822338307344378200092) (lf 5436219409) (lf 5436219409)) (node (lf 450601) (lf 8634103149472806371386) (lf 450601) (lf 450601)) (node (lf 139653010940122) (lf 7453205264187376533526) (lf 139653010940122) (lf 139653010940122)) (lf 3342663)) (node (node (lf 15944730714125) (lf 8043744278822639026216) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 8486529211176512684116) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 7969759141945038684196) (lf 57731273498665) (lf 57731273498665)) (lf 3391869)) (node (node (lf 8412526040113556504708) (lf 8412535051706494795828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249052440094493409292) (lf 9372026979807314968678) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1007715) (lf 8191327257303536304202) (lf 1007715) (lf 1007715)) (lf 116560312827956))) (node (node (node (lf 11074183301) (lf 16107110512) (lf 11074183301) (lf 11074183301)) (node (lf 3288703017) (lf 8855401025763917086774) (lf 3288703017) (lf 3288703017)) (node (lf 972895731106496662) (lf 765688909446594572) (lf 972895731106496662) (lf 972895731106496662)) (lf 3391773)) (node (node (lf 1220629) (lf 9371900838335818137628) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 8486457149184428113996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709957996704) (lf 720660609754202138) (lf 123709957996704) (lf 123709957996704)) (lf 3473755)) (node (node (lf 2080595991) (lf 1035920281325846568) (lf 2080595991) (lf 2080595991)) (node (lf 12027664488512300269574) (lf 981902374564741206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407411962059) (lf 7969903258232626429990) (lf 131407411962059) (lf 131407411962059)) (lf 1053958868151468043)) (node (node (lf 2751782949) (lf 9371864822732938641460) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 972865488697360416) (lf 7449731143) (lf 7449731143)) (lf 8121147479) (lf 125356540198966))) (node (node (node (lf 352267) (lf 8412490002516081475612) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 1035927977907241014) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825608357357961242) (lf 7969669061156398088212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244331)) (node (node (lf 954862087519248530) (lf 8634103132980131954716) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 17114325179) (lf 8486511192379956658252) (lf 17114325179) (lf 17114325179)) (node (lf 15772442819) (lf 7969903251635556663322) (lf 15772442819) (lf 15772442819)) (lf 3424615)) (node (node (lf 2886000675) (lf 9371765739143089799212) (lf 2886000675) (lf 2886000675)) (node (lf 14564237449) (lf 8634085152666482901082) (lf 14564237449) (lf 14564237449)) (node (lf 132507192090855) (lf 8191264189316566958122) (lf 132507192090855) (lf 132507192090855)) (lf 131951865233436)) (node (node (lf 7046832169) (lf 8265123228703135580212) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 7453151213295266594824) (lf 6107603027) (lf 6107603027)) (lf 2089087) (lf 116561923440716))) (node (node (node (lf 918828892453707908) (lf 8043600157037493141532) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148056213) (lf 8634031091878768312378) (lf 12148056213) (lf 12148056213)) (node (lf 6241820701) (lf 7969759133148945661972) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 50031738724379) (lf 8043591156435308150824) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 8265105231896812109908) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 7969849211738563002400) (lf 61029942616103) (lf 61029942616103)) (lf 3359091)) (node (node (lf 88255274414891845003001860) (lf 9371900847131911159852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119860459299010) (lf 1053965466160939104) (lf 119860459299010) (lf 119860459299010)) (node (lf 1657386792662138960) (lf 972874283515314224) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 11275272232)) (node (node (lf 10994736873683535806474) (lf 8855473082258443518004) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1744981) (lf 7453250292487068925960) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 139652204838996))))) (node (node (node (node (node (lf 548899) (lf 128657222615126) (lf 548899) (lf 548899)) (node (lf 1053944578930204834) (lf 1080962874669400116) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 102762974708232082422267924) (lf 7453376393276635529224) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3227913)) (node (node (lf 647199) (lf 8855256896282189807644) (lf 647199) (lf 647199)) (node (lf 3691307031) (lf 963872582892437562) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701915) (lf 7969849205141493235732) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 120407060603027) (lf 8412553059507934543912) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 8265123246295321624660) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 7674755349754201849888) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539315)) (node (node (lf 95119098552453) (lf 9371972904725949218860) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 1035953266674679908) (lf 1679437) (lf 1679437)) (node (lf 16175186096) (lf 7453376422963449479230) (lf 16175186096) (lf 16175186096)) (lf 116559775957036))) (node (node (node (lf 4630618117) (lf 139653010145376) (lf 4630618117) (lf 4630618117)) (node (lf 1450155) (lf 8633995060882726027318) (lf 1450155) (lf 1450155)) (node (lf 103367511432038939215151126) (lf 6493974566855176880140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293461)) (node (node (lf 5570256915) (lf 8633995046589074866204) (lf 5570256915) (lf 5570256915)) (node (lf 991273) (lf 8855473085556978401338) (lf 991273) (lf 991273)) (node (lf 53332690018337) (lf 7453277321781414592534) (lf 53332690018337) (lf 53332690018337)) (lf 3490125)) (node (node (lf 10478164980977407000588) (lf 8855419032465845207080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13758931077) (lf 8634112170965712289876) (lf 13758931077) (lf 13758931077)) (node (lf 62129454227497) (lf 792723701350400036) (lf 62129454227497) (lf 62129454227497)) (lf 3539325)) (node (node (lf 10847144912192639614982) (lf 8633913994989921583156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 936861435992506508) (lf 1144046255204139120) (lf 936861435992506508) (lf 936861435992506508)) (lf 111830139851395718072385586) (lf 126455917625396))) (node (node (node (lf 188423) (lf 7895963154052764991516) (lf 188423) (lf 188423)) (node (lf 7583703081) (lf 8412724203990356328502) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769431) (lf 7453340366678639755276) (lf 66526963769431) (lf 66526963769431)) (lf 3227941)) (node (node (lf 10182836931262867980292) (lf 8634058096983858167836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482909) (lf 8265105227498765598796) (lf 1482909) (lf 1482909)) (node (lf 7181475939) (lf 7453250302382673575962) (lf 7181475939) (lf 7181475939)) (lf 3440993)) (node (node (lf 2214846493) (lf 7822230229749414133804) (lf 2214846493) (lf 2214846493)) (node (lf 15503909063) (lf 9371954913417183887446) (lf 15503909063) (lf 15503909063)) (node (lf 129207784521898) (lf 7453277332776530870314) (lf 129207784521898) (lf 129207784521898)) (lf 94568469331996)) (node (node (lf 57727649128487) (lf 8486457135990288580660) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192721) (lf 972870985852846122) (lf 62128917192721) (lf 62128917192721)) (lf 7986798679) (lf 139650191573046))) (node (node (node (lf 80999653353768227677749252) (lf 7822230220953321111580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 7822338323837052616762) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244826) (lf 7969687075554907602964) (lf 122060489244826) (lf 122060489244826)) (lf 3457325)) (node (node (lf 10256777031044682629126) (lf 8855473069064303984668) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228259873) (lf 8486529206778466173004) (lf 4228259873) (lf 4228259873)) (node (lf 13134604255219359170628) (lf 7453223284083444187168) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3391851)) (node (node (lf 12013887651) (lf 9371783753541599313964) (lf 12013887651) (lf 12013887651)) (node (lf 118760544960648) (lf 1035947769116541018) (lf 118760544960648) (lf 118760544960648)) (node (lf 17114734831) (lf 7453340386469849055280) (lf 17114734831) (lf 17114734831)) (lf 100066832859176)) (node (node (lf 92919941079177) (lf 981883682867068980) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107586627) (lf 7453205256490795139080) (lf 6107586627) (lf 6107586627)) (lf 14093884496544365527102) (lf 131955086458956)))) (node (node (node (node (lf 1597573) (lf 123159932829786) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 7822257256844736544822) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 6124985642184786214924) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 3288473613) (lf 8043618171436002656284) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 981886981401952314) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 7969903248337021779988) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 119857237680274) (lf 918826691014000680) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042021443) (lf 9371927890719907987540) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857387704518) (lf 8781559994178788212768) (lf 130857387704518) (lf 130857387704518)) (lf 3424633)) (node (node (lf 125905424130181) (lf 1053936878858616876) (lf 125905424130181) (lf 125905424130181)) (node (lf 42336231399437) (lf 1080989262948466788) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 909831585313407038) (lf 974965) (lf 974965)) (lf 126455380754476))) (node (node (node (lf 9463472261) (lf 139653278580836) (lf 9463472261) (lf 9463472261)) (node (lf 1400999) (lf 8412670160794827784246) (lf 1400999) (lf 1400999)) (node (lf 119311441649815) (lf 7969714092754625363980) (lf 119311441649815) (lf 119311441649815)) (lf 3277079)) (node (node (lf 14161191059) (lf 8043735265026314502172) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1053944575440011322) (lf 32439015923739) (lf 32439015923739)) (node (lf 12986944728738600517664) (lf 6125039693076896153626) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391829)) (node (node (lf 88521223348365) (lf 8855446054063609479208) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377247941) (lf 8855491114249139077204) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757368004648) (lf 7453250308979743342630) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473791)) (node (node (lf 12282306727) (lf 8043699249423435006004) (lf 12282306727) (lf 12282306727)) (node (lf 114362968211596) (lf 720652914447876108) (lf 114362968211596) (lf 114362968211596)) (lf 15168323762) (lf 139650057355316))) (node (node (node (lf 1188959098322862084) (lf 756690507358601244) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 132503030833321) (lf 9371954895824997842998) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272279) (lf 7453376395475658784780) (lf 15101272279) (lf 15101272279)) (lf 3227943)) (node (node (lf 117110136283283) (lf 8412724189696705167388) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341791) (lf 8412697194487219961932) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 7969786158045244817434) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 1319068) (lf 810742498980167724) (lf 1319068) (lf 1319068)) (node (lf 14564253893) (lf 8855473100950141190230) (lf 14564253893) (lf 14564253893)) (node (lf 69826572574827) (lf 7453340383171314171946) (lf 69826572574827) (lf 69826572574827)) (lf 112160655638556)) (node (node (lf 3288670245) (lf 9371900851529957670964) (lf 3288670245) (lf 3288670245)) (node (lf 15101206733) (lf 1071961172771455038) (lf 15101206733) (lf 15101206733)) (lf 13872496543863466164312) (lf 123157785346106))) (node (node (node (lf 112710479093893) (lf 8412526031313100505116) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187621) (lf 8633995063081749282874) (lf 3557187621) (lf 3557187621)) (node (lf 6241869909) (lf 7305631310497920057364) (lf 6241869909) (lf 6241869909)) (lf 3309873)) (node (node (lf 12215050386) (lf 9371999917527620468764) (lf 12215050386) (lf 12215050386)) (node (lf 4765294659) (lf 8855473095452583051340) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 7010528447911373914144) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 55528357404707) (lf 8043735273822407524396) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979623499) (lf 1080983765390327898) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114718439) (lf 8781532981377116962864) (lf 17114718439) (lf 17114718439)) (lf 117659019165736)) (node (node (lf 792726454291169416) (lf 1008905280631341108) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295916691) (lf 7231862342004387381256) (lf 14295916691) (lf 14295916691)) (lf 17114579134) (lf 119860995244116)))) (node (node (node (node (lf 106663500726404) (lf 131956025983066) (lf 106663500726404) (lf 106663500726404)) (node (lf 1351104630041640972) (lf 8486340043499488362550) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972894631594852500) (lf 7969660049559096819724) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326221)) (node (node (lf 5435957257) (lf 8633913981795782049820) (lf 5435957257) (lf 5435957257)) (node (lf 104465886920854) (lf 1008908579166224442) (lf 104465886920854) (lf 104465886920854)) (node (lf 140202699612375) (lf 5903651740395191353366) (lf 140202699612375) (lf 140202699612375)) (lf 3162439)) (node (node (lf 1286173) (lf 8634031081983163662376) (lf 1286173) (lf 1286173)) (node (lf 13758931139) (lf 8855446078252865290324) (lf 13758931139) (lf 13758931139)) (node (lf 1071983720075411622) (lf 7453232293481722200100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 7822239241346715402292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249052440094493458500) (lf 1053968764695822438) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 974947) (lf 972881980096708670) (lf 974947) (lf 974947)) (lf 100067638165556))) (node (node (node (lf 10000375941) (lf 139653412798566) (lf 10000375941) (lf 10000375941)) (node (lf 1958055) (lf 9371900852629469298742) (lf 1958055) (lf 1958055)) (node (lf 122609976533143) (lf 7453232280287582666764) (lf 122609976533143) (lf 122609976533143)) (lf 3244315)) (node (node (lf 12013756563) (lf 8634031075386093895708) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 8043735291414593568844) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025113761) (lf 7305631313796454940698) (lf 123710025113761) (lf 123710025113761)) (lf 3490135)) (node (node (lf 2214846491) (lf 1026913082071089192) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 9372026969911710318676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355992209000575549482) (lf 7453367402570055188518) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 954857684640038923)) (node (node (lf 15503646887) (lf 8633995059783214399540) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 972858891627593748) (lf 5302214727) (lf 5302214727)) (lf 958517) (lf 117659958689846))) (node (node (node (lf 11275411588) (lf 7527046286976412385308) (lf 11275411588) (lf 11275411588)) (node (lf 3959857203) (lf 1026920778652483638) (lf 3959857203) (lf 3959857203)) (node (lf 52233044189211) (lf 8191327223218675843084) (lf 52233044189211) (lf 52233044189211)) (lf 3408169)) (node (node (lf 117110136283269) (lf 1008892086491807772) (lf 117110136283269) (lf 117110136283269)) (node (lf 11732696719070832541726) (lf 981896877006602316) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15772475619) (lf 7969849208440028119066) (lf 15772475619) (lf 15772475619)) (lf 3539301)) (node (node (lf 1335331) (lf 8264961094718503436332) (lf 1335331) (lf 1335331)) (node (lf 14564253833) (lf 9372026971011221946454) (lf 14564253833) (lf 14564253833)) (node (lf 69826438324303) (lf 7453376411968333201450) (lf 69826438324303) (lf 69826438324303)) (lf 125354795368476)) (node (node (lf 7046766629) (lf 8634040095779488186420) (lf 7046766629) (lf 7046766629)) (node (lf 131956429430988) (lf 6272523563778688778248) (lf 131956429430988) (lf 131956429430988)) (lf 1007675) (lf 131953878499386))) (node (node (node (lf 112160656171140) (lf 6863008536317934354460) (lf 112160656171140) (lf 112160656171140)) (node (lf 12148170917) (lf 8043735281518988918842) (lf 12148170917) (lf 12148170917)) (node (lf 6510321741) (lf 7969732111551181389844) (lf 6510321741) (lf 6510321741)) (lf 3522869)) (node (node (lf 1269787) (lf 7895981175048344272936) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1080976068808933452) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 7969786161343779700768) (lf 125909249589412) (lf 125909249589412)) (lf 3441009)) (node (node (lf 55528357404677) (lf 8634031084182186917932) (lf 55528357404677) (lf 55528357404677)) (node (lf 129206375243971) (lf 8855473106447699329120) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913457) (lf 8191264192615101841456) (lf 62129856913457) (lf 62129856913457)) (lf 126455112319016)) (node (node (lf 1400875) (lf 1026919679140855860) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 7453232278088559411208) (lf 14698569923) (lf 14698569923)) (lf 3195139) (lf 128657088397396)))) (node (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 8043699250522946633782) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721043) (lf 7305604284502109274124) (lf 52232775721043) (lf 52232775721043)) (lf 3293455)) (node (node (lf 1204243) (lf 8043699236229295472668) (lf 1204243) (lf 1204243)) (node (lf 991287) (lf 8855464078357723643962) (lf 991287) (lf 991287)) (node (lf 139653010940118) (lf 7969714098252183502870) (lf 139653010940118) (lf 139653010940118)) (lf 3195211)) (node (node (lf 18143888187405) (lf 8265105207707556298792) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 8634103163766457532500) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 765702103586127908) (lf 66528037642343) (lf 66528037642343)) (lf 3416479)) (node (node (lf 1368103) (lf 8486322028001467220020) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1144040757646000230) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007699) (lf 972888577166475338) (lf 1007699) (lf 1007699)) (lf 117659824472116))) (node (node (node (lf 13221666949) (lf 139654083887216) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672361) (lf 963870383869182006) (lf 62125695672361) (lf 62125695672361)) (node (lf 999917328870719638) (lf 7453277316283856453644) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490077)) (node (node (lf 29139004465171) (lf 8486466129995403804700) (lf 29139004465171) (lf 29139004465171)) (node (lf 1532085) (lf 8634031101774372962380) (lf 1532085) (lf 1532085)) (node (lf 1013431976446263456) (lf 7453223280784909303834) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490139)) (node (node (lf 4228112411) (lf 1053934679835361320) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 8412724221582542372950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 129207851638955) (lf 8191264187117543702566) (lf 129207851638955) (lf 129207851638955)) (lf 116556286296071)) (node (node (lf 22542605918217) (lf 7896161325630509187124) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 87968782811168) (lf 7449862223) (lf 7449862223)) (lf 8121147447) (lf 126456051843126))) (node (node (node (lf 614411) (lf 8633850931400998748188) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 9371981917422762115126) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357895706) (lf 6125012668180596998164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260715)) (node (node (lf 954862087049461892) (lf 8855464061865049227292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325175) (lf 8634085144969901506636) (lf 17114325175) (lf 17114325175)) (node (lf 15772442787) (lf 909811794104107034) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 11208532131) (lf 7822257251347178405932) (lf 11208532131) (lf 11208532131)) (node (lf 14564335753) (lf 1008926171352268890) (lf 14564335753) (lf 14564335753)) (node (lf 140203907735787) (lf 909820590197129258) (lf 140203907735787) (lf 140203907735787)) (lf 10469965852)) (node (node (lf 57727649128457) (lf 8412697181293080428596) (lf 57727649128457) (lf 57727649128457)) (node (lf 5704933443) (lf 7453160220494521352200) (lf 5704933443) (lf 5704933443)) (lf 69826438225983) (lf 119860458373196))) (node (node (node (lf 139275) (lf 8264961085922410414108) (lf 139275) (lf 139275)) (node (lf 99517749035156) (lf 8855392020763685584954) (lf 99517749035156) (lf 99517749035156)) (node (lf 6241755165) (lf 7453277320681902964756) (lf 6241755165) (lf 6241755165)) (lf 3473723)) (node (node (lf 32437673615379) (lf 8486313014205142695976) (lf 32437673615379) (lf 32437673615379)) (node (lf 13624729795) (lf 8412679184486756958292) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 855771897110446112) (lf 57731273252903) (lf 57731273252903)) (lf 3391859)) (node (node (lf 95119098552483) (lf 963864886311043116) (lf 95119098552483) (lf 95119098552483)) (node (lf 128656552321218) (lf 1080987063925211232) (lf 128656552321218) (lf 128656552321218)) (node (lf 1657386792662138928) (lf 1071953475720249392) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 139649252048936)) (node (node (lf 10994736881380184383498) (lf 1035926878395613236) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 51133264076869) (lf 7453277314084833198088) (lf 51133264076869) (lf 51133264076869)) (lf 3482023) (lf 119861129461846))))))
set_option maxRecDepth 524288 in
private def p26806 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0634386e28d571a1c35546498d82192233cc6ef0cf1191637786448bef1c642fb45db8e4e176a38ec7250bb51c6e38e85da8e0f1c6c2ed47058e46176a381c7210bb5169e38385a68dfb1c142d346918e06169a2fdc6fd0b4d0bd634882f4801317ec00445f78bee00222fac5f5001138060248e009c3702940238e1a9d2704dc74e4e8b805e015a72bc5d51cad17962e885e484f700f413d4e538472350c1da83bd1d1504f609e8e931a6a394c3378d669ca7353c0ae8cd500b6359c7098c851d2a311c047820d004604747294e2f8092020c04e8d8b06b60d546c08d8f1b0e13fc7174197841209b40f981968c9f351c02d82ad02ba193a74ec05b014604640804e9b89ba005a333c6fb0ccd193e100865d0e12193a74cc0950bf301142fc865c9d2f0b9c5f3464f8c9e01241418e7d1c01386604a8e189d2b04c40a74e93827a0b8c6668d311a8e0574651814f01de045c04f86349d2300bc71882c501b13a3e04f80a90c6a3a0e741811b02323052741cc2d023a31c2735c65d0e12193c354c0491cd519860fe86610d82185470e80668c6b017409f82ad1d060402316c05d0c8a190c37787190cbe18d4354413d8c5a34d46b38cd51a9e04f4654466f85d233ea09ec0a5027a012414381c31c0219bc328462d85c633346988d47194e016c156815d04021974384862d1cb13a366ab83551ab13a2e69d83551a713a261738cb89d0f388c6324e59827e01241458e589d0b12dc24c4053812a014a325c04900a60d2c30184fb0e2e192a0ffc05d040207fc0ad82091c6e345a741c639040139561f8846a8c73395431c4e8185c634c273ec1c31cf9384609e82871c2139fe1718d469cfb07245ff4ca385c60b9467a428585060a146514e7b80663772725c3d1074918ce38b86328ca7002472586529cf3004c19b44a7894e293273bc015066d39d60af81989ce70d1c21e465b8cb6080272fc0491cbd21de16988769ce30f542604e6f87aa163234fc7190d3d187601d80768113022430e80e69cdb00e403e4e6b85063802354c201000a040230cc6070cb90f2e04486190e2e1aa41e54e69807601d2733c04501cd399617c838486e714cc1b94e638c320222730c04500a5380e70181a28dff1c7c37f85a69c5301140df801f0099013e022804e9c23011471486c10ca6068400280031c2138a6022860b0c6238a2342c6ef0d09397e052813d00ba0ab414581011cb2389431b4e158012022470a85f69cbb1b0433046958e121a5234ec6870d39186e30d80888c47007402280930232013c31180c69cb7181c3084e59814a039272bc46d07c2120c22e41fb80ba07ea33ec71f0cf93956377865e8c2f1aac34386169ca707f40338e518cc21b0430a4e4f843e38da726c7a90fee03143ad4e4b8d8217ea724c5db0e1a1c7c38e46018c021aca35dc71f0d75391e712865c8e1f1c44387461f8c3e022235bc6b70d961cc2357c71f0d5d391614d894c9c8706bc14845e58b86122c2f247298e561ca46f646238c461c6430249819302123c4bf465b8112385432d46598e2e1962720c7090c9d181e38486069c3301240e28e1881d7011c044861d01d519ee395867a8cdb196c33682488c1f1c643074dfd9bfa09226dec5a70bb636f437e4e3f9c76179271ec5b11bda38ee2ed8dbd0e5138e65a186cc9c6f00e403a4e2d80ba01240ae8e2d03fa193471ac7190cb538ce0248e2c9c6300bc03a464b8c9638b2717c2ef1c5a0cfc34dc6530d821a6a716c15d034538ae097814e9c53013400080e48cdb1c643364e278062015a712c7090c59187631687090c3919be6eb80e48bfb17f43374e23825e37ea710c7a90f56153c3d7462b8e2e18aa70fc6ef0c713836706864a9c3b045c0a74e1b827a039270cc01d0099385e38b864a8d2f1c5c34b4e158e32186a709c0a901dd17e62fc860700a518be31786ef0ca13846072804d1c1f18ac706c7170c05382e38c86229c1317f43294e07846a0a52702c72d0dcf1c7c3734e038ca602242fe861e810b0214700c15d034137fe05881149bfb022433587170c3137ee01b80749bf31cbc37cc57f0bff17fc37c4df78b72178c6d8cdb10b9d37d61e083a49be7158c2f64df18646104a300c6010e2937be07e81229bdb16e46f24de78bb612c46f3871c9bd7058400b4de98b8a17926f3c71f0d8937962e885e48e030f042c246b98e02169a358c7110d611a0635f86cb0d011ad639586b8884b1094356872b0d69378e6f085ae8ce31c443384de18022004c2704693862a002434987170be9377e1bc83a48de71ca439586f28d8f1c3c38886c69bbb07a402b427b84f602b406c4ddb85fe0df2574c2ff07092b9e5738ae90a3214945784ae995ee146c5774ae795d62ba428f8ae69bb310dc24c4dd78dde18ba6eac5b309da374e2ed86d10e221c820b0c16102c616ba6e8c585045a16326e7c5a90875373624384b09b9702a406d4dc9831a13e26e3c4b7093937160ca8185002d370e23885d506de370622d8dbf8bb61ae46dec72b0e3536ee38686cf8e3e1b3a6dcc5d508e2084c6dbc5db0cce1bec3914db58baa11c41b784609b6711b422e4db18e162d0e395872896072c0c58b844516852c0e2238449160536be1f683ef002d36b612185829b57175c12c82cd056136a623685d509060f8422d4da78486084a2e7c5b10b9d) (q (ReplayFast.packedGroup 6 0x330c09e8d2e9a0b05840cc4c4d876a1982336c4fd0cc308e46bd464f847235822d3c6830b4d021617480848c33151c26884df0339021609e81c30109025617b834a810b04f40ae8085012a193c3308c2d041a006c30c46618c9e021409e866d02ba198404a8e89189a384a336c64f010a04f40ae8661182a19b41408e011c12182c70c4661812a0174106801b0cc119b6029814f058e08e42a287c105361ea2327ce95010a04f4682864f19ce00e433682091a0f04cc03a4c4d850231347004639820218e41004d059d2a02143278ce7007204f40ae8c710146386400e86030c0a385c32c8e0b034207f41048687022e01d2629c16103393136704860b1cc11a1e14d80c68cdb057474c81fc8c9f0254105871a8c2b0bbc27f869b1c65156e327865c8aa70b84122c2390bd5021609e8053010a020c04e808f048a31445ed8c531cfe0d6c32a8c4d06aa1a7462784ff05de0cfa122c085013a020c09e80530aa62f9c68386151c5a38cc12286550d0e156c68746159a1a13fc1aa8d048aa704f430a8ca302ba2fc410581fd0cba39040d082810cda2f7470985528cdb1c9c5f846159946383a042c13d02ba014c042866d185a08340fe865d1cba390430a81a10502398c7018e131939398e6168e831cc631c2740c68d0bb519b6685814f0f2208346298e8102a60b1c737866c9d230a8c3d54e899c06306273fce3309fa39fa740c5771cff08e462a47918f22399e11c85449cc7008c0334d0b8592053a042c0851c562f9c68581331c61342e09982c5006e01dc74880e1015e0c8c6f8835f0749154e7018bde810b04f40ae80531d2a2f9c01780850aa608247188079058e342a722c32509e1342e2f4866d8f560a8c41e45e987a216322a9c66d03f902167318e3105860b1c121815d0092017471681fd0aa6197472e861f1c8202140a082811a160b842f485451c89398e63887270446339a2a9c5531a1f08e46874e51826201d2717c2091c5d38fe6e984ea9c7b0a8c41d4e2f826238c21a0c4ff0681383e0f68e8a9c070a1c700862f1c3537de35a848508b51c6e0ad801f0c3307f430c804c827b04f438d4de9804a056c6d9c0671ca207f238dc2e919d519ae10481171c6104f674a8c37041a023c09e8db30372389c63c811d0046019c306865903fa056c2fecd17049300cc02b413d986e04f45fb808f041a006c0a7811700ce1c6c308413d811e08346a0814f02a6045c09e86970cb207f4003800300ce18542fe82490af634ec1af84b706aa34f469f8d390776108419e413d811e183433580670492009c2bd813c9b67076c5fb42fb85fa0bec2d74d67809a383c70d4ca3826200e411180748e5712542f54727841600a4392c15b04e607f438cc179079b191c32e413d9a6e0d6c69d4053827a1c6402983cd199a351c61f8d6702ba1c7c63f82ad0502080432e8e41034206e47138e7c8e3f047439044ad8e3a1b2425643cd879a1c7a13dc117023a09ec63d47238d4e1c7238fce7f1a9d0f3638c8053027a0a040ae83cd1842083438f81fc879b05741e6871f8cba39040e181a08c9f390470043cd840207f4156820d188d014e38c83cd00a6359c3278ccc80a7014c38f466f9c3238ac63d40538e320f3409e82810cde1c8c60181c51c02382430580528e471c8c0e28e968e4705741408e010c9a38d410082ad1d1109ee13d82908cdf0574140866f18060714700864d1c1238d430581fd0412388c70c8c848cdf0a0473e815d1c0219347048e350c1608040fe82ad04122f8c7118e1918c90f361e6866f1946359a337c3cd0e3204f4140866f19e20b9c6a7466f8cde3a2466a466f838619ba390c0a30c6919be0ae8e010c9a38d410082ad0cdd0f360178719027a0a041e68d67199a351c156815d0402197472081a10372015a1e6c3cd0e3f0b8c6a7469b8d360cfa1e6c719005e04f4140805705c600bc0ae81b91c02193471a81fd041201e41c386550d5638bc121815309460f3c1e68d8a8e37181c02647199d0234d2029c04500a51c5e0248e028e23174471f437380be0dca311c0a30c451c262e88e3c8df704e473346f18ba237da377c5d11bd10136022804c80a3011402845398ba614e229dc5d30a7514de2e985368a6b174c29a445f8baa117a22dc5d508b513ae2d984ea8203016c08041a180920682035c05900d507f602e81fc8207016c081433f80960cfa033c05900cd0cf6025833c8683012c1a0410580b604120d3c049034d068e02481a2834b01240d240e7808e039a074c04701d1039602380e486e3017c1b8406980b201a213ac5b704e9101e2da8406881716d420544098b6a1022202c5b50809080602e82008bc317442f042b18bae0ac2230c5d508c111762ea845c8dd717546d942b78bae0ada15ac5d705690ace2eb82b2880716d420145e38ba2178a2f3c5d10bcd13b62d984ec89cf16cc27344e98b6613a235cc7110d711b7638886dc8da31c4436846cb8e3e1c6a332c71f0cc918f638f863c8c8f1c2432346258e121892347c7171cc517d638b85f48d1b1a3c34646838d1e1a0a33bc68f0ced19a634786688c831a3c32046c98d961b2235fc6cb0d7d1ace36586b28d4f1b2c353463f8d9618fa17ac6fb05e91b9637d86ea8dbf1bec36f46a58df61a92369c6fb0da517ee39585fa8dc71cac37246d98e561b62343c6870de1) (ReplayFast.packedGroup 6 0x21e2fe8087045a3642043c13d0bfa3214051852f19f600bc0ae805d009218940fe820900f20e1c043861304a1021e0dc81e9010d189632f8e351c3e191430d8103029a0efc1de8455094636346ec8d868a5f17f42978ca88c2715cc1e88d8b076a0f2a2fec15d055a18d410080a30cba39041dd85f785ca31c2216c01f001205742168c0317b618d40518e2b17b910b600f800902ba3a5462382ad0c6a397c100809f0146306432e80ef182a389c72082810859021e6958d8f010a13f404386208a5f380c280c1cb1b1d12de0518625010a377469541ff82ba0ab4100865d1c8207fc02b442d837238021e6cc0305ca2f9a1ddc1ff1c4d0cf60ae81fd0cba39040ffc1b90d51065e6f48ca8803f045c0048007029e007c5ed82210089007e09e822d02ba0174024801f032e311c62a82ad040238d430d83bd06aa313a00fc22d02ba01240cb801f18a1065e08b8196827b04fc09b8cfa808b045c718807517ce00dc08c8bdc803f01746238c55055a04fc1da865a8013001c115800917ee007c61b808b003634bc6618d35008a0404301804e808b330c0048bf7003e30dc045801b000e013c08d8ceb022e34d409f808b008a016c301868f045a350c1da83bf1a7634fc25b8150803f001c115833d003e00245fb8ca303aa345a00fc00700122fdc6618d2f003e33ac049813d0776000e0808603009a0004001863482030ab4319865902020014100413d822e046463c8037044201d200fc007001234bc6618e1d07762fdc00f812f18f2028c00e8101027a18da080c2ad027e040200fcbf71c9e345c00f82ad03fe197409ec60700a1002609e8008877708ac69a413d837204f42fe433d99d60b9469a417b843e01e41e88250827b075c6a04009800e34bc004813d19d630dc0468cc3023604dc73d8d1702b600941078d4100ce184430986470c8a05ec0a684e51a6e0d741ad833c827b001c6618009027a33aa19ecd3b095634f2143c15b03fa0f340bd413d9cf6345c69782e51a6a394c0ad8d41027a31e4099c133032f08847184157889a0fa46f8413d805e028c08c802904e6021431386290c921aac0bc817d0412139403c8d37070e0d741ad8d3d1a76026c25583c880a70bbc19e4009800e08ac0044021804604f2004cd2f1986001c69a8009186e008473d8d16804304fc156805b02b6009410782010cba38d4323817b1a82139469b835106b634e469d804b01220ecc30d40099a5e330c69a80071cf6345c0048c7900330884711400982b6028c01486350cd61c92003c007199a351c698805300122ffc73e801919ea024c09b805b00923984301868f189a065c6b980211ae1006600c8d46810f385c7194019810e025c0458d73187e00846b882391af6140471980191c1204bc3058c7f003a014200cce2d1c66082470480750c1600640284021869a35e46b6866d004238cc0a0ce0d00a1021e73086031c2e38cc3368d788013001c6988141000e002467a8d311a8e014c0ab80830136021a0abcccd02ae33d20cbc3bd0cc1055e698813702ba016c6bc866d02ae1c5a004c0071a6200240a0c1cb1af100260038d471a6200240418e95187e0244043cd7306b6021c6b6413d841e1c92043c3551af218546b84009800e351c6988ccd1c06329c029815d00b63a5461f8197027a021c0a08d771af20a1c1408e010c9a1954704860f1c1638d434e86c1040203e407f800918fe02a4078841d086e0d046b840098092008c00480c900d20bb41fe8387061a35b41ae8351066e35d46b884e30b9a13fc29742879af234c407a842d086e08e43368d750a2a173441a4197806200cc63f8d23023a36ca09ec05b009204f41408e011c12187c0abcc4d1ae608e41aa8d7b077a35c209ec15d00b601240778e13013e31fc08e80231af219b471987170c9a31343078e0b0bee35cc03480c906b60c346b64085805209cc0634007810a001c1748cf0800f0214003808f1d2a30e2003c053027a02146638727050e30e41dd8087028235740e18bfd003601343018e170d2e38446528157001603c4077841d086e0a046ab81a1000e0cf20abc1c317fa006c02686051c16183c3018e170d2e38446528e0f0342055c003800502b2346c0cb8c7b015203c420e8437067a355a0cbcbfd00360474063819700cd0eee024805b03862ff400d804d0c061a3c70b86331c22329470781a1034a001427d864f01e2004c054834b18f6355c08e83b30776040c6ac8d5d08aa3a12327ce191aba0efc3274e19886e355c27f8d5e9c1f2ff400d804d0c0a382c14080ef1c26027c63d811d0d0d0a1e042813d198e1c9c1438052851b0a342d74d5b9946346a337c2f50d210a1e0e18bfd047235843378e2b029e180c3028c7b022e385c70580a3003a031c14d82870349343626885468e4f02146638e9518721c9c00c8031006631ec68d80a3023a0844139879180ce031c31286108e4f021409e872706be0d546ad8d571abe173427f883b106a135c2894727810a3a540298d590e4e357c2bd814f05920b1c2c6861910711c9e61c8d1b044a08443c8428789fa357a042c13d02ba1c9c10681fd0cba39040478085038638041748281050e32e464c8e1318ca008c70e8d0c8e4f0ba40428c21197204f40e18e2b18ca1c9c6518cbe9bd30a1c70d4db3841e37a2687c39300d134361068db2827b))) (q (q (ReplayFast.packedGroup 6 0x14049800902ba00840348cfa80430574711820903fa19747128e411c020a047098285032d007e003822b00020014049800902ba0204003801f19f631c415680a3003a080431c865d022e181c7278ce7037e014200fc005001207240008005012e0024003801f004200740ff8067007234ac392820902620112033c1311c9e01d40338d2a808b01ec1e78150804305740348c84803f05740348d8a800b0024003800517c6007c1158cd4803f008400f8c211c4e39ec65f820f06790086632801f1842031c0108104803f053408080a6800b001c115801f000a002400083cd0106011467d809b1b1614041ad8d8f06aa360430a8d86808b057415682010cba39041dd401f803e00140038009000238ac0228c03027a03fc1568e130522096c13182a10f3101167138e7b037201146238d2b1b1e0244012820f050e362c272835b1b01011671381b9017a05741568e5f0402197472080871c020a04709401f801200040038e1d02f2007c0a48c2c803f001c0048005022e393c00f8bf1037a03fa00fc15d1c3a011410481fd0cba390408b803700ee393c00f8d2b037a184a00fc33d1c4d0016004815d000201fc0038005003e04fc0d2821f190a33ec051809b1b1605ec69581bd010905ee01781e902f50216017815d009200a439280850412188403c85f5074636041aa82ef1b0d087e0ae8635014617da0d2c1a5014618d4623808d19f50696638808d182904fe004815d000e001400f81a51cf6087c09f80a30c6a06f4695421f83fe321462380211a5507fe0ae8068834b057401781ff190a12dc32e8e2f03f9007e601872117b9001608b80051c3a3a0c727813f0232007a09fc1bd18e904f60ae8c0317be0ab472c8e470401001670e815d00d2001207fc15d180601a615682830ab60802033c2090e490016642811919f50006003822b01fe00046638009000e357c6a781c905060b5c68d8e11194a04fc5e1823b034a31ec09e8c390036013430186050c66385c30781a1000a087c03381031b7201a210fc27b1c2504f60e4828305ae346c10f8e23027906960e48283003a01343018e17034a13f41168d6085af05647148e0d034103fe003822b0002002407f82af8396357a07fc00117fa00046a78009000e0a0c663822d1ac203fc73d8d1a827b0b9467840ff827e016c02481590342382430f83b5077a3a32001c0a301090006003822b0002000c00480ff19aa0724610801b009a180c70b86a881ff33540a68cd502ba07241418e010c9a382471a860b03fa0134104801d1d0d032624a85ee809f006c1c9804f1cb601a2001c00100120724000800902ba0174024800700060bb409f8bcb179a04f4623801b009a180c3028e170cb2183c7058e011c66080414085c9055e03e407f8e1300d217d464284cb01920f7c186869105ea13fc6c7413d827e2f345e5813d02ba0174024823b00c20b5c7118c850146007402686030c0a385c32c85f51c163804719820103fa132c2e482af01f203241ef85fb0cc6021410c42ed800e0024000800302ba017402482ed0bf208042eb82ad055e2f2c623801b009a180c3028e170d1e183c7058e011c660a042e4833b1c26321219dc63308590bb600380090002000c29782d705da33ec19d8c85006e341a19dc0a3003a046402686030c0a385c70586871c010bb60ae805d0092388c64280a3003a01343018e170d1e17d471982ed0676361c116864b1b2210dc1df8d8c8a5f057415685f9040110b6051811d0bea040c03480c909960cec1f3830d0cdd000e0ae8e1119520ab40018201022e19743038e29009a328400d8e4f18310b5e104821f0e3634aa000c00704560002154c4d109e108762af8544803f06f467340018012001c0008cd517c6007c0a6c2e51971007e00f8117020230846d981059cf632fa080c117005e04bc63282830202326402b8e7b037232fc7008cdf04e619343288e0b0cf20214154809f0b9a03c40a9844f19b90406141812f18ca050c080401f82ba029c6108e7b197e083c00f4101814203943188e091c02031e0e58cde814f05747278e31197e082400fc1bd1cd607f2000c00902ba01740248007003e0b5c09e8179018e2ea45d58c0317ce0ab431a81010c5a080400080a70c1a053432f8e3500d211dc70f861b0e0e37dc08240c79b6604f4030842d19f634ac0f480331c4e04d4280815d190a028c31c82af004636cc6958bcd17960174024884d043a031c3108e0b0c66385c2fa86430206380471984cb029a0f9c14486b908da1c0a063c0c704da1862216cdb31cf60b94673417980c2057408b811b1d062f9c67d8031055a080432e8e250c8e396464e8e8f1c4e39ec06c81b919ce09b4012820f02f10b5e0ae805d009238742168c03055a04fc38f8e5f04022f745ef865d0cbe38d47098e410d0a186c14081a705ae15641168c0a885b36cc2168e7b1a5510b60ae82ad0c6a1c7c72f8201013e1974720808701de39ec1408c751c0206e4713408798b6389c0dc82851c01007e004815d00ba0124003801f085a04f40438c0317ce0ab472f862d04022f7c0a6865f1c6a128c70f861b020a11542428c091bb2301c11683bd1815021e0438c4705ca30b2043c009000e17f4297808701521522309cd8f1c6613fc6c3835506a20e922a4cd8f045a03bc6c884fd052216ac2a485111061) (ReplayFast.packedGroup 6 0x337e39b81750e7533561c0837f07d6333617c8418998f168c2304cc380b6017407f4c6d821231b2072c21705ea039265fc263052132e62de85ce996b11342094ca988a214ba0d3c5ad052905760ae81a6994f125c2ad489f88de227a652c5250a3e2a6a651c2a30f313286292851f17053146188861a913f11f423d889e8c6b314431a8cba993b171c2de85c3173d3266642846f08f61f7a642c7ef08e61d4263fc82b0fce0c443fc4aed8bfa13a42638aec98f72cac1888af0886310c42504c7989da1bf42bf41a182b2068263ac0311b9531c642b885d06222162636c3eb08cd31962398dee98c316bc17d8c5b89b6005a62ac5b91b621782317c4dd06ee150206fc00f05f2302412d80de8bf313142fe85510bf1095612a8dbc8c2711bc1ee84028273184c25940898272026404441fb83f639743174c51823e04646114c4f89e231362d48418988f07e46d545038aa2140a337c46f0cdd30fe26784f297f316a421e46a18d422fe2615c4c509cd307e60f8cb7023a30aa60fc11f0232307a1e6c3e9079930e62dc85e0986f0de42a04c2d85a237b2614c17509d9308623a84ae983b11b43884c1987b6100a350c1bb18011a56267851286e316a42d6816a81bf104c06f431586e20c5434a86a0982b1d7c608c2a30e91302e17c837c98130fcc603c3070b5d300e09680e0947b28f4395c0c904721caa5ffc53d17fb0c1c1bf4133892a112c25c83e9026610e25fbc493169f0b7c2f74a3d8b7a16fc51e82df169d2fc638286e50a692d3e2de85bb169e2f9e2b785ec8d7b1b9435e4be3811a0eaa5efc36d0a692f763d28757018a1fca5edc7bf0a361ef25e6c5630bd52f2e2dd85ce978b0fa42d74bc386960d9a5d5c4c709cd2ea62dc85ce909b1344686873184661502394c37907591c9e26784f0873b019438286a507391c9626385010a691c8e236848708b51c862a684c90a691c7e18d832d002d1c6e0058e788e2f00ec03e46fd8da21bda360c4750b6a096416a81688d7313142d98dbc8d570bcc70a44ad878a12b2354c613095d1a761e784c08d371bf434cc6b308051a461b78da88d1f152c2f146738da619ca343c44b06051a16625820f1a59049e2ed8641024d19fe26384e88cf30dbc22d466f87ba1012336c4c703f20dbc29d466b87d611aa330c3c10cbf1c142ff857c8cbb07e415b85370dca19fa32dc6f90e09196638286d309cd19563728536827f04fc29b46519c76178a0b4c5d702d118e631c86378c6e31b408e8c288c7318e465a464f8d060aca325ccd719fa046c62446018c021012323c5ff0e09191614284028c8716c42e7870d0c771b3c365859d09d118e6630811f183918de08c811b182118d608e8c2e8c6717442aa86cb0e5a18b20b4c1f90e0e19ec158416782ce05a42d746318d761b14257462f80ba187a316c5c10bc518a600986071b5e036a313c62718020724699462783ba070c0ed8bf88c4b1ca438546218686005a0ffc3f103fd186e26384ea8c3315fc2ff87128c2b0dbc61046138d921c72044c0470111183e02080168c1b056c10781fa8c171254170460789b216ba302c1f90a9e354a2fec4c509d117ee1ed8443080917e628286d90d9917de25785f58d921cc22d3c2d30ddd156e1f8846681c302ac08640dd81c2002c06e45598a9e178a2a4c323083514e61f58df08a5f0fac209450189ce1b4437444fd8e0a17fc2c144e587d61052265c37900d112de391839a885b0c8c20c44178d5e1b3c27385a308050f9e228841487bf0fac20c43cd865e10621dfc7070dc614e21dec18d04fd0eee194833d87d2105a19dc32908350c3638286e50a750c0e1f484148603096c13f42f58dc6198a177c37908d50bb62408dec85af114420942b5865e13da157c48108cd0a2622084b8850f1014142c6b30e390a0e268854084f70b4415a421f86f21192100c4d309e107fe084846683fb0ca427841a5864a0eba0d1c6410bb5065e069841882f71354269801682f30fac232414d87a61612049c46f0125050618583a4827f1b94382413d88a212e2099c34d082504c633d863a8257134427941059c92173a081c701073104062af858481ff095c15b40e580be017404d40c78e1e1ba2053c14b0249026e263853a81270f74230408d87020e1417c83ae8117183c34c408789ae1502042c3f108c9020e058810c810302dc12e810c80ff16bc0b0801709a60672034c3f109221192033c0ab02560432024c091004e0e4c0354045821a044405c8464803f113c25c401989be3a6a004c4e10b5d001e22784950971001618183010b5d000e16380da8003001c0048001000a000c5fe8093011633c461c80191ab608ac0df815918f600746a7828302820682001c005000201fc0408009000e007c678808d013630e46ac8003011a04cc61c400399e2331c5e18bc5009231ec0bd80a30232346c0ac8029000618843198e170bea3a4c08183e7037a05640d081a30996096414182890b4e0ac200fc0050002020c00480071d2a30e40488d59055e39ec1ad83551a3635546ab8d5f02b213fc177869b034500160008009000e0014049808b003e32e4610804500323192022c1c90456335400e828302823802010c28b0142380431780e4803f0004002808b0012001c00f80210456311a010c1c903fd007e0028009000e0724115801f0002)) (q (ReplayFast.packedGroup 6 0x18c72982ab1466394c1b682a316460e6423f85b702490e6614d8a1c8557040c38080631ca6265c14f89cc80c7040c1618e5300c60aac1cc829b11090e661b68e5305860a8c4708399053621e21ccc47b1cd50aae2da82c306da2194438886f08f626f2031c1031ca60b0403182ab018a11f41b6839907360a6c4ad85a180ca16821cdc29b144d0e6614d8a5285570b0408180631ca60db415182aa872f152c2c242ab88fa16d469b812597e2152c2f54063979a0db4031847d136e25344fa89fb06220194262839b0d461b44273851b1405018e72982ab06da018c23e89bb1cd627da031c47d132a018c69741038586040c09283970206049423f89ab05462b0a092c2c308f611f443282c308fa11ec15188aa82070b0c0928103072f219c15188ba82071c041608125020625dc55f8065166627241b68b1f02ea17442db85db0e3a19a435382190cee0e62081c701024a0b041b68e2f072e040c2db836d0ba625ec38e86a70bb619a4591817517e2152c5618065073234fc10c41038ba6251c4d589c500ca16cc5f8871d0a961a9c0814397854616c42e989471356273c4e2806517e21c742a585550d4e271c1cc83c10b1208a428a4125858638bc16081250cea0e5c45388ef10be168c38088dc8b4705d418888ed0ba216d438e87030d661b4427585a31182100a1cbc70105820b0c092867505460e5c2e9836d11560c1c47043978b6a0db442b885d18e20e5a33ac8510e0221c439d836d10ca21bc183c3110b6a1c7438189a70d4e1b441cd820f18a1049638082c1024a0c1c15180c506da263c57a8065171616862da8175062219d41cd82750d4a1684382496b860a301a183c36d0e761c0425b41258e020492093c7050dca0efa092c12505820a8c4b585d3060e019473f8126860f16d42e987050dca38bc1b68af9077e2bac5f8854b06fe0c1c2878af092d70db44b589851cd716d44de4b3f888a112459f49bd86220e5a092c1250e0337641bf43bf8992155429a43978ba61c745f886a70a960e5a092c3bf0582174c1b681250ba616d438e8bf10d4e152c4dd8311072f1c041cb468f8d1e1612031c5b500c6269a1dfc2c1077d1c661ea85848c1b381429a43bf86da0efc2e982ab024a26f4031c311098e174c2da871d0e061a9c368839b18a2139c032806302b618342948718937b174c092836d1c5e16d44de8e6b17e2152c28a894b8452161a092c5b506da26cc4a580650bb61c7432086a707320f040928e7f81ee39fa092c0a7024a27a40a284bc877f174c2da89a7077e176c38e89b31296152c33486a700ca08541cc8d3f847634fa743c2c310cd3a163688c508cef08ec33b4e83858621c2740cdb7042d12de2da84b69cff119c182837e896f25344fa89b70622019425b48a1914239fc44e8477116139fe23c847f1571228623d847508fa228273ec8bb08fe2b0a715ce7d1c56273273ec2a31bed19ce33982749cf70a6c5264e7984760baa735c9b3136a15545f84e63860e1382730c3c10971268615189a0932b0a7c4ca4e5f81ee156a72ec71f09e1396e1fc810b08cd23062208445118239661f884388cef0f042c646758cea19dc35985db0b3e1022729c2db0bdd3926127858c850b0a142054e47829638d624586a89c5f0bfc1bf4e2d86c200d41b44e2b853628d222fc0f708bd38a64e08997138627344e7848705a61c22713c2a316bd38962a58bf09aaf21cc6ab89e69c47174c2638e1f9ba613a270ec2390b152fc62e984c717e1386e0a5881c9b9b033400b40c78e42031c6e64e19898613c2666c01701b2333270bc14b0eb51b1e25786c70b9d384e1518b8a9c230cc40cb4e0f8b6216cc4fb406780ce12ea706ce0d015610b2706c32301b21062705c2a11281382614f8a529c070fcc00b4e018b8a0b4c2f14df7853e265a6f7c29f133137a60d985149bbb0b6c2f94cc7837a14122c9c4090b231acc36a4461998e16442c9853b0d7a1182663c707061a1ad46634dd9860e0be4278409381fa024a6e6c51f1795372e19287269b7f0c9427c4db9831213ca4cdc29f133536ce292857e9b63113c21c4d91888210e26c7cba516d636362e88d769b17068c0944d87898a146432c4d81831213e26bcc285081135de6df8d5e9aeb17042a885e09ae72cbc2a88b269ae3153c2aa8b2895f7121c2458afa9adb03143b04d618a9e15544fe4d5f87ba1c8a6aec3f50b5d356e2478b409ab30fd4076843e94670a6c5194d57890e052c3544d5585462092361c6b50d85354e1e883ae9a9f0f4c0464d479d020baa6a1c54d165935061688aa0984317942fa8c209a7f0f042c54d3d9686346a69dc54f0de134e61518d378536295a69ac6e50e5e178a698c9f71a5f0a7c4ce4d2b87a20c941b24d238b6216d44e64d1b8aa218b268bc2a316310c362e9830c9a1f052c09c4d0785462cc267dc5d10d961c345d44cf58e1a173a678c5b3134d0d4e1a9851499d7280c4d0c29f13411fb622387ec8247052c0914ce7864e0eba66fc7ad053e1e5a4d3c5d3098e0c32093c5b5018a049a4d1c5d70ba6269a39ec29f13450efe2e983be8e7717442e98a048bf311243d6439d88fe0e72281c5190bf1050e2e085028043050c01047378122343a027c091009d0dce1dc83728bf711b46e640e58a3217f202ec4750bf5016666f805900ba1cf439b80e50e75) (ReplayFast.packedGroup 6 0x174c1b6857316c62e4c5ba88e108da121c0a587070d521ad422087231b520f6421c8b4c855723041558383060a003c0098015003e0b0c66642ab854616c446085d3003e0db41c382ab058615cc4c787070d6a17c44ef89e91b52055c4e94501898e0efc28d850085570b0c15188c1070e16c457485d306da15cc4c782ab0b62263c38386b513be27e443789e9090e1c8c6d4814b07b2274c6c886a8931f263c436847313b9263e236847910d525de4bb846d08ee2b624bbcae508e22d824b8c4e912db36ec2e7495b84c62f12082c5b1020917c65f8854b0be125361858418814f019405348fd89aa060c27948dd88ee2342461c5b90b762bca460c01f18da0fac2338e5b11820c8c70683d1083200dc1d748c186fe00540078ccc916322c4455847711ad22c623f847915c51b5636a847708f2228a36acadb08fe233a352c6a515ca11fc46c46a588ee11e445646998d3226c423f886c8d3311dc23c886488bf0fac0208059807a106200fc01f00b22cc402c801f05462722144c555077e3814316425584aa11b423988b084ab2c1c23c88ae80b3007c3fd82a300b1023613182bc80b301641c3801f139a02347298df6811b01642b9801f138601644e089cf090e27342dc846d1a46174c1b689c50e22269c714871d059607dc13186bf08be0af2031c3bf1c0a21c200fc0590ae60164160801f0512023425e401f80b2007c5e68e5300c61a9467585b51c261a645cb8a6116d613142e485d507ba095234cc01f00c6394c4d0406380b20e1c03145df8d321b521ccc3dd07b62cf2031c06300b215ca031c39900b2007c72985b506da17c42a582c300c6168623e85de8733016400f85a1073216d41b68e25003e17c616e85f08b43394c698401f80b2007c1c3c28905820e1a00fc0590b42007c1b688c10586174435285b511a635dc46348c1858623ba352c46f08ea2d7233ac3110c89177e23784751185168616085df00b219d4352408d870a16840464875849e39ba25fc145097d177e02c85730bbd21c62aa85c10bc121761ee86448eb70c4420b473b836632fa2efc01f00b22ba41b6885d0e761d6c2ef485f84e236f23adc46f0ba616d415187070d6a357c16188d68bbf2ba41b685df08ea389a2efc5b505461d6c5f885df0a9615545b3829b0a2a06cc522473b8732217c2e9873b058621b242fc3990b6a277c4ee89e7089233ec5f8851b0a520a7c2a589e111fa37a44cc485d90ba0a8c16188f290bb0b0c43a473b8b6a35da2efc2a112510e66237847513b90e5e237847b08ea2b3200fc0590ae6007a144c3d30701007e1cc805905820a2400f43878bbe0e02144c47d018a0e1c2e885b506da0a8c4c78b8b16d60e5c1ee87031b1e2bd43588b7d051210121c3c2a31749007e23e85b506da278c39d8a05070e0f7438386b51abe116c4f5848f07a6007c4eb44b78892291a1ccc0590ae612dc35282c100b20e6433a847d0b6a0db4155836d0eb7174c2da8b751aee2d8a1ccc4b70d4a0e645c9473f82ea388a25bc2a3096d1a9602c83808ceb0f4c2efc3851a9e168425e439986da0e622d0c00f1ca112de23e85b500b20db425b82ab0701155e2d5850e896f174c23e85b500b20db425b87030e0e1ac435a85570ae737641c2455788fa045c4ef89f907ba357c4f483d3097211045ee8404896f174c23e85b515d20db41c183051bb21c1c4ef89f913661ad41ee8dc31abe123c4f48db113a512362a5858887970f542c44397818a11f42d0438788fa1cec25b430788f6174c18342f58916178202cc0590483159c2f5407f88ea21fa031cbf11a71016617a80591d0e0a8c16188ba80b3018c72d82c100fe018c353836d0582018c17a86a50eb6090468385b700b20e1c22085d1022e1c1436982a3164605d430d830b07a20e5a1c3c44112e625dc4bd897117e2111c2aa896d0cea25d202cc3870ae60164120c4791a2d0166683885d0b6e174402c871d0d920a8c591873f16322fc40a584af0aae04e424685df079609046a3485d854625ea3adc9c9138a270c4e68d2308f2052c5f88555138e1d6c2208447137e19d61f886748eb7152c2e8871d0d92176c34684b30d520f042ef87019cf21622352c9cf16662c9458d85b708f20aaa17ac2c100c60bd472d807e8d47098c14a45a38916308203fc32507a213c42d5807e872f0ebc718836a80ff0c941d784f109f216a401c807e85eb168c03182c10d461a94161836d0eae1d6c1e984c710e61d1c0ba839705e919162da86448d4b1a8c2d186a5058623b2352c6a30b46018c160870105860db443988610d4a214623a88d68d4b05d42e985b50d491c0616188e08113028404446a58e0a1b4c1e882f48d470a8c2d18e830b46018c1b686a30d4a1a9e1e98dd085eb131c30d830b075e16142c680610a9608ec29a82f504310e5e36686e3072e14d2352c5b5058621b423a82aa8d470b0c43745a380c6168c71e80630b460db435183991a6e0db41cc80c50ba611f42da836d0e06176c38286b10c821b941508b93077e24dc5c386a503660f4c2c6822b197d1a9623e8b7500ba048c72f8b4c8d47018c15185a285130f4c14445a38b461ea233bc3d3097119d61a384388b470db41cc87a48737052c3d1439988fa16d4155cbf10a96040e1e8858480c7040c72982c30e02018c155887b0536219a155c1030e02)))) (q (q (ReplayFast.packedGroup 6 0x2a462e88a90956317445584e0f8b6e383a314c0150c51037e18280de9dbb00cc6f54edb8b661b2a142c5b5050918ee2d9863a9db311c43814ed789e223f438f4ed584860baa70cc493097912be0a58479095d09c638186b1080a1914138830b1c3236f24e6c26704ca133c711871f139a3a9a312c62517513b4e07682949da33a9c6ae4e8f83ce0a522c4c24d0aca1622199c333140535a612685610b110c86269832109e126de7478d6905d233f24cdc9b713352176237885c9d9f03b41494ecd8b560a4a73dc5b91cf52d7e24084ba95fb0b443d8411587d60fbc08a4995932a2bf45af4e8589aa13ca64ecc9d1d0927d64fa876585461d92765c16916a93b2612d860684f707e413d4d498ac21cdc2c5421383f2084a692c4910ab534761b782889563175c2e98ab0952317542eb8a90987715742a14c3398663524620820f1a4930ce619820b042230ea619cc33041a34724a9c2d305a2254a763c2d105653b16240855a9d0f041c7434ec387e216ba39bc227045a150a013c0270e6d3b0617c801681cf02840734e9381e20a5262acebb1aba3152377cde50dde3a4a691c5b71a4539ee64e8e7a9d7f2ad41668a649d7b15841414ebb84b616ba75cc2a70efd3ade1fc81071d6b0dfc235408980be0ee40444eb39d4e16ba758c2d115013abe14a8ead816a16ba755c2d10c65032e06580169d53097c13080169d4f0994753442b885616ba753c267002d2bf62458b3c95f72bec57e4ea589021192751caaf0aaa2aa2750c3f504ce16ba74fcdaf002e033420a4e9d8bce18b45b3848716f13a6e21c85ad05213a664208e9785461eba74ac449141d3a4e2e08a5c948b2a3c6d58a449d1f0b8c1728cf6960f0b343ed4afd95fa123c58347ff8ffe203c24788009d1b206c241880c93eb27d43d64765854e1d9214ec7c5053a1df26bbcd7714691d9e14f82a70ecd286616982d11431189e31381e103ba072c5fa40ad815a02bc2d74e538b72394a0a9c267052104d60a981349d130b4468d4e8787f2119a742c5bb16a523ee15188fa9d070fdc1bf48078fee111440347898f0e11143c4412f8a7204ba5abc3dd08de2d12077c0ef08790e9e2dc85bd16ad04be19183cf1be2106c1f684c1025e0e141d34e7f903211c43f44e7b8b822d4273cc4c70a69287e237847b143d1a3e2dc872d0d1d39ae1a3844f06cd38362278e0c9cbf0a8c4e546198a9e18645d44e5b889e39c20ffc49103fd2d165a287069ca7170c2e28a3e9c97392c23784711585392e586847b15ad36d628c854d1b511af635e8db49c7b111c4014aff888e2bfa339c1750ce6186a4e4c5d308e22722714c5af18b7136462d4b478646392a35bc445168d109e35b84269c4f169422e4def8a9e37ba181c44d060538960c0818b002d388e0d984d9068a144a709c29f0f711cf6151873c939f0a8c4e7429b94160a6c5324e0d868e0d82702c3f30c0d267614f82a3133937f62928d079a0e369a6fbce7b13dd37be2928da89bb30a8c6f74dbb8ac636c611585869b5316cc36587071c461bd4371857f0416345a04ec09d0af237f265ac5b30ba632d26c8c5cf1b7619fa6c7c445100135de14f87fa9aaf0d1c28a4d4f89021c422fbc5f71bc934fe68b8e050bcd34e61a38de89a6f0f1409c4d358a9e345a698c5c50e211ffe243848b0ffd34be69a8d17898e14da10bc175042e341e666867e99d717043884cdf8ba6374c5d54ccd8cd21b5a32ac705098e1952335c6bd0a690426084866a996b3a143814005800a0d2a638c5b31c45127624e843a98db0c2c2784c5587e63712610c36d1be9301e2298bc296db063427a4b6b87e616ba0a0c36d02812d36121865a968b1ad422e4b1f891635d257ac36f0e412bce121857e95cb11ec5704ae3864a0e9256dc47708ea26aa56cc6cb0e5a1782566c6cb0e5a179a55cc34706d1298626784f494a712042f74a33868e144a1cbc39714651bae1ee86ea946728cc23b846d156d28ce55c8471160d289e2cc8644940b133c2d748c78ba6231a501c18f09f123ee14f82a711f527f62df85bb146127ee11f821293f311d42378b5e93ef16ec59649f585421df24eec9dd19bd27ae2368b0c93d316e42df85bb14bd279e264854d0a6d278e2ea85d313c527860d8851293bf1e8c223879e84d714ac29189fc84d309a4135801693bb0a8c14d87c493af17542e98b6a93a70e141d649cd831e13d24e4c7070d6a36d2256c477095927161f48cb4938306cc2678510937b154428f857c936f0a8c73d49b386521c9a4d3c48b088e3152463c5d10baa2db2460c1ab052121762ea885c8e470ebc71883648be311e423b88a68ae70be41c1438785ca1c42155c47908da231a00fc01f0f52007c71e412388f2048a00fc8c1070e007a092c12508e211b4571412596be11dc56b401f91820e0415588c106da007c4f389ef08da17c42b98e0f024a27da2f8c2ab003e27bc46085d30586279c505848708da2ba41b685731c1e355c38384410d6a36a422d89db07b210e200fc8c10556007c161857306da394c46b8d370b6e17c200fc2c3003d0e7e26d85ae803f007c15588c10e460e7c1f68384873f0db446b85b717e2152c4d3839f0b09269e20c83851333004c00780d8932f37ec1d74995891e121c5a248d790de2d7c23988d690df11b423c88ca8e4716dc15588c115d2) (q (ReplayFast.packedGroup 6 0x3a762f185b91d393ca63d282a310593c9e55582cd14bd296652c82cd1545285e16982d11429257616982d1142d10a621485ae92a7254c4ae82cd12cd2c1e5838f2595fa1f1a75fc25b0525286650c8ebe9e470a7c52c4e9594320b440e682d31d29141e2628506946f28dc3fe4f219d4e0a4a546c5d50bae2a3278fc51b02093c763f48f1b85461e6a777cc7b170d35b6217829297eb15747774a379ada1eba0e6c2d105a6284a0e3c77302961d120e0c0b7021906fe0df81c1039a071c0df81c1039a2fb20ecca37059a2a0a0e0c1bf03a607640e08bf4838f071c5f44f198e6e3c5e2b085869e2b11f423f8abc9e27052c6324f11869a13c26d5c32909f134de23b8d3689670f14259493780ca0314094427187b609c231ac635126d32ce19489c48677114419d4c6b86162712335c36f0cd6116a5f8c5b317e1309e1688650984b06cc0f94c1f88a237c25ecc67b1b55077e6358c27023a32ca0e6c1cd03be076468a46ab876e1aaa07dc0f901f638525ebc11d184924d660f893497ab2f5c7888bd504162f62788c20d041e2fb2687c4791a1d3c3e1f4844b08792fee0d9851317d716ac1484bd797ae2fac1088bfa9e17135c7854f0d8ba611fc36548919e1a224423a888c9e1b11e423e8a789e0b004c1fb8ed1821a11aa746c96d1755214642888ba9aab11e423a88b2911f223c239846f1119223e447847d14ed2d865b08a8908f2223a5b0c47308da22425aec8cd08f22d82155c2ab11a611cc5ae4d198b62147c32d4d0788f21b2a666c311175532e610c8ccd09d52006227849109711ffe0cf85048c3b0a8c3d240e98a3620ca050c0a101d10e8e1d1861c8cb3131432c47e18892207a39fc44910451a262b385868ce709340d781f28b8b1ffc746882685ab17142e882d50ca1198e3c580650fc1118e26b85690a850ffe0fc8d0681ff03fc4124217860a118c1c240ff81fe208415187a3053e1eec15f82170f9d09a60568016842f175c26b825b0b5e15a40438d19103a16cc2f5848108c6203c24c82c7178a1d5478287f082430a547578bc501e103fe78380ff058a1e2a07fcd19103a174c76888230a4a16cc07f830b02421cfc36587a30dea0afc3e781f919e20db46d683c107120e943f0412181fe0c2c68c881d098e3b4441185250ce61f3c0fc82171972166c2df85bd0f76200413486cd0cc61a24274817302ea1dcc3d181b304b60b1c14887550596090c76a8121042909a633d86e304d1085e185853108820ffc3f8852f0826106c4078d5507da11cc3f0875513a6035403082170f4532e61858d19103a131c76888230a4a173c38687130dce17fc29d836d071a1f841d283c11b5919ce68c881d1da2208c29282c30eaa11cc23e880f0fe214bc22086731b2205d415f87a28ce716fc2de87bb10020b6c24b85ee81ff346440e84c71da2208c29285b3175624ec36686d30cf61b8c38980ff0882173c153859b0b7e16f43b987bb100209a43e7845985b61cea134c1f9056e14ec07b8459194e203a07fcd19103a3b44411852517561b4c38986cd0dc619ec26382690f9e07e429d836d1e1e1d5465c87f10ce63c44297841b101e035422c80ff0f4519ce2d68253082a02f406a86730f4532e668c881d1da2208c292846f101e3b8c4008f0d19713c467888d5506461f82788c2fb0b5e105426d803f1d3d3c3e08b847308fa203c3f88f0987d61054630c0e108d509a6161875508fe11cc23e87e1101e1fc41f5852f082a0c7419882691e12318220bc41719e93c366c788249e1715a42874f09819e3c1e15187a29e0700dc03e4ed19be60b7c412829f0f7534664128d19054e1dca6aac47108f6203c1f587f09a67064461f4d199aaa3bd43d14bf3939a0a42350c32f082507467688016838b15a428841bf837e1a845f941bf83a207140df8d2683a334640e88d3298df114419b497991ea091c4bc4c698a4a236a61cc4871871109e2e184271bc900be017807898c70ab429987d498bf1a1c2258c3b807e104a212cc1907b6109233cc3e10cf1306e26b8c3a982f02ac057846698271d7c607c29f0e95075e08f81191835072e71c8840837b06f40ee81d7039634520decc0f037a073c6994c0f9a4e070c68c493d8b6a11f4365493b8a4a337a49ac935182524ce4998c0e926f305c633811b18e524d6637811b18c524ce62f811b18d11476499851d126e250428c893c92673c0c49d89350a3e24ca782c0fd16ad24ee28d852512753c0e29185290a562e1228ec51d171e14845c3451d8a3a149c5cd42bb8576011219fc2f3076e0cfa780c25905653bfe3d1879f09161eba058c0b101e10bfe17f834a8ec3209c0a587608a0f146c2834efd8926119a73bc0411cee067277dc4790d513be62408ef787aa04f20f7c35103dd3bd60c68c3e9de71494778c5b30c86165c2ca8e1e97fb16a45fe846a8f0f1e2c22487869b671e243ca46fd8aa2039437e8db29ddf135c2884eed9b5e104a775c62d0dbe1cba774c37b08c93b9e12d82909c73346c71c80e49dcb01047604ee3892e0212340c68108b919562d9865480ef0e8403b800f06f936e62688db89dc3157c2c34edf8abe150a529c2cb14a531360fc853a8ca7095c159460188f619122d0c6010b9d068662684f68337066c162819882b3056432981a08a071704281407380e60eb212ac5a104a9) (ReplayFast.packedGroup 6 0x46440a8cf31a2614cc68440a598e6319c62e8c81192a323c02d8137014a02641dc80ea80430b24098801b0bba15e42278021013f053c26040898e9a1e62010c2c1013a0b2408882c501ba10746e3863500ee086c11182210746008411b85450112319c6438c95191e318c63e4089808e046467e8d0919e6318c68940479976326c66e8ccf01123392010c09f008e326c66b8cc91982333c66281bb0041011e02d81190146327c67e8d0919d233dc6818ced008e0bc4014828b0376056204fcc73190e0b9c640401b889e0b2407c858b0af2113c04e841d05920b1416084950222342c26087430bea206c07e801b009a037451b8c66809b0fa4209401b82920d6c1d18be50c6a308c00d803f01b2027c0548c9b0df6375c30482a1009917d63a1844f1a160b0404e82c9022212542bc85f519751d0e16084950fb517d607e881a8b170b1409884950f5d04c622781308af30b241628c1482630b2407c409d813a113c09844bb8ff61d7c06287ac82630274164849101f3053c25d409d813a3ddc1628e98813b0fc47ba846709020b0416482c5041221b42bc858b104a110427280bd07e23dbc054843d182a1f6423c82d1013a32cc1a38e0f19d627fa04ec2d1029611e42e885b702623abc5668de70542016c07c87350139162e2e883f108ce120416082c9058a26a416885f50b1615e41648157116117d62c785b71bca27bc2fa88728b17174441286cb0d8a12bc3af457987e2119c16082c50592120410488250fb2348c2e888510b360b44566875f0a96016c4288d23029603e46f38f6b078208ec2bc858b1c161d0c0dc809c90db16c42e883f11eea119c24082c105923ddc16282a31df6269439686cb10da3b1a77dc2a30ba20fc47ba846709020b0416482c50f3230b4168872d0e1221b434c847902ae219a763c69902ae270a2cdc2d10ba21c1c388867b0b363b1a4d4ca97113226a40a58efa9eeb3de416482c11ee93dfe23b847f11a93df61668f009ef722f423c8b1a9ef30b144ee488b85a20b344454f77892e0912436c5b50d9624f423a886c9df716dc77d4de38382378c086460d8c1a179a72ec5ab04ce3972705ce0b140d3dd604181c11e95385e5bc8b7d10e22e025a7c497169d169e2fa85a68e9b1d3406287c8994f0fc424b8ca7010610ea285c50b052901c603880d89043385c4104f739046052c3ae4a5996fe052c47849f197fe11924d2c9a5185a27c22adc0830ab5285e50b8a588263048c09886529eab34942488066855f03dc157465385a2194a05bc0b7022529062df85b914812dc64ca8b709e0b17047aa42f58b860bd26ddc3751e0919e623886788a0f16ec283412f88a204ba1d9cdbb1be5014e1d98052838b135c0e243bb889a0eea73dc5dd1cf5317e1f48c5e8d3716d434d4eaf8b6e351a230c5d508c11bbe6f686ee9bdf099c7574da98ba636a21dac5d11bdd02761da809c9b6b174c6da4c9d8b7232727b8c767053937ae01e8dea9edf036406e803f0a5d2b8e1e78ae29edb08d46f94f6b8bae351a20bc4770622112420b4f6986da0e92636c3d90b5231b42014f3388ea3cca259c477096516462628b190a32164461a4e9b8672067c74d4f67865e373619084f10b52135420c8e111b9917d62fa84ae9ecb19ec7804f1f8b763c7a04ac36b012a0da27b1c4cf0d2a08dc2874f618b6a0a1a7afc4c309cd33ee2d88cfa9ebb11cc07e8b448df30b8c37c4f5b831236fa3adc47b0eb53d661f5845f1a0937e613e80dc9737090c28f85511bf235d239ec73d173615545d0473d8a9e15445cb429b8e7a0a6a7abcb9f174e15345d24f55899215542824db780ca11fc6db82189ea715a40434225846608927a8c3d508a53d3e1bc8c6107f2036c01f80370e511cc639885469e9b10f405480ee84eb095c13a4f4b9c0e0a4a69ecd3d0d993d261b786bd0a69389e2a88e269e8f131461a4c5584b631527a2c49707e2087a252c4a51ae9168e22185a29633110c58c4f4385a21792713cdf90bcd1aee2d5826704ca3972310c3eb06f2318420c4439887610e40768620856737b4396867d0d76389c1594f41801a004406d4f3f8eb21fd406287a68d57175c3654245848a17ba02fc05f0d553cf60fc89e69e7713cc28e4f398e0616742734e03815e380a72ac0e11ca931960d18c649e6f0fe41fb8dc49bef3aa42d7499b933637da318c46d090e18c422e4f35932a2e02317c015040e08cc3174f3388920412792c0110016066276bc17b09e9310e1e2857c987b157c2f64689849a1a22501ced711fa05ec38f8a02986b0c4427347e18b32165423e828684231f843fa420b8422310c61a820b1879363e1e783ae9b172cec2458b5a8fdb1fb441287fb0886202a3f6c7ed1b1e1fc23f6c4490fd92ebe2d68292975b2eb45d78d8a855b0c2c746428981ee0ab4235836d05113a06032847f1d01352e20a835908312c661ed831108f6100a4fcc3790a8d2146428847d08f22c624f5c9f913d62c621d6c07507592d5e2ea85b516ad347e4ca85e0960f3c941698b06842308446a5820f1a4d0846108820d1a3d00ee01d8ec09c83057c307415d9c820572798c4d109ed3cbe05b80b90a153cb623383848a17142c2d74ead8a1216ba15ec22f057902ce0598eac8c1f0bec307419b82be066a546c5d315191d463a8875508921d7a795c05506d5))) (q (q (ReplayFast.packedGroup 6 0x96415851f0a56173463385b119422dcc3a0873311b632942e984790e0e1c14371866713e60a8c0a58d0f058a15ec2ba83c3078e260c6a381f904260b3c10a85370c3e0094266864902f9319e415852b0eea20ac28f861d04b620a426b8c63836628cc62ecdef1d2528ce0d98a3288c706ac0c081f0838b07141178462919f355423e88ce9097237c295884a93e70a8c4f94c4f88fa3d8261bce030b5d0fce1f98e28984702ac06d439d878a0e72026c44b00990826248820896bf11045af4c1d83f234ba608c48718392fb60fc8d3482b305641bf416782ce081a5f3c14b17cb01945d6421d843a30f25e6c49917991af607e83e10d792f86307827e8d7b1af4336421d846208725eec3e91c512ebe180818b03022e9e6d7841480cf0fac2728efd0926019a084c37902112dae16f8be6968b06ac00b4ae185b60322566c4dd16d529060588292946f124c10f49f9821a0fe46f1446989263bf474184688abf157c3c84045808a11a24f7c1f919e1177e23d8311082e165c2cc85df09cd1d6e3ad8cf4935305b44d2c0bd060126662d58c3d04623b7a4c8c3d309822f8c728815b001e0e122a9c5530cfd263e07e8f6492db199c3698da709d207dc2618542923f01841b683a8915707e46d3474d82da09fa36bc1b30389154e2a986d6843b08743a68ede8e4b0dbc392488b9dc208ac61e48779e16376c7a9487386f2399a15dc37913f20aec234486d87563ba400b481b892616a4232853d0f21205600c85ae8f5f0a8c3d4428b89260a2c3c8c4930bd50b7616e856d0bd91d3626e837c8e8711cc5a244238baa3702068c31d0825012621180488197034406540b3816603c22d0c5950b3e168239ec3db1ec11bee4b684ec8dd7153457946c38b5a1062340c18d025519ae2ea8ed88beb11f42fa463183862fb230bc54d0af9182e23986aa8c1330dc2d4821e8beb111460c459b898a1464273442d87d610b22c5c5b31b0d15e61978c4e844308842be45538cd2084a242cb5b0c262c4a123c2e519f108f611e824713210f262d985b516450ec62de8a4080d70ec41c583c90c2e01aa1a0c341117110f6228841a886f36bc20c41d196d607421dbc5af07570fe41fb801683bf18e4171863905ca077a182c3051d910e8e1a28f2f002d0e3601981e700ad0e262f684a08683227c23f8ac085e71114224891e85730a9c3a242b59282090c47c42b3815203c2150c47109921534335428f87aa0d82145c2390bdd09a62e986cf0dce1b2c5d5838d0e41093e2e885d7156908961178542844708bc1188290811711143fc40539efe22a423c8ae08093014c045804883830ae40e0405b80b6222c44d4221871214d210dc01f02f108360188268806b00d419b420987e210ea0fdce7d08fa11ec45540c58eba03143d5411d8f6a1f1422287b681470fac1fc80da811f2e7c5d385191725008e011808f041a028c08e879083771cf47ab419387a6056a0bfc5ab0a21056e1d58e69074905664cc8cd482930f8407e8f48826f124c2f7413187de0362038c3ef00e103ee35085a90569008612780210b0d030e2d986aa813b16cc66f4021859206246c080fb0b19006e16280210f5a0b0400d82c5017d006e010809d103215e4164809d0036008406188250296175c2db88d718c9030e01082c9058a04dc25d40a185923052010c2a30142006c04e82c50592263c01085b105821e643d087a30bae052c63240a1858a0b24608402180360b2416282a3026e02640108c1481331e8c224879c8043006c16282a3073604dc04e82c50262008404e82c505461e8409b82a3058a1e7406183dd02b20a9c7bc8137058a006c151829f013a0b2416081550f4627d40a486310902121474b85ef022232ec050860300a22f841ab835f06ba356472480990f5614945ee40a1883a1a5c31580a1192e10bc1478cb7068232ba0acc01b013a0b241608155022232f20a4c6eb0d8612ba0a3cea7002e137c5e24137817a0c0a098c2c1058a328a03bc48700ed03ee1d18224814b08ac70e4099814a13c200dc01b08820b24162809901f2125474c402181fa008204cc0fb058a0b2404e801b0262110404c848101f1026616881370f5a1e743a487a108fa026209bc2a30ff61d7c40c847d01fa0f743408652826311041f48c5f0d0e0364054843b090204c409b85b7054620643af80fd08e6166a09bc2d10f5a1d2403b87a0826304cc74c40fb858a03ae16080bf99461f62043c56b010d02960bd819309f1022623e80fd07ba022204cc0fd056502263408f0080ef03f423982b280bf10f45d78235034d00a6753802880b7222c43b404b8c16154a023c17f030e005a014ce071e41006e16482c5089e006c0a7804d09820d343438c5f01b202a4787401b8af2113c04e82c9058a0b0410480dd0262044400d84370052319c646805b0096342c260863518e601dc10d822304420e8c09b8c8f18fa31dc6408c8b076e0bcc0ad802d013203ec0fd402985820b2408882c50112008407e8cdb029e0b0416282c90112008407e811101ba130431a80770436088c1108cbb19ba333c6648cc1013200a40ad804b008e1e740a380c100bd011e02580bf028e017a010c7ef018a1e8200dc2c1013a0b2408882c501ba006c2ee8579089e107401082e1046208ac140814f0472130431a80770a8a0294044804701fa) (ReplayFast.packedGroup 6 0x942178a030016032c63e838b016202a403c8134871731f4617842f004a0e2c35d8a030026114c6788c571ad10e2e03e82c718fa00942178a030026032c03e8eb709360e0c35d8c2f08a633c43f6800b0b8a3c746ce838b18af0d6c339438b9b420e2c03c8c5699e71344750407d885e009401085cd004a10bc50186bb00fa063413f85f58152335a03ecc7d185e00942178a0301961aec03e417d8472161a03ec453001601f40aa80130bea05f460a45f588a6228474c8c150ba233c418582a30f3a16c438186b10bea1e7a678c4f91d1e2f0a63ec025085e280c0058013005303b40144ac7889211145634c638b6238ea617c025085e2c1635d84cf18c510be012842f18fa07f221ac22f046e150a217c765058e1d940128b0503220654065807d085e05546788453030a18d421a8cf3185e05f6058817c99e71d14291875899e300943b28b05163706540c286350d761e32582c02514eb31f427946358e3e05ec27844358422148c3b684490ee510be3b282c7004a032c35d8727187e1d9418d8dc51a6626cc38b843508a61fb405cc155099e281405680b90c6a0ae2199ca75088e29e20f3cb1b088e2c12065c6bb064a372c6df83d10196280c1d2833306d60d840f38ed305fd0cce19283d11b7e032c1998d811c8a134c1d780751ece10bc01440cb9c8a135426985a9064a0aa41e88dbf0d7633c46e2819503220ebc745807506d634ac7b383a501962ba42178107017533c619283d11b7e1aec7a58cf1085e0dac74583ae885f10bc2294cf18af23d9c675442f9c8a134c2d480ed085e3b746954ced8eb2052c40f4ceb8152036401e8cdc99cb16ac7a54cdd89f213cc19a817a98fb31f44a5c237129530be12d8f4a97bf37142698c548f1b03b47a54529846a0a4a21ac4cf140a3a8472084350529064e6f080ac80ef05343c68192804b01dc2948025100709347374427884e200a017c717005e0daa3f1c7e30fe927e61ea8dd08fc7111440247d188f62292093c36f024d1e3e3d382c50f1d1e9623a847715791c8e17f87228f1b152c5ef474185be17b22fbc4471009168e4fc8bfc8aeb09342f44077804a14a434480768a133784750448d85be30f203bc48d103a12344178cdd0a1216ec246807710061d04223848b08f2052c3e885f680ef01dc24685750606035430e457580ee12340aa85cd0eae052c15187a5058a11340ab878d0fc6019403d8c2e80ef123440e848d105e12343f9848d00ee15d440185a30e831d043ab45a38296168c3e8c2d10fa101de03b8cdd891a15d203bc48d00ee156e40e84490fe501de246881d0a12123441785bb0a520a8c03b82c70f4901de6aa82a30fa21e943ab82d1029601dc2fb88110902096c2ad8cd7835e0a52284c48d0a1220a2246c48d0a36142466b4cdb86323a7a66bc2a3057e1e9a176c2cb05d9123628d8509103e146c28488370b9a142428d8025091a335615187a6891b0b1c3ac84790b7217442d8814b0fa60b442464ccf85462752662c2a31401294e1e8868e891b3b6c6a38d0f0e5a08ec1e0848d0bc514a62848cc50a1214a2354c5d70d52294c6a345298a3614a43bb4cc9802a003c0cc4abb88fe2aea648c5c5192113362eb84cc998b1dd429188289983144c06c4cbd87d6318265dcdaf0b5d32de2d483e69943158c2c24c9f89d61b5264dc55d0b09325e26d8c3a992b0fac2d74c8f87aa323a4e4c0fd13912bfe6d78eb292272bfc58849119222111c4894c8f85be127a646cc1b045e2fd2284c1b70a11322e2e28da28a13142401285650a2114260128c7d0a12252a63ecbeb18ef08e46d84629801e18a261dc5a909b21054483c0d7120d29061318cbf14820af2457cf0d0cd622ba289cc3b082910d62d484350a2531ce6f5841898cf0f542c44bfb8f3a11143cf4b7385861e62406c80d088a1ff208bc1b304b6045c148445f86da05e2186c3eb08bd045e1158c250aca16241aa8de8804b045c012852501d1045e01285290a4a1dec32480250a3614944198117004a1494294877a822f0094292880905462dcc0d98117004a14942d887ab04b60b1415f82950f261f5c2eb80f1016602a405a84c309ae09fc41c816d03f23a043f383cf07ce022c3fc847d07b619140a0830c815702ac0894a3d891e30b20a8ca3d074d045e012851b0a4a20cc01285290a4a1dec5b980250a4a2a7408b82a30f560afc0a841978b5a3a9c195819696e700945b985250eb92dce16380250a4a3a4254ec823088e20224f9c1b3059e07c249cc2df019124ae2488e58804b00944154907819e005a46dcc5b0a25009628f80251051109e22287f2804b14ac012877481c7123c1f08291052a0b2c07184268237046c10a461f88fa11bc46240258e82187c012484b88a214e42728f6f015602b426b8bfc8c3f187c0a7822b184a08e46f4835506ae1302012c0250e830b1c30e4649836628cc69c823917d5117e22f8c528c3f06cc14b815317f60d1c07840258aea00922bdc4350b5d15d615f861c8a6f03b471242cf9c4606cc02a8ea70a6d00962d885cd105614ac012884b1256241c23c85d70e3a1b240a58d0f095e15ec2408f6b05960b442f78938804b1d5c16780248a6f0b7c14844cd8ba62a72167c5cd0c3a054671181b304b60b141488295010605441158239184a07b46f48e3106ae38940bec0a90c69)) (q (ReplayFast.packedGroup 6 0x174c27c831b065a3a9c1858425064219141ec85af02f603b4256849710ba1e82300c6010525148e04a8689003902e601281dd012b0a8c01286130d2a025458d802501720cb429180ed02f613ca291c02519ca13ca135c1c70a4633b204ac26b01291a56062801c8c27009426783471d421a540da871f14c231544fa44ad89e6280c6e7834f1ab112165948485095a2af2296c2110a3e10ba212c52d0a3e1092173c2e70c0303b450142e789f2060c72e8292818b0b7c010c5670bd90076012801d018a0a8c1948dc9160a0b9c010433586520cd2010c025003a03141948dc900423a4222dcac908ee11c45a08ca916750cd616b84f907da0bde1f78096832311dc71d82f4818b0a8c00e8025066a04ac0c6845b0a3e03140c889c6818b0cd417b845b0a3e009419a82a906160074095818d054603144ea8a01088a0f6c2e886ac88b7009419a82a906160074095818d00420a8c06289cb141227642e8844507b60c9430089b8866b008422d83350ff2147c3fa433588b6009400e82a3018a184c28f83350f4e1f8c402818d06020b1c1ed80bd189e1d62356c3250c8a11ec4da461388b60094010801d054616c4419883f10721eac0c682bf0c263aac3eb42f7804a00740c8c4d1055206cc34a82f71bde064222dc01d004a270411c801d004a06cc5f940c5804a007401081dd067615c406282a308b6147c19d883710621e9c3c7844f0dc2153c12d818d057e0c04163869704461f4c3ac80ab102607e407e8cca88b7009400e833b018a008415181dd106616c43d586ad031a116a370c777140603b410446ad8ff211bc23e88170eba12447438a028d2f01a4717892a8c271fe423d8dbf0fcd116e22d87070dc620fc41c83bf1b7e0db43f38069024e205a062c025003a00840ee80c5031a156615187ab05cf147c3d340c5804a00740ee833b1b7e031428f82e7084b1e9456e847b16250b9e19a82110b621c1c3828b430bfe20dc2dc87e5103e20c41e28d370a9e15641738580866b17442e98b98818b00946df8021003a0cec2d8845b0a5a10bc0628301017a1c7427c86b30616102c3fc40c58042009400e833b08b60cd426985b1054628244f689cb1b7e14b427c8a030616031475b89e5084a3632062c9cb018a0a12296c52d162e11dc560452d88ea2b9222dc5d10ba62e8a217c73f0ff110964dc87a906de279219dc4d102560aa467988fd1dca1cc20eec4cf1465064661f809791fa063c00b401d804a007404b819103ba0cec194845105ae13e42d683ed17860e341d3c2b30529077604b89b3004906466598024812f008404b81910042080404bc1dd0a561db401080250eca30fc0ca8185012e0774295842f099e13c46e5825b076e109446383a6884b30fc0c284cf032a0edc2788c0b10990e9e0c2825b099e06541db82c7113e0cfe185825b140a0f6432241dd804a00843b28c3f032a061404b84cf09e2372c12d83b7061634cc27d84e3067e05b42d881dd058e20fc3c987e70eba17446db433f874e249c4a189190a5a10bc49183dd08de184c370848f0d5a1a5c21286b5067e116a3bbc325079e2b8c154857995d20d82217c76d088a00ba1ddc90b08fe2112124c47b108506462958523106500760c882490039064600e802501720cb402b409591fe147c480401d8eca009404a8021003a0ca427c819105520eec21782c702da16c42bc852b0a4607745ca88e713122bbc2e98db68af3008400e820087770eec0678bde885f13c42bc85ab07470acc7a542018eee147c3bd4095803a0e8c012876504b60254217820109de3172100c42f08a608045e1442f84b60a540768bde87470254010801d004a1d9412d8f3b04fe135414a80a90e3e13e205cc4f90049025600e842f02be08d405c80250746007411a80b906d60d943b2825b1ada0252217c0b9004200740128f3b09aa08d427c83a3865a0c6c753871f1d9e0256229809485070a0c2958523165211d45bb40b98042009405c832507ad0cd62798024817300740108025017213c42698ce5066a03b46034335804a134c6e2876485070a0c28f892d08ea2452141c92f08ea246205ccdbf07ad007601289b3003900be404852b0edd007601282a5065a015c0128097054a0cb418d8ea7099e317401282a5065a133c18d8021066a025c17984531d660da47538dcb050206d411b8017076e0e8c05680b50936376c6458283005e34cc00e402f804a0a94196831b1d4e06d40108335012e114c1798017085e0b1c6e5802f017110be0128021066a025c2298369046e372c26782a5065a0c6c75381b5076e376c14182f31d66005c05a849b015a322c1d18281003b007471042f3960614ac1798910854b1c9c0124097868e3d8a00ec49b192217146708cad181a368400e8097054a359a1c5cdaf14090cd601284cf1e2206dc34a402193f20082190c2a30f3904d62278ab880f3002c19a807919b9032e239847f15a101e619084f10b5231ca010c025085e23f4501800b00420ca46d7807900fb033420c4079804a008421783291b92280c00588fd1b5e01e4675841880f30094010832909f210bc50189b300261aec4e28079052a0e341a5836480f3008401286bb085e280c00989b306520a4c4e28c9d0596372415480cb06fe323c16c81791562305474c8f1d0b8a11fc6318de480430094217802100fa) (ReplayFast.packedGroup 6 0x2136224844714510a162e98284908b239c28d88de908711cc55b483f803a295428d8a5a8fa31f4423a847d11a11f46589847911691dee3bd8f150fa120e641c886708f6219241cc47d08fe26aa3f7c7ef116e11ec45347ef88fa11fc55f40b981721fba419c449088a274240fca2308fe2202259c14b0965204e40988b908f22c5a409c47508fa23523fbc5a913c11fbe560847f11711f9e226833c8fbb0c8c1d747ab865600f420d47a581b2005c18c84368f27146c30a46b7888a28e20f3c1e708921ada1c6c355071a145208dc11b058a0cfa30ac95d1e4d156603280fd0c29046e08d86890ab1075e49981d717ae32ba291c5230f2510962cc85bf0b7627f42128a248ceb2cfc48944258cea294203ec5bb084901e603c85a900fa05ea309cd8b090e356a08dc6130235073600e81cc823727e408d4793957622ca3bdcf1511690736524851b148d046e2ac81cd02360ca46e4833e8237046c380c01d053e2f6a232c3d102ae0c8c3918b46839b17340e6429b965a11245bd41cd839a0074232829a8af323ac49e8b2c85370afc14d44658ef622842e88579039a046c00e85b1057e38ac4cd87010d961c0c28d872d0d6226745018c6d00260dfc4d088710902121c2328dd88ef707343bd811b003a0afc4ce851b0e030a7c151899e8af315e40e645e3946224f44414579803a0afc47d44a99492112451841cd8b9a0074348879311422ac40e6829f003a16c43658578839b007408d8793095222842d883c1053e2ac4365872d039a18b42aa88851a1e292a0e6c05b1a1e0732254c8a1156216c43c784a9053e343c44144a987822ac42d886cb0e5a1a2c4f4895d0f1e1c442f184a90a961c023c9c11b003a1dec3c98f230a360a7c52f47938f261dee1e8877a8f270074012801d1562046c4f485b10d961cb43c9851b142e178c2aa8e088f270074558811b12ba16c43658a528f1f0a7c524477b834a38dc6df477786560c647544765868e11341f48f4d06051cfe56d89c308f626c21b8c1ad06e11afe16389dc8d370c4434d46ad8b5a09840774691853e1f1a08dc11b0c270b1c19f411b93f2046c19f86910c26007414f852d8a5a11e423f8a208d331a6445e847b11591a6623e847f15891a5614f83ba8d23046c00e868f853e18d63da847d0e95009614f8025145a11e443d461387a20c8c5a383af1c620d9457483df01ae01d2291c47d08f6228a08dc3b302360074609411b82360cfc00e829f0f8e16c400e829f0a461b2c15f83d50af32bf4347411b867e0afc309801d0af20b8414f811b05c60ba40aa87b10f821e0c0fc8cee8c27007419f82bf0476046e2d8829f160e2ac436587070e0a1a2c33d866705d6052c5278a131496255c13d81f9023515e611985868ab300743b3452d90f211dc43f452b8be2234a291c5d10ba6298a1ddc3bb143a11fc43d43bb88fa11ec43c4249877611f412444d59aaa233c58844ad87a20c8c5a385390af1121623f88dc88bf175c2e98aa4884b16f42df8a3a880711c423b8b5a87b3120422f410b82163304272438b853e1f0a1a0c341115211c4464434188fe11cc56a41c1892607042f741598902086a085c10b02b10cfe00e89dc863f231423888a2860b0a7c3de418f88e62b3a0acc3eb02b211aa0c1c5d70ba62ab205cc47d08f622a204aca2b08e2287203fc59f080500be23e847511b1009623e807e803b009400e802f018a0ca404a8dc90172060c0c78559099e388c57f4095803a031404a8025005e36ac4fa825b030a06541c542f385461a6205cc02f1b560092017c02f003a009405c825b031a09fc1638dc9007e036c05482df05250a962eb85d312c50a662d4849313e21e42141c013178502e634a80b90ab1080618f84f0817302e401780250366133c6f78e23012d02e600e89f3005f1a540178095854e0802017c02f003a009404a8f530ad20aa43c883251815025600e8765004a133c04a80b31d7e0b6c2e68025012a1d9461f82a50d2a34cc6e582c704b6281479b80b9151a133c0598ebf059605b419f83d8805f1d9412d8025005e134409582a90b5e061418d83250c1e3cdc21a80b5053208c40e9c37d1a1900be012876504b6025401781d3050616bc0ca81850c6a02d47a54283832a134c277845304d7015c5e141d38eca00bc15f869504d60b140e9426b8b523cea0e9c0250eca096c2d784d5040e1a543b28251012a009401784531b7e0a0c17985b109f20c2c163871704d605546198ce9177a33dc38181d312f21ac460c88f6805f1d9412d801d004a28140178f5302560aa41828f37064a0df2017c0250eca096c5028341005e0e5c79b8c3e87b316c42ed86690d1a121415382e911ea240c109891681ff02b406d402f804a1d9412d801d140a025461f8f37084a0b6c546869506820f6417985b10e4e0c2c38e86450d7e00bc07f87f70fba1a443f7448585d60a9c4bc824312311096012876504b6281461f8195030a0b9c31a43419b96009205cc89f01710b9e05a829281730eec2958340812b00946598025012a02e40c182e709de3a8438f42e7803a009404a82df05cd02e629180b9004a025419d801d0b6224e46df84f9084a0c2c196861309e60afc180852d169e05ec05e8a8d01da0a1438e84ad0d661204242851f0ff1184e151801d0a4602e40128095067624e46df87a90a5a))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c4ee80070d5a1afc03b811b0ba6178c38686cf0aea1a3c026830b1756055c40f46ad93ba001c14f86bf0ba6046c45185748bc72f2c3df4575820a16ec3df41938326036a1ddc14f1cb50d8639585751141085e35683431d5101de03b80ef853e1f0203bc5d3042e046c14f89dd000e01f42e7870d0e2617fc1b080770d7e3de449e85e301de1bac443407786c2046c4ee800700fa173c386829f042e0b1435f85b107761b9c2e9893d0bc63ccc264807710fd0eee2e983bb0d9516260c68dbe86c30a7c10b87b4869711441ea82d706c20fb41a542178b1201f408d85cf0e1a1c3c14f89dd0e921f042e989dd058e303c36785b10f7a2eac381830b114611cc228852f0f7104f61e782d7074a085c09e4749865237221cdc39b0e91177e22485de8fc70f4c1d747e18ba61ea23eac0131d6d08062698200879316c41e447cb8bae3d7209fc5d3027d1f262d98f388d6f175c63240df8026037a2c7c58f0fc119562e986548d3f11fc49b464d8fc620d2323c47b1969029e23c80a68b13001c4ee45639c361d5a28ac03713a5136e23989ae89b30a7c3d844ad8f9211143e54007858a001a1d8c37f197907062d681c11df9054617d803f066d045e3b08cfe800f3bd40a88117000d0e7e2d683ef07da389413f43738c8e0b5a1a6c3e90d0e317c0678e2882a305446338006830711441ea8809094212e20a8c15103060b1c0124309862e0c9c6fb4151800e060c15f81b909f6046c18481510ac6008c5e68f6d0762145422984551a8a35941a285891b4a040c719837f069a19346cf8d9b0d3e0bc41b943098fda008c35b418383060b1c4514183857e1d9400383b3023616c45588151088220742568705053e1b4c3e0867f175605b4185841b01ae033c1848c5b04be21e20a8c11b053e33ec3e340238ac63db46ab40079046096c0d98295000e046c01187d501e231741638011001602a405a84c3060205b41cf8183011605444b8882a873f30ec21b844109b205442e7870d0d9e0e7c41544d98646014a0c1c2c71025008e411825b03660a54003811b0046136404580f118ba0afc05484c303060c040b685b1020a1c142de86d309d22d2a26cc7d51045008e411825b03660a54003811b0242136c01180f1057e002c0548c3b030610dc1808441061605b40828dd50b7a2d2a011c25b03660a5409084d901da008a411c0070715205e40b846d1045221662d8cba90fb238c2398b6490a7096c0d9829501da381471247f7962a11e445b44c196ba11b423988d8873f130c26c84db09ce241c4a640239c4a008a0f7c1ef08fa11bc43e41ef945611cc43d402387d22f141cf827f09b2241a003c11b03de001c3ea825b03660a4414a826d016203c4163800b0152088c115814f00ea08e46128de906aa0d5c2608d6519c6324c62c80231af9130622084c10fd91f5612d81b3052208e469c4007858e001a2b7c2d11a750ec6117820709b615ba1c6cb33127a23ba003c2bf000d0a1e4428104800f07bc347800681df255449e8852800f001c558828703de046c07783cf053e1f041c683b1023a04121c6c11b0b6238341858cdf0f7903be2d8800715621b2c37a828703de046c4568441112e0d1c35680ef1cd60d841e0857d0fee152c7a6838d04fd03be1a3871b0fee03ba003c28703de046c3ea88c5079e001c44288970209231608d88ad11531cac44bc29f02390a1e0f78025050e1ade2d88ab10d961c3408d829f109a2ea434845f1853e1ada143c1ef023616c43ea86cb0e1a17c444b88a9050e22d614f884c850f0d1c2d887030da21b2c386811b0b9e3bcc2cb85990b7e05b427387b506160a1c05e827f0aae3ddc2a5865f07820d947188be2915316c4365870d0fda22142e748978ab622a42e745f18b6222b422087ed0be2225a456c5b10e061b44365870d0b9e165c2df88a90f6a30d43d948a98b7e1ef244bc3470cc30f5c1b045f18e360d1c35680ef05f616a419b850f1c5a152c33041ef858e07ba295c47308fe2b4a0f7c2bf03dd0e062f8852b08fe2b7a0f7c381035a0b5c21e85a90b5a0fbc1f680d703dd0dae22883cf064614e41b0836b15d238c41d441ef802e389443c41ad86560c64754864709b606040d681ef02d5191e1958319120e14b66d783e6854b175c2e982a5176a225c0328a6e8703046c2d887d50702096c0d9852d052a113405980f10b52033c180841902da0c2c191835d069e07cc6f4823b0a9631e42bf86d50c8d0e0608d87d507021d9444288a30209229e62d887891470a7c3a584790f7522162de85bf0f6d1f562eb85d30fa90e0622083810a5b096c0d98c9702410e061c0825f09b6060443c438188822214296830b08360c2606780d70a5e241c6d78c5b068a0e0418448818826220420d452d888222142968765103914b62d8829f0a5a24ec3e048859be21524440c3ed120d21e60d681ed044e05aa0f7c233044e07bc28a433f954e146c54f411b867e007414f811b0a3e1efc00e87671dea007408d85250609207671e881c8fe71fcc23e875688172e4428d8b9c880f101c20548458b56097c130871f16d9101e203847b07b62b2a08dc11b003a0e2a404c4510a5e14e4784831906fd03a6074882a863f211428f8c68831f0c7c23f818e8adf15bc288408b81162022433c3c51a1d21363dd84490f691ade42686b71459) (q (ReplayFast.packedGroup 6 0x35c06788a71315253615f87c3058a372413e82c7124e38c41af83af11ed1f0e13e8279058e0afc26b88790f86262c11281550e6e015461b87ed1299262e06b8eec8f8709f413c84d710f21f0c4818055186e114a481c4d703ea240c22947c3858a09f413c84d710f2372416382bf01ae36bc48383770f85262626188f4844b1cdc4ab822503d5260639b81ea835308cc0d4816a92ff16ac4bcc737126e25c611281ec92d30e7c20c44bd829e12f24b3caa103f226124b1c2e11e9e2372214c4e108510da641d87e9105a191c3fd400587aa00141b282fb18de0da24aecb31167218cc59542d383961f14169884090db12444364937845a08dc0f64095912e24dc14f809492af08b411b81ea92a720ec3ec882d108230743ca494d85c226da4a1c7f91b2d1b06554898b172e2e7c5bc86c114b924f67518ab4903f2cc440f8a80925b24b46b88d7292772c74592855116411e166a8893b0d0a1e1249dcc4b1b260e4c6c2493795221c044f481048c5f063479843778c5e0dda499ca99059a293a1ebc3d706d124be26e88e680930b8410589531956364c6c48d851b320124625492d966e350c59946358ba22b620f7c29f03dd184e30986348abb157438c48bb80b611f40ec47f78fee2c3423988ba92572a845c78b931d122e1a30aca190c2a1e4c26288f50ba2175c14f8a1a83b3076416882d3141d249e0fa822903e1248e5c08b5915f22c6459c491980260dec1d58ed0922f17442eb8bb1113629cc032896692232a1c765897e8d231a4467d87f992220c1210fc1690d1e1fec23e875e82d32c1c1e487f9049e1f6441e87950f8a21043af808904b2090c7298711075605a46db8481043e1fa23fcc89707163bcc18247bd8f7a072e41e8835039620b23dec29f0f79102e7298650823b0474169880c811f102c047460590761f6441e87950c0a2102203cc7f080e1fe2489c15512251a46348884092030f242d388b510a21f1469888408b4f24043e288410ebe169c41249018e02240246fcbc1020903a646f80e9122b20d428c883c81d3149407448cf80ee214446749138b66158c5dc49118a4a0e2a485c1550ba21d845dd4903868e08b428749018c4a1a4247fc5a10f2d0dce6d783728f27285c3c98a188f8f131447a47c391ee241c26e85ae8f7f0b5442047bd8f861efc3de8e390f8d23ee03b86bc897b128425e48f780ee22c4467c7d90f8a09640b4c077160e1e543ec882d107616cc0b4425d84ba3aa431788ce91eb16cc70f464b8c96304a182c3051059239e2b08540917b004c45e48df85c205545838cff0ec23dcc2b18e3919d9237624d85c51b2919fe33f80e5172d1af641d875f101620643ec882d0fd21af43ca48d987323d8246ac4ed0bfa0c445774591901620943fd882d106a1fa42c8883c91a70dec65e48d18baa175c54748cf8b560ddc75448cb8baa175c54548c7974231c45c7489d913a0412462cc711baa2bb42fe8311164d102e205851f0a4a2e2245ec37b1da1221e32688869173148c05c877b1c721a62432c065197102263af886510321f143fd80890fb11d4e642847d08de1d4a10bc44f042d22de22988af086d0dde1bb85469167039441648af86ba07ca456c49f08cd22961888b34913b13546c886be910f2d9c3378b2a90ff36442fe88308c27184c5b4848316a518d63098b7a8c33265479a8b7109062d62029c38100a622c430c86a487e7135c6ae83f3002d178e60587308a6736746d185331ac514ae2f186350a5521ae4c0899290cb202c40c848f1081215e00c8542909b00fc07f484580fa0412421c013001e036a0e4c1db03aa072468a42d58f8a0b543ec4833921e0dbc494482383f204fa40fc1f912f51fde23e846f11951f7e22786968f83053c73847b9961611cc45c440388062b442368adc8f6b032c452479b8f3611c43d0461f915e210c44e4607917a11cc587428f88263bdc218828e89b714e434b42af855e11fc26d446988d211fc238885a88d3215c2398968821b0ee4022c493008a0dfc234801302190ee616d813682831b3c3738bab028239e218ac61f161211cc459413d864604f2077c3eb01de0be423542f18c0e316c759429b8b7616e414d409b8136345c17883b906291ec61df887106da3a923cbc58f02091d76171857e812b287c04a474f846e17b23a5c5bd088e04121dec8450779109621281048d871b0c13f46eb941e284c50a85df141912de25b8a2e8d7f1fdc23a847d11a51ab61e28dac8cd71c3438786cf0f9112fe24084be8a0311143ad42af90ca11c44354123895e0abc091434b906626fc22389c2867b07042d740ef87d63ad203bc0ef053e01dc19e87b5109a04742e986bf0e9624f439682a30f2e1cac3e38f71057e001c1dd87b10f7e3a243e1433d867a27743a48f70867b0a7c03b844102361ef41a586bf0e9627747b880070f7e0cf4026813306161f1c04e850108e60db403487b8867b1d2c2d887bb1146052c04e830b0a5e0cf415f87b9017a1adc3d8434b853e1ef403b84410d7e1d2c1a5847f08e61ecc29c87b886970a7c4ee8f71000e1efc03b87b7088e1eec1a582c50f0518d62f18f0d08e61f7a2f1c7530cd61d3a1a5c9dd000e046c04e8db506160d2c1c5407780ee1d9a2bac7f9127a1d7203bc29f0f820a7c03b811b0ba61afc2f189dd000e15d465986348bc7) (ReplayFast.packedGroup 6 0x1d52000c27d017a012401d82bf05c20b1416384f9016e07642518e6f0e320f5449387c11bf608a41138055089e1f8c61180db02d202bc29880ff17fe3184000805b00d61c04044406b9b0a34b46c98c4b1aa200b4048868500d5076616380b71e82210c13e803b09f2012415f82c5124e015463a8c2301b6076427080ac83b3249c718815505c22c1c0ec87ed08a6192a0ecc1ad03620d545fc8f18836315842c241ad86be374205bc03b058e020413e803b09f2012416282c7057e02dc23288f6816f00ec2b0824d0b0d012601d82bf058e012405b855d0e3201dc2a5875f10821fec2da847d05a905a6421844f07aa0ebc4ab805501b602bc04a88fa816f012401d82c5058e0afc64680b7031a233a05bc2c7057e00ec6468049058a30fc467404980760afc16282c7136632340408049064623da040c4510f8101264b482bf058a00ec64689b3058e035c03a8d5311ed00ee02482c7007602dc0408077026a05b40c682d2826b045c4934081810202dc16382bf0d0218543408081058e012401d8357007e210c19b80e9023b053c34e4081816e0b1c024803b057e0b84191808100ee15c40dd880914322f3c73f87be81030124195803b010209f40c0852c81030124195808106ad02de16380490076045c16282bf016e06c40c0818d031609dc10f81350c1e0f3c38d411786ba0d6c04f40b7835a012201dc2bf05c20b14163803b016e045c03b8571037628645e786c0822f00ec15f8681160e076415f82c7016e1a04583804905c209f401f8843066e3d3c07481170fda237208bc04904fa02dc16380e9057e1a04421803f066e3d3c06d80af01521272074c35d124d02de1638049057e0b14191832911ee012419480b7058e0afc182803b01d205b41ab40b780920cac040c279019e103c40a403b9dea02dc163803b057e0b14467403b809202dc07982bf05c21a0401d8181031609dc04383f305f2114c3f6833706f2237201dc049016e03cc340811709ae0b1c0aa82bf05c209fc2d6825f04c21cc418482f90076228401a81f1045e150c040850d07ae18e422086910ebd045e26b82bf058e09e401f88431e8230dc19b84530fda258a079c2bf160d02de02482bf058a0b1c191832911ee012418c84d70eee02dc13e839f0b5d02de13f8879120d02561bf8c6080930afc04a8077143201240dd8dc9058a1ef204ac0491b920afc163809502da09f44b4840c812b0d5c02481171b920afc17082c5058e02f44938e3100aa363c05b83c918ea025404f83c106aa24dc3e18bf900b6245c07981fb0e0a1b2c2ff872d125604746d9864d107a14646d6411d879207ec38186b1017a365c6c184070a3231ea079c8970e02365a02dca19023a016a04ac0db079238c405e82e10882113c1af805b122e03fc04a81fb0d961cb441a87d9107a3a244204095815e0b8404a8c610a7e1c043c240b788a2104c29785a907da0df43984049822e372416282c7009201dc05b896901e605b40b48e311b1e0da20b4c0f3031606046e482bf058a02dc4b48117058e39ac10f40f3816e09fc2d581b100aa3aa41a289e0816f0afc024807714320b146e48ab1022e0b84163827904fa02dc1e481b11c62015463a8d8f01b63d040fd80af040e176c341850f01e6102c2a5860481e7113c73940b788a2229a024c1171b920afc16282c7044a25a445d8e3100aa363c024816d030209dc1f981690d1e07ea024c2c51b92045c16388bb1c62363c26b873700aa08944b483c9057e0b8413f87c303da097c1308ea9042e152c286822f01e6246454880b7160e01240448c991286102c4064049960e38c41af88ff096a01243fc808891ff0b8431c8c0f011122ee08b822512d2372416282c7057e39ac0d881810316087e0b6821e844b135c163827904fa21e411281b100aa036c39b87c3015e3ab40f641b1836207c2112c0d706e5045e6e482bf05c20b141638225022e01dc2b881bb14322f3c36089c5057e01dc50c82e1058a0b1c0aa8d010ec2394c4a946c180ee2864558885112ba1b2c2ed86c10e5a1a0c316850e8f7b20d442085c112a518560b6840d8f7a285c45d8614822f37241128117057e2c1c0ecc1d906af25fc13f41d982da1ef208bc2251b920afc17082c5058e02f41ab840d03b2045c3c98e3100aa308c377c1550fda192a08bc2bf058e0b146e48225017a10340ec83c906ae0b843c98e3118ea055448588ff17f2373c1aa8481075e2284365872d0dde023c08b48ff84fa25e23c9c27d124d07660ec8a1900b6112474a8932881b0d5c13e827901ae104c2d48daf03521f0a1abc27d044a372415f82c7081a0d5c229405b80b6076445d879311fe28621abc3571203036c02a892686af2c1c05480af124e0d5c21f848112011f0e39b8970881b09e406b80cf081a2052112c2c70f860afc162822512d23724467450f80ee264c03b8ba5156a311c5324225858a0afc3e1850f044a060413b818b07e6106c163807505c205543f68b07189233f46438661823e304a112c4d704fe08942d680551bee09741a286608a1f1f0c2878181031609dc21b83f308a5143e26b87c31b920afc17082c5058e09fc361825f0792240c718805506ae097475481550a1e228448c854b152202dc365872d160e18e460788891c0223ca3e1cdc9058a0b1c15f827904fa1f0c4a688cf114f))) (q (q (ReplayFast.packedGroup 6 0xa1e12d82870f22206c15d854b18ba1dec0cf830f898a1412143c7d1114217f47a7874c81e700945a78287004a2fdc07942e18b76364216ac56b0a21073664e85cf0e162d0c38985ff039a0b5423e893b15e625ca16ac8e30612224a0e6cc9d0b9e1c2c5a187130bfe1c3416a847d039a0c3c74482d1185a07bc170877a861f176436785790d3225f461581ef1b5a0c2c1e08dde839b0734541826d14f50b5664e85cf0e162d0c38985ff0e1a0b4c16a83098ade3a241688c2d0ef62394170c13b0de10b562ec86e70d9e15e434c8863185636b479e830b0782377c47742d3839a226c44a826d8aa22bca015c01d0b9e1c342d88cfb0d9609b42eb8aa3150600ac3ad8a72805f204c3e888911d1200bc7bd429f8d9e1abc365859d0bae232c27489a905c10a1e012801d0b6209b43868bcb0b9e117c2cb85990b7a1c0c2ed86d10d6219a4143816d09d22a6c5c2898311562e0a143c301017a2d3c2028b0084db00742d886cf0d9616742eb85d3099a13a453e816d134a1682079c01d0b6203cc5e585cf0b2e16542de8703169222fc58086d109d226a42c740f3803a16c438687130e2a1b2c2ff86c90bae1654136802b06aa2a7c4b0848101e62bca136c5b10e1a1b2c14385950bae09b454f42878b621c3436585d70e2a1b2400e825b050e168405e827f02da18ec5358a930966224a143ca79111a12cc533405b8c0e11f402d41ef925a2bcc4af89751d1225f20e6c85508fa257a0b7c7b908fa11bc46440c185aa11f4239896e80fb08c44394025857e0b1c0008077004a0714169807d088203040b7839102660e2c60785b1053e136470987830f6e182c07e824307c21bd43a18583090239820b7c02500fa22a400040c18516000203ec00100ee00940e282d300fa04cc6078067072221142398e1280fb00940008077038a0da4169807d03de1cac422407d86d20b4c000807705761a542124025858e01dc00081c5057e0a1c000807d039a22d4012807706123d1416980250b621b2c38181050d8a1ac42cc85bb0b7e27f4322873311061e3c4ac873914b62944521866f061e0c4c68784af1de603041e183c7091205bc70a4309908a0b4e169829f14aa147c52842d38a4a146c14f8a5a839b01dc2eb85950bb20e4419f8f45014e0b4c015c5cf06f2190c335816d06161ca403a803700561cc2053c333088a1124542407d857e0a1c00085b1114201f4184831f0e06176c3688641039a172c2e6829f096e12a437584c506fe30d45158a2d10f6255407e80a686ff28747998a20839b22840e68424863f17542eb8595119629dc19f8a69082e2a22184c8a1194e1104184870108490c262eb830880fb01f445085b10612175c365870d0be2173c0e6cae7063e16c414f81cd10ce20fa184c33f053e1baa143c2c700ee00040e28287057e0c2445181570e020e441bf8844867f329419f43918baa175c14f8a10850f0afc14387650b620e2c38088a309b21aac37a829f0f761e0c35687b2850f01dc184800110ee0afc143837f853e1eec22387b6850f1c04451828706d3175c26c4357864625a21aaca93095e224a06ac3eb01aa3182184c2c7057e00041828077057e0d441848441153a2074297830b114613642eb858b0bee1e3a1a8c3eb117a135c64a825f120e1ddc1ef4309857e0fac2d8807d181e1c042e7870d0e2a1c3c367863d0d92228c18486ab0f920c2c4b480bd053e048c50943458baa175c3e643098b621c3436585d705a50c162268ca680cf114403342e18baa167c2028a7685ab2164237885a8577124c40d82bb0bdd0b4e14f8a1484db29c454a8a7f067e105a112c3911b59087e3c584790e8d085e5c58aeb170e2e4c68e8b62813f114404f41d9803232520dcc3d10fb906b63af84791049068e595847d11d105a63798af282771204079c54b0c11039e1888593186902de3f587fd0bbe209a048c03f011300dc6c7406b966225ec5408c471469016e23788cc80a30c9c79540498632241a01dc08b107900d62a78b54800b20ec41e854f1081000601d8001077a00141e88dd0805716ac13f4005805600ec02482c7006a045c3e08927089e062c13b8004806b01441e4802b0e3600ec02482c5058e0afc02d835b006a161417c892f0a961b0202dc2c7005600ec15f82c5124e06047128ee5125e233a028c0490076000418182c7010203cc01583190eee0e7c13f85af082a352c0c084e10882161429e85a7090205e42e2402b80760b14163802b07a217a41d78e311c9e249a015c05b007637240008049058a0b1c15f807b00561f041708b07122e0f240aa88a100d61c0438e863f00a101ae6448c4b0cc233fa015c2c7057e0b1402480010076372402d807b037227e413681ad08a610741708b071142110448b83c900561c040d1815505c201463af88250fd21e5431b80a6805705541708d85191233fc602802b0c4601442d38cd90c0604ec041862b01ce32aa02dc96900030afc17082c5058e09f4000803f00ea016c6d5812b09e6308c06d807701d2249c0548a1906a2045c5fc86ee80b70b1c000803f058a09f403a82bf05c2016c61180db01d2249c0578351022e0554583864b1e9a1fb202dc2c7000200fc162803b00ea012415f82e108220c8c0408155160e244c3c9835b0b0a152c02d870111621efa02dccff1896365c6c984ab0cc6) (ReplayFast.packedGroup 6 0xbc00780cb00b6110412d83011e82210c27085af1d86095407c84330862017a0a5c5b10d3220dc38186d105d5032e15f8168818317442d880cb117203043bd40cb9ba62312045c22704562fac0b5400f857e009402d802f0882096c045800d0016003c16384e10b5e032c0e683fa81170b1c012805b005e096c065819304fe05b40a5872b095a201c2138db3063a022a079c2df1c85016e15f805a81830b8c37e405b804a007401780f302d2096c02d81810316074426e829b003102de21787870422156c12186fd016d016e012801d005e03cc0b4844106020b1c42182091522095414d80db01f21204048831f018205bc02d8b9b0ef50cce0d781f0863f16c4365872d063e20dc61687d2863f16c438186d10d961cb41758c2d1aea1f5a175c82f0fd63d1c3fe42ab886603e214dc00b0051095654885b104aa10bc3c3821105362d342a887fd1e66209a104c025060202f412d82c7003a00bc0798169088216c403e8ec31eaa130c21787870422156c4508209169a154405b4169901a12b46d9808b0c9a3a242a88168843f223c02d82d1117108262e885d70b3e29cc0738a8281e7009412d80f3043e2b341638025005e06040c582090882096c0e88e250b5203b421d84950295087e012802f01e606040c5820902da00741a284270c9a131447a82c70ea50826220828b0fda125c1f8843881e700bc220802504b60c0416380cb01e607360a5849501f1052e00e85b104aa10bc3c3855b04861d440e6868b0dea2bcc2a585ed0bd60b2c24082eb02961fc440787cf01fa2d5a0e6c6ab1db617543e640f38566335a065c28b169e1fb2063c295013f31d40f540538032005c4b5856d0a8100be012825b005e014c0d9800709ae0482029c2bf005e00940298181018e062c04f80cb003a05b407982c7039a0d52065c16d058e007412d8209019e087c065822580322f12065cc9d0b9e1c2c5a187130bfe1c3436780cb09da0ccc2fe84c3120e0ddc1a08469044a1ed210fc01d01e508260b682c7003a10dc1858303193a173c38687130e161b3c2ff8b4301e613b4065c1ef10f9027e0298181004a00bc163825b013e032a0f7c829041220aa04fc02f07d6014c0c58181018e0094163801d04b622f4483809f05de06a60418cd6813f10dc18584e507d622f40b68c6f089a0c7c64e86fb0da9014e012802f058e031c00e825b060206a4558833f00a602e409e84c105562d842b7881680a70074781809f178a088c0f7834108d2090c029804d08960bec61984e1045623020f7cab10b6204143838cfb0b76230c37181ef17322aac5b4866d1319027e64e85cf043e1c4c1a084690bfe090c6d680530782027a19fc1a9004a00bc18080cf058e096c0fb8dbb06fd07de65e896b076106a6012802f0602033c06b80c7058e007412d8019178a06a40fb82d38602096c1bb8215920e06ac101816a83ef327410f85cf0e2617fc1a0846915e6152c42b81f7042906a6012802f04b60c0406780d700320b1c46989070352080c42b42158e2617fc386866515e6090c6d68215072a1fac2a887e4843f173c38685b10d9633ec2eb87da818f0afc012802f058e007412d82d3018e05b40c0818b019636bc2d784c301e60d54199813305562d8410f8817063b07e46fe40cb87d63254065818f9cc63182065cc9507be378430740c785a6009412d802f058e0c04067833f003a0c74065818f018d032e00e80cb06d10c7618080cf01ae0b1c12d831d06ff241c0d581571d250c7618e896b0759032e1bf8bcb01961d621bfc5b10e1a1c3c2954369951a00742d88703020a1b442cb828718d6139a19fc305192a32f474981ab1cc50b4e012801d067e0b4c0b680f30316060401782c704b60a7c6d780cf0b5e130c181833306ab2044239875686670ccc274433f85a6062c0b68025005e0b1c00e825b060a32545fb81d90986033c4b4830b085a0c7c64f83338da61c4c14385ce863f0554778856317820c26143810485a70094017825b06020aee06b80cf053f00642d78121035636ba017c2c7005d0826744855115e625820f7cb8917222a8c4c38f3d171907360e685bb0b7220da0e6c5cf0e1a1b3c43f40f39de2031e46581050b7620a2017c02504b600bc0d980070522135c118856b0a8501f61bc87310b520bbc041807d1d9900be15f80f3004a00740178a910ea602e667d829f020900be0798025057600bc2dd85b9165a11f4475402f804a03cc15d801d0b9e1c2c5a1802f01723494041844f041102e60798025003a173c38682bb0bb2073405c85790e1a17642ba870b16861c4c2ff81ef08fa0c2416940b9839a009400e80f30576173c3f9870d0d9e30ac18585d9017215d43858b430e2617fc38685d9018e07bc1c6847d1d120b4a0e6c025003a03cc15d85cf0fe61c34367825b039a1dec7a7837904fe05b4274831389861cc20e6c0f3004a00742e7870d0d9e0aec2fe816d06023d3c05cc1cd01710aee00e802b19f60a7e2dd883681e7009412d80f303660a54003856909ae145c2bd80b281e70afc01280f30ea600742d8829f0e1a2f2c2e788290b2e16542cc88f502da0c0405e8f610fe903ce0128b4f01e60a1e2de85bb100903ce0798025003a173c38687130d9e1b7c2ff828717ee1afc3e888a109aa3a341858813018f185c61080c6850f0a1c26a82bb0a45)) (q (ReplayFast.packedGroup 6 0x31c05e80071c962a34156871d0e0e1acc33d806b073210241858dc880a7044402982610b5a001c4cc80a503823b441bd8e2502561642052c053014a05ac4cc8111019505ae31781d305f23432088c05304ee09e43bb86c282032f6438340538202014c340811102d609f40038591039b124c60b89008223222c00382c504fe39b40808681042104060298101019e035c0ec41018d02014c1f58d4b02020fac2d784c307be09fc003830b02da0b1407ac83d0f2a1fa4416875f04862192029c0530d020874065c00711a2392c02fc83d062a20b2029c05f019e035c00c8053002a080c1be8546817705540c1405f800e09fc0b6818d043a0c7405d8111043a09fc0c58181000e23441b98125058a09fc0c0818d031639b41b9816d000e25a402f830b0196073407a88f0839b079c07ac15501ea079411a81de81eb05541a78935088222bc0eb823b09fe2aa45c38b7919da16cc35440cb81963754575898516ea2e3c1ce88e0817709fc0e6811101ea02ea0e6c18d02da001c0e6831d91a2392c1e482e18e061b4417040bb84fe062c0c0839f0176014a18bc00702b60c2c4b443158fd220d43fd83110b150b8641e88b310690ab62da87fa854b275c72588d90e0e2c345988ac316561b8c57a42558f8a1f6412c82548543374c143c4eb0c3613145cb415b905a056c6ea42558f8a1fa441a880b0ff6172426283db0d35089e41e87e9106a202c40c882510760f8424182a0844b08d43a740458abe011210fc86111da23a46da88e084230f240fd883d0f2a1fa441a87fb105a1d7c188851900ca2ed46c341e791d21464470418391621e543f4875f17ce20920b7c30b05ad056e41e814b905a146441a40cb82aa16cc2b18bbe8173175c2e98aae814b08c42b683890be5001e1628006801f005c70180a90875001e003800f1b9100ae2d881050b9e1fbc44f870d0e1e187a007c007031a003c180803f04b60b1c10f8329000d003e003868100ed001e007802b000e0ecc000805183662fd2015c2bf001e00ac11382c7014a003c015822502de096c1e880b907a20034193805500a208441b240b982b6096c03a83af062e02e47a080c11cc902e618085091c490296007802b044e003c0158225014a11043f683d3054a0b1c1458990814b003c01586a70056003c1e8822502de0074229805117a20a1c163807506121afc26a82ad075d00ae0b7802b058e02e41f4800f044a0c7412d83bb0196110420a89c5009206ac231829106b60292065c2c7003a05542268d110ec2158c41085b918d63a3205cc02b0196110405c8181031622046d78049082902e60b7802b0602033c065825b01723a4a065c31d044a05bc01582c7001e060c64e801d0b9e1c2c5a1870d0dce1b3c1638ab1020a1a9436a838101962eac0b6830b0602052c12a85550805052e65e836d077e116c2428a6d1e862b72065c6d51b220e0205cc44102de06ac065402b858e00aa053cec31cc601a2015c16f005608940f38ab1014e05b400e800f077602e4450814b0ab502e605c87ef0a460b843bd42a5888236cc32684ad100e203421384b905a215540fc84811a7d079e16381e6817302e40824211868610a20f3c22502de00740538e6d054a00ac007816d06c21cac0f382110f8e156a0f3ce6d054a05b444e80b98b2e16ec47a8828814f08940b7801d04b6003c18082c7063a00ac02d8151033e064c0188ab10b620eec45080b90e0e1104108855b0db20d9c19c85068057089418e8ab102de0b1c00e800f005627e464e85b111420c5438387050cea029c0f38b430da630b43098afb098a30d4563402b863a32740b782c7001e27e43f688a100550cde7618e631ca90c760b780c5001d0c564508104844f0b1c2324225844a003c0d8c3d10361089611382250302062c18a831d03e609f418fcdaf086e0d7420a431d849a003a113c16f044a0c5411382838316060412d81d1052a137429b4227801e08940c0818b05f63c5c0f4c22703d237441168f510506215a18ac1af02dd0bee38d83371dca24ba175c1af00b50a7e1be854480b70b1c02d422582de0c04007825b044a035c0678019053e04840d5822f1b5e239c760885708260d7c4ab42158602033c06b801904b60b1c15f83eb117a085214fc16f0602089406780d7003235240074255952232742e7870b168609545b0897705a23a7212acc9d020908960b78301044a00c4199422582de0c0412d82c7043f17d406d4209845216320f7c01906ee005a04fc22f0462089c04f8296839b05ac000416f801e000403b816b849a3b82017c0cf01ae096c112402587d2105406780d704b62f14209801905fa022c270400f804a062c0c0802f001e11046d784150092003c012818b030236bc017844108250096012825b02d6022e0d5808b03d905ae012802f0882003c065c3010092262a063c25b01e502de06780d7002e0bec4c5405f84b60a7c6d780cf0829003e012800f000e06cc26b8def058e016c7118e2480b7096c14883010456031a007c2bf058e016c0078ab1004a007401780cb04b616c402f816d030202dc060816b062a20bc36586f50e5a07ba0b5cab10ea6052e63888f5098a20c2060cdbb09c23b0a05bcab1088200742d880b70d2e087c36586f50e5a03040f7882e818316c455887030da2052c0608c7111aa2cba02fc025003a) (ReplayFast.packedGroup 6 0x2cd459882430a32154a052c89908fa2a0204fcaa915420394559405d95022a1c02e8a9680eb05b409a4053818e0094003815b00a6027c03a816d0302062c09a8dbb1d5202ea03ac0531eee027c003815b00a61cac42883c911a21e5441e88350e061c1436885ff105a1464615830b00ea056c04f800700a61cac4288835107a1e5413f82250b560094003882d1b6a20ec12e80551301017e0ab802480a7001c0ad802500be20f43ca882d0296027c22987ed10a2014c06580a502da214431d86f50b662bcc2a581230e0a374c4b6867e8247175c3ec40cb817a3d3c0a887fa814b00946dd827f0b5a09847548ed100aa0c9c02182ff07420d8a029c00700be056c04f87ed105a20f4428879511a220d409a8db502da20ec02980bd11b235da029c02504fe014c12f826100aa07ba04fc05f02b60094052816d0302027c6dd89070859027e003882d0b6620f40a588d111ae23d418b84c5017a33b404f40a5804a001c02f815b107a20b43ca80cb017a02941f580d506f214e422080b9035a16cc76d871d043e1b1431f812316f236d45be40a580be032c012800702b620b441e814b0f2a234446b8edb0dea0c8c03ac0251b5a0f044cb405f800e056c0128075014a05b41e7805f026b0f2446887f705c1029609a80251b1e089471881eb045a08ac2f64075804a02940c58074814b009405280d700eb0c8c03a8d8e82b716240124151817216d438386e30e7a2d445438f3d16a903062d682611da102ee7a280c080bf053c70c40459d622572012c2c7057e0114000802500be02ec12d83f11caa302404a815b0091017e0e98045004a000412d81d700be06040c6818b031d017e003802503ae0114000825b03a607dc02d81ab03b205440ef83f7014600c402f89f9180d017e0fd824f00bd077e6308e630b5d07666e484f3063616a404a41d783a609f40e98045000200940ad82ea83a7011400081af008a00940eb808300020c040c681d30792001c0fd818b0302096c1d5829108ce0b2c24088411cf61c420ebc00104b6335a0e9c00700020c040c6824f07d62ebc1f38441116221043af880b105a20942d98e46839b020c456418f8756063c1db415b80020fac45e80cf1c4a085208bc25b1e820cda05dc00104b63b0c1f883010302063403585091cc63b42035c00101760c02012c045000200940358049835e0122035c025000e07ec022800100d62a4412d830102da06040c6818b022e056c0e884c303be23d40eb81af02d731dc1484117808a0004180806b017706bc1414049800209f402d4025808a01ac4e2844d0e9200041f4841500920604012409f955223a435b8b6680d7027c13e806a813f001c0e681fb03a60114548809f02b60f2405d89f90c321b2c38e872d0d66248c0ec8e7b10e207946f240bb800e0114162806b017a07340f4809f808a00040e6800703a60b140358f03017a096c5018dc90152027c149811713f202ea08bc16b0456045c0fa41e5974a0b4455741cd80d6001c0e982c50d7a033c501406b83a6011400082c5060206340b68a91000e073410183c903f627e430c81e500d61b2c38e8eef0e5a1acc70b89231cf618d4438893d1e862d52101c0450002074c18081cd000e06340c5818102da10dc18589f903cb22c40efca9102b616cc150415b82b6085a0e6c1d3008a0004180818d02da2a4400381df079207ec36587050e5a1b4c0e6892a83bf001c02280010602074c0c5818106e6089a0e9c1df04fa080c022800103a6001c0fd86810792077c4218841013e39ec02d829f0a9608241ea81e48407011400382c50d02074c0ef80bd03d32a440fd83c90d961cb4495871d0d661bd4420883d110e3a242a8851915e625920efc1d3008a00043408007060206040c581df05f607a442085871cf6152c0fd83c903d2210473781e58c3218d20efc1d3008a0004340830102da001c18e41d3808a000412d82bb008a00041628681000e0c040c0818b12d20c7c339830b02da178c26180f4830716cc71f415b9a822e4a022c2c50d1207940ef80071162080c108818302da056c00381df040608440e9804482b7056c1804211831a24dc2f68225045607b2101c00703be01140ad830283cb031c02281e50d02077c00381d39eee0f2445088d1107a0c540e941e5808a0fa42268303019e035c7a68019068637da0efc72b008907665a88b2b15e22c645bc41d79dde2b9c28c88a483a7234455088e114ae2d8c0e9898f0e0d074e55082cd14ad01ae05c8aeb11c226140358e8083070f2405c87070e0a1b8c3698183039b0a1c77780e517422bdc6288b3483072e2c5c78b8700d6279a086caeb17162a844708b6300d603f41b7846080d7259c5c5405384fe16ac1128980808b060c029806b008a0b1478180bd021a001c05d418380d6014c022825b060206040c6818b0b460eda074cf0301750116003804501d20b140adc155017a3c0c0c140e9808a01ac0298493182e20244218e25039901160358053000e02e402288b102b61fb41de80e882b7001c05c83eb07be032c185816d031a056c6a5824d0b190116162806b00a6001c0e0827f031a39b44048045042105ae22987ed024a2a3441e88d9054a207c5e3411181e20a4a074c2551059032e13f85ad082a03a4361406b800e01ac02982c50d79029609a86c280d70b140298749077a)))) (q (q (q (ReplayFast.packedGroup 6 0x16ec79f40db800a04ac1908c1508fa3c742d8810308821a5c06d872b1d320a8c3d487a7024e1e82086ca0309e623f400583f501da10e41768ecc820700140728321182a11f4080ccfb0e563a6207cc4491e0d03d62de85bb199d036e15189e2815f0a8c41c40959e12139429782f9076101fe2d885b90ca100ae03f86ca800b0b1416382a7057e13e4002812b000203d4196832506361c5c07c85b90602036c61180af012a0a6c2b9802a81f3001c000877e81eb0ca40d080d7019e3b5a074c00700023ae2072c12b023501de095807681970a9c12440c9854e1dd2063c23d056903060bd83b68177033c06b81468167000468240ab8a4e23c2052cf2501473a4c11a8110800f089400382df1dcd00260b08008813f2a5c5408443150d02465b785271251023e48d8b230a4e2cd2019c0330c4d022e4848ab30a4e2a8203ec5b10cb501d61f2869280a70c4432c402b82362a3401580530f11017677282a880b71dcc223876e80a7014c222876c80a724744238921121a1564482404b8a4223a2012c185032a0ca421b400780020a74002c76700030afc0008007000a009412d81b3052a03b4429805b0047035c5ee4007804a001400088530601000600080051eee0b14163804b000e01744f58023017a23443ca8f410156055403a820700a60f2408085db0e0e1c7434186b50d661f6441d81f91032032c7be8cb107ba1174253866e80eb00940e2800080d7131c626402380ba001c02589eb058a0ef401280050002008c46883c90e0a199c3ca883d105a1f641a381c5107607e432a854b00ea155c3a6404b8002001402580c880bb00143b28024809309fc2d7816d13110016012800500d6012400081b304b60a5407880b107f222b2024c0c7058e0b1401283b3000e001402e8d770fda214402480b900fa02f439e880a80fb001c002805d1aee16d44288795107a012405c87050dca199c41d806b077a20b426387d903f204fc29d836d00ea05b4060827e80eb31c42bb821280bb0b1c162800700d61d24416802500ea20ec263805d09ca0f7c03e83591941017603583eb00ea059c0038005017a033c06b805d1d5236ec074407d8e92001c1ef842d06161ddc13f816d01e901d60358351004901ae0028025000e01ac000849b0c32096c0d9829505223a4c6ff822b0022002c00980a9016a02cc11884d704723cb445b8baf0fda14cc41d406b800a009403582cf0932309411685ea80d70b1c003800500ea35dc2da89eb11a2012441d85db0e0e1a0c35a82c500d501d6012800711a2001403a82c504b606cc74982c71dea3174008800b019e235c26184d7086e0c04185816d0646060c0864075858e001c00280490e920b1446888d7107620b42d987070d6a176c341806b8f2a1f640fc88d71032311c0658a4d1cae28fa024c1c50049001603580250092096c0d98291052a0b2c0038c5d016216a426184d71dfa11ac233822b06da12040be884110760014306406b804a012412d81b305220b1c0798239094212f41a980f880bf31741598cb680930b1c0128001058a07140038ef500920f2414587f70f2a017c3ec82590f890126012800100920b140e2836a80bf02e42ed868310761f640fc80e480bb009462d88850b5e06041b84049858a000414582c70091014e77a8024809300940008049031a133c5308749109a0ef2024c1c511f5009615f8024808b23c423c8b7e804b0b1c012402f85a23072012c02500a60004162825b009200bc02f815b008a060403540458002096c012830100b606ac19b8193108601f2017c075017a017c024802f00a60b14003815b13f21fb412783c910a21c0c358805d108201141688f610e7a1694488407580be0124012802f00a600040038301077a06040c5824f079227e44288707168606bc42080750756073414b822b0bd101d673d883b106a155468f405f804a06c40174049858a048c017c07500be014c0008049005e0094421815b0326045c03ec03f0a2901d60248053005e000412d82c5004a0c040c0818d00d7062c05d405f80be0126035804900a600bc1628025000e056c03e83c9037620b44208e7b011621440d1809101b601d460b897b166a3ac424082430a32389a045c24f108239ec0dd83c9017a1c0c02286510d6201d4168803f006e363c02e407d80d6056c0298049017a001c01781bb058a093c1e487f70e0e2d0c38186b1107a221c420814b169a3a244b2407581b6028c60b8c6109020db431a81a308fa018c476406b809209f4012804900a6000412d806b1b76022c483406b80a6001c01781bb0ae2009409e88d7093618645e988411cf618d2024c02f00a600041628007060205b40c68103079202940dd824f0e061c1c3688b43013e24ac024808f1cf6309a024c67f118d00be029800100ea01ac017804880eb009402982c5000e01d403e815b079202f41278f4f0fee20f43818707029621043588b43110e35d42a88b4d10d501f60128001058a033c06b801903de0604169407580a60004012807d0206001c02980010602063403a410386ae009205dc509017504061e480b910a22a0451a881f0201014e01280530ace040a091c4650049014e162805281cb0adc065c8d1148a040407e88888177074400b81ef1cc60bf41d640a5814a068c05d847d11c223c443081e707fe23b205dc97b1646) (ReplayFast.packedGroup 6 0x2d0c04d80c302063a6404a813c82070a8c3d0879f147a2dca061c01d01860a2c74c40c387d61b9c15180c30f5e0b0c3d880bf19aa15bc06d8e908187042409182d1017d026e151879f0b7a00742e7870d0d9e010c3c0809913ea1e6c1f58451031e144c1858319185603ac0c68cd481333c1c0618c1508f20554021809b13ea0074151839b02ce0c8404c85df19f63bc478e8e9902da27cc08181110baa3d143d0416785461e0460a847909c60fa40ab802b1e3a39b40328bad016602f419587e682b711dc0a6c1571e39030e1518f0713ea00740618321013211d467d8ef11d3205b416189f3039a3c7c66a40c381363c1c00e81571e3a11dc4e2830306160c6419580cd013a051c3d7409b803a026c7838c1508f205540d082a307361e7c2de88de81373c1c00e82c301360c8415180bf0f3e175c2de8f3281373c1c00e82a30f3e026c3d085d508da1d2a04dcf070546010c3c081a1003a1e7c2de85cf0e1a030c78e86e707fa11541618181017e1ebc0758d9103f205dc04d40c388ee030c5b941358aa21bd40ad8af3129104861518167139e251c1368e5e81b70f4c64d814d01b61ea2075c5cf0e1a1b3c7468c290f5101c66b087a880870b14021404782ae00aa021c01b0592010c08d832113ea03ac00e8c1508fa075a021c9f50362074c2288047008606b2023c0eb03a627d471181b10366114409087af098e0074038884b005604d40b68187008e068c6d786a301521052075ccd5003a0764190811b05922f2c60a870d08fa030c07541d999aa07640e9845113ea010c0d881ac83b3074c4fa84c5182a01c478e802b08fe05b400e82c10345074e78389f503a60b2460a8479034200740ebccfb1de23a640b689f283a706847838cd5003a2f2c38685b30592305423c86ab01d5016e153805a839b175c651412189ae2bfc09085ad0a25056e36d872d02b507162a885d11a320b8c03f41c385b632fa036c2a30695010e036818700aa0cac06980428363004413281ab1d2506b666d8eec826337c40988548834723d42eb80be83430a8c4ef418f85ae10f42d485ad07de0fb40698b45024101c62288001064637c42a480711b1d01be0378ce6820f0de439885a90032041c177418187d60de470882ef020e006439841458386140a0a0c4410a7104ee240806282471bc409d8624815b14e422880ac81cb0de46ef83c10afa152c102854481b7152c0a040af86f21884185831309cd02b61bc8157093e05e2015c0ad000200ac03b80c8815b01dc015861c80f716f4280402b805601ec0008081854e1daa03dcf1b005700ac03d82f308ee11fc00082a7109101ee015818102aa01ec000830105720b1405e8f03054e071c5f2876280f700ac0aa8181003a27d403d8e9905463c1c1cd85df064227cc66a85bb0102277c46f4081854600742d881230f421754635865880f727d40158155030200742d885d10b7233ec365870308821b1439686d103420a8c78389df073602b43d08c39182217ec2a582d11a721e6466a82c10cb201ec1c98c3080570204015847f01d23052015c02b010203a474c818f026630542d882a30f3e1e841f085d50e0e1ad412284810cf21f2c3d782dd0f3102562b68740805702040c0801d0b6203a41908e9913ea00ac08d89f305162b8466a834500a502060408001012a11fc15c40958102060418080bd058a0afc00085d1003a16c42ed8641054e1d8c3a2876900ca0b440948145021902060d18181003a02bc040809519f6110407280da812b060400e8cfb088202bc040809501b717442d887070dc61b2c37a8cfb088217743d784c7013a0c2c06d828f1d2102be04085d1030200742d880af0e061b441908ccd0f5d020604081a388fe3052040c9f50346060400e8cfb0882020426b81b31bde04842d682650a261e92040c5d10b621b2c36d801d19f611042dc8cd5098a19641858413010216a42d68e91024215443ff41a3830202bc0d0c9f5032717442d887030da2007467d811b0642014c61a8127824e335205dc0bb0d0d043e16d8df30a12043a0c7c3eb05320cf20c6c4d71d65062e26b8a3283031d9c00089dc82fb1cb437a84a5137905ee26286d10dba331c2fe416982ea36da015c311005505862228cfa82b735d42108142824f130c519410d99f62d7c38440ad89ca14bc7b7830b1ebe02b2085c44b09b503461f680d081f3174c09340b38166314a072c3eb0215036e2a7822081830f544004077987e01dc06d80c100f213d2060c32900ef13e406d82c90616001403b815b01f20c8203bc00502f601dc395811a80ef00140958161029616c40bd80c106423c7423d86cb0e5a01dc4fa844101ca05a40868e9882f70c2c0adc00501ca056a0b0c2c301b50306196800502560c2c06d80770b6213cc1618e850b56052c06089f9072e058422086cb0e5a27d43f6810d018a3a5a0b0c0e5000a0584062807682c333ec0b0802b13ed059e15189c682c30414151873e82b70c8478e847b005503063ea80c082a3124c120414b8546268a06dcdab01b504d615182ae82470c1424b8ee312b62ffc6ee4117860a125c10d402b8b6200ac38685cf0b2a289a015c6af0055036e06d8005022e046e1518bfa822f00141908c150256039408840db825600140728321182a036c07c811188fa040c2e98e4d0b41040e23e81050f2e)) (q (ReplayFast.packedGroup 6 0xfa44e2851306323c840768146819b11341f4852f0a260c6414d814681830f6440c405580aa031401640558022007c41a802d00e6000474c8011104a093c2d98054817315542e080bf05a218b4697872d03f20a2433e82c90ca6253a039c0c50002004441284771e3a11b440c842d07d611e460a8e99168e06e4056836d025a20ec09d8466805b0044000801f106a20942d9883d122a00b4039826300b6055c78e83c500ea3a644e282db03860c641958293035603b400b4073805a0044000801f122a20f441280730172055c78e83c5000216cc05f85d70cbe13f42a582e91bce12042f540b98b66093c0358e9880e70044000815b104900b60088001003e245441e85b3005a098c02d80731d32023616d82930162023411985ec80e71744035c7070d962d0c37a80651069016e412847900a30b0c60a402d8022000400f8915107a0ff44128051017e1eb42d985d70e0e19ec661880b0e6a20d4262858b0b8e01ac1e2802c80ab1c1c5a180bf1e86202a028c01100022094271847708f211b478e8c1510320c8c21683eb0a72034c06681b1002e0dd4039846b061a300c1d4835f066500d60688e9f0662034c20d401f8c92000400885b3006a014441d80550ba6116439d8e99059602e40d980550d4602c439d82cb0002116474c8011006a014441d85b300b6030424d8619003e1c445a385990b863c746e18b3c806b06cc00080110b6620f402a826308b21cec3518e931d320b2c05880b50016174401a80b981861c1c5a188250bca202a01ac5d11c46030402d818d0e0e18645a187110bce170c01a4055802200043d681b30362388c05c8055002e054c16580110002030c2d980bf0bae1aac412880b0e0e1cb42f2867b1d321b5c06a40558366002c02a8e9303e608b40bf40b99c46004400081b1036616cc06080591b5e005c0c6815301720b2c3838b430cf61eb406ac1b3000202fc12b82b1104a202c41d85e503f23a643ca82cf049607ca060ce23036201646d780171d4e06340608043083202c419180ef024901660d9800b00aa0cac74981f10b5a0162061c82508ea1fea060c2670152010a03ac5d10aa2197a016c519098a171c47a802d02e209bc35c83e300e901862e3855100c102be1ed885f0e79026e2e085510e0a1be432840658aa2019204cc5c3091617441c38e3480f723d41398f6080d716cc38e88f509fa1b2413782e9096236f420f813880d317442a8819080cb1d7468d4061891618d202dc3eb1159000e0018300808f1e7423a87a2808706cc14a402b83660b52008c0110002011c15c805b01d20074153802b00861db415f847d0ed20b440a7810c8087096c00083e918be1a1c02680cf061601a440a87710ef211cc04e402b80020a9c15c80e9003a1dbc015876d08fa0582015c0010086096c2718061088200ac79287ab1cea3a4a015c11d005501860218001054e0ae407485b90ba200742718ba9020a1c3423f84730d9e1b9c04087711eb200043b182bf06021da405780d50ef20db4035405b8022016c0238001057203a42dc85d1008600742d982a700c21d8c3b981c707d211e438e8cfb0c7e110420a80bd02ae04a4032808080c30a9c3b68f330ee5016e00880e90ba2000400e805b17521c3402382b90b660a9c6838772808f0b1c008401585b62902008c4e30086026400a807b00220c8404d8c15003a16cc151878102021104023872b1d321744060871d0f4218fc1ee80c3061610041e783a51b1e0db40308423097e04a2061c5b30e061b444fa801d0cb2049c273404786423054271802b1e3a05b473b8e6d00ca0c445d98dd48023317c34380d900220674023409b982a11fc23e80899e3a055c190407b81320a8c3cf85bd00f601fc08d8099002a0a8c3cf85bd00f601fc220809b005604c419180890a91026e4fa804309c61eac0d8819c80ff00740828cfb0baa175c74c87a107721e6203dc2a3002a305404c89f508fe11f42398f1d06421e841f5807f028201ea03fc1c1077206a477e407b85461e7c2de801d002a305423e832108e61e841f5847f1e3a010c3c08099015a05bc07540698d0e317c225810b00d2037c0a340158546026400a807b003a010c3c0832101360404220872b1d3227d40c98f1d16e6174476d872d13ea0b44616807f0902152c33b8d391d22071466a40c1899603043d783b51d21026e151847b08de3c743d084cb03fe01a469287af017e0db407b84c703f214ec376872b0d0609ec74c407b8642010c1518781003a046c3cf809b0b7a01ec23785cf1e3a1e8438687130bfe030c74c879102a2152c5798e9081870a8c00e8b7305460b4437881230f5e15bc2aa8e9101b6335200ac04305461e0404c89f5003a16cc00a80c318be1a1c099804d019a3a6418585d1013a19643d78cd5028e00640d9855d0692145c748854b1699030e00a82a3013227d404d8441031e0c6419581b11d3d026e3cf85bd003a04142eb8b72802b010c15187810132007404d8687026601340668e99061600543d7810b17561e8436682c3168619ec05f827b08ae30b200acc5f0896051c00a80d110da1e6a04dc043054602644fa801d013611040c7830b06320cac1918197035a1e6c00881ab07d60a2c1788e9919aa0a442628c2b05961b343678b43026a37b477c8e9081370a8c3cf85bd013200742e7870d0e16) (ReplayFast.packedGroup 6 0x9c027861102ba078a026c00f13e900d629385c10aa205ec37b857f039e0512017c25b0746029413f402b9a42076c5f74021839218c45f4401f907621043ec883d17da1e52007c00f00421cac0078011003e1fec010880300023a64008802b1076192441a80af08de11f440c8c1507e207fc05c402b8022000441e85d10b66062c41a891500563c74265881908de026a015c5b308f6014a010c00f10060044000801f0ff6003c41e8021106a2454015883b005e0a2c40c846f0a9a174c2d9809d17e2014c32f830b06da37d478e402f802220d441e883b0a9a24543fd802f006a36a41608794806b000423e8050805f004400088351076153474c80bf006a067c01740359e0a1b7c3978e888057025400880010042245441a883d1016007c3fd800f0b663a642e88551005a2064015858b00ea014c18583c11bbe3c72015c00108f611f478e8c15079e01bc0834021803e00845b58011000220ec0d9883d1d32153c01582d9005d00b62e1802c805f004400080bf10163a642e1883b0ba61fec2d9802b059634bc0fc87950ca211f405040218002008436b8e988043004440585c309ae06cc00f87fb0b6614442a58021103200b6247846f0c69008626b81b30a22152c2e880210ca20b2c0154021800211ec78e8379010d007e00789f9001e007c026830b000204cc74c844b002220f40108835122a13142e085510b361b345a186d91a3635d40a1830f0596120474d40218c92007e00f8263011a003c4fc800f003e00040108011101600b441d807b005d00b60088001107a20d474c85c30ba2003c035802d00aa123c40c402184c606cc02f86a2803f003c0088021003e00d40628011001e008400f80350002202c41a84c5017e20f448a80671032016441d854d00e604f478e407380021c940a4830b031e305202cc011001e008400f8095006b000474c880b106a171c01a8819091e27e402ace990b6620f42a88634806b000405f85d7100600b61f58835107a05bc2c5401f8042004400080bf1016003c0d9801f0dae20ec263802d0022003c09e800110320f8441d80bf0b663c7401a89c9182900d640c836f017e0b244f78794805b0fac3c88493026e119c2a58179059603dc058836d052a14d4129864f0dd9007e01080110002202c007801f107600b4017ce990b8616cc41e854f17e218d41b68481091e05e440c4021802200040078021036200bc5fb8054805f0004008802f103211cc2388c151e3a114401a402f80020fac51b80591e39008600880011016003c74c8021106a01cc03d8001107615542e180bf005e21d43ca407b8022000441d8e99001e01540088001122a20f441a800f07d601ec60f8f1c80f70fac00780010b6609a402c872d04ca06ac68d82cb052101ce008806b100620f2035c001002201ac40c847308e2305478e8323031d01ae0008e9907d602b478e805904ca06ac16b829106160b2c69e859a80b311fc60a84510a2606b2010c02d0041015640c847308e230540978f1c805b06cc015822b0aca0f2a010c0110002007c41d84c7036206cc4058e990b8602fc2eb85b3107a153c0108f1d005a2064247847307c2178460a872d006a1bfc220825301c500b60008e99002220ec41e854f0366202c2e180bf00560b2c69781f90f2a0b24425402b82a603c414b40218362000423f8c1508a201640d6401f89ae00aa007c011003e003c01680550186209403582db00e620ec01080ae80e70b6c00880010ff620d426282c1187a1e5441e891500e617542cf881905863d1425d80e71e3901ce3fd84c50b661b2c2c5805311ea1bd41858f1d02ea03942fc8073103101ae00080c3106a20942d98e990b8201ac41d855517e218d41b68481090e021440c406b8002030c41a882500d6000474c85d10ff613142d987070d6a01ec18583111e3a0f446ef88191ed2357a03dc00103060b043ca81750f5901ae74c85d10b6620f448a806a80ab114c3f680110002202c3fd80c30586037425d8bb70e7900b6008807b10760154016800f0186007c06280af906a20f46da801b0f2901ee02a802d0022000405f800f0186007c412848d0bae1fec41a84c50b6620f448a858b00a623d42ed8f1d0c823d1440c80730bf210040ba8f1301421e52039c7fb07ba131403d87ac80ab004400080bf0bae003c061801f106a1fb400880010ff6202c2e384c50b6602bc3d6402d8022000405f85d7001e030c00f88350b663a642e0802d10761554613402d8022007c0078001017e030c016805507a235a202ac0110002007c00780c30ff602fc01688350bae131478e8311030605b412681af03d900b641a8e990b82175c2d9883d0aa2309a007c00109c600b402a8263001e0b6c0e182c3187a0af400a8117021d003e0008073029a0044000801f00aa01cc02d88351d3217042e8802d104a16cc3838b43001e20ec07c887102b22062007c95b002216cc26f84dd01aa11341f484e50a26034c00782cb1a9d01ce0008e9900aa00b4008801f106a2094039880b01823c7416082c308c9030624585c1000200442d98711058201442e885b30f5a1e54171816880ab00b406280550022000400f8835005a01cc2d9824f1d32055c78e870716861b8c066883b01f221c406083be819b000402a8011003e20d474c85c1104a16cc06680d59032304416580d3889a))) (q (q (ReplayFast.packedGroup 6 0x84018802308f200bc2788047006701e460a40238ba200340108031160a327400e8033193a0ca40fe81a11dfe01e41cd86c680230084006801d00460a8c01a803900222824015833b048633143f087a90a9a01f201cc00d0b7217440118021003a16c40158f330e0a17fc6598120806b003423a8cb30641008e74c8031001a0084015801d004611e423a8477005e0aa403889a7137e21a46e689ac80470034010802b003a008a019c06d0209008e0118e9080630a8c006402f864a0ca439f402b9c46372c4e681b3099e00bc03b40238ba216c467d86cb02fa17da010c00d00061872006c825001a1a24010800d0032077400f8a030016004c0768f210596008c6598d2280473a6441a883b004618ca010c7ad001a031400680190b6e202c74c85d10b86122c0108727055220d441d855500c618d40c8836d01862d1c78e4021901616dc19487ed0ff6030c138400d8f5a00842db801906760774006800f107a1e5441a883b017e153426481f9027e008e65980c2801b008400c833b0b6e3a6441e8795106a20ec00680bf04c6016c31982cb0c01003626485c10aa216dc12b8f3d03f2197437486e5027e03dc338872f001a3b142f040218f5a00640138021003216dc41e8795106a008c00a847908ee030c60a8f671e39008e0d882a909a20c2c19683290d760edc3f687fb10ba206200ac83b002a15342648823017d008600c8023129e281c50589db0042090c396872f0cca1b9c2ff802b160a27fa017c0430522025c05a828c805715442c083c1078a26ec1928dbf055205b43d48219123e1c82011c5b70032202c41e8e99004620d4013c9cd0366133c62e402380d2018478e847901860c946e68c1480430bd458f854b138227fa00fc8fd025633cc02e8ebc8033000c416401185462542007c26301e5003623b846d13d621bc56b83cd065e01e405e84f712b605b413a8a8e8013034407d82f70d41000e02682c7009a0b140118009003e013412d800f0022138c01082bf1c0a000c0b6800d004e00e4020801907e2124469280830a1610fa013c25b033602cc0138294801b003c026825b00221e5400382bf049e16cc26b8ec31d761fdc3be8027034e08bc60d8543107a152c2938b4c80070044007804d04b6007c004802300421e5470283010056000c01b803f005e1df44e9883b02e600343fd402f857e038469240038012013412d801f0046008411180028057003c026801f0012008c01083011e82004412d87951c0a135c1f98ebb041a213401b877d004e05cc3fd82931b1e08ac3f483110055008612d834c80331fec41d89d3001b191c3f44003809a0c0400780110f2a000c07f80a91d9a08ac02b8dfb0efa2f540f0820a80130134163800f009a007c011825b09c6003401082c50032332400480270a52069a013c5a904b610ac155401989c60044007804d000e009c12d85090f2a0c0400188431e8200fc01b80a713a6006449f891b121e20cc18340278a3a00ba010c011001e013400f80230896317c343825b04fa015c5e280b702ca0a4411581bf0ef90036026825b003e0b140068033052208ac2b083ca803300443ca8173009a096c1808033004e0a44018822b00410036008800f009a007c01184e3007a00d412d8795018e09440b980551792332479280bb1bf200342d48163003201245f080390fee1ca40fd403d8776147201ac00f00221df2019c23704520f2a017c0c704a2013a013c011001e1e540b9804d000602a414b822b00ae0082011c00f009a0b14271802e801b09440068199086a00ca006c00d02be015c313401f809a007c4a5825b02d5007e02682c7009a0b1400784e3004e147401a8347009a004400f80231e4a00f473a88da80470044007804d006a009c00f84e30a3a096c01181b700b1007e271851d00a6096c00385b3057e0c0c045824f10a2023c38386b50dc6007c26b80871d860db40498090804f01341628035009a009c13e8011001e0944063815519f201146934059802216cc0268007057e093c42885db0d1a003c128825b052a0a4463a82cb037e071c4a08ed511f1008e0678022808b071c0b98794804f003c1288011018e138c0aa804d000e096c2d98281057e09fc127816d1e4a011427d830310a201246ea863b0bb60fc4334811319f2320c66981c714b21e5408c8026808b09440638044806b0134163804d058a003c27180350a3a013412d801100a6031c128815500b206dc1d3405989c6096c00382bf04fe3c947498e411cea00e402c84530fda320467b811f18810166271808b1eb2106408a80910936186407e8cd0806b0134163804d058a00d2027c57100cd011602c81ca806b017c01a800f09c63c94026825b036e3a4a01ac00f00be05b41288011018e01340038bc9006a23d42628834806b013c01a804480bf003c1288011018e013402f830104b60e9c12d8629036a241c22987ed1af9017e0268301057e003c1288011018e001c271805500e6017c06b807480bf094412785b310a21c1c02f8b43046a01aa03ac15500ae33e460081d5038d01ce007801104a2031c02c8d6a80d706f449889451e862492033c1bb1afd017e54b809f150e026455a405982aa091a02ac51d1a4d014e055884e806b014c23c88f3006a23a2029cb81006a2de2027c93108f2213a013c6f50cae08fc4fd85830432) (ReplayFast.packedGroup 5 0x4612d827f030a065400581d0801b002412d8003001a133c0db8c5c801b0024163800d0012096c1d1400d802a002412d800304fe06540c28011174e1f0412d827f057e001c1628001001a03a400983250031004e2e880cb002e00ec0e2864c801b05b43ca824f018e20f43be87fb0b6a00343f480131b6e012a00cce371b1d004600a80090006110400840138f2a093c063883d03f61fa43fd85b50d9636dc37a872d11e60194474401184b60b1415f827f000e000405180110026134467284ef156202c40068e6d17fa0e0c4fc82510ae2005c06381bb0fd235ec6b7838f1889005e00e82b9061211fc04040158012000c00a845304b609fc0ca80010146004400984ef04d5004612d80110145005612d802504fd004662e82350021000e004800100060324416400f865a0c6c014871e801300244fa400b89a63a9c3c680168013002c00d800880170024007800b03120cd47ad8d811b7201dc185880b0ff60f6c1648f1d0ff611ec41d85d31a4612ec6bc401185ce16ba007c00905920024007800b031201dc6c08db906160ca4450883b0fda1fec25d8284801f00247ad800b80063ca2004c00b001224e4007800b0012000c30e89f500220cd4013801f064203d478e847b054601fa004c00b13f2003c4fa80030c3a00640ee8cd5002a3a642e8801d0b62002c748855100123c7419a832108f62d32004c00f1d3200740048ba90e162d0c38985ff00c9006600589f9001e3a6400e800b000618740088ba90e162d0c38985ff13ea3a44013806519a900464fa83350235002600780030c3a27d400584410012004408d401585461e02007c9f50032003c0ee800f00161cac007800b00320cd419d8d230ff620ec41a8e9900223c743ef847b01f22062008c44f0dc1003e00789f90015003e00c8b050f5a002c00c800f0ff620d43ca883d1a46004400f8f1d08f6025400a401f879e2b8c192800d0402069403782a91ca238641c240118016006440588350b8e1e5441e800f0ff6348c74c85d10aa200b440c80111e3a11ec2ed86510c820b4417280bf0d3e0142008cae3001a0db41bc8a03107604ec743400f80320cd4005400d9b960f3c57183250e45002e4fa800d1e0e002c344800b001a00740088021003e00ac19d800f029616c47488cd50f5e16ec365854d1e661bd46218088803f004401a802080230034010802b001a0084008847908ea0c84194803309e10046006802101ea0074018801100da00742298bd10209004607a832903420aa43f081048017003400e80210022008c0ee801f0d76280c005801301da3c8414a82cb033e3a6466a87af1e0a155477540239d32)) (q (ReplayFast.packedGroup 1 0x24001800d163629d4004800d00060b14000825100220afc1638005000e1e540638cb31e82003c79884f7040e06ec2b8800b1a52353401b820f1889) (ReplayFast.packedGroup 0 0x2800100063dc2002c9dd0007001400680090006133c62a84f2800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26806 : (runProg 6 (evenMask 217) (s26806,get4 s26806 0) p26806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h54 h64 h69 h76 h87 h94 h96 h100 h116 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123) u128 128)
  have good : Claims4 f s26806 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4869 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1049 u23 23),Z5411,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2151,(R Z6837 u116 116),Z2151,Z2151⟩,Z3337⟩,⟨⟨(R u7 Z304 7),Z4960,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R Z5549 u124 124),Z1341,Z1341⟩,⟨Z2401,Z7124,Z2401,Z2401⟩,Z3595⟩,⟨⟨Z620,Z5085,Z620,Z620⟩,⟨(R u65 Z1700 65),Z5756,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7460,Z2632,Z2632⟩,Z3837⟩,⟨⟨Z892,(R Z5290 u124 124),Z892,Z892⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5852 u124 124),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7770,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4885 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1116 94),Z5457,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2194,Z6926,Z2194,Z2194⟩,Z3412⟩,⟨⟨(R u1 Z389 1),Z5005,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5575 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7209,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3665⟩,⟨⟨Z667,Z5161,Z667,Z667⟩,⟨Z1746,Z5776,Z1746,Z1746⟩,⟨Z2673,Z7514,Z2673,Z2673⟩,Z3876⟩,⟨⟨(R Z938 u23 23),Z5323,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1954,(R Z5869 u124 124),Z1954,Z1954⟩,⟨(R u57 Z2944 57),Z7843,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4903 u12 12) u76 76) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1196 32),Z5480,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2242,Z6988,Z2242,Z2242⟩,Z3458⟩,⟨⟨Z447,Z5025,Z447,Z447⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5714,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7316,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3756⟩,⟨⟨(R u7 Z720 7),(R Z5190 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u36 36),Z5797,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7621 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4673⟩,⟨⟨Z974,Z5374,Z974,Z974⟩,⟨Z2030,(R Z6343 u116 116),Z2030,Z2030⟩,(R u57 Z3029 57),(R (R Z4809 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4935 u124 124),Z247,Z247⟩,⟨(R u121 Z1271 121),(R Z5504 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2320,Z7059,Z2320,Z2320⟩,Z3524⟩,⟨⟨(R Z492 u76 76),(R Z5045 u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5735,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2556,Z7392,Z2556,Z2556⟩,Z3793⟩,⟨⟨(R u65 Z845 65),Z5229,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5822,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u87 Z2855 87),Z7677,(R u87 Z2855 87),(R u87 Z2855 87)⟩,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u28 Z990 28),Z5392,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u57 Z2095 57),Z6764,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3232 u64 64),(R (R Z4852 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4873 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5416,Z1076,Z1076⟩,⟨Z2161,Z6871,Z2161,Z2161⟩,Z3355⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4964 u124 124),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u28 Z1350 28),Z5559,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2405,(R Z7143 u116 116),Z2405,Z2405⟩,Z3614⟩,⟨⟨Z635,(R Z5113 u124 124),Z635,Z635⟩,⟨Z1706,Z5762,Z1706,Z1706⟩,⟨Z2652,Z7475,Z2652,Z2652⟩,Z3854⟩,⟨⟨Z903,Z5304,Z903,Z903⟩,⟨Z1925,Z5856,Z1925,Z1925⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7780 u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4889 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5464,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2217,Z6937,Z2217,Z2217⟩,Z3420⟩,⟨⟨(R u65 Z415 65),Z5009,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5579 u124 124),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2463,Z7259,Z2463,Z2463⟩,Z3689⟩,⟨⟨(R Z678 u30 30),(R Z5170 u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u100 Z1752 100),Z5780,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2681,Z7521,Z2681,Z2681⟩,Z3880⟩,⟨⟨(R u87 Z944 87),(R Z5338 u124 124),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R Z1973 u118 118),Z6005,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2961 121),(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4914,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u23 23),Z5489,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2254,Z7005,Z2254,Z2254⟩,Z3495⟩,⟨⟨(R Z462 u12 12),Z5033,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5720,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2518 57),Z7339,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩,⟨⟨(R u32 Z772 32),Z5199,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1805,Z5802,Z1805,Z1805⟩,⟨(R Z2771 u125 125),Z7639,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),Z5378,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2052 u36 36),(R Z6527 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3033 57),(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,Z4943,Z269,Z269⟩,⟨(R u121 Z1279 121),Z5534,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7069,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3534⟩,⟨⟨(R Z517 u12 12),(R Z5049 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5740,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2582 u54 54),Z7407,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3805⟩,⟨⟨(R u65 Z856 65),Z5260,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5831,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2862,Z7701,Z2862,Z2862⟩,(R (R Z4754 u12 12) u76 76)⟩,⟨⟨Z1008,Z5397,Z1008,Z1008⟩,⟨(R u121 Z2112 121),Z6793,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3257,(R (R (R Z4857 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4877 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5423,Z1088,Z1088⟩,⟨Z2177,Z6892,Z2177,Z2177⟩,Z3375⟩,⟨⟨(R u7 Z338 7),Z4972,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1389 u92 92) u123 123),Z5565,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2428,Z7167,Z2428,Z2428⟩,Z3627⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5148,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1729,Z5768,Z1729,Z1729⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7484 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3861⟩,⟨⟨Z908,(R Z5310 u124 124),Z908,Z908⟩,⟨Z1935,Z5861,Z1935,Z1935⟩,⟨(R u57 Z2935 57),Z7786,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4894 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5468,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2226,(R Z6944 u116 116),Z2226,Z2226⟩,Z3428⟩,⟨⟨(R u65 Z424 65),Z5014,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),Z5583,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2478 u64 64),Z7295,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3710⟩,⟨⟨(R u94 Z692 94),(R Z5176 u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1756,(R Z5784 u124 124),Z1756,Z1756⟩,⟨Z2719,Z7582,Z2719,Z2719⟩,Z3885⟩,⟨⟨(R u87 Z950 87),Z5366,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u7 Z1981 7),Z6067,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4921,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5494,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u100 Z2279 100),Z7022,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3503⟩,⟨⟨Z483,Z5037,Z483,Z483⟩,⟨(R u32 Z1557 32),Z5727,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 Z2538 121),Z7350,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5207,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u100 Z1848 100),(R Z5809 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2830,(R Z7658 u116 116),Z2830,Z2830⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z982,Z5383,Z982,Z982⟩,⟨(R u100 Z2068 100),(R Z6695 u116 116),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,Z4948,Z292,Z292⟩,⟨(R u28 Z1291 28),Z5539,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2356 62),Z7076,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3566⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5054 u124 124),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u1 Z1666 1),(R Z5745 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7428,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3825⟩,⟨⟨Z873,Z5270,Z873,Z873⟩,⟨Z1893,(R Z5837 u124 124),Z1893,Z1893⟩,⟨(R Z2872 u103 103),Z7712,(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R (R Z4760 u12 12) u76 76)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5402,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u121 Z2121 121),Z6800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4861 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4881 u12 12) u76 76) u124 124),Z35,Z35⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5429 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6911,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3382⟩,⟨⟨(R u7 Z342 7),(R Z4977 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1393 u123 123),Z5571,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7182,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3644⟩,⟨⟨Z653,Z5154,Z653,Z653⟩,⟨(R u100 Z1740 100),(R Z5772 u124 124),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2667,(R Z7499 u116 116),Z2667,Z2667⟩,Z3868⟩,⟨⟨Z913,Z5319,Z913,Z913⟩,⟨(R Z1948 u54 54),Z5865,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2940 57),(R Z7794 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4898 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5474,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2236 u123 123),Z6976,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3446⟩,⟨⟨(R u65 Z431 65),Z5018,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z5710,Z1485,Z1485⟩,⟨(R (R Z2501 u110 110) u128 128),Z7301,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3733⟩,⟨⟨(R u7 Z710 7),Z5182,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z5788 u124 124),Z1765,Z1765⟩,⟨(R Z2743 u54 54),Z7612,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z4349⟩,⟨⟨Z970,Z5370,Z970,Z970⟩,⟨(R u7 Z1993 7),Z6313,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57),(R (R Z4805 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4927,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z5498,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2304,(R Z7032 u116 116),Z2304,Z2304⟩,Z3517⟩,⟨⟨(R Z487 u76 76),Z5041,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u87 Z1590 87),Z5731,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 Z2547 121),(R Z7368 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩,⟨⟨(R u1 Z814 1),Z5217,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1855 100),(R Z5816 u124 124),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2842,Z7673,Z2842,Z2842⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z986,Z5387,Z986,Z986⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,(R u62 Z3182 62),(R (R (R Z4824 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4955,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u94 Z1320 94),Z5544,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u62 Z2364 62),Z7101,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3585⟩,⟨⟨Z602,(R Z5071 u124 124),Z602,Z602⟩,⟨(R u65 Z1692 65),(R Z5752 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7442 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3829⟩,⟨⟨Z885,Z5274,Z885,Z885⟩,⟨Z1905,(R Z5845 u124 124),Z1905,Z1905⟩,⟨Z2888,(R Z7721 u116 116),Z2888,Z2888⟩,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨Z1032,Z5407,Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R Z6816 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322,(R (R Z4865 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4870 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z1062 87),(R Z5413 u124 124),(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨Z2157,Z6850,Z2157,Z2157⟩,Z3351⟩,⟨⟨(R u7 Z306 7),Z4961,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1346 28),Z5550,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2402,(R Z7126 u116 116),Z2402,Z2402⟩,Z3596⟩,⟨⟨Z621,Z5105,Z621,Z621⟩,⟨(R u65 Z1701 65),Z5758,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,Z7464,Z2634,Z2634⟩,Z3839⟩,⟨⟨Z894,Z5298,Z894,Z894⟩,⟨(R Z1922 u69 69),Z5853,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7772,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4886 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1119 94),Z5458,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2207,Z6928,Z2207,Z2207⟩,Z3413⟩,⟨⟨(R u1 Z392 1),Z5006,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5576,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2454,Z7221,Z2454,Z2454⟩,Z3674⟩,⟨⟨(R Z675 u30 30),Z5162,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u100 Z1749 100),(R Z5777 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2675,Z7516,Z2675,Z2675⟩,Z3877⟩,⟨⟨(R Z940 u23 23),Z5326,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1963,Z5870,Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z7850,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z4910,Z87,Z87⟩,⟨(R u32 Z1197 32),Z5483,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2243,(R Z6990 u116 116),Z2243,Z2243⟩,Z3470⟩,⟨⟨Z458,Z5029,Z458,Z458⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5715 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2507,Z7326,Z2507,Z2507⟩,Z3758⟩,⟨⟨(R u7 Z722 7),Z5191,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1793 100),Z5799,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7622,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4721 u124 124)⟩,⟨⟨(R u28 Z975 28),Z5375,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2038,Z6469,Z2038,Z2038⟩,(R u57 Z3030 57),(R (R Z4810 u12 12) u76 76)⟩⟩,⟨⟨⟨Z265,Z4936,Z265,Z265⟩,⟨(R u121 Z1274 121),Z5505,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,Z7061,Z2332,Z2332⟩,Z3527⟩,⟨⟨Z493,Z5046,Z493,Z493⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5736 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2560,(R Z7393 u116 116),Z2560,Z2560⟩,Z3800⟩,⟨⟨(R u65 Z847 65),Z5231,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1866 100),(R Z5826 u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2856,Z7682,Z2856,Z2856⟩,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨Z993,Z5393,Z993,Z993⟩,⟨(R u57 Z2097 57),Z6773,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3233 u64 64),(R (R Z4853 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4874 u12 12) u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5417 u124 124),Z1077,Z1077⟩,⟨Z2162,Z6873,Z2162,Z2162⟩,Z3357⟩,⟨⟨(R u7 Z335 7),Z4965,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z5560,Z1358,Z1358⟩,⟨Z2407,Z7148,Z2407,Z2407⟩,Z3615⟩,⟨⟨Z644,Z5138,Z644,Z644⟩,⟨Z1712,Z5765,Z1712,Z1712⟩,⟨Z2655,Z7476,Z2655,Z2655⟩,Z3858⟩,⟨⟨Z904,(R Z5305 u124 124),Z904,Z904⟩,⟨Z1928,(R Z5858 u124 124),Z1928,Z1928⟩,⟨(R (R Z2928 u118 118) u128 128),Z7782,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4891 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5465,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2219,Z6939,Z2219,Z2219⟩,Z3422⟩,⟨⟨(R u65 Z418 65),(R Z5010 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z5580,Z1447,Z1447⟩,⟨Z2472,(R Z7263 u116 116),Z2472,Z2472⟩,Z3696⟩,⟨⟨Z679,Z5172,Z679,Z679⟩,⟨(R u100 Z1753 100),(R Z5781 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2684,Z7533,Z2684,Z2684⟩,Z3881⟩,⟨⟨Z945,Z5363,Z945,Z945⟩,⟨(R (R Z1974 u110 110) u118 118),Z6007,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2962 121),(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4915,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 Z1209 87),Z5490,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2269,(R Z7007 u116 116),Z2269,Z2269⟩,Z3498⟩,⟨⟨Z472,(R Z5034 u124 124),Z472,Z472⟩,⟨Z1553,Z5722,Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z7342,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3763⟩,⟨⟨(R u32 Z774 32),Z5202,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5804,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2825,(R Z7641 u116 116),Z2825,Z2825⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u28 Z979 28),Z5379,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2053 u36 36),Z6577,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u28 Z3081 28),(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,Z4944,Z270,Z270⟩,⟨(R u121 Z1280 121),Z5536,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7071,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3545⟩,⟨⟨Z519,Z5050,Z519,Z519⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5741 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2585 u54 54),Z7417,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3806⟩,⟨⟨Z859,(R Z5266 u124 124),Z859,Z859⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5833 u124 124),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u87 Z2864 87),(R Z7703 u116 116),(R u87 Z2864 87),(R u87 Z2864 87)⟩,(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R Z1017 u92 92),Z5399,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2115 121),Z6794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z4858 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4878 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5424,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6894,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3376⟩,⟨⟨(R u7 Z339 7),Z4973,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1390 u92 92) u123 123),Z5566,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2430,(R Z7168 u116 116),Z2430,Z2430⟩,Z3632⟩,⟨⟨(R Z650 u69 69),Z5150,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1732,Z5769,Z1732,Z1732⟩,⟨(R (R Z2663 u116 116) u123 123),Z7485,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3862⟩,⟨⟨Z909,(R Z5312 u124 124),Z909,Z909⟩,⟨Z1937,(R Z5862 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2936 57),(R Z7789 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4895 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5469,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2228,Z6955,Z2228,Z2228⟩,Z3441⟩,⟨⟨(R u65 Z427 65),Z5015,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R Z5584 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2480 u64 64),Z7296,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3713⟩,⟨⟨(R u94 Z695 94),Z5178,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1757,Z5785,Z1757,Z1757⟩,⟨Z2735,(R Z7586 u116 116),Z2735,Z2735⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z952,Z5367,Z952,Z952⟩,⟨(R u7 Z1984 7),Z6071,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4802 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4922,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1235,Z5495,Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7025 u116 116),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3505⟩,⟨⟨Z484,Z5038,Z484,Z484⟩,⟨(R u32 Z1560 32),Z5728,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2541 121),(R Z7351 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),Z5208,(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R u100 Z1849 100),Z5810,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2831,Z7659,Z2831,Z2831⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z983,Z5384,Z983,Z983⟩,⟨Z2070,Z6705,Z2070,Z2070⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4821 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R Z4950 u124 124),Z293,Z293⟩,⟨(R u28 Z1302 28),Z5541,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2358 62),Z7078,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3568⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5056 u124 124),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u1 Z1672 1),Z5746,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7430,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3826⟩,⟨⟨Z877,Z5271,Z877,Z877⟩,⟨Z1897,Z5838,Z1897,Z1897⟩,⟨Z2878,Z7718,Z2878,Z2878⟩,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5403,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2123 121),(R Z6804 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3263 u123 123) u125 125),(R (R Z4862 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4882 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1110 94),Z5430,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6919,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3384⟩,⟨⟨(R u7 Z343 7),Z4978,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5572,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2450 u79 79),Z7184,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3649⟩,⟨⟨Z654,(R Z5155 u124 124),Z654,Z654⟩,⟨(R u100 Z1741 100),Z5773,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2668,Z7506,Z2668,Z2668⟩,Z3873⟩,⟨⟨Z914,Z5320,Z914,Z914⟩,⟨(R Z1949 u54 54),(R Z5866 u124 124),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2941 57),(R Z7813 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4899 u12 12) u76 76) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z5476,Z1182,Z1182⟩,⟨(R Z2238 u123 123),Z6978,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3451⟩,⟨⟨Z436,(R Z5019 u124 124),Z436,Z436⟩,⟨Z1487,Z5711,Z1487,Z1487⟩,⟨(R (R Z2503 u110 110) u128 128),Z7303,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3735⟩,⟨⟨(R u7 Z714 7),Z5184,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1777,Z5791,Z1777,Z1777⟩,⟨(R Z2744 u54 54),Z7618,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4567⟩,⟨⟨Z971,(R Z5371 u124 124),Z971,Z971⟩,⟨(R u7 Z1995 7),Z6315,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57),(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4929,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),Z5500,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2316,Z7047,Z2316,Z2316⟩,Z3519⟩,⟨⟨(R Z488 u76 76),Z5042,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1592,Z5732,Z1592,Z1592⟩,⟨(R u121 Z2548 121),Z7379,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩,⟨⟨(R u1 Z817 1),Z5218,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1857 100),Z5818,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2848 u23 23),Z7674,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),(R Z5388 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2086 57),Z6725,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4956,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1322,Z5546,Z1322,Z1322⟩,⟨(R u62 Z2365 62),Z7112,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3589⟩,⟨⟨Z605,Z5073,Z605,Z605⟩,⟨(R u65 Z1694 65),Z5753,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7455,Z2613,Z2613⟩,Z3830⟩,⟨⟨Z887,(R Z5275 u124 124),Z887,Z887⟩,⟨Z1914,Z5846,Z1914,Z1914⟩,⟨Z2897,Z7722,Z2897,Z2897⟩,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R Z1044 u23 23),Z5408,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2131,Z6818,Z2131,Z2131⟩,Z3325,(R (R (R Z4866 u12 12) u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4871 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1064 87),Z5414,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2159,(R Z6854 u116 116),Z2159,Z2159⟩,Z3352⟩,⟨⟨(R u7 Z311 7),Z4962,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u28 Z1347 28),Z5552,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2403,Z7139,Z2403,Z2403⟩,Z3610⟩,⟨⟨Z623,Z5106,Z623,Z623⟩,⟨(R u65 Z1703 65),Z5760,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z7468,Z2635,Z2635⟩,Z3840⟩,⟨⟨Z899,(R Z5301 u124 124),Z899,Z899⟩,⟨(R (R Z1923 u69 69) u103 103),Z5854,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7774 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4887 u12 12) u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1125 u118 118),Z5459,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2210,Z6933,Z2210,Z2210⟩,Z3415⟩,⟨⟨(R u1 Z398 1),Z5007,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1409 28),Z5577,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2459,Z7232,Z2459,Z2459⟩,Z3675⟩,⟨⟨(R Z676 u30 30),(R Z5163 u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u100 Z1750 100),Z5778,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2677,Z7518,Z2677,Z2677⟩,Z3878⟩,⟨⟨(R Z942 u23 23),Z5333,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5871 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7851 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1198,(R Z5486 u124 124),Z1198,Z1198⟩,⟨Z2245,Z6991,Z2245,Z2245⟩,Z3472⟩,⟨⟨Z459,Z5030,Z459,Z459⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5716,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u57 Z2509 57),Z7328,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3759⟩,⟨⟨Z758,(R Z5192 u124 124),Z758,Z758⟩,⟨(R u100 Z1794 100),(R Z5800 u124 124),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7628 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z976,Z5376,Z976,Z976⟩,⟨Z2044,Z6471,Z2044,Z2044⟩,(R u57 Z3031 57),(R (R (R Z4811 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨Z267,Z4941,Z267,Z267⟩,⟨(R u121 Z1276 121),(R Z5508 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7062,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3528⟩,⟨⟨(R Z514 u12 12),Z5047,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5737,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2576,Z7394,Z2576,Z2576⟩,Z3801⟩,⟨⟨(R u65 Z853 65),(R Z5233 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5827,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u87 Z2858 87),(R Z7683 u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z997,Z5394,Z997,Z997⟩,⟨(R u57 Z2099 57),Z6775,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3234 u64 64),(R (R Z4854 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4875 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z5420,Z1079,Z1079⟩,⟨Z2166,Z6878,Z2166,Z2166⟩,Z3372⟩,⟨⟨(R u7 Z336 7),Z4969,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,Z5562,Z1379,Z1379⟩,⟨Z2411,Z7154,Z2411,Z2411⟩,Z3619⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5139,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1717,(R Z5766 u124 124),Z1717,Z1717⟩,⟨Z2658,(R Z7477 u116 116),Z2658,Z2658⟩,Z3859⟩,⟨⟨Z905,Z5306,Z905,Z905⟩,⟨Z1929,Z5859,Z1929,Z1929⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7784,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4892 u12 12) u76 76) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5466,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2222,Z6940,Z2222,Z2222⟩,Z3425⟩,⟨⟨(R u65 Z421 65),Z5011,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,Z5581,Z1461,Z1461⟩,⟨(R Z2475 u64 64),Z7287,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3707⟩,⟨⟨Z683,Z5173,Z683,Z683⟩,⟨(R u100 Z1754 100),Z5782,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2689 u36 36),(R Z7537 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3882⟩,⟨⟨Z947,Z5364,Z947,Z947⟩,⟨(R (R Z1975 u110 110) u118 118),Z6041,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z2963 121),(R (R (R Z4797 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4917,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1215 87),(R Z5492 u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u100 Z2270 100),Z7010,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3500⟩,⟨⟨Z473,Z5035,Z473,Z473⟩,⟨(R u32 Z1554 32),Z5725,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2525 57),Z7347,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3775⟩,⟨⟨(R Z780 u12 12),Z5204,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1845 100),(R Z5805 u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2826,Z7642,Z2826,Z2826⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z980,(R Z5380 u124 124),Z980,Z980⟩,⟨(R Z2056 u36 36),Z6579,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u28 Z3091 28),(R (R Z4818 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z4945,Z290,Z290⟩,⟨Z1288,Z5537,Z1288,Z1288⟩,⟨(R u62 Z2351 62),Z7073,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3546⟩,⟨⟨Z535,(R Z5052 u124 124),Z535,Z535⟩,⟨Z1659,Z5743,Z1659,Z1659⟩,⟨(R Z2586 u54 54),Z7419,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3809⟩,⟨⟨Z864,Z5268,Z864,Z864⟩,⟨Z1871,Z5834,Z1871,Z1871⟩,⟨(R u87 Z2866 87),Z7706,(R u87 Z2866 87),(R u87 Z2866 87)⟩,(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5400,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u121 Z2117 121),Z6795,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4859 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4879 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5425,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6895,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3378⟩,⟨⟨(R u7 Z340 7),Z4974,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5569,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2433,Z7169,Z2433,Z2433⟩,Z3635⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5152,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1734 u36 36),Z5770,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7490,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3863⟩,⟨⟨Z910,Z5316,Z910,Z910⟩,⟨Z1939,Z5863,Z1939,Z1939⟩,⟨(R u57 Z2938 57),Z7791,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4782 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4896 u12 12) u76 76) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5471 u124 124),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2230,(R Z6957 u116 116),Z2230,Z2230⟩,Z3443⟩,⟨⟨(R u65 Z428 65),Z5016,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u30 30),(R Z5586 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2487,Z7298,Z2487,Z2487⟩,Z3716⟩,⟨⟨(R Z700 u110 110),Z5180,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1758,(R Z5786 u124 124),Z1758,Z1758⟩,⟨(R Z2740 u54 54),Z7599,(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R (R (R Z4041 u12 12) u76 76) u124 124)⟩,⟨⟨Z958,Z5368,Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z6095 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4923,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u57 Z1239 57),Z5496,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,Z3506⟩,⟨⟨Z485,Z5039,Z485,Z485⟩,⟨Z1566,Z5729,Z1566,Z1566⟩,⟨(R u121 Z2542 121),Z7364,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z5212,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u100 Z1851 100),(R Z5812 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2836,Z7661,Z2836,Z2836⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),Z5385,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u100 Z2073 100),Z6717,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4822 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4951,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1313 u30 30),Z5542,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u62 Z2360 62),Z7089,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3569⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5063,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1680,(R Z5748 u124 124),Z1680,Z1680⟩,⟨(R (R Z2610 u116 116) u122 122),Z7438,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3827⟩,⟨⟨Z882,Z5272,Z882,Z882⟩,⟨Z1902,(R Z5841 u124 124),Z1902,Z1902⟩,⟨Z2884,Z7719,Z2884,Z2884⟩,(R (R Z4762 u12 12) u76 76)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5404,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2125 121),Z6807,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3317,(R (R Z4863 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4883 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1113 94),Z5454,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2189,Z6923,Z2189,Z2189⟩,Z3385⟩,⟨⟨(R u7 Z344 7),Z5002,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5573,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7196,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3651⟩,⟨⟨Z657,Z5157,Z657,Z657⟩,⟨Z1743,Z5774,Z1743,Z1743⟩,⟨Z2670,Z7508,Z2670,Z2670⟩,Z3874⟩,⟨⟨Z915,Z5321,Z915,Z915⟩,⟨(R Z1950 u54 54),Z5867,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z2942 57),Z7837,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4901 u12 12) u76 76) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 Z1193 32),Z5478,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2239 u123 123),(R Z6980 u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3452⟩,⟨⟨Z440,Z5020,Z440,Z440⟩,⟨(R Z1499 u125 125),Z5712,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7305 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3738⟩,⟨⟨(R u7 Z716 7),(R Z5185 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u36 36),(R Z5794 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2757,Z7619,Z2757,Z2757⟩,Z4575⟩,⟨⟨(R u28 Z972 28),Z5372,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1996 7),Z6335,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57),(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4931,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),(R Z5501 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2318,Z7049,Z2318,Z2318⟩,Z3521⟩,⟨⟨(R Z489 u76 76),Z5043,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u87 Z1594 87),Z5733,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 Z2550 121),Z7384,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3787⟩,⟨⟨(R u1 Z823 1),Z5221,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1859 100),Z5819,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2852,Z7675,Z2852,Z2852⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u28 Z988 28),Z5390,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u57 Z2089 57),Z6742,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211,(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4958,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u94 Z1331 94),Z5547,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u62 Z2367 62),Z7114,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3591⟩,⟨⟨Z609,Z5080,Z609,Z609⟩,⟨(R u65 Z1695 65),Z5754,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z7457,Z2620,Z2620⟩,Z3833⟩,⟨⟨Z888,Z5276,Z888,Z888⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5848 u124 124),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7728 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R (R Z4766 u12 12) u76 76) u124 124)⟩,⟨⟨(R Z1046 u23 23),Z5409,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2136,Z6823,Z2136,Z2136⟩,Z3326,(R (R Z4867 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4872 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u69 69),(R Z5415 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2160,Z6863,Z2160,Z2160⟩,Z3353⟩,⟨⟨(R u7 Z315 7),Z4963,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1349 28),(R Z5557 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2404,Z7141,Z2404,Z2404⟩,Z3613⟩,⟨⟨Z632,Z5109,Z632,Z632⟩,⟨(R u65 Z1704 65),Z5761,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,Z7474,Z2637,Z2637⟩,Z3841⟩,⟨⟨Z902,Z5302,Z902,Z902⟩,⟨Z1924,(R Z5855 u124 124),Z1924,Z1924⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7776,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4888 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5460,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2212,Z6935,Z2212,Z2212⟩,Z3418⟩,⟨⟨(R u1 Z405 1),Z5008,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5578,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2461,Z7242,Z2461,Z2461⟩,Z3677⟩,⟨⟨(R Z677 u30 30),Z5169,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u100 Z1751 100),Z5779,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2679,(R Z7520 u116 116),Z2679,Z2679⟩,Z3879⟩,⟨⟨(R Z943 u23 23),Z5336,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1972 u110 110),(R Z5872 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2948 57),(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z1200 32),Z5488,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2248,Z7003,Z2248,Z2248⟩,Z3491⟩,⟨⟨(R Z461 u12 12),Z5032,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5718,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u57 Z2512 57),Z7337,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3760⟩,⟨⟨(R u32 Z761 32),Z5198,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u100 Z1799 100),Z5801,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7637,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z977,Z5377,Z977,Z977⟩,⟨Z2050,Z6477,Z2050,Z2050⟩,(R u57 Z3032 57),(R (R Z4812 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,Z4942,Z268,Z268⟩,⟨(R u121 Z1277 121),Z5532,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7064,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R Z515 u12 12),Z5048,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u32 Z1614 32),Z5738,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2581 u54 54),Z7405,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3803⟩,⟨⟨(R u65 Z854 65),Z5234,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5830 u124 124),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u87 Z2860 87),Z7699,(R u87 Z2860 87),(R u87 Z2860 87)⟩,(R (R Z4753 u12 12) u76 76)⟩,⟨⟨Z999,(R Z5395 u124 124),Z999,Z999⟩,⟨(R u57 Z2100 57),Z6787,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3235 u64 64),(R (R Z4856 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4876 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5421,Z1082,Z1082⟩,⟨Z2171,Z6888,Z2171,Z2171⟩,Z3373⟩,⟨⟨(R u7 Z337 7),Z4971,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5564 u124 124),Z1384,Z1384⟩,⟨Z2413,Z7159,Z2413,Z2413⟩,Z3620⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5146 u124 124),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1720,Z5767,Z1720,Z1720⟩,⟨(R (R Z2660 u116 116) u123 123),Z7478,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3860⟩,⟨⟨Z906,(R Z5308 u124 124),Z906,Z906⟩,⟨Z1931,(R Z5860 u124 124),Z1931,Z1931⟩,⟨(R u57 Z2933 57),(R Z7785 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4893 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5467,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2224,Z6942,Z2224,Z2224⟩,Z3427⟩,⟨⟨(R u65 Z422 65),Z5013,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R Z5582 u124 124),Z1464,Z1464⟩,⟨(R Z2477 u64 64),Z7294,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3708⟩,⟨⟨Z689,Z5175,Z689,Z689⟩,⟨Z1755,Z5783,Z1755,Z1755⟩,⟨(R Z2690 u36 36),Z7572,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3884⟩,⟨⟨(R u87 Z948 87),Z5365,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6043,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4798 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4919 u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1221,Z5493,Z1221,Z1221⟩,⟨(R u100 Z2273 100),Z7016,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3501⟩,⟨⟨Z476,Z5036,Z476,Z476⟩,⟨(R u32 Z1556 32),Z5726,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 Z2535 121),Z7349,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R Z5206 u124 124),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R u100 Z1846 100),Z5808,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2827,Z7654,Z2827,Z2827⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),Z5381,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u100 Z2067 100),Z6597,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z3092 u64 64),(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,Z4946,Z291,Z291⟩,⟨(R u28 Z1290 28),Z5538,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 Z2354 62),Z7075,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3550⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5053,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u1 Z1663 1),Z5744,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z7425,Z2596,Z2596⟩,Z3823⟩,⟨⟨Z871,Z5269,Z871,Z871⟩,⟨Z1879,(R Z5835 u124 124),Z1879,Z1879⟩,⟨(R u87 Z2869 87),Z7711,(R u87 Z2869 87),(R u87 Z2869 87)⟩,(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R Z1019 u116 116),(R Z5401 u124 124),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u121 Z2119 121),Z6798,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4860 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4880 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5426,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2186 u122 122),Z6897,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3380⟩,⟨⟨(R u7 Z341 7),Z4975,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5570 u124 124),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2439,Z7173,Z2439,Z2439⟩,Z3642⟩,⟨⟨Z652,Z5153,Z652,Z652⟩,⟨(R u100 Z1739 100),Z5771,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2665 u123 123),Z7495,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3866⟩,⟨⟨Z911,Z5317,Z911,Z911⟩,⟨(R Z1945 u54 54),(R Z5864 u124 124),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2939 57),(R Z7792 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4897 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5472,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2233,Z6965,Z2233,Z2233⟩,Z3445⟩,⟨⟨(R u65 Z430 65),Z5017,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),Z5709,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2489,Z7300,Z2489,Z2489⟩,Z3722⟩,⟨⟨(R u7 Z707 7),(R Z5181 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,Z5787,Z1763,Z1763⟩,⟨(R Z2741 u54 54),Z7606,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z4215⟩,⟨⟨(R u87 Z961 87),Z5369,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1990 7),Z6155,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4804 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z4926,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u57 Z1242 57),(R Z5497 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2299,Z7031,Z2299,Z2299⟩,Z3509⟩,⟨⟨Z486,(R Z5040 u124 124),Z486,Z486⟩,⟨(R Z1579 u23 23),(R Z5730 u124 124),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u121 Z2544 121),Z7366,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3783⟩,⟨⟨Z811,Z5215,Z811,Z811⟩,⟨(R u100 Z1853 100),Z5815,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2839,Z7667,Z2839,Z2839⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u28 Z985 28),Z5386,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6719,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4952,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u94 Z1319 94),Z5543,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u62 Z2362 62),Z7091,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3570⟩,⟨⟨Z599,Z5064,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5750 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7440,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3828⟩,⟨⟨Z883,Z5273,Z883,Z883⟩,⟨Z1903,Z5844,Z1903,Z1903⟩,⟨Z2885,Z7720,Z2885,Z2885⟩,(R (R Z4763 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z5406 u124 124),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6812,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319,(R (R Z4864 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4884 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5456,Z1114,Z1114⟩,⟨Z2190,Z6925,Z2190,Z2190⟩,Z3388⟩,⟨⟨Z387,Z5004,Z387,Z387⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5574,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7198,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3663⟩,⟨⟨Z663,Z5158,Z663,Z663⟩,⟨Z1744,Z5775,Z1744,Z1744⟩,⟨Z2671,(R Z7510 u116 116),Z2671,Z2671⟩,Z3875⟩,⟨⟨Z917,Z5322,Z917,Z917⟩,⟨Z1951,(R Z5868 u124 124),Z1951,Z1951⟩,⟨(R u57 Z2943 57),(R Z7838 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4902 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,(R Z5479 u124 124),Z1195,Z1195⟩,⟨(R Z2241 u123 123),Z6986,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3456⟩,⟨⟨Z446,Z5024,Z446,Z446⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5713,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2505 u128 128),Z7314,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3739⟩,⟨⟨(R u7 Z719 7),(R Z5188 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1788 u36 36),Z5796,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,Z7620,Z2764,Z2764⟩,(R Z4581 u124 124)⟩,⟨⟨Z973,Z5373,Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z6341 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57),(R (R Z4808 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4933,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),Z5502,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2319,Z7055,Z2319,Z2319⟩,Z3522⟩,⟨⟨(R Z490 u76 76),Z5044,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u87 Z1597 87),Z5734,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 Z2551 121),(R Z7386 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨(R u65 Z840 65),Z5225,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1862 100),(R Z5821 u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2853,(R Z7676 u116 116),Z2853,Z2853⟩,(R (R (R Z4749 u12 12) u76 76) u124 124)⟩,⟨⟨Z989,Z5391,Z989,Z989⟩,⟨(R u57 Z2091 57),Z6758,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3231,(R (R Z4851 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4959,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5548,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u62 Z2368 62),Z7122,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3594⟩,⟨⟨Z611,Z5083,Z611,Z611⟩,⟨(R u65 Z1698 65),Z5755,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z7459 u116 116),Z2623,Z2623⟩,Z3835⟩,⟨⟨Z891,(R Z5283 u124 124),Z891,Z891⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5850 u124 124),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7732 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4767 u12 12) u76 76)⟩,⟨⟨(R Z1047 u23 23),(R Z5410 u124 124),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2147,Z6833,Z2147,Z2147⟩,Z3335,(R (R Z4868 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26806 ok26806)
