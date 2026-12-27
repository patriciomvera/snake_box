import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s31757 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119856096297000) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 864790088797028392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 891787497707831304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 7231916400593078714404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9664798854) (lf 125353654616164) (lf 9664798854) (lf 9664798854)) (node (lf 11879702699) (lf 1116987273641852972) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 7453367386077380771848) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162383) (lf 7969930289725995352120) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 125356405981236) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 954868679756546112) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 7305793435686459179020) (lf 66526963769417) (lf 66526963769417)) (lf 3522875)) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1008922872280514644) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 7674638250666331865110) (lf 6913024035) (lf 6913024035)) (lf 3244399))) (node (node (node (lf 1204359) (lf 1026919680415924276) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 117653516124200) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495239061920104516) (lf 5903651732698609958920) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007219) (lf 7231916401692590342182) (lf 2007219) (lf 2007219))) (node (node (lf 86321394720901) (lf 116558702215196) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751766673) (lf 9150503893848021368884) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 765688905285664780) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 46732801187861) (lf 136351656640566) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 1008911877164236864) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558295504352788506) (lf 738678302235164692) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162443)) (node (node (lf 123158188531856) (lf 15033303136) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111747289283) (lf 8634103170363527299168) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 7305631313796454940698) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 105562176553024) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 819749695013699628) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301325) (lf 6272631650169745866760) (lf 121510062301325) (lf 121510062301325)) (node (lf 16711884985) (lf 7969930279830390702118) (lf 16711884985) (lf 16711884985))) (node (node (lf 385055) (lf 14227767336) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 8043645207327418089526) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 7231817308207136849932) (lf 121510599237829) (lf 121510599237829)) (lf 3326247)) (node (node (lf 117659959222406) (lf 123158187999296) (lf 117659959222406) (lf 117659959222406)) (node (lf 12550758555) (lf 1035945568885194824) (lf 12550758555) (lf 12550758555)) (node (lf 14832803997) (lf 882796790993436692) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 8338730055520019054755) (lf 1053928081825529884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1103490770692259866) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 7969930273233320935450) (lf 15504007367) (lf 15504007367)) (lf 12214951990))) (node (node (node (lf 1122439) (lf 1117004867103031372) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 954857686519414828) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 6494019600652427411464) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 7305793455477668479024) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 117659287601196) (lf 2214731789) (lf 2214731789)) (node (lf 134152768102564) (lf 1053942375879884854) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384919) (lf 7674593209172499939340) (lf 14564384919) (lf 14564384919)) (lf 3391797)) (node (node (lf 1286173) (lf 116561923440716) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 136347495825480) (lf 4362477601) (lf 4362477601)) (node (lf 15101305049) (lf 936857579513495572) (lf 15101305049) (lf 15101305049)) (lf 3375461)) (node (node (lf 125905692565637) (lf 85769423749148) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 6051162634893771505672) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630361895557480490) (lf 7305793446681575456800) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 15436177510)))) (node (node (node (node (lf 155659) (lf 128652189450280) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 864791188308672552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439491) (lf 74774172827656) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584211025) (lf 7231952429390097743908) (lf 7584211025) (lf 7584211025))) (node (node (lf 352267) (lf 1117019160754192486) (lf 352267) (lf 352267)) (node (lf 1433771) (lf 864790089333997620) (lf 1433771) (lf 1433771)) (node (lf 123159329751184) (lf 7453376393276635529224) (lf 123159329751184) (lf 123159329751184)) (node (lf 3293455) (lf 7674755369545411149892) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 7896161332227578953792) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043093) (lf 7969885229540465754124) (lf 136903762043093) (lf 136903762043093)) (lf 3195205)) (node (node (lf 10625756950164884652048) (lf 128657222615126) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 1117009263874408532) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7969822184643240591382) (lf 15369789635) (lf 15369789635)) (lf 3482023))) (node (node (node (lf 1335435) (lf 1116991672695062580) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 1026937269984591912) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 7305604282303086018568) (lf 114912724082885) (lf 114912724082885)) (node (lf 134155586912434) (lf 7231952430489609371686) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995960976) (lf 8412697181293080428596) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 891789696731086860) (lf 14698569923) (lf 14698569923)) (lf 3277083)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 1053947873438023744) (lf 105565532897460) (lf 105565532897460)) (node (lf 14698569931) (lf 891800691847462932) (lf 14698569931) (lf 14698569931)) (lf 3342667)) (node (node (lf 2886000675) (lf 136354743648356) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 1117015860944175200) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 6272640667264605274138) (lf 125909316706469) (lf 125909316706469)) (lf 1105931))) (node (node (node (lf 9463472261) (lf 1035933474257109003) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 864785691287486508) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 7305649318299359805448) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941725) (lf 7231952432688632627242) (lf 1941725) (lf 1941725))) (node (node (lf 1187979) (lf 15301640232) (lf 1187979) (lf 1187979)) (node (lf 6863008549520194945170) (lf 963870381587365942) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364932) (lf 6051252709085342334988) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244331)) (node (node (lf 85231410240267290920763402) (lf 12885819456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953542831) (lf 1008926169741606984) (lf 12953542831) (lf 12953542831)) (node (lf 1843419) (lf 828755793682972692) (lf 1843419) (lf 1843419)) (lf 3359063)) (node (node (lf 55528894275619) (lf 7822194192156302082076) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 1103483074916057126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008761233574) (lf 7305649331493499338784) (lf 127008761233574) (lf 127008761233574)) (lf 13691314252))) (node (node (node (lf 1122313) (lf 1008923973604081750) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 963864885774172204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 7674611221371986198536) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 7969885249331675054128) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 128654404042796) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 954865381221662778) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430036119) (lf 7305676342096147333132) (lf 14430036119) (lf 14430036119)) (lf 3522869)) (node (node (lf 18143888187405) (lf 126457528238156) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 9150566957436944203852) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101272225) (lf 972891874627551252) (lf 15101272225) (lf 15101272225)) (lf 3506533)) (node (node (lf 1026915284114751620) (lf 8412724189696705167388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 7305541231908302716936) (lf 44535120437257) (lf 44535120437257)) (node (lf 129758144315562) (lf 7674737335355692335136) (lf 129758144315562) (lf 129758144315562)) (lf 16644104312)))) (node (node (node (node (lf 548883) (lf 864785695515344940) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 102262098051112) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478226456714) (lf 6124994647185017716744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974931) (lf 7674728330355460833316) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 136348770959472) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 8486367063997741006900) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 7969903241739952013320) (lf 6107603027) (lf 6107603027)) (lf 3227925)) (node (node (lf 5570207763) (lf 112162400469046) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 9150539929242110165056) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221012) (lf 936831191234035732) (lf 136354006221012) (lf 136354006221012)) (lf 3211591)) (node (node (lf 106113677893777) (lf 125358956118106) (lf 106113677893777) (lf 106113677893777)) (node (lf 42336097181763) (lf 1008923971792142422) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007331) (lf 7453376400973216923670) (lf 15504007331) (lf 15504007331)) (lf 3473779))) (node (node (node (lf 1597603) (lf 1035927976698888203) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 1035951066443415592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 6125039683181291503624) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007221) (lf 7969822193439333613606) (lf 2007221) (lf 2007221))) (node (node (lf 7526974222789667537028) (lf 136349911810076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 1026919678603984948) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 76973196083212) (lf 46734814781461) (lf 46734814781461)) (lf 3244321)) (node (node (lf 10256777031044682629126) (lf 126456320278586) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136352328261812) (lf 112157702848584) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101305051) (lf 792723697592205332) (lf 15101305051) (lf 15101305051)) (lf 3490125)) (node (node (lf 11476967587) (lf 15704391786) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1103464381204840456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307497435301) (lf 7969741122048971030554) (lf 130307497435301) (lf 130307497435301)) (lf 123154362793995))) (node (node (node (lf 13221601413) (lf 116557561364552) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 8633941012189639344172) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 738665113061720072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991297) (lf 7969822195638356869162) (lf 991297) (lf 991297))) (node (node (lf 1433739) (lf 16643981352) (lf 1433739) (lf 1433739)) (node (lf 1387139475112869924) (lf 918834387058524214) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 47834326425623) (lf 7305631306099873546252) (lf 47834326425623) (lf 47834326425623)) (lf 3440941)) (node (node (lf 102814874558611) (lf 14362001480) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581231) (lf 1053965465221333064) (lf 1581231) (lf 1581231)) (node (lf 1794263) (lf 972874282441244692) (lf 1794263) (lf 1794263)) (lf 3359067)) (node (node (lf 55528894341157) (lf 8633850931400998748188) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 1103496270263746616) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1884388) (lf 7674593220167616217120) (lf 1884388) (lf 1884388)) (lf 14362402902))) (node (node (node (lf 9740205138888510980100) (lf 1035947767908483083) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 8412724198492798189612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 7305703361494888349704) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293449) (lf 7453367412465659838520) (lf 3293449) (lf 3293449))) (node (node (lf 5436219409) (lf 102266661453876) (lf 5436219409) (lf 5436219409)) (node (lf 11437512781245968597014) (lf 1026922976333332538) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 48934106603593) (lf 6789194529629104635916) (lf 48934106603593) (lf 48934106603593)) (lf 3522871)) (node (node (lf 87971467575436) (lf 117661971955796) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033730115) (lf 9150593979034708475980) (lf 5033730115) (lf 5033730115)) (node (lf 123709890896033) (lf 7305631311597431685142) (lf 123709890896033) (lf 123709890896033)) (lf 3424615)) (node (node (lf 30239321546787) (lf 9150593952646429409308) (lf 30239321546787) (lf 30239321546787)) (node (lf 12101460473106039095304) (lf 675614712372822024) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906726093) (lf 6789149506826970382372) (lf 15906726093) (lf 15906726093)) (lf 963856091493089308)))) (node (node (node (node (lf 1138821) (lf 94567329038380) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 1008911876090232872) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921925) (lf 7231799291609604079624) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 7969885242734605287460) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 100066027552796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 963869282075738164) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839151123) (lf 693631310173995020) (lf 5839151123) (lf 5839151123)) (lf 3211543)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 8634058116775067467840) (lf 66524279119913) (lf 66524279119913)) (node (lf 190221619183690) (lf 882790193923571732) (lf 190221619183690) (lf 190221619183690)) (lf 3342663)) (node (node (lf 105563922071696) (lf 136354072559706) (lf 105563922071696) (lf 105563922071696)) (node (lf 55531042054213) (lf 1008926170815397978) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 6051252716781923729434) (lf 1876069) (lf 1876069)) (lf 3408249))) (node (node (node (lf 1409359877) (lf 1116992772475125814) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 1117021358502264872) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871693) (lf 7305631303900850290696) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798647) (lf 7969876236634862157862) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 12482723880) (lf 253969) (lf 253969)) (node (lf 12550840499) (lf 8264979114614571089974) (lf 12550840499) (lf 12550840499)) (node (lf 1531270608053633044) (lf 6051225687487578062860) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211559)) (node (node (lf 118209782145171) (lf 112163071557696) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 116555749425224) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 936838887815544852) (lf 15101305045) (lf 15101305045)) (lf 3293521)) (node (node (lf 12013854883) (lf 810733698323644444) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839556) (lf 1103490769752735756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808136231) (lf 7305793443383040573466) (lf 61029808136231) (lf 61029808136231)) (lf 1138728))) (node (node (node (lf 73735) (lf 9060614216) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 94565516771372) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 7305658325498614562824) (lf 5436465223) (lf 5436465223)) (node (lf 3162371) (lf 7231952435987167510576) (lf 3162371) (lf 3162371))) (node (node (lf 1695919) (lf 105564659515436) (lf 1695919) (lf 1695919)) (node (lf 101716973740197) (lf 963870383332311094) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384979) (lf 6789140486433576091660) (lf 14564384979) (lf 14564384979)) (lf 3211569)) (node (node (lf 981870491076804746) (lf 15435874376) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1499311) (lf 1117018059967332424) (lf 1499311) (lf 1499311)) (node (lf 1843297) (lf 891820483057057812) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 125905692565667) (lf 810733702350274588) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 1103500669249847366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 7231952427191074488352) (lf 1925227) (lf 1925227)) (lf 15033524320))) (node (node (node (lf 79174032212100) (lf 1035951066443415563) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 9150593961442522431532) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 7305739390291907379208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 7969885253729721565240) (lf 3244301) (lf 3244301))) (node (node (lf 14026940557) (lf 116560312827956) (lf 14026940557) (lf 14026940557)) (node (lf 12416639143) (lf 954865383100809274) (lf 12416639143) (lf 12416639143)) (node (lf 66526426882121) (lf 7231952416195958210572) (lf 66526426882121) (lf 66526426882121)) (lf 3391803)) (node (node (lf 120957017759884) (lf 126458065109076) (lf 120957017759884) (lf 120957017759884)) (node (lf 97322144410151951708749891) (lf 963886876006727764) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6913040483) (lf 6494001593950499291158) (lf 6913040483) (lf 6913040483)) (lf 3391851)) (node (node (lf 56628540203047) (lf 864785690750451752) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829174300739) (lf 747672307484491784) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906480301) (lf 6789167521225479897124) (lf 15906480301) (lf 15906480301)) (lf 98965375057960))))) (node (node (node (node (node (lf 155653) (lf 123154362794024) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 981883680853491752) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 909801896485748744) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143666798638) (lf 7305703376888051138596) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9664798852) (lf 1117018060974129252) (lf 9664798852) (lf 9664798852)) (node (lf 11879702695) (lf 819754095744565300) (lf 11879702695) (lf 11879702695)) (node (lf 123159329751244) (lf 7674728314962298044424) (lf 123159329751244) (lf 123159329751244)) (node (lf 3211535) (lf 972878681964478520) (lf 3211535) (lf 3211535))) (node (node (lf 14027071633) (lf 126455917625396) (lf 14027071633) (lf 14027071633)) (node (lf 12282290327) (lf 963875879145504832) (lf 12282290327) (lf 12282290327)) (node (lf 12691792317210438565960) (lf 7674728317161321299980) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3350935)) (node (node (lf 35736342749213) (lf 123159664394326) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 9150593983432754987092) (lf 13624729795) (lf 13624729795)) (node (lf 7181459523) (lf 7231952421693516349462) (lf 7181459523) (lf 7181459523)) (lf 3285391))) (node (node (node (lf 1335431) (lf 1053941278180196404) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145828) (lf 119852807815208) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1495239061920104460) (lf 6125012661583527231496) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 7305703377987562766374) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 954862084565925940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698602707) (lf 792710503452540940) (lf 14698602707) (lf 14698602707)) (lf 3162395)) (node (node (lf 10182836931262867980292) (lf 105565599039546) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136901614297269) (lf 9150593972437638709312) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853195) (lf 747685501624123412) (lf 14832853195) (lf 14832853195)) (lf 3195211)) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 1026943867859796064) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848296484) (lf 7674566195271317061658) (lf 195719848296484) (lf 195719848296484)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 954868683179196480) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 8043600165833586163756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323533) (lf 6493992579054663139336) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905573990584) (lf 6789194546121779052586) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 647199) (lf 14362001448) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 864791191529979958) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 7305604284502109274124) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3457321)) (node (node (lf 1269787) (lf 125357211287616) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1053959967663112264) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 891803990382395412) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 1351717) (lf 6641602571436743295004) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1103490771094913056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007335) (lf 6125057710773940551712) (lf 15504007335) (lf 15504007335)) (lf 12483387450))) (node (node (node (lf 1237127) (lf 963886877550231636) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 9150539918246993887276) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 6789167505832317108232) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 7674728336952530599984) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 123156845821996) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 9150639002936354357302) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 7969741114352389636108) (lf 119311441649815) (lf 119311441649815)) (lf 3424565)) (node (node (lf 18143888236565) (lf 117661435084876) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526449) (lf 954875278705459276) (lf 12953526449) (lf 12953526449)) (node (lf 15101305041) (lf 972886377069330452) (lf 15101305041) (lf 15101305041)) (lf 3391845)) (node (node (lf 125906229436549) (lf 7896161312436369653788) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 6272523563778688778248) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 7674728328156437577760) (lf 129207851638955) (lf 129207851638955)) (lf 15704580202)))) (node (node (node (node (lf 286731) (lf 9060614184) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 1008906378532012072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 5682272789415183171592) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584210993) (lf 7305739405685070168100) (lf 7584210993) (lf 7584210993))) (node (node (lf 614411) (lf 128651921064042) (lf 614411) (lf 614411)) (node (lf 1433767) (lf 7822284277342989189172) (lf 1433767) (lf 1433767)) (node (lf 123159329734800) (lf 7674737322161552801800) (lf 123159329734800) (lf 123159329734800)) (node (lf 3326223) (lf 7969903274725300846660) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 8043735284817523802176) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930391) (lf 7969930265536739541004) (lf 136904298930391) (lf 136904298930391)) (lf 3227973)) (node (node (lf 87046201075363972919820304) (lf 14362214486) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 981902374027870294) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7305793441184017317910) (lf 15369789603) (lf 15369789603)) (lf 3359091))) (node (node (node (lf 1597579) (lf 1116991672963498036) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1008923970718318632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 7674539163777948139528) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 7305739406784581795878) (lf 2040053) (lf 2040053))) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995944592) (lf 981883682330198068) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 909804095509004300) (lf 14698569875) (lf 14698569875)) (lf 3326235)) (node (node (lf 47830836371475) (lf 117660227125306) (lf 47830836371475) (lf 47830836371475)) (node (lf 1116998273120780468) (lf 9150639008433912496192) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14698569883) (lf 936836688792256532) (lf 14698569883) (lf 14698569883)) (lf 3375437)) (node (node (lf 3422871587) (lf 128658296356966) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311429) (lf 9150639028225121796196) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 6789149501329412243482) (lf 15906676933) (lf 15906676933)) (lf 85771235328007))) (node (node (node (lf 11074084997) (lf 1053947874981527616) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 7822284272944942678060) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 7453223270889304653832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16376496348) (lf 7305739408983605051434) (lf 16376496348) (lf 16376496348))) (node (node (lf 1187975) (lf 15435874344) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 981884780365283382) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716100) (lf 6125039685380314759180) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3309867)) (node (node (lf 85232590831888008332066826) (lf 136352327729216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581243) (lf 1053962166686400584) (lf 1581243) (lf 1581243)) (node (lf 15101255887) (lf 909820588183601172) (lf 15101255887) (lf 15101255887)) (lf 3490135)) (node (node (lf 29140078370853) (lf 8264916049926136627228) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486173379) (lf 1103490771497566246) (lf 127007486173379) (lf 127007486173379)) (node (lf 16711999717) (lf 6494001599448057430048) (lf 16711999717) (lf 16711999717)) (lf 13691347020))) (node (node (node (lf 40134925950981) (lf 1035945568885194763) (lf 40134925950981) (lf 40134925950981)) (node (lf 1062946280693907620) (lf 8265123224305089069100) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695947) (lf 7969759126551875895304) (lf 1695947) (lf 1695947)) (node (lf 3211529) (lf 7674755358550294872112) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 11543642156) (lf 5435957257) (lf 5435957257)) (node (lf 11437233557518980268054) (lf 963872580610621498) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 972895731106496662) (lf 7453250294686092181516) (lf 972895731106496662) (lf 972895731106496662)) (lf 3359031)) (node (node (lf 88521223397517) (lf 128656551526476) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115221553312) (lf 8412724216084984234060) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101206689) (lf 114356591919124) (lf 15101206689) (lf 15101206689)) (lf 3539301)) (node (node (lf 1026919682161262724) (lf 8486511165991677591580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166948361) (lf 7674476113383164837896) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062978719843958954) (lf 7969885240535582031904) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 16644137080)))) (node (node (node (node (lf 548899) (lf 94567060275244) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 105557948629032) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 6272568599774962565128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 7969876235535350530084) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 10469310492) (lf 1663115) (lf 1663115)) (node (lf 62125695672361) (lf 8633941016587685855284) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933443) (lf 7969930263337716285448) (lf 5704933443) (lf 5704933443)) (lf 3277077)) (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136297) (lf 8043744292016778559552) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354476007638) (lf 738675003700232212) (lf 136354476007638) (lf 136354476007638)) (lf 3227975)) (node (node (lf 123705863938193) (lf 126458467762266) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734143692867) (lf 9150593984532266614870) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442819) (lf 7674737329858134196246) (lf 15772442819) (lf 15772442819)) (lf 3506547))) (node (node (node (lf 7158066364012550996100) (lf 100064618741814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 1053965465221333032) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871749) (lf 6493974564656153624584) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147479) (lf 828753598283710502) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 11543085096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187619) (lf 1053941276368257076) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 5682272791614206427148) (lf 48933972254741) (lf 48933972254741)) (lf 3277089)) (node (node (lf 10256777044238822162438) (lf 12483166266) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 1117004865827602504) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 828752495148040212) (lf 14832853205) (lf 14832853205)) (lf 3178833)) (node (node (lf 12013838499) (lf 136355146301546) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 1103490769484300296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 6789167515727921758234) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 10470088732))) (node (node (node (lf 13221798021) (lf 117656804573256) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 9150449846254446313516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898083468) (lf 6494001586253917896712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 925793) (lf 7969876238833885413418) (lf 925793) (lf 925793))) (node (node (lf 1695883) (lf 98967589650476) (lf 1695883) (lf 1695883)) (node (lf 1387139475112869908) (lf 9150503894947532996662) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 65426780905495) (lf 7674566187574735667212) (lf 65426780905495) (lf 65426780905495)) (lf 3457325)) (node (node (lf 120407060603027) (lf 14630469704) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550856879) (lf 123152819290184) (lf 12550856879) (lf 12550856879)) (node (lf 1794255) (lf 882806686598234132) (lf 1794255) (lf 1794255)) (lf 3391835)) (node (node (lf 88253503491431971867082756) (lf 774704905331245084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035941177349128326) (lf 1103490773510832196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644882660) (lf 7305676353091263610912) (lf 16644882660) (lf 16644882660)) (lf 14362435670))) (node (node (node (lf 79791760605864921497911300) (lf 119855828041818) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 8486511174787770613804) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 7674638242969750470664) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326217) (lf 7674728341350577111096) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 105565196386356) (lf 9731940489) (lf 9731940489)) (node (lf 12416639155) (lf 1053944574500208698) (lf 12416639155) (lf 12416639155)) (node (lf 66526426882133) (lf 7305703363693911605260) (lf 66526426882133) (lf 66526426882133)) (lf 3178809)) (node (node (lf 120957017759898) (lf 119860995244116) (lf 120957017759898) (lf 120957017759898)) (node (lf 5033746499) (lf 9150639015030982262860) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 6125057705276382412822) (lf 123709622460577) (lf 123709622460577)) (lf 3457383)) (node (node (lf 30239724216359) (lf 9150638988642703196188) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039078920) (lf 693629111150739464) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906726061) (lf 7305658340891777351716) (lf 15906726061) (lf 15906726061)) (lf 981870490002604060)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 1026926274868150312) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921869) (lf 7305586267904576503816) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 7969930278730879074340) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000833945388945089052676) (lf 105563585773596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 1008905279020531764) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 720652908340871180) (lf 14430150867) (lf 14430150867)) (lf 3227927)) (node (node (lf 12013756563) (lf 125356540198966) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 9150566950839874437184) (lf 66524816023593) (lf 66524816023593)) (node (lf 190221619183642) (lf 891797393312530452) (lf 190221619183642) (lf 190221619183642)) (lf 3408201)) (node (node (lf 123156108116112) (lf 125359358771296) (lf 123156108116112) (lf 123156108116112)) (node (lf 55531042086981) (lf 1053962167089184858) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542276) (lf 6125039693076896153626) (lf 195719848542276) (lf 195719848542276)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 1035930175722176523) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 7084360466799689891884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 7674566185375712411656) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986667575) (lf 7674737338654227218470) (lf 7986667575) (lf 7986667575))) (node (node (lf 385041) (lf 12885426216) (lf 385041) (lf 385041)) (node (lf 12148170915) (lf 837769593765707830) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 6125012663782550487052) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227943)) (node (node (lf 100065692762246) (lf 116561118134336) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414162721943142426) (lf 1117009263874179144) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 972867685371379732) (lf 15101305037) (lf 15101305037)) (lf 3342673)) (node (node (lf 15235080355) (lf 864776894657396764) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 134701180551188) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 7969876230037792391194) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 11543863340))) (node (node (node (lf 188423) (lf 136348502523976) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 918828889500385324) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 7674593206973476683784) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 7305739412282139934768) (lf 3187075) (lf 3187075))) (node (node (lf 927837190414745734) (lf 11543314476) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1098979476296319140) (lf 981884781841825846) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441748167) (lf 7969732107153134878732) (lf 119311441748167) (lf 119311441748167)) (lf 3244337)) (node (node (lf 981886983818403978) (lf 15704342600) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105565600006318) (lf 126451354222664) (lf 105565600006318) (lf 105565600006318)) (node (lf 53332287299617) (lf 909834881834975252) (lf 53332287299617) (lf 53332287299617)) (lf 3539291)) (node (node (lf 125906229436579) (lf 8264961085922410414108) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 630578715964833800) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 7305739403486046912544) (lf 61030076604459) (lf 61030076604459)) (lf 15301927012))) (node (node (node (lf 79174032212100) (lf 1053965467436007520) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 1026915280557473836) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 7674674271766769500168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260685) (lf 891813888671662136) (lf 3260685) (lf 3260685))) (node (node (lf 10805715081) (lf 117659824472116) (lf 10805715081) (lf 10805715081)) (node (lf 12416639127) (lf 963872582355566650) (lf 12416639127) (lf 12416639127)) (node (lf 53332287332425) (lf 7305739392490930634764) (lf 53332287332425) (lf 53332287332425)) (lf 3440955)) (node (node (lf 2214846491) (lf 128657088397396) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 9150548947436481200212) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 6789149499130388987926) (lf 7181475939) (lf 7181475939)) (lf 3441003)) (node (node (lf 88858040197222780681601030) (lf 94562832187432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 792708304429285384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1067481769849749676) (lf 7305676355290286866468) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 9328721960))))) (node (node (node (node (node (lf 286725) (lf 125353654517800) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 1008905279020367912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243971) (lf 936823494652624904) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143398363182) (lf 7674638258362913259556) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 106507) (lf 126451354222603) (lf 106507) (lf 106507)) (node (lf 1450159) (lf 7084387492795500675124) (lf 1450159) (lf 1450159)) (node (lf 1008921229322190992) (lf 7969876220142187741192) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303))) (node (node (lf 14027202705) (lf 128654940913716) (lf 14027202705) (lf 14027202705)) (node (lf 828762948696850582) (lf 1053947873035092032) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691900403601495457864) (lf 7969876222341210996748) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3547567)) (node (node (lf 53330676293661) (lf 125358687682646) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1053958868554301524) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 7305739397988488773654) (lf 15504023779) (lf 15504023779)) (lf 3309935))) (node (node (node (lf 1597575) (lf 98965107114036) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218129416) (lf 123151745351720) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1495237412451287052) (lf 6272586614173472079880) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 7674638259462424887334) (lf 1859763) (lf 1859763))) (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995961004) (lf 963869283820683316) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430134467) (lf 828739301008375820) (lf 14430134467) (lf 14430134467)) (lf 3195163)) (node (node (lf 10182981046450943836164) (lf 12482838586) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 1026926275673751616) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853147) (lf 828750296124751892) (lf 14832853147) (lf 14832853147)) (lf 3244363)) (node (node (lf 2617548835) (lf 128658162139236) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 1053965465624068192) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 7969714100451206758426) (lf 15369789637) (lf 15369789637)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 963875882433953856) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 819749697698054188) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 6789140484234552836104) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007277) (lf 7305703380186586021930) (lf 2007277) (lf 2007277))) (node (node (lf 647215) (lf 14630469672) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 9150449851752004452406) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854716114) (lf 7674539165976971395084) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3162411)) (node (node (lf 50031738724379) (lf 126456722931776) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 117655261069384) (lf 102816283967642) (lf 102816283967642)) (node (lf 8265136760400524181660) (lf 936839987327189012) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490133)) (node (node (lf 29139809902627) (lf 774704902646890524) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217785703672605851654) (lf 1103489671851704356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 6493992592248802672672) (lf 15503777959) (lf 15503777959)) (lf 12886007872))) (node (node (node (lf 1368199) (lf 116557293158484) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 8043744281021662281772) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 7231889363602151653384) (lf 14027448519) (lf 14027448519)) (node (lf 3547567) (lf 7969876242132420296752) (lf 3547567) (lf 3547567))) (node (node (lf 5435957261) (lf 125355869110316) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 1116992771199991862) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134471) (lf 6789167508031340363788) (lf 14430134471) (lf 14430134471)) (lf 3473717)) (node (node (lf 18143888236557) (lf 123158993305676) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526433) (lf 963882477960216652) (lf 12953526433) (lf 12953526433)) (node (lf 15101304993) (lf 936859778536783892) (lf 15101304993) (lf 15101304993)) (lf 3424613)) (node (node (lf 810742502000967812) (lf 8043735265026314502172) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 6493884492663606050824) (lf 48933166964745) (lf 48933166964745)) (node (lf 129758144512202) (lf 7969876233336327274528) (lf 129758144512202) (lf 129758144512202)) (lf 1106032)))) (node (node (node (node (lf 548875) (lf 9329049640) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 100063074762792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 5903633718300100444168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856716849) (lf 7674674287159932289060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155211) (lf 128652189499498) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 8043645206227906461748) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 7969885227341442498568) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 7969930296323065118788) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 105565330604086) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 8486457142587358347328) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930389) (lf 693636807732150292) (lf 136904298930389) (lf 136904298930389)) (lf 3342661)) (node (node (lf 10625756967207516225552) (lf 136353804124246) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 9150566962934502342742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 7674728322658879438870) (lf 15772475619) (lf 15772475619)) (lf 3391859))) (node (node (node (lf 1335443) (lf 864791193073483830) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1117012562409111592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 7969687068957837836296) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007269) (lf 7453313359374526644262) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 8412724202890844700724) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 936825693675880460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178785)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (node (lf 136351858475188) (lf 1116998268758130752) (lf 136351858475188) (lf 136351858475188)) (node (lf 14698504347) (lf 972865486348091412) (lf 14698504347) (lf 14698504347)) (lf 3440973)) (node (node (lf 6644097059) (lf 15435956326) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 1117021358502314090) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 7231871359099246788634) (lf 15906676901) (lf 15906676901)) (lf 112159246352395))) (node (node (node (lf 13221568645) (lf 1116998269764829248) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 8043645201829859950636) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 7674584199774221926408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991345) (lf 7453313361573549899818) (lf 991345) (lf 991345))) (node (node (lf 1433745) (lf 15704342568) (lf 1433745) (lf 1433745)) (node (lf 31339638579237) (lf 100063074910262) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 6789122472035066576908) (lf 1761367) (lf 1761367)) (lf 3326251)) (node (node (lf 85232590957988797898440714) (lf 13690830920) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953510063) (lf 119854284357704) (lf 12953510063) (lf 12953510063)) (node (lf 1843415) (lf 828759092217905172) (lf 1843415) (lf 1843415)) (lf 3178841)) (node (node (lf 55528357437477) (lf 8412490002516081475612) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 1103489673193881656) (lf 127008023044291) (lf 127008023044291)) (node (lf 16644882660) (lf 6789149504627947126816) (lf 16644882660) (lf 16644882660)) (lf 14228185172))) (node (node (node (lf 40134926016521) (lf 117656804786262) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062946280693907596) (lf 981879284283686956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695943) (lf 6789194527430081380360) (lf 1695943) (lf 1695943)) (node (lf 3227913) (lf 7969930285327948841008) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 136350985551916) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695334) (lf 981886979388538938) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1777753) (lf 7674611223571009454092) (lf 1777753) (lf 1777753)) (lf 3408183)) (node (node (lf 121506572230797) (lf 13691125836) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 8486511192379956658252) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 5903651740395191353366) (lf 123709890961617) (lf 123709890961617)) (lf 3359079)) (node (node (lf 8412526040113556504708) (lf 8634085118581622439964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 7969624018563054534664) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207784521898) (lf 7969930276531855818784) (lf 129207784521898) (lf 129207784521898)) (lf 85771235426332)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936879865249836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 963875879145439272) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 6493929528659879837704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 882795694300626980) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 864790092018352180) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 972852293685411848) (lf 6107619411) (lf 6107619411)) (lf 3326229)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (node (lf 35737953542185) (lf 963875880890449984) (lf 35737953542185) (lf 35737953542185)) (node (lf 136354476007636) (lf 747682203089190932) (lf 136354476007636) (lf 136354476007636)) (lf 3260743)) (node (node (lf 123708011454621) (lf 128657491050586) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412161093) (lf 1026938370301657174) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 7969885235038023893014) (lf 15772442787) (lf 15772442787)) (lf 3252619))) (node (node (node (lf 1089541) (lf 100064887177270) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 123152819290152) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 6789122469836043321352) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 7305793449980110340134) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980976582794) (lf 12080021544) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 9150639001836842729524) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 7231799293808627335180) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195173)) (node (node (lf 10256777044239291965446) (lf 136351925076026) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 172627285393450) (lf 963886874261880904) (lf 172627285393450) (lf 172627285393450)) (node (lf 14832853197) (lf 891802890870751252) (lf 14832853197) (lf 14832853197)) (lf 3211601)) (node (node (lf 15235063971) (lf 16643981424) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1103500665089097736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 7231952423892539605018) (lf 1892455) (lf 1892455)) (lf 10470121500))) (node (node (node (lf 882795696314450053) (lf 128651921014856) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318390292645) (lf 954857684640268332) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 6789149491433807593480) (lf 1695823) (lf 1695823)) (node (lf 925761) (lf 7674737340853250474026) (lf 925761) (lf 925761))) (node (node (lf 1433735) (lf 100067101294636) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 954863184077553718) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104419557713788998) (lf 7969714092754625363980) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3522861)) (node (node (lf 120409073885339) (lf 15033172040) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532087) (lf 1117015860944044104) (lf 1532087) (lf 1532087)) (node (lf 1761487) (lf 891813885987192852) (lf 1761487) (lf 1761487)) (lf 3440987)) (node (node (lf 88255274378863047984037892) (lf 7084360458003596869660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 1103500669115629636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2031846) (lf 6789194540624220913696) (lf 2031846) (lf 2031846)) (lf 14630871130))) (node (node (node (lf 9740205152082650513412) (lf 119856096477274) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719403) (lf 8634085127377715462188) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 7969786148149640167432) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178765) (lf 7969876246530466807864) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 12080185396) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 102262098165818) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 7674638245168773726220) (lf 53332287348809) (lf 53332287348809)) (lf 3277113)) (node (node (lf 990879889489084556) (lf 123159530176596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570617411) (lf 1117004865827897420) (lf 5570617411) (lf 5570617411)) (node (lf 1013430876934635680) (lf 6493992586751244533782) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3539303)) (node (node (lf 56628540153895) (lf 1116978477548830748) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 720650709317615624) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 7674593222366639472676) (lf 15906676941) (lf 15906676941)) (lf 85771236016156)))) (node (node (node (node (lf 1335429) (lf 864790093561856052) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 105560632983592) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 7674521149379438624776) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 6789167522324991524902) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 10469572636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491159056) (lf 98963563282484) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698586323) (lf 738667307118788620) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (node (lf 11511056563710617616424) (lf 8412724209487914467392) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 190221619118106) (lf 936833390257324052) (lf 190221619118106) (lf 190221619118106)) (lf 3457353)) (node (node (lf 123158188531868) (lf 126458870415456) (lf 123158188531868) (lf 123158188531868)) (node (lf 97926090784102505085681668) (lf 9150639022727563657306) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542244) (lf 6789122479731647971354) (lf 195719848542244) (lf 195719848542244)) (lf 3473785))) (node (node (node (lf 4630585349) (lf 1053944576715079738) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 8264952087519248678956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 7969714090555602108424) (lf 130306155323589) (lf 130306155323589)) (node (lf 2039929) (lf 7969885243834116915238) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 589864) (lf 647185) (lf 647185)) (node (lf 12148170899) (lf 864791188845625398) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 6272586616372495335436) (lf 119311307530437) (lf 119311307530437)) (lf 3260711)) (node (node (lf 117657878806662) (lf 117660629778496) (lf 117657878806662) (lf 117657878806662)) (node (lf 12550824107) (lf 1008923970718318664) (lf 12550824107) (lf 12550824107)) (node (lf 15101304989) (lf 792724797103849492) (lf 15101304989) (lf 15101304989)) (lf 3375445)) (node (node (lf 12013887651) (lf 1008892084880736284) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 134703328296980) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219110) (lf 7674737332057157451802) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 12080734260))) (node (node (node (lf 319495) (lf 981896878281670732) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 9150503889449974857772) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 7969741112153366380552) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 7674674293757002055728) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 112161729380396) (lf 1187857) (lf 1187857)) (node (lf 134152768102578) (lf 9150566945342316298294) (lf 134152768102578) (lf 134152768102578)) (node (lf 119311441748119) (lf 6789149493632830849036) (lf 119311441748119) (lf 119311441748119)) (lf 3309873)) (node (node (lf 8043618171440365453450) (lf 917576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 128650377510984) (lf 1581121) (lf 1581121)) (node (lf 6510288929) (lf 936856480001851412) (lf 6510288929) (lf 6510288929)) (lf 3318163)) (node (node (lf 99517413499013) (lf 837755300114546716) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 5682227753418909384712) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 7674674284960909033504) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 15301959780))) (node (node (node (lf 79174032212100) (lf 123154631360608) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 1053936878321745964) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298454544) (lf 7969822176946659196936) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293453) (lf 7674755362948341383224) (lf 3293453) (lf 3293453))) (node (node (lf 11879456905) (lf 119858847760436) (lf 11879456905) (lf 11879456905)) (node (lf 12282388647) (lf 1008908578629353530) (lf 12282388647) (lf 12282388647)) (node (lf 66526963769429) (lf 7453313345080875483148) (lf 66526963769429) (lf 66526963769429)) (lf 3473723)) (node (node (lf 2214846487) (lf 14227996756) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 981901274516242516) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 7305658333195195957270) (lf 7181492323) (lf 7181492323)) (lf 3457387)) (node (node (lf 88859811084653856798556166) (lf 1008900880973791272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 828737101985120264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 7969759141945038684196) (lf 62129856929895) (lf 62129856929895)) (lf 112159246352424))))) (node (node (node (node (node (lf 548869) (lf 126453166161960) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 98963563118632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 972852292208459784) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503516619794991923246) (lf 7969786163542802956324) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 221195) (lf 126453166243942) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 837768494254080052) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199888) (lf 882780301137838088) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260687) (lf 7969885260326791331908) (lf 3260687) (lf 3260687))) (node (node (lf 7674638256168252833928) (lf 12080513076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515577) (lf 9150503900445091135552) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 7674737324360576057356) (lf 123709622509781) (lf 123709622509781)) (lf 3457347)) (node (node (lf 10625612834976808796176) (lf 126458199326806) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 9150639019429028773972) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 7674674279463350894614) (lf 15772459235) (lf 15772459235)) (lf 3342703))) (node (node (node (lf 1204363) (lf 98965375549492) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7516782632) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 6789095448238279049224) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1728691) (lf 7969786164642314584102) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 123155772080156) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 8265123228703135580212) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134419) (lf 882782497342128140) (lf 14430134419) (lf 14430134419)) (lf 3244315)) (node (node (lf 10182981059645083369476) (lf 112162668904506) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184565) (lf 9150620994035402981440) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733373595) (lf 882793492458504212) (lf 121510733373595) (lf 121510733373595)) (lf 3293515)) (node (node (lf 2885984291) (lf 15301738596) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 9150639026026098540640) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789605) (lf 7305649328194964455450) (lf 15369789605) (lf 15369789605)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 981890280943468608) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 837764096207568940) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 7231862342004387381256) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007261) (lf 7969786166841337839658) (lf 2007261) (lf 2007261))) (node (node (lf 81605370723245044590002182) (lf 15033172008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 954863182198407222) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 7969687071156861091852) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195179)) (node (node (lf 50031738740763) (lf 128655746220096) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953542839) (lf 1117010363385823304) (lf 12953542839) (lf 12953542839)) (node (lf 15101288663) (lf 972868784883023892) (lf 15101288663) (lf 15101288663)) (lf 3539285)) (node (node (lf 29140078338083) (lf 7527046286976412385308) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 1103490771363348516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 6789140497428692369440) (lf 127008828350631) (lf 127008828350631)) (lf 1105992))) (node (node (node (lf 1630343) (lf 116557561593940) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 8265105209906579554348) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712335) (lf 7305676339897124077576) (lf 1712335) (lf 1712335)) (node (lf 3383707) (lf 7674737344151785357360) (lf 3383707) (lf 3383707))) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 8265006138411358617658) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 7231889365801174908940) (lf 14430134423) (lf 14430134423)) (lf 3506485)) (node (node (lf 15944730714125) (lf 125358016593996) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953460897) (lf 9150548943038434689100) (lf 12953460897) (lf 12953460897)) (node (lf 15101272273) (lf 972888576092618772) (lf 15101272273) (lf 15101272273)) (lf 3457381)) (node (node (lf 1026919682631049378) (lf 8043744272225569259548) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852101) (lf 7231754255613330292744) (lf 48933703852101) (lf 48933703852101)) (node (lf 129758144512170) (lf 7453376406470775062560) (lf 129758144512170) (lf 129758144512170)) (lf 1138800)))) (node (node (node (node (lf 286739) (lf 136348770959400) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 864793387331960872) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 6051207670890045292552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974947) (lf 7305793448880598712356) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 1117021359777448042) (lf 1269899) (lf 1269899)) (node (lf 62126769446959) (lf 8412580087702768582708) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 891787500392595464) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 7969930297422576746566) (lf 3195157) (lf 3195157))) (node (node (lf 3422724115) (lf 12214403126) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 8634031095177303195712) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687700) (lf 738672804676943892) (lf 123159866687700) (lf 123159866687700)) (lf 3162439)) (node (node (lf 10625756967207516209168) (lf 123159932829786) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1613893) (lf 8634085150467459645526) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 7969876227838769135638) (lf 15504007363) (lf 15504007363)) (lf 3424627))) (node (node (node (lf 1597587) (lf 100064618414134) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 1026943867054456872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082829) (lf 6051252706886319079432) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 7674674288259443916838) (lf 2007253) (lf 2007253))) (node (node (lf 6346382602072256233604) (lf 10469900316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 1008905280094470196) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 972854491231715340) (lf 1744981) (lf 1744981)) (lf 3211553)) (node (node (lf 10256632915856606773254) (lf 125356808634426) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 1053954470104891464) (lf 136352328261814) (lf 136352328261814)) (node (lf 990912328639266970) (lf 747687700647411732) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457357)) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 134699301371912) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 7674593216869081333786) (lf 15369543845) (lf 15369543845)) (lf 117656804573195))) (node (node (node (lf 11074117765) (lf 112155286896647) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458404) (lf 8412580083304722071596) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898132620) (lf 7969732104954111623176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991329) (lf 7674674290458467172394) (lf 991329) (lf 991329))) (node (node (lf 1695889) (lf 917544) (lf 1695889) (lf 1695889)) (node (lf 31339638464533) (lf 8265060179407863906358) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 7231844329804901122060) (lf 48934106488855) (lf 48934106488855)) (lf 3375405)) (node (node (lf 85232590957989897410068490) (lf 14227767368) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581239) (lf 1117012562409111624) (lf 1581239) (lf 1581239)) (node (lf 1843407) (lf 909823886718533652) (lf 1843407) (lf 1843407)) (lf 3277145)) (node (node (lf 55528894308389) (lf 8486276978811053899804) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 1103490772705525816) (lf 127008023109831) (lf 127008023109831)) (node (lf 16644882660) (lf 7305658338692754096160) (lf 16644882660) (lf 16644882660)) (lf 14228217940))) (node (node (node (lf 9740061023700435124228) (lf 1117010364392734806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 9150566939844758159404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 7231916385199915925512) (lf 1712209) (lf 1712209)) (node (lf 3260681) (lf 7305793459875714990136) (lf 3260681) (lf 3260681))) (node (node (lf 5436088337) (lf 100067638165556) (lf 5436088337) (lf 5436088337)) (node (lf 11437512781245968695318) (lf 1008908577555415098) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 53332287348821) (lf 7969759128750899150860) (lf 53332287348821) (lf 53332287348821)) (lf 3473719)) (node (node (lf 121506840682637) (lf 136353133035596) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 1008918474234003532) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 6272586621870053474326) (lf 123709890961569) (lf 123709890961569)) (lf 3408231)) (node (node (lf 1026919682631049348) (lf 1008892085954936860) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101460473106039095364) (lf 630578722004631560) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726117) (lf 6494001601647080685604) (lf 15906726117) (lf 15906726117)) (lf 918820095219302428)))) (node (node (node (node (lf 1106053) (lf 94567060602924) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 981890277923356712) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 6789077433839769534472) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 7674737337554715590692) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 98966515908636) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446953) (lf 9150449850652492824628) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839151171) (lf 675616911396077580) (lf 5839151171) (lf 5839151171)) (lf 3162391)) (node (node (lf 12013723795) (lf 119858981978166) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 9150548936441364922432) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 828746997589819412) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 123708011454609) (lf 14630649946) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 1117010363386036310) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 7969930271034297679894) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375481))) (node (node (node (lf 872488965) (lf 1116992772206690358) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 128650377510952) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849485) (lf 7231844327605877866504) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798679) (lf 7674728331454972461094) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980775231620) (lf 12214255656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 1116991671688364084) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522515988) (lf 7305586270103599759372) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162407)) (node (node (lf 84023517546408279781031942) (lf 12885491776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 172627285393434) (lf 1008922871206674504) (lf 172627285393434) (lf 172627285393434)) (node (lf 14832853149) (lf 909817289648668692) (lf 14832853149) (lf 14832853149)) (lf 3244369)) (node (node (lf 11476983971) (lf 774704900767809564) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 134699569807372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365639) (lf 7674674281662374150170) (lf 61029808365639) (lf 61029808365639)) (lf 1105960))) (node (node (node (lf 1105927) (lf 128652189450312) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 981879282807144492) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 7231871349203642138632) (lf 5436465227) (lf 5436465227)) (node (lf 794689) (lf 7969885246033140170794) (lf 794689) (lf 794689))) (node (node (lf 1695879) (lf 102266124582956) (lf 1695879) (lf 1695879)) (node (lf 1387139475112755220) (lf 9150539923744552026166) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12618104419557713788950) (lf 6493992581253686394892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178801)) (node (node (lf 837755303000948874) (lf 15301640264) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1532079) (lf 125351842578504) (lf 1532079) (lf 1532079)) (node (lf 123159933796558) (lf 936849882931986452) (lf 123159933796558) (lf 123159933796558)) (lf 3473755)) (node (node (lf 99517413499043) (lf 8412526031313100505116) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575865442438) (lf 1103496271203270726) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2031844) (lf 7305703374689027883040) (lf 2031844) (lf 2031844)) (lf 15033491552))) (node (node (node (lf 9740205152083120300038) (lf 1117012563684425818) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 1008900882047959084) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 7231952413996934955016) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195149) (lf 7674737348549831868472) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 112162266251316) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 918836586081779770) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 7969786150348663422988) (lf 66526963769431) (lf 66526963769431)) (lf 3359035)) (node (node (lf 120956816408716) (lf 125358553464916) (lf 120956816408716) (lf 120956816408716)) (node (lf 6644359235) (lf 8265105231896812109908) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 7305649325995941199894) (lf 1859683) (lf 1859683)) (lf 3359083)) (node (node (lf 30239724199971) (lf 819749693805658152) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979623499) (lf 738665108095533064) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 7969741127546529169444) (lf 15906676909) (lf 15906676909)) (lf 1116978478823964700)))) (node (node (node (node (lf 1597573) (lf 98965106786356) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 1116998268757737512) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 7969669054559328321544) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 6789194543922755797030) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017453136196747268) (lf 112160655638556) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 106114751783085) (lf 918833287546896436) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 747674506507747340) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 945853788618670227) (lf 12214730806) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11511308769138242388008) (lf 8634085138372831739968) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1558295504352788506) (lf 972862187813158932) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490121)) (node (node (lf 1008911880453062800) (lf 128657893703776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 97926681079912863791333380) (lf 1117012562409291866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 7231844337501482516506) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 102263910432826) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695816810634) (lf 810742498443296812) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724033677) (lf 6125057697579801018376) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264353848) (lf 891803993067012134) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 253963) (lf 13690830888) (lf 253963) (lf 253963)) (node (lf 12550856883) (lf 7822284278442500816950) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785989) (lf 6789095450437302304780) (lf 121510330785989) (lf 121510330785989)) (lf 3309863)) (node (node (lf 963870385950048390) (lf 119859653066816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824091) (lf 1026938369496236104) (lf 12550824091) (lf 12550824091)) (node (lf 14832804045) (lf 828753594659684372) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 15235113123) (lf 1026906483658653724) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 1103490770423824406) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400238163494748198) (lf 7969885237237047148570) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 12214919222))) (node (node (node (lf 581639) (lf 112159515082828) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 747672312316477448) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 7969822198936891752496) (lf 3227907) (lf 3227907))) (node (node (lf 1140957193) (lf 116559775957036) (lf 1140957193) (lf 1140957193)) (node (lf 134152566751396) (lf 1008906379606097974) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384967) (lf 7305658327697637818380) (lf 14564384967) (lf 14564384967)) (lf 3375413)) (node (node (lf 981886983751221386) (lf 16643981384) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35737953509409) (lf 1117021358502264904) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510223393) (lf 972885277557686292) (lf 6510223393) (lf 6510223393)) (lf 3514795)) (node (node (lf 125906229502117) (lf 954848888547246108) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 5903588682303826657288) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 7969822190140798730272) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 15436144742))) (node (node (node (lf 9195012228) (lf 1117015861950873696) (lf 9195012228) (lf 9195012228)) (node (lf 7449468967) (lf 9150638997438796218412) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 7305793433487435923464) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326221) (lf 7969903268128231079992) (lf 3326221) (lf 3326221))) (node (node (lf 14026940553) (lf 123157382692916) (lf 14026940553) (lf 14026940553)) (node (lf 12282388631) (lf 9150593969139103825978) (lf 12282388631) (lf 12282388631)) (node (lf 66526426865737) (lf 7674674273965792755724) (lf 66526426865737) (lf 66526426865737)) (lf 3506491)) (node (node (lf 2080595991) (lf 136353669906516) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 9150566961834990714964) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 7305703369191469744150) (lf 6913024067) (lf 6913024067)) (lf 3162479)) (node (node (lf 88859811120685952419553286) (lf 94565516541992) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385855918090) (lf 882780298318872584) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856897071) (lf 6789194542823244169252) (lf 62129856897071) (lf 62129856897071)) (lf 112159514787880))))))
set_option maxRecDepth 524288 in
private def p31757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fee2fc84489ff315ac7684ff78ca606327fac5af07653fce2b4819a87b3019c1ec4ff18c82144a7f7c103090d3fb617286be8e531c0c39446a38f421a8a504c2e5042a28227f5c08501c609340208098825f042c0974fe9811e3f6a7f3c65503193f9614182a69fc700c41db468788da1722063c687018d01e6024806100f13f860258ecc9fbf012c7604faf802a3ebc04c4fdd820a119406d4fdb820a3f6623380da9f5f3ebc33c4fd78d6e0272041c04d01051a4e3c186929fab0f8c7e9c60d08f53f4638786688cc3016404586611f693ec60328fb09f9f105c243478d8f1a1dba7e6c3731f553f2e1b481a09eab3d540634f2984f63ca27e4c7110e471e8c3914fc781220a0406d4411812610427abc10103351c4e02c8fc68d0b031c7ab81308d03031c34086850f421e5433487131f8f01c400383c2882b024c20a4fc580ca0a0c06d4fc387d211e27e0c0771eee06327dfc0cf01b20a9a7dec03701393eee06782a89f7319b43644fb588ae01641b98fb49f6f01647dac3e307893ece399847a9f6317141eb468b8d16031a7d7c7950cbd3eb602c81309f57176c2004fa98cda1cda7d3c681018d1e9679581fc8f1b1e943c6861a9f4b0164109803b00dd3e8e33686da9ebf039c10b82770d7d3cfe32b81888d7f01647af875d0d7e07ec00780051e7d3d7e02c86710d3e3d7a7aacf5503fd3e8612282a29f3f1a6c3534f43802a031c7a1865c8d971d743654f9d80c6138409e470b8f2a1c2a38cc7030e313e6e1b182a89f333c447be46b78d6e031a7cbc04f04b606c40f246838d06031a7cac03900b2039c0b180710d1e048a7c9cf77030d3d2e0d78f4a9f2318f4196413b80c604ea7c7c05901be02640388f8d8cda19e2790c0651e4108ae044822a8df31e9437c4f8b85060aa27b7c08d01ee09847b74f89920a3e1e4bd812111593e1614182049f07088c361c6e50f121b0a790c2831e411d4e3d287528d131a24063473f8f4a1cfa7c0c2b105a53dfe15883369efb0ac4168468f8d1e1e8c335466381e6198a797c0631e5d3dd61588f748d8b1e843624f7b809601fa7bcc06101fe020235dc7950d753dde358866d8f2a19b27a3c05d042e3d1a09bc05b018e3d5c09b4f7585a23dce3c783368def1e9c37b46d9820615cc0d046c78d8e1b6414d46778f4619da36bc6d705353dc62ce8f338c363ccc3b04f6f809e02ba7b0c08900ba06a47b0822d1edb1ae47b5c7a30d8d3d567aa86ba9ed306541b54f6780ba3d827a8c17b02ca031c04d86b78d021e8433a4663811a012405746618e32031c331868a8cb71adc35f865b0cc219a438b8f509ecb1a140634f519ea201ca7b1c7950e253d860d481fc9ea7016c7a94f5f80de000c0974f5d80963afa36cc7a30db13d6e02d812e9eb3024c23180da9ea73d4c063469b8f2a1a6a7abc69b1eab1e543424f538d0e1a7409746dd8cc21b727a8c00707891a5e3d086969e9f016c01d80e71e9b01bc792c0c71e4a19a27a5c28b00ca0be410246a98f061aa279dcf3b0d6d3d260bf812e9e8f00e40374f458f421ada352c7a30d491c3e3d0870e9e871e8c3414f418d5a06220adc08f02b501e607980789e7f04bc0378f3d8d2e3cee3d086689e73061c0918f378d5e3cd63d1868e9e671e9c3c541ef812207ba76bc0931dad3cc633086be8ef31e943bc4f2f85f604ea796c28501ee0a9a795c6bf018e198434441ef851208fa0f3c1e7003a07ba0afc08f02bd3ca60d481fa82bf04540af4f2785321b5e06386d71e4b1e843404f2380ca0a2c790c1af04093c7e033837b0de13c7600f803103c93c6e0268eae9e3303f41534f1791c213e446d4f15811e057a378c46d07a5199633286f08f1f1e3c37b46438c5e14243214f13837206ec3144efd8a863bf2788c7990dc31e943704f0f8c620adc16e4f0d8c560c943214f0b8c56126c28484c48dd71e9c3754f0983ea39023c7c7a70dbd1d6624884b68ea31e3c30d47418f361d02333c6670ea2146237fc7590ebe1bfa783c73d1e0b1e9c3a84f03832a15d2780c61b0eaa1e6c3c747498f4e1d22371c79b0dc53bfe2a180a5032605d277ec191014a05d277dc61d1d493be6144823a891714fc2fa83a70891120e24180cf09153bde2788ef5891e12d2779c01b005e0ec2778c345012206c4144823c9ddf13a4272811e80ff018403f4eed8a76066a75dc3831d753bae049846907061052774c6b70f421b5a773c0cf03353b96275855680f703ec03d4ee38e2a1a763c1869c9dc30f4c76fc5c10c513b7615c82da9db7034c06b8032836b06cc0da86289db3019c23483d09daf11ac20a4ed58c821452769c53b089d3b4623385569d9f03ec0cd4ecd81f63afa765c53b08a53b262fc864a9d8f18ac3214ec58ad63b0e23384889d83018407e807c9d7f018403e4ebd82020da41544ebb812611a420645718ae2192a75cc5630c953ade0cd85650c953ab6049837d1d593ad62328eb380ce0dec1e94eb180c211941e94eaf80c203fc03d4ead8852118c2064eab88ca0f42754c4a5094e189c30f82db1d4f078c0ed80329d4b150c3254ea3836e08ea3b1c7a50ec53a8630f85f91d3f14ec3254e9d87ee147a74dc11d02b13a6674c8b8109e62e4274cc4f709fa2de274bc49f094200ca74ac1b7050e0832749c4950a313a46188831b14192dc6239847716e1) (ReplayFast.packedGroup 6 0x38c20e80430139437e29e8178a1bb00f41ef83c521b73f4403850d9a1ae39a41f58e60a1af0f7c1f28e64a1ab14c429d8159003602c2869c04901614346047854f0a92036c0108158a19f17e422850cd8a563a6a839c09920e606227d5c11b0572055a2bfc0fd0105124e10b8fab04f606a402c808900723d1c08586690cd619647a286c51e6a3ca47b382310c720b94173857f1eea0cdc09386fb09261d42865c1e703d20aec16e50c986f613a483150c781ca010c20f809ca0d317bc83446c7848e069c36350c5854e430e06c8486a18303f40405007820a0a9a2cac595200d42fe2cb8628a17b14fc85dc62f0c9542e62a0864a870f0e1c1c28628a16f0a141b190aaa16b0dfc1d850b388ca0f4a811c265204542c61b390aaa15f124428c4f3b834a3e9479d81faa15b0adc16d50ab820a0aa2854c285054d429e013813aa14b0a1407b82a8a14700dc1f4841f214301c484fcf8d013542762f885ea9e831a5c7a0509b80323afa84cc28506c60bec1ad50978a9e036a84ac2630c95424e1b381012105424613e8f64a11f0364242508d8ad6067a845c2851f35422603180daa10f0afc1a2508586ce0aa2841c285055142061428fdaa0ff16342f5507d8ab611e283dc36f078541e638186c0a0ef00e403750758312026c839c6770d5d41c61bf83b4a0df0b947a4506d85fe18a21bcc3790e0d41ae23684e907ad41a62c385eaa0cf026409190658d2219e27bbcf770311418e23683d0a043408479450618d46052a82fc5a70c513ffe33686910d363ffc038505d806e01ba82dc2b10669416620f809aa0af195c0c350558a7e1312829c641065d41461da85f51da5413e081856b034141362ad8188a0970b640f54f8f81ea3e3a824c6410bad411e01883b2a08b0fb403b5043836a07a2820c6410a2140fe315864aa07b3dd4091503b826240e634b868ca06f1d7c7a04fb38ebe3eca81ac4b3024940ce2668556a06313840a0502f86d60d6a816c1b503d940ae33680729f6f03a41f68fb6a053197c36f502785960b8c194502586de0f12811c4430165408635e86f506391b1e13a86c70459407e2a18172a03b16bc1da474b8e96186a80dc6971e914066089817b0cf219d433d869b0d461acc7ad8149030e0b8c80bc33306ba0d6a80ac0f9087e02ca809c37b07693ffe09284f102613f7633886dd1faf0a6c32a82989fab040c0cd4fcd81323d8433c4fc382de192a1c0cfc10c950dfe1c0837f0c513f060278267088e02ca7dec06f1e7a3d227dbc60d08b611ea7d6c54d03413eae07482750076091c0d3822d1ec21b227d3c2670c953e5608184849f1f12247ff84869ec319b40374f5f80b23f027aac0851fad1e9602e87a49ea301747aa4f4f81c23d42770c0671dc11e9e0788fd48cc31174330465b80be196a3d1c17d1e9d1e860758fc28f37022c7d5479581163f323c9c10d1f291e460428f8e8de3019c378412f82fa04ba03ec06700f91e2e0338fdc8f1305f47d6478782fa3d7a3c2c4591f6d1e0e0428fbc8eff09ec7b0407380b201ca037c05900dd01d602c807480e30164038407780b201da0a4c087029107ee02e81fa813b021404e409f810a027a116c0890459052e043814a829f021c0a743c780be0f1a1e2c05f07890266042809887fb022c1fe43c380be0f0a1e4c05f0791080602e820083fb01740fe41ff80ba07fa098c05b026104ce02d8132826b016c09a43fb81160fea1ffc08b07fd026e042809a84630224118440181161002117c089045d0536043814c8ea31e6c3a847718f361dc23b2c79b0ec900563ca80148d231e54348475f8f423e9a32cc7a10cb11c863d0877e8e0b1e8439047018e0a1c02374c7050dd11b5638286d48e971d7c3a547458ebe1d12398c75f0e611c7e3af871e86f31e241bc477d8f121df23b9c7890ee51cbe3c4872e8e3b1e2438e47678f121d9a32fc7a70cbd1dde3d387768edb1e9c3b647038e061e1a39dc7030e751c36381870c8ebb1d743c2474f8f061d3a37ac7830de91ace3c186b28cbb1e8c32e47098f461c2235ac7a30d69186e3c9861a8e0f1e4430d465f8f16186a1bcc70706f1005632f80148cbb197400a46598cb200527c9c0e700b23e4a808c05902f603a410b803902c63e4a794c05d1e513d26089805b1e9140260bd90089f6311947d84f8580ca3e12807c5411e153be60488ef89d57019c7554ec582063b12206c093081902de04680b68167023405942df8c620b7a102c0650409103e049840e8827024c209420d80ca0832104c0650411081e03282068417019410542438122090a11dc091047508f6048823c847f024411f4ea381223a8a120c0910481131631784c487a7019c1e9414180c60502040c061010102c604680b0815f023405740b5811a02d209fc063027d04f6031813c8b6718b42d944cb8c5e132a263c62f098d130e31784c2899318bc26442dd8c620b72170c63105c10b6e31882da9d37023c74d4159811e05620abc08f02ad0576047815c87ab019c1ea43d780ce0f5a1e8c06707a13b763188edc9db30e0c76c500d81fe3d72805c04d1d993a560328e9480f7018c03d4f939f2601ba804c087021a058c0a44fc18ab60fb47e050078b2600ca802c43f090d400e2f8864aa0031b94369c7890da53d1e0748f469fff110c2b84ffd8bea192a03dc04900f5)) (q (ReplayFast.packedGroup 6 0x1fde2ce87eda2261daa3ecc08d012217dc0ef826e8f6b1f0c3e087d90fda1eec8ae87b50fce1ffc85387f7028a3b1c047808d1102025c28688190ade15cc3e5881b81260234015801920a2112a3fbc5490fa91fb63ec915d0f821fb43f390a710361fdc4308875103645743fb80d1012200a4047814510ee223c1148db31ade0b941028da890ef024c04890690be217ac2c685cc90c3429c0688093011a0244014808f10c2025c43d8229111e152443b814511020834659c58d0bd921ee0468091011e32f40a288758a9221da410c1cd0b452066047808d110246748c882e510423432402c87b0ca62232400c3731e851ffe06887f5805208123f9c2a706d51fbe2858ec68fdb1fb432688348fdb1f9c40c87ed236246cc31787ef0c9614e443e47ef8c9a467c046808f10ea05143f78229111a17c442f80970fea32fa3f7c64d0122023c3ff47ed903246c43f691b310fa1f9c85385490fe61934048808f0fde21d4446814504521ffe6d987f5862620323f9c64d01a60344049808d00560244014808f10be21d404b8145197a2204114820d111a16348ab85e88fdf024c0489069011a00ac00c85f123711fb63f388192362024c048887d0a6214ec3fa82290ffe1fcc3f783f70fda39323ffc2290122023c40088051b660c4c3ff480181260234048809719d633941fb831310011fd640c91b110fa14ec29887f4910332fc65982e519751fd6049808d00560064048808f0c9a1fd4446886710ea217c8348145012e0edc440839b1981186e30d8d258e8a12d268bcd251a2e059465247e79ee61f9c3f548198c9a20628dcc3b508a11f9e32687e6a36f1d9c37251af855e0b4a8aec08d011e46ba84dc53922b935b6690816519392176064909a904305a46b648058fde051442e47f98ff2072c0e888048ff31fe40e68820a36b07348cb51b38c9a1fd28d8c08d011e21f48d7c53d032a05d27b9cf73234206543ec51ad8bee07aa3ecc7d90ca61f9a8d5c3f70a313dce0688029040a46ac7b987b5233e0c9c3de87c30f721f540a280c900323afc18391ad235e0d948ce51af84263dd28d6c08d011e2f740b4836518413dce3da91ab233e0c9c18387c11ee61f0a8cfc093011e14cc8cf51ab864e46b48d587c0a35b1ed43de81210f9d46ae3e787b50f860c9c18391ab1ee70ad43de87d505a605147b951ab864e46ac8c58549056a0c1c3ec87bd05a61b9c3a2911f0fa546ae29887d9056a0c1c3de82d30dce1d1488f85510fa546a61fb85e0a34f12dc8d2c2d323471ba43a351a1811a023c0b8519f893a14ba8cec08d011e366c68a81691975466e3be86fca3331d9c2cd51978af616728cac0d101920a9a43ec64f0c9a21f28c9c6f90dd94646046808f1b3a32fc0b48d168fdb0c4c3f6518f8c62192a8c6c489089d462e049808f094614ba8c4c03700e23e343c14cc582d2058c6624cd582ce33528c3c287036e081a8c2c28322f5460e02880b28c1f183c30a84d4a30306f40df8628a2ff18a40df8344a2fb022413a8688a2f706bc103440188ba0dcc1e48fc9080145e602e81a50cb145de0808369054545d622f83730b720f228b9c1130d0945c607b8257016545be1a08156a2db14ec219864aa2d7040406d51699cea0fa4740516785020a9a8b2c465090d458e140825522c306c411d515f850a0d9c1ad515d8a0e22128adc57b0b4145660299070a1b7106c20c8ca69f5f11cc1cb83f71d11323e32a8bac973f19545cf4c5fa1b60f0a5f7c05b0116176c5f78c8f18be3024071803f04920dcc0d4810b1f5d455e2f685f108190bc608180f519590bae175861305e1455601b841b0135454e1f683e91b1d45462ed83fc829305fc0898148a29f0a141ad5035808e40d28a6c0910512036a8a5ceeb1d7645262f885e68d1f0fac259868f00e1451e08d833f0aa23c528a2c10b02263262347c68f0249450e2219116a283046c78a513f8cba19aa342c05b0d093e7e0bf81491f3e04c27dccfb9045544f6124913b835208aa89cc053006544de2c78628a26b09d40d38247045944ce306829ca263137c897c46d07ad44662349118a25b0d04144835aa2570d0477c512986463b1a893c265055703dc05942a58556033415251258a8602b40bc512386d642042ba51218af2167288fc48f09de12da3b6c76d0ec13dc62bc8f70a23b14e4261511b8a1a443288cc38307a51dee2398e8c8773166c3b2877a875f0ebc00f83b8a22f03e4059511580a210d41be83b0a2271ba416851118c4a16ca887c7570e5e1092886c533093a1312885c6170b35442615c8344a20f1cfc3b1859b0c2a12d2882c49d0991440e0ef82dea2030e9c26450ff8936131a442c49b098921e61d385b28f1f1e3c7c048498b0e1792290c58b0b1200ca19dc8850a4221e432a833b109121c60c980da90d708dc2f3483b8e5e1d5a418c2b10671148632988848677021c04580890a9215341a7834b10e221ac418883b092a0ad419d86ff0a4143f62bd85e08a3f124428f50fb80ba1c5c7b18f311eca002c0fe50f9811a03d406d50f78036079287ac5431dfa036c0468174a1e70dec1e8478d8f1a16f2878c05101614236081908ca1df19dc38850ed81d6037c0748cf4a1d70f147e88072a1d311b427290cd0a56064c2ab4fd982063f62873c16901314396318862d03d5438e2c685e4a1c3) (ReplayFast.packedGroup 6 0x1ebe1248f548e93035406582a88c1f37741f18dda89ab37841f18de289a718b42fa8ea486eb159c73941ad842638320d5c06700ca38f48ed8e3a831b38641f68e16826f46ec09b806700c230040c68d6107da0fa407591e7035601840338c011ac6355432080651a861fa40d6854d0a2106b63d4805721360e9c3e887db0c6618fc3cc87970ec61d2430784d50b3e125c24c803b034a44fc7d241ab80ce018460091e700ca350c0128017076616bc9028d34831b018403381371802035c06591b30ace15ac6b183eb1ab206ac3e884f909e21fa43e6911b0f6240140338d1b031a34a20d5c0670ad634a401280172136151c1d887b1087e346c0c6c171035a32a209bc137241e06348d983df177a0f941f18d5d1ad2009400b8023035634e480e85af03d2130476483b2835701946a282131005063609b83df07ca0f8c90783750f5e355c6b486410ad234ac07380651a8a355c0318d1100ae1f443d487e90782134426983bf0c7e1e5c0d5818d04fe35aa3d7c06700ca158c2b38d5f238a1ebc26286230b911ec606b80cb0042056480290de8f5f019480e91dd0f6d0dde06b80cb090d0dd684d84cd177a01940318025002e151c1ba8d111a8a35746b4901d23c60ec42b48d3923e634ac68e80e702263e9479e878886eb2ef401280170ace15ac6af8d2d23c60ec421f91f3195e05c468f81ad82ca1eca09bc06117fa06b409b91bb0a16301c1f083dd06ee30141ba8bfe826f06b4907806117fa04dc1f083dd180a2ffc1bb87d706eb01845d78057004a005c2a3909b24223ab480e91e307622fd46018bf7082e10fc8f9808b08ba2f6c7a78bf2826f13340308baf180e04dc84d85610ace30148f391e30c9504de0308bfd10fe46cc602845906ea1ebc3d881368f5f032c03080ef01e22fd47e58bfa86eb018c0308bf1019605f48fb8bf4826f01840328bf900c62fc402b8137181106b690791bb00c201945fc806317e22ff406b805724222fd40be9213180e159c60291e708b20f6c077864106ea0f0426884d3035a0ddc0c680850116021c5ed8c0317e614b4687437780c201945fc80d5019609dc7cd8bfa831b05f406386890d663cc40c641ad80c2301c5fe864100ca2fe40d281ad03562fdc3b087970b5e167c31f8882831b05f410082e3065e0d740c641ab835a06ac32f437580c201945fc806317e2015c3d7886f026e018460441378b7209fc7b28f63079200441bb8375026e0ba4173863f0cbe1e5a909c4cf0fa148462b4856b180e0f84602520f8ab246ea7a7c0411e9d483631184eaa41718c475252098bae17542c285b2a40f035406585d70bee0a9a902c2130f6d480e0438f4ea4031b8416b51ff8a7e22128fec0cb03412ef601280170c5e18b41da8bbca3f739dc832c3df1ce540760128017203936860b490649987330c6d0816719a1330e0b48163198547e62d5864aa203126c29f9100a3ef0d940d051f586e60fea8b9c17f22e547ce0108ea502b12f7e5ee8bf517b605945f94bdd97ba2f7c0b38c2097bb05a40b18bdca3e307442d150658136419409251efa3da31e2875c013000a43aa8f6c3e307d239ba8f5c535231d479e03391e723d30f8c1f48d58a3cf019c03091e598020f6c5ff51e3804a005c2d583b4a3c311e4329847aa3bf17dc32551dd9a8e084c69d41f99f4a19a40fc875e9ae7133c6b950dd86de4372711c06700ca018462c8df39be6087471151db80ce019403083e107da31628ecc20f042631d23f6c7ed2241475e3eb87c709ea1f428eac06700c6126c27551d18f6e47443df51d3802e008c2fa85f903d9055629b815502e547460fa87dea39f10ec32551cd8a82150c1d851cb84aa0a8a8e4c5370c95471e8d18f80a38b1f7c3e383c10fa1470e10b82131bfd470610b87b6a37f17dc0ef91bda2220b6a8ddc7e50ca61f5a8dcc06700c231e41098e0aa367035c0658488a363007410247138cde1c541f18712a34f09dc3d2465b8cb607f28cec11b02e54646271813ca14f14dc0bc507f86de0f741e15051834a40ae13f81fc9f0740ac39b4f73809a01fa7a1c01f004a00ac0188e97098d393638587249b673b6c1e94da98b8a45ea6b7c0cf0341343e21a8d0d86fa1032675c27901c63d92295c52b1e2932f67898204962b0e2c3144ad98a5a3aea448c27b04011d5e3be8756911f18cc31a864f0c9a19444478adf069e2c82447c54d15b20d3c58a488d8dd21e7c31f4889920222a40908976910f34d469d84cf1a1d2206031813d004e036a43dc065040e00a406d487791aa025c44c4875893618a2430c4c50996127c1d948578732184e2bd859a8c23184430991a69073108441ac7310ed120ae2c382350bcd0ee62bd83b90bb9208e15e82de901f17f42be85dc901b014405b47e18126024483f478d8f721f043f087c3056a1f9c3da880f101a18ac0688029040a034c0648093011a00ac01380910c7207d42e890690bee1f6413782c90b5e3d742d383d30c52123441185fd0afa1e32411c82310ae0c2c413cc551c520f7c715480d906a203444381f50ba2023404885f70fb209b41378827051a070c1858f831ef9203e0688029040a1ed43f380930122173c83487d9101e20d440688871122223418981f51033387471685db1c65203e0688029040a19344448839101e223c41581f50bfa0c2c71947ff8af6))) (q (q (ReplayFast.packedGroup 6 0x5c011846f07d2135480e83b1076a372420b8599034a026c0ea8cd1048a091c22280af1ba644ac0b9418f826e0fc4033806500c6039c3d7825705d20b9c0be8d7d1afe483c7a3866f0d660d840c742e787e204dc033806500c60e0471d8d931cce0b9c7a3438187e204dc073803900ce019403183e9241e0624358866d0d2201bc5e383f91e8e35f41c08e3487f3019c0318e611afe0e0680e810b06f312bc09242e984ae0fc407381370072019c065806500c60ba41bc920f07f22f3c7158d85237647b40be8f770a7a437c1c091b887f30de490783f107da0fa41748257026e039c01c805707f2042c0be836303121ac4348869b0246409c09743f980ce018c0128017177e362c6ca8641239a30e21bcc7af00ce1d2473b42e984ae1eca173c17d01ce19bc359920f0311095e3d783f1026e039c065806700ca008400b816102d2058c1738e3b1a0e36f40578157048a0ccc1748f6f04ae385c72a8fa5034a09ec7dc42e98042055c199806700ca38ec7338bd91e8e19a4362916f22763952173c13702d205841f880e700ce032c032806300ae005c1f483ed17820b9c5df8d851afa32dc6c58d95016202bc2228641086a091461c8d911afe2f6404584571e8e085c33486710ebe1b740c1829885cf00840b0813707e20fa45e0815902d21ebc03380cb00ca005c17381ab19be38d4058844700ce01945fa8bcb0c950b9e0be81370216058401083f107d22f040ac83ed02c605a4073803900ce015c5eb8cfb1a022ee4684864117ea30e46798bd91e8e1e1c334866b05d20b9c34b916f0f1233a4044849317de1d7c24b83f90b060de261cd2070c952fd601280170a6a13041d84bd78f5e0fc45fa80cb002e02c405785f90042056429a8067086a2f5c3254bf58196005c05880af0bf200840ac8535089221bc3254bd980ce008413b827b22de39125e0c16302c2019c06580171782330c6dc80b117a71114223864a90c33d1c13b8f248f5f1ebc0be806300ce2efc8d98eb90ac621847e581790f651ebe06b80cb0f5e12225e3cbf500ce388c5d9c2131c051ebe1f8813717661ac45e987af0cda039c01c806700ca018c5e38d7d1796042c7ff8bd91c792f1e3d780e701ae032c7a38fa5178e2f643d9848701aa032c0339125087e0a9c86c4bd98ada40125e3c067002e008c8728bc697a7437c43087b2976715641f880e7031221860b0802100ce04dc1f887af19860564298816910c21ec468083eb0ace3422430c0671772192a3d7c16100ce032c00b80b10a7610fc3d78bd320091ebe03383eb0f5e159c5ec47af8196005c058853b20090fc60338061026e018c5d98c791836042c1f887af191a218461c817d02621a6c35891bb1912322c2b68eed01c23a82776c56d0ab201840338063183605f45d9818902d23a868028be899131564030806700c6306c0be810b02621a6c3588bb30196005c077818902c205a40b18be9185202c405790d51d9122160b4888498cf032c00b825b015d2fbe04481a90cb92216070809a90c32184431c36523f9218603080670f5e15a464647af80c2019c0658025002e1ebc25784fb096631fc1d88863110a3bb4430488580c2019c01088850fa21f5c614854702b1218e3d784af004a005c0338061096631fc1d8854310c3478c03380611766192a3d7c06100ce1ebc4308be91766032c00b8863016202bc2fc864b00ce0184220844519160f9c63f488580c2019c61c81630f65218e27687cd0fa21504442486180c2019c0318c1b02162184614817f20762052430c03f00c2019c0318c1b0216035401081591e2a0584092868d0d221a5c33c8131017205f41a080991872319c122824922ee31c23d7c4ed221a218c2a391ba87e304dc030806718f23fc41f88c8b1eaa32341f387af18fd205601f816702491ebe5f9857500ca019c0308c5900c6306c5d980d50196005c011864b1d7a478c2d58c71098a218413b8ea10be245b422387af047a32245f4817f18ce30a412490d1102a05845f74bf3804a005c29c8bf28f5f01840338c8b1766035402b8017004615d43258ebd23c616ac63884c510c203c475084170be245b4223823d19122fa46338457007e1eba7aac06100ce3fc42668c79208214347aa4da182d241d21f8c13700c2019c0318c1b1fe215ac61c810b01ae032c24384170a760fc464684f10f9a132c21f8be90e3b00fc0708da087e30184033846f18f213b4320871d07e13fc603080671fe231e28ebc62309913fc6266806100ce475c7f88c8c9877126c2644c37986e30ec1ed8c38a27f45bc61350058c963f2e06b80cb0886121a7cdc3db18393dde7bb806e8f3b093404e471d8e3a1fa43ce8e789ecf19047aac7e90c9a1f927a7c5af03d11d261b187489e7b1d1c37482d69e772ff46aa83e31aad39e6447863e9bc70f941ee8c769ad703a410b82770ebe1a14334800300dd2ed60308bb50c952fc60338bf11ab335641f283e31d01356673c83ed1ced2f5e5eb83e917a5300e5ea80d701aa032c60184869a7306a43d24d35a36e168a5eac86f17a9344613d8f668f63035c06587b09813084c79d4c039d920a9a5ffc43d0c952fd614682171c452fce29d83b097e3019c0308c7918fa0f8463d4bbd87ba31c25d7c6bb03f9220e10791a690ff09241268c4090df009400b862f0c5a0ed23d8c43d090d) (ReplayFast.packedGroup 6 0x9424ebc1af0409270e0e7859c937f143476349b98506082a4dbc02d003607aa340c6810002003462f4891803600bc1da91ff07650bd617a8208910706bc104486fa2ae179a431c3651f59218607c80b48cb743ac32d480383522242174c2e919aa36923fec53909891f5e07e82a88f930d1412a8ef08f6f24dc18b88f4886700dc219452b823a14aa3d8c3ed0ab611f23d7c0f321a51eb612a87a98b5e1d260d881e88cfb18a41bf85838b2200ca24bc37b1d55124e1b8841907f510ce06f8fcc87f337cc10b8bb287e303ec04043bf822a3cba1dec5f10b2610142f2439387260ef44e181cf13990ef60e581cd13ad0e4e4db89bf03a226e21c8c61d0c463c4c1418206831f0144057418d810201fc067801f07a1049e2dc902a80af018c0938057031a0e441f283e31b2e0f7c0c78d8e8723018c0308c1f07c20f7460e8c190f6246ec031806117623ae21c0c54302f10d860b4836086f305ac058405780ae049e7b3812686ef124425a4375807e3682173c1a511050a8e28b855684af14b40ac41ab82fa03b4342413785c644b202bd1bb031a06ac1f183e507be015c7468bf3024e15d409b82a31cd904de03291c11c81015e8dd8257237604dc0d5818d05ce158c3d483df07ca019402b83bf06ea38e46018de521ae039c0be886086eb06348dd81ab07ca0f7c5ea87b11d710ba60b48163198d06ae8dd818d0356133c12bc54d0fa106ae09b810b031a01840d58c3d02fa095c22c83bf08ba324c3e881311922475434c83910f9a19dc6428395008e1f24442842f17d9095e030813703561ea461e812704ae01840c68c9307b6483c64287d717e615d212bc17d00ca018462e80d70196015c85b8c7504ee03b406386b30912035406580610ab206240b0816321a230b20fbc5491e2906ae03082e71926063403281ab07b632145f9854d00ce47145da85c923c607ce31184c48357218c093412f8a1a175a093c12703ee06ac5f84127824e01840fb8c7b031a116409b8063182e03540658057186a1ea40be80ef241e1f5c12b869b025e07cc06386b3031205840b190d1184d07ce030806518aa07cc3db425780c2018c60b817d00ca315402b80210d623d940c4827b02c2058c89f8c6283ef0184093818d031e378c12b8c7c824f049c03687b6824f06341f1813700ce019400b8023024e07dc5f891fb17a238bc7d28f471c1a397480e85af098242540f441f7826e049c0c683df07ca035c06a80cb00ca063c73a8bcd1c523e947a38e091cb20a9c13184890ada192a0c7c7b110de035c06591cf090d049e0c781f7024e2fc44378025002e0ba41d883b3098247e2174c4330862192a093c137031a0f8c0318d87021601947178bf10cd63cd4334803900ae009400b8e7d01160dcc8bc8bef1c1a393c80e85af095e13041d98125024e05841658c6723a6113a0fbc18f05ce19a434b866b026e00e40c683e500ca018c02b87a905d2095c6ef8d891c620e44097817d021639fc22e837303ed0ba609b80630f5219a434b866b031a0f8c01c806500ae37746c38e2f025e05f40858131077a0efc0fbc1f70cb9095e2b391ba83ef07dc3af418f831a0f8c1ef83e51cea0dd40c683df07c646cc739418d831e06340d5c569237506361f88067031a063c1738d58831b063c1f880670546095c174818d1cd20fb473387b110de035c06583f8831b0ba412b886f031e04dc1f8803906ee042c0c6838103563d1c3358f3517a6032c012801701620ec40b083788723009400b81d588523ab488683b0831b0ddc08580e90072019c76281ab042e3d1c33586771e6a1ad41c8818d03aa341c1f68d0883ab069401280170726093420b81d50b320eca1fcc57109110e4e0338023013602740b3879d048a09246d3912b1bf50e4600b8023203a16bc0f584af0596049a1bbc0e90072019c0328063002e008c6be8d95042e0fb46c9806f0cd619dc1c08cb706ee105c04e8245049a3d3c6bb438190de035c7c74361849a0262174c18f06ca15a48fe4257831e0fc4065806705ce095c32082e91daa066c289854118750ba61f88067031e0b9c2b4825685cf15ac8d942a381aa3af212bc25707da0fac74242579d0e0fa4747418f87e204dc0338065031e376c6e782571bae0a8c173826505d209846e482130196005c05880671786035c32587fd0a7a121440184711bd10ba6173826500ce2f0c3258441088a0ba2173c0d501960a9a151c0670072334406f82e706c219e404c824501aa032c1b182a286c30b9c0338cd101be018c6b8810b00ca373c01c866d0d223e940928dc9095e407485b82e99bc20fa46f442e780ce33440318d71021600e40b08cc30042055c19980d50196019c1b1916f1ba63e8403280671b9e06a413d80df010a015c012801704561b24365866d002a19f47d287831b92105c1c88ff51bc1095e09b8067031e01946e783f100423d1c13b86690d8a095c0b082e719a2330c8b781571ba60ccc89e42e7826e0fc40c7806704ae05840328dcf1e8e19c436e8277042e03a40658017015e09147eb425780ce018c6b8810b00ca373c7a386690cd61ad479a867701d200e402b8125024612bc16582571bd20b9c6f083950726026c5f78cd11ba63e5c6e4917901161eb42178de685cf019c01280170762105c21f809b19a1095e03280671b9e085c07480cb004a)) (q (ReplayFast.packedGroup 6 0x744526865514d92b0658c8655173521ce43986551716435456d4873958243545894847a48a211c32a887324962aaa423d245108e492c5464b0b961619545be4837906e213277fd1331fda0d1477f80230a9e45323abc5fd1d461d5c1c783f5212d44f68998591227a02ac2a7887107014946248849516f5493e1bf838b212d49360f482daa49718c492290d122660d5c16f81b503d2007c02992499dae425a012c4ad004a0dfc1c48357212f14f4923844b014a425a923c48108fe036a922c5492265490e2a084c4a48318a42c1c58f0b0548fe7fa8032a47b0e84264523b806207a291ccf33224148de55b8ed515c946ce78291b2a46b266c919c653134d478e8f186dea45b074486a47f79d8e0c1c3fb50d5855e15ec247863b245941d686a9074a2b736e48ad442190761082918c6670ec140a619182dc82a300b40a84eed83a20abc24a863b20523bb2917c1d1055e48b632f8761232d48ae31d9229855e40a2913c0ab0701186e1cc861aa44b0abc31d8750a1fb050c0b94309a1fa0c2418a88b6a44715ec2ef517fa2fe3fb2910c1cd1169487e0e887fea43b03ec0bc521b8afa18e42fe921983ea16f290bc46b0aad1d5e28f85dd8eae177290ac0310959484e2fd864aa4230fdc2104f5f8a1e3a326bec3f707360ddc6be874302861df47af8344a40f3fb41a2802d240d483e1c383d8a40f00c42569180a40b0e6c900c37723fb36e42d14e8b865e0b72682c3951d1a3a2c20d8d04a2670d2c89951fb88e61082899d13320e947e632a89a0a3b7476c4a751dda3ba255242cc05710b147de2528628a3e73c140a1918ca3cf0ae419382dca3c73c1428d51dd89e2260a8edc4f512e147560f182de9f3f0abc0e58f9ea3a715f41ca861aa39f01440bb485580ae21528e6c46b081d470e1ca8ef6a383193c8bb51b9a1ca268a397c4210e5e1d0a8d9c4910a3546362488e9ca1af007401883b098cf0e8c2d94b9389fa13fc4aa4b838526093a18bc317063222ea27dc9a312be13ec4bf4a1f862a2342188ca1f11de23cc188890896ef023404980c901a6463259ec0570f8d207e02b881e89ef2cf463384f712fd2cf65bb8b3d17252dde5bb8b8309f22cda59ec4f309fe2cf2868c08f00523fb250fd0d121ae287a5c9cb5509e22e4a8d2c46b082145e61aa832ea2ef1934557516986ca05e28b2c54122af18b48fc44f789ee14044a8513f819206848d0513d858a00cc0a8c1511fd90b1e0678556858b0b141638032a277023c0468176a2670d2c86a50fd921a0c2c45d50eb834205d2873c5410991435e18b90d6a1cb194c4da50d78612248250fca1f1589435632b86531291434e0b9817701ea0682868c30d062e24326f0cde108a1428e22880f9091142561a59075934241ce32a8940a0b30ca476350418c9a268281dc0d90aad40ae0928f370311409e1868918a047072c168501d836a0792734c1d11cd140165378b1b1daa2b727fac5910c513fc631182029fdb0d14144823c9faf085c63d4203840617227e6c533093a3f2e02984c8945307440e58a289f7312447d6c39910ae349669287688c330e6c30c4fa583a2073c4fc4b2f87360e645974f9f86160b427cbc05307693dde1cd8ea39d461d0c25a4f6781ea02ba7afc22721f93d568d284ba9e9f0b9c64f4619824218648ad4f3d8736184a792c39b0b353c1e3b391209de30abc1684eed855e0c241684ed5855e0c240e882d09d73109441a85a09d471d9c3094ea1809e02da73ac48f096d2c561c48b149cd3073c4fe4e45812e1092396ce450e59395602780b08c331da43b586e90e8a0b5430c84b8943f0c2c50f4e458eca166a711c1cf224137ce1cd8ef49bcf0afc89b4de3830a266a6f0c41508c6114a5c0c159019e00bc20a485b8a7e0ea4264483790b620dc1848056965b289432b8a1296472c8c329864d17052c8e5c0864f17112c8659086550ca2195c5d44b219646193c3268b2096472cb43298b22956b2ad43288a929bbf0a041214ddb803e07aa6ebd1a30969374e29d903e9b9316142e44db98e8a1da26d3c4fd09fe2d4a6d2c11502b136863cc86e10e7e0b4c30c84b69b23040c2444d8f8af6270a6c4d2010f31361601982c71aff129c3144d7d8922147c78384b49aef048444d4d71a2d231f25c2c2a104e12c3e5c28655161d35665458655154516ee1e085ba9a030e6477b4cfb87a2172258fcb1f0cae19545d24b1f963e194c5944cf3875633ae0f085b299d32a4c32a8ab299ab04844534cd189f613f45af4cc7861a0c6445b4cb79e7a12ea644c1b7050e090a633c4fb09fa13bc5a34c6389f613bc4a84c3b8ca62e1261cc0531fe9309e0709072982f03ac7af47b181d61ec21b0c0ed06c10dd607083748e2703ac3894c0384323fb25fac08519d5205607891328f4f116c3d3466181d619823cec10d10290106020879c97e308648e1481b8a76206a43ac62f10e92fbe072905897b304148b24bd7850a45aa5eac1131f3d2f4e01f90e6979f0394851479b88be1e6a3cac45d0f291e4601b879085eb06e417a47ad80a61eb2249c4570925221601f8884905717cc4154bcd822a46425e5c11502752f1e07c9022978703f403e478381be1e0a424c5ef10910e462e1839097830a1c7514bbf809e07b25dcc411081e12741be84c8976b16e432d4bb388da137c8794bb183a2) (ReplayFast.packedGroup 6 0xc6e252838c862f21b454a831706352a260f18a8896170adc89b424f8452093a33ec49b0cf92c261d2849f09912c1e7218df9049a3392582c0c921d52b160498ac495cb2b947238cf70496381a572cae5048e09346774ae599b609246fe4ae1850208fa56ec28104752b6e0218bee95af0ae416e4ad3805a43da562c37d00652b0681388fe957f04c4004875e957b042c0984ab99bca38e46428e651abe40446dd4ab78512090a55ac5db04592ace37884ea954b0e242064aa1827a0c1254ecc7d1cbe085c7184a978516081a54ac31711e52a4e6398e6307be399a307c60f18692a4629b84ab02a62a2e8e6852e9513294c16e4a83949a18a2540c03900e129fe3bb85de94df042c0be868494d70dec529487390e631145f88df08447072c1114a6583963df2531c30514bb04643144a5986ee29aa529c2bb057a00ca528c3a5148529361608a4c945b014480a4873945a21ca526c2c30065292e23384849493253c27e8954948b01746b54a4390460b7c15d8032945b08741078c54943f129c16186289117318c8ed48739c3e2fc46364871859218a2340c05f0d0121b64848a1f12950c6e18d88b490d7252c490830f11a1219629e903e90af17cc325485585620abc55c4853834205c2426c11709d5212e43880db108f028c86f48458be621aa421c62d239120be1a480da905314f432547b7927624dc278893c8eaf25cc2798980802f0d2c00b43a9864e3b1a00bc355002d0096012897a80af20a44bf40178656015c00b431189fe25c202bd13300ae153478b83a9131218f418843a989f21edc4ad890f0e0e23d2188c8fb122a0c4438340578c7a0ae47454017802e0cac1d484ed00ae44cc2a6875680af44cc29e861b00ad0ea600b832b09da4162012c98909e2256a00bd1330a9a18c415c83a9004a492c011801703d20b7a414c95f09e226320a8c82d12950096922815121a2009489948259a6a0b42410cd8d18320f8c6c5481f86162342195c34b0655207609d84ea86570cac409c63d0bad10ce12684328c37189c262432ba26614f430d862f0c9617ec412882106aa015c313833d098645b482c832b062239444d98e830bb639fa02bc35706aa44cc2a690d110861ff424688291d8e0c1c40f805710aa20bc429881d1025210e29e9247108315d42a78870906f0dec1ea4825a26604bc30d48218c3644cc29e82b905ba20840ca918f02f217ec22390490995208630d83a985720b7c86891330c5e14f432585fb104a132c1d4843d0a9e20842ba482585720b74899850d22f120861ab81e9004621c2408c64d1361186e1a5861a8e0f0abc90f461b8c36194632686511291186e30d87068eaf152441b8825104215ec40892510eae252a408cb8d091e2042410cb7b14c62e1c56b8b1116fe1254423461ba266153430d9133057e0ae42a4834b161e33a4560882114fa1954528482183a220845ae8ae116520e6476a91a306ed208632a8b050732480230dc61b067e208230dc8410af644cc15f82b9055a15244258491108a210c32a8a6914b2186c5224845909a0744422839910ae216632a895c90af2c0c86a8abc909b12442bd884d154a2a74541861b8c76186a426c6551f5a2a22425c57b109629945218a57091e18ec79988569097212c0e8887290972a3432a8aaa90830afc15c9245108116ee2fe85ba9083292c585857b1ab22a2c5848abf092a2072383c8410e0d21168ad8376908729347dc8a48908315348994837991e2caa414c8371051207631d881c904344cc0ca853d02e520762bd922e8e0f0d2c38347578596195442247078e0e1d5c4109251103a21041aa884314fe2cac5b98ae30736375c76a48438af635f45838a5d16ce210c569484196f6298c5c38b110af6210c1aa8ad6903b1c1c3ab8821226614f440e88410c62484a420caa11afa2ad2410d245173a2dfc5378b8d16d215ec247839b096a1d0c3b385a1039a28b240bc39910411d5e899853d0bf640fa383c757102e49443838631104a210432a83551089211e2bd8842908b2eb45408b97246e2b942bd922a908718ec9148ed49083205c92887070c6220945958b170af63bfc0a18355158a48943aa851a904b2a5c32a8ab68e0f205c92892452266054486880250c520d541ab8577104a0b2c383865515022b945cb922b246d1c1e2bb90d12266294c562884d162e074431d82af249e1c1c89e876722422c9a412c825105b19544da482586aa3a2c54b481d962219545c44817a48a2e7c58d481195ba48ac8024757a48a44cc0a890d10c560d5490380250c520d5c42388430eae20744088655102e21b4445922d10652046408884b105a48b4422481d8c5649148689133249e44f42cb801d076a49223abc4910eae1954412924b103a2aca412c023002e2094926830710b120769258fad15391d5e40e924b152a1d5c549481d8046005c40e924d10820c1c02b4757892218ac314857722660d5c0a190d12496493c89e87571521210e423913321a20544922862b004a0d5443288431497298432a8a4a908744cc8688151248a0094314857703a2210c545c65515aa3bb45bc4843a26643440a89245004a18a42bb835710862afc584924f0c760abc24a913d0e0e3c1c586486595161954551886524952a2e421924b1515211e89990d102a24914315802506aa2c2c4238ac110e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3a8e75185c8930741044d18ec70c560fcc4c1899f0b1a438c914871b0a46155c2e484d91d47134417e8628930748bc4cd90411346231c4c188ff039e255476384ed232e1da43a28ea312ea0e649184ea38bb241044d189551d8e2684917899b098214fc29989650906263c8d28fae9307260c744c62505b9260e82089a31d8e0fcc4c185c909be11b42878d81a41e155a4c1c9a108261dee1458f23040a06e416d471b89be3b62268c28b1979104e1a7907287130e24294841487e70fcc2fc88e30be2267c4d0922f1336231c0e68293232e1dac36a824f244a24b21f9c9a1245e266c4b284d112ea0e6c209895509060ebc3bd84731b020fcc2768ec70e36260c4cf471b918e19144cd858d0be618a447181cd24920b640f343f389a248bc4cd896512ea0e6c24183af134225542398d810ef6231c8838e8d0e3619041f98e73043e48142a8898e9b0325d48ee8f5e930715448d5898e882748bc26884130ef7268c4cd896512ea0e6c4d0895509060ebc5c985150ef5104e917899b1342260c251898f094a188c4b284d112ea0e6c4aa8483075e11cc4638413133e17cc47184e509b207342e48ec71e964922209c5d907ee104c7444983891a48bc4cd896509a225d41cd8983133e477475149838c4617cc4c185530a5212a42f69095178233ea4c1c5f3134248b492644d192ca26842688623093612746c088ff1fe2260c4cf85f3249b155c23585ed1df248961a59072930748bc4cd857b131e260c6ce924d0ea93fc66c088ff09a212744c7849b13062594311848d245e266c916899f0af6155c6ce846d0eaa3fc49128918a49b1d944e188c69b033604268522d8aae11b423585c9036e17b26c0c49d0936189c31182df05ba3d2c343855689a32684916924d12ca19244d08955090611cc2688053098a493c6c088fea49f48bc4cd924f24a11346917924d208e259424186490c8a0ecc017837f09a213b42625253989a0f9470b44d193422554239838f0c921314284898324a60adc09f84d10386360632082e089a30adc48c863b055a48bc4cd85a30ec21da438f83ef07e6190417088c703d2098c2f9899f0af6197c2688d8704423602929c9a112aa11cc917899b11fe493c0f592518c823834463830b062a24641a78940a49f073c4635047803a411a926c6490991492e91689a0a49325944d0895509060e5c2398e10a48b0a2c17c8cbca46f0aec16d523186ee12ec4c7853719a948be4d085cb245b19344d14e6587d23992915c53f074e130a588cb11006548a623590e2981b05fc0bd8c0c9f4742b410e8fa2a41f18bc299864aa057042c0be902aa40f14c429e8158a40319241364e4d86e20ff4726839e961f012458751db84b20a928d5c4910af60e6c2cd83f72461367624a91aa997f476c65f81671b39476e0b48cbe997705a40b18cbaa35f0a2c1024bb588c22ed28c5c4cf1711367e31c8b8d83ea2e32696c46507ad333e29f84ca869b0d340a04cc19982059c0b18cce998333040b48d9e9a2b34546544ccd999a327a691c01f1d7d347e6578d1f02ca34b268dcd1902ca349a68acd2902ca346a666cd1502ca348a65fcccd02c632fa80ec04b20391fd63fa80daa15b00ec8564dfb807601c243fc09515ca21fc62183e51c0521fe124887f07ca37ea8bcc217170942ee29c90baa2e700ac1d9515b806e026289ec64d13a544de0898130a1ef460411d4d0d88d614b468650eb88d6343286ad1811df13e8e7d18298a1a3118c24350ad843a01ba850c37308ba0f1284bc03700e141fe4af907d8c9a2572826c09711d940a600d9028a0930ad419b4dbb80a600cc1d28dbaa05300bc1d95027806200bc164837ea02b022413a82471e4d40460d281fca00b1c3433f4fb98be621924f5c0ef2099276e4ed89bd03ea27aa78bc1b7050e0812783c11502793bfe234838307b13bb667981e69dab43ec1e28e8b801a004c3d24e7f927a06144514e67872246142d94e4787c241f2721c37d23992eb62f78bac9bfb04848d74df980a63f8c0f64dd788ae11ea6ddc05303d93636311852f071647326c5c46b08192c2e3188b0a9afb17c481f4d6b856e40a26acc5e7044e416a67bc4a709d533ce1908f0e8dff0c84856451b8dfe146a677c5f9054933a60788fd299cb13948c04cdb9e260822647c5c51d6531f60f28ad71df12c3601c810d02c6039c0a58b0d00e10bd617a920e98c70b9410c8f2898bf1164267907e983303ec2ba4bf188ba0dcc1e1423f87d6107485041bf847e08ec0df85e497df045412b468f80721a3a5e9c36f07ba12cc1ce4bad8b0e179a5cfc73f0e352e767c091a3223d2e6e074807289af163442244998216126426b4b978562197a5c6c2b505d90d8601f83608e271164389481584f220525c5c5f919e521e62fa88788083038c020444d81c22f4a0fcc05d03f1112e226864908952e260be8abc970f0fa401e8070970b1af4337806f000a07f25bfc71307c61a743c480110006317a5bec08722e52dee150829f01b52de60a2851a96e704847c04b69857a0b725b3c19716570d4406d4b2984e209bc14f8242964f028c5c24b1b8bce2c665e085c8960b023c0468b04962f02340498450962744648598448956704e45594b11949a35fa587c0f301652c36352866a90db14dc4364a95832a437a528c3ad14a121b68c58a910065) (ReplayFast.packedGroup 6 0x2972758c1a704f6084c0fe46bd81fa2f6c0808c9b020a32b406686bd193e3bfc75882069dff03f45ed8105195a040464d86bd193e033480b8ca91dfe081a80bc101193603f45ed817d011201640828cad01ba0f8c6fd86690ebe3e8e13e8cb09dff03f45ed8105195a040464d86bd193e00c40678bb724f60f62758cbb708ae11646558ca924f63bfa35ec08904f6084c3d186b588b632c20e9c275048e3e8c80b822a80c3133413f80ff255232a42328061255616d493f8eb080c3018435c86bd1ed61ad434e813502620b940018113228a023c7ae914d193a036c650828503a6328a955d0511eba3272954c4cd01fe09fc2dc8461255245d468b83c91956329c1b68463085201341d8909b09094aa638a87170d3a3cc409892a7801e07f2025c0ff1d7e012c64e820f25292afe39b87330d362afa952c06101fa036a951c3e307ca32b42b38caea5370e0c755513986fe44e2819d29b20654a860be817b192e326494fc4e11e0d40ce077805f08ae022c8608ca3253a40cc39b8f6502fa05ec64b8c99022a436c93a8f9d195d436e3068cb0a0673d8c5f884cd206605f40bd8c971e0e3262819d29d00be022c22b80ef0d061c8c3af87331ec640cc0778457195e391c7b990daa067115c0458f7b193a3d3c654929f0ab23dcc0408ca7019e0f6c2498bf10a2e40ca7a7d1310b6a17147a7529f88ae1ccc7b98ca721b60f6c23c529d84f232c294dc3db25333dcc65352979946087407882790c1a461c14d8247194142160809084a52b4304651529381d601ca948c3e307b62f6c8058ca680c7091c107829a801b0f8c3c28fb5001a018c655528f93ae32728e5c0cf0512472a69cc0891a714a36171928b99424a268968c98a50f083c10b8c9d17b64a16941900d19594a0e83c92819ef62f6a83cc0f104fe085c7d9c3e317691dfe10782470efd3bbe2148ca68f0314b477546d784ee01743d286890dae068c0d4875d048a3284300912b1df2176419e8fec8e73180420b85d9081d1b1e3ae873880c7116436387810e423d8c39983c519d20db4009836f082e018c65346c784f2183422c860480c711ac04982790c1a116487591cd0a5a176464c8c3902f605fc64e8c9b192e018c64f85b9041e180483c81fc80c7018c13c860d01e21164145830301b6053407d8ca517b6088436386cb9e2e3282006c36f194e00341b682790c1a03c422c805f0d161a247d987030d96105c77786010b6a16e464f8c39193a44d48c38ca0a1a7087464e4eef882e0dcc655836d0bb24732431c1410276138400d8caf07c20f9465687a79d5e2f6a0a6d283193604ec0178109022e045494081411932328c2668eef09c20d944318ca9195e033406780fb05e20f84658835b17b618342a68551066606740b090d30a8610346558bf10e221c5c7b186a50eba1cdc0a6860307ee1e9a941c17b17963262940cbcb193205ec0a08c9b0202218a93fc01f1d5d345e2dc836f08c20f220e9c1a7048e074c115878f8f1e3dfa642c0a302f12e4e5c98c8507c63a325c9c3db07be324a27dc4fb149329245c9850112e932fe65f8d16a4fb136c314527b89ca3c4a0c3c0e7030d49e646f88950242234a93bd0db1ab9359693b8d65083a32b293bc41f083232aa7c1c0eb1f06375a93ac4590ab60f8423e5273803e0f4a8c4c0df231149c620c8dd70bb61cd439183fc9baf10646eb4fe38c5a18bc00e8fe2a4df22d44608121112549b607583ed08fa3ea4038526ba30e461413745258a4a056a934c0f90882292a933c8c71176061444952658236055a931c4b307ba253a50dca011f4a286a930c30b117910c6218852321d5467e00e8031076944ee8e28be2a003150489d4d99891e13cc25b4b178bea2c5a68fc539231d0ba61748d1e962f14fc1d38b168bbb006401481ea8a330fdc2ee85189adb275c13447e18be61f82690c5f91d4929fe049809119651b3e127822914fe1b3a68ac08d012234541364d139ada344a664ccc91b32059c6904d15811a006404880290bee07ac1344ccb811a023c0b880c9034214f489d4cc381a6467c28685090aad200622e880094cb2994800824e97cb059c6654be399863452177c12905dd2f865f1926117c2091c5f252618492092c621525f81a21ed41ad525d8a6214ba843c091011e421a884c16503113186048808f22112f8e5f18c41049a31827b6cf6d1a210b26018802f0591475e29f83a723ae21e292dc091012641a2675c5f7075a33aa92cc26f24af03dc05852558b16076443c4adf8c9e193456f52518ca6268a927c8ef249b244c0908898a497100c2f24e698c9e231a556c52d0aad28f60858132940b281455681cd147920d67348a71039628ba213c427106a168a924c6650ee948c62a688fea45f15344cd522d87e626727e8cfd117e1434621780f921a13cce799859aa44b19344834b3b9672193459d40a7814e09c2282c5030c9e141290cc43f21e1441e0758b86a17324240e889a8a12b03e42ba507391f6228c090897097a7011c5e95041856208a419c4ff18be6104a6acc53f1af9260e31c921884471b0c11144138b1a179a1f9d24b082624644d0922f1336231c4c1830707e619544a08327069623fc49681cf1ebe3df44cf86df0b1a1bdc6ac4faf8c5e42e2209c4131341260e1f99041134618ac4c1864a9ebf073c18582af0ffd)) (q (ReplayFast.packedGroup 6 0x1334098869d170a2df2431d14d19411e9e010802721011a7e01786f08b8f00f48088f8308f632ac20b8ad8826711b400d869f195a1e9c2e38ca3205a00bc1e985b507a20184099869d22f22df22e3c69f195a00bc1e983d10042009c2e381050f163f1c3bf469f805e0f4c2da83d100c2404426f8caf00962f6c431813307da328c34f869d1daa3cc43378c9f00e200141004863805e0f4426f8caf00c204cc34f869d1e620fb43378c8f10c6327a647d02d170e323c6534ed58b8e0a0c08c4863842e2e6c00281fa826701f464b8109099a04ca2e3c28500fa325c0308109005e00840138bb701b603740808c9b02fa3d4c0438c990713046c08e8ee0823341ac658407d99620e2403e8285194501f61c4807d0516327a03ec389019a006c08c8217250e2f6c03e8ca8869b40b42dc82e7250a327208cc02f0232116c2308cad10c632a208cc05d205a0d341c481151932021c08c811700c200bc3448f3101b20a2465081a9024e171c654434d8712036408a8c990232045c030802f0042009c05c817b19360fc45eb828b19622f6c6518c9f042e171c6548bb520f20f946568caf09c20d3436c45c7976e3b521c4c119022e00bc5db85c7071232a476ac4e91dbe0f62431c4e91d550e266589099004e00842e380db01ba0e2464f8115193201842dc84611daa326c0bd88629dab03741f882f125222ed45ed4863810e3d4476a82e310c542662e38119022e00bc5db90991dc232a284cc0270042171c06d80dd0712327c02e81151932021c0308109005e32c42dc928708c2328c9528bd7020a2f6c64d8cad043205ec65280c70d12198484c86a90eba32ac199814f0a2e181c2ec84149e9f11b465445c79e9e40442e35017843242dc6524f4f88aa0e2464f8115193201847a7817b193611b423383f1196232a46568bdb0b724a4432d8219194a053617d814c9e9f11ac08a8c99010e018422a8389193e01746588f651ec6033c00d8cab08da119c6548cad0b723ed480b4dfb81ba404406d85c788ce32b2234cfdf17b50e2618192b28177171c314406199624ac49508273005a09f413c8ca119460184102820721c617cc8ed8347047501869508273005a0814958827d1942178c13c8ca300c232a495080c5018202ec1398109005a2edc17182c3060618a464b84ab040e16d41c490c117b50e2686e8f5b194e1a7475687ad0cde32b464e83e31bf501866588273254200b41028061195611a4958827d1942178c0178bb7058635fc1e84061a5624a84139802d07ea0184658827d19423be42f990e3040d01861c48bdb08da009c0308cb087134ad49508303058600bc1c48cad1f4611946508341023e129c1e8438981824ad49508303192e0b8c08482f91eb61a743378ad705860fd465892b12542006c016827d04f221246508ca3046e3d3c0f68388a56b4a8413992b3805a0812958d2a104e600b410292a1196209f4650835519114abe2b0864aa543327c93ec27f196149ae9358bb724f549ae01883d4a0d7116c230845f195a32a465580930f153d3e8088bb7170e329c1bf807107c60fb46548caf0722171493e83d49d5f41146574b9b842e2e6a6f3c21f19392f0e0738070956b0a0c15382a908b211ac2e78cab1f6a1c5c3ae8ab5194209f42ed8606956b0a0c122846b19563ed43888f6b156a095478b81b704b248a41a38b28956b461c1038ca10346213e13e8ab48b9f40442da884f17b60f8c3998c9f050646148c389b910f6081c15482a7193a328423581a3048a00ec6588cab24d609f42ed85f7045a173c36483250cda329410f8072909f0fc464d885d206632ac2358fc5193e1cce2dc8cb08097012c00f8eaf003e2f0c651929d07e2326c07683831956022c1bd8ca7070a00bc5db8cad0896359422b8f4f195e156c1f38479109e1cd439987230ebe124c0be817b0a2e325c64c906b09d204fc6f38f149e9f0fc464d80ed25423d3c956cf7b1939012e378804b16fb171464f406184e609e4956404b88da0f442748c9709ca13345db804b195a01848088ee1196209fc5be914719314ab69528ca280c3012c35a8cac809711b41e884e919620fc464d8c9702fa012c03052ab87da0fa46578bb3194d404607580ef20214aa61ed907aa4ff00f47a65145a302090a816c0ed01d2404664d83f117b53fd607490ac90df17141034389807632720dcc461196104ae29c84c8804706dc6508089035e327464b90110516068c2da8bb71962118401181b9195604ac65682f1020a326c651821d0f4506e606781b7037216440188ff50a5221bc1c44023993a325c0d180290046007406d846708d632b4655812b202f3afc5ed412b86e6017c01d8fb50cc21c44095865ca02306dc777cfa319413ba622b837107f93ac6777848693f71834078827305160a2464f8ca125064a1c64e8d111dd2018a3bfccb101b2033422d846108be32b46548cab079a1dfc2c6886f0a8e12223bfceeb0a8e3b0a06acc9702fe32642da8285194632c406c80d501a22edc27583cd13f61e0465585db0efe32740da803302363b824fdc5b5044e03540688bb70bb216347f8877f175a18a464e8a5320590a1e2da8caf04e601340298bdb193a03ac1f68dfb0cd23d144fd8ca1050e327c109901093f732742da82271d62327c1418ca304d2091c10e89fa9dff0c0c64b4a5d822e) (ReplayFast.packedGroup 6 0x180464f85b50b9e32c42dc8ca922321a246568bd91d6a11941528131219d1a262e786890d170a0415446898b9e32c43008c9f0b7232a42da91191956012c5ed8ca10d12329c75980d905511a262ed846f08be00f41f48d651c9a181e2cc85d08b9f42a43008c9f053e1a2465685cf0b6a11b4033860701b51a262da8cb10b7232a4232878b0c0f00ac1e946018b6a0a0c8c29187054e09bc2fb85d08b9f173c65444699e26081a198c2470535018e13c8f64809732c48608ca3253a3de4656901107e2326c2348c9702fa016c22d860d009632a40318caf24ea133c55f406399523de46568331193e4a1c031446988d23de465645e3801604f2234d29508d232a400584e9027911a694c85e308d232922f1c00b1e5d11a61ed83f119360d7c183828d08d2086c956446986d6284a200c45907b64092198c3f1193640cc6558459218202047b9807f08d2328c06680cf194e007400f87171ec609e430683db040e1d7439b8ce90b6a1ce2031cca90c1a09e41f88c9b08b240442008c9f250616e464e90510d821aec38186db0c02205414d80630bb20d741af8245194207bc652833d0c820b7c198440188021b6c7b1846988b202047b9807f019a329c00e83db06de081c2da83c488030fc464d881506ba0d7c65282f920a50f66935886e879311b41ec8283079221ea1ecc46d176e328c20083d924f62a5a200d131195e0fb4808836d06f60e0c6538cab08ae461c6508cb10c1a49c21e4c9b9230a32748c38ca10d7a3bfa039c03b01ba2f0c0398c9b043a0404651433b994e00f41f6821721b63e0c173d119195508062c385b283ff32840f8d16f1931054e005813a8267002c7ce4131890e14ec24441278ace122208ec283023a32a410385b5196241ac86e901101ce32b48588c9a823b0a0c437407d8be609c2030cf151931002e0058ca9037232c40f8813102a6049c64c800b195201f464b801b004201846518fe9195a047464d8b7f1d822f6a08ec1f100c242146514061801632a408e8c9f0b7207c4098815300fa325c0308021004e4a1c099817d19360fc47ec8bdb20f232b20f8c153023a327c0058ca903e232c42dc82850512328c650928713f6344465686c10e3245d468b8cab1d5a329a0f8ccb1024e32642968cab0a2e054c08e8c9f001632a42dc84010bb60a24650415382a640448168cad0f4e328a0a9c00b195201f464b84cf195e133408e8c9f024e3264010802703e205f464d83f10ad22f6c65881531fb232b483c8ca322d60d9c6b741538ad2033406c855706a2054c0cf41f1823a327c0058ca903e20a141448ca3194232c404481a90b724a1c8d341f183e20cec65841f180fa325c08e8c9f03fe0b9465282e3001632a40938c9900b601843418f6b0e660f240f8820119460d8c896835b19420ccc115824505490806173821704010f2608e8c9f024e326403e8c9700b601840168d390f4a32840d28341225644b464e9163048a0d747938ca283ff07fc6584201a50232720ffc1ff023a327c0938c99001632a403e8c9700b6018401085b906763d947a88f630d764a1c1008ca3002606947f483c5193a32b41f184688677002c654811d193e16e40938c99005e0224045833b194232ac235852d082a178c2e441ff823a327c0938c99001632a401780d903fe02240458ca1195614b420a8cb10bc616e42e4833a83ff0f24651811d193e01f464b805b00c23d9435d8cb1001632a403085b9250e07fa1e4c11d193e002c654807d192e016c0308281196232842dc80891e56200a08ec28b024e326408e802f00360084013802d176e081410385c315050e262358aac869b156423c414f8b6a081a099d0fb1d160f22093ccb10712327c03e8c9702fe021c0058ca900c216e423081270266328c1a68c8f17b504ce14281278262002c65484610712327c03e8c9702fe021c02d80610d123cc40998ca3250e0d340938bdb000a3d32099c07d192e0e2464f813305ca32940058ca908c205fc030808700b61a2c38c86890eba1a0c35287c90b720424017836306b60ccc303814f0bb2145c3eb8bdb055242ac0678cad082a3ed46554133801632a423081328f93002c654846100fa325c0bf808700c2042417181311ea51b5e23385670aad1a7e0dc8ca88713002c654802d051604c410282e3037204ce03e8c9702fe021c03081091ea504c601080271bf5002e03e8c97005e2edc005817f193211b41c4400b80fa325c0998b85193e0b946528b7d17b604c434f85b505c6016c030802f003600840138bb7191e002c651878b06c632b41ad9011058a1b5c1098c9d0b8218a4658811d1932021c344875d0c0e17643e446d7805e009c010801b00fa325c09980610d3e16d40988b7d17b6323c17182e5194a002c651836306b60b143c58cad202234e4650912d1932047c04384a70f4a069464e91cb07a1002e030902d02621a7c2da8b7d17b6085c69c8ca10266323c1718cb1175e1b5c005808706ba4a225d7c69f0b8232c4017801b0042009c0168bb70c1a32b475584a71b0a4354121854d0be6192c241842b21c5002e81686d7053a002c5d786da991f0a141448ca3194240b410b8d38970b171434f4b7d803601fa098c13100962f6a098c1310d3e171464f8cb1042e116c6519017195904c605e80c308aa1a7c2da807d192e0184084802f07a2))) (q (q (ReplayFast.packedGroup 6 0x21c945400980c2325c0068101193605f40828cad01ba033c0258bdb00b21d7c7a68669000600f403b8685194e0f8c266814c800f018464b800d01ba033c0258bdb00b2085c109821919463274652810502020d8c6568c9b02fa00243af8f650cd23d8c5c38133194e001c0018f530d0a07d42668785029b43cc654400980c2325c0068101193605f40448087251a0022099c00d01ba033c06580c900962f6c0058bb7170e01c465383ed07c616bc0298caf1952404c3208eb321e60dec1978a4d0cf904b60d7800d019a081206bc04b17b600f400680dd009601bc5ed40d58ad20e22039c1af227100260068105195a018464b80dd00962f6c044800919423d6c3d6869d194e19bc5c3406180c2327c0a9804b17b601cc10c82fb1949030612a82a480e7018464f815305c601cc7a28f29194203041ae80d70bc6003406a810119360bec1a08ca515ae05c418b87ef24cd035e0308c9f00e63d140a982e31e52328400680d501ba012c5ed9163193a49f460440c180c2327c0398f4502a60b8c7948ca10bc6003406a81011936041465680cd00962f6c5db88bb0542035c56e90f7034613740fd8caf0182305a06bc34702a501ce2f180d7001a012c5ed80d5025a327c3348105195a037406580c900162edc1f68073170e32746538f21035e0c0489c412d8e9a19a400680d50202326c0828cad0bc6133406e804b17b604b41098219193a32940998caf07da156c5e18b870a0600d465384af0f5a16bc650901304f632a422c814d0d0104b600680d5020a32b42f180dd00962f6c8228caf09c632a41f1807681ab178c1ec8ca300c2327c13b804b17b6085c2f184cd01aa19a43878f45025a1ccc0fe8013078d04b62f1804b17b60f9406bc4e1195d03560258bdb1946018464f82170bc6003406e84e1195e0f9403b406180160c0c09d400d853632a4236829b1952012c5ed80d7001a327c10b82e7050e325c033914d1942035403086691e8a3ca409688c2850f03542f1406181aa0184656829b1952012c5ed80d7001a327c10b839121e6329a06ac061195a0a6c654806700962f6c06b800d193e085c816914d19420cec2da8d111e8a19a406a84e31d5d03560258bdb01ae003464f821700c232b414d8ca900ce4534650833b0b6a34447a286690722329c1738c9702fe326404784e509be036c14380d486770184656829b1952012c5ed80d7001a327c26f8caf1d660cea1ecc4e919510b9e1738ca1053632a4033914d05363d3a173c061195a0b9c14d8ca901ae003464f827700962f6c10b902d00b234e48be85b50eba44646558cb10bb618343014391807a0fa49494061853632a40258bdb01ae003464f8217205a01842da8eb5194e00f41c88f610e490e4614d8ca908ca01842da83d306da0e446558cb100ce453465085db05ce3f3c1fe414782fa326a030c391195632c414d8ca908ca019c1ec914d1942176c0068c9f03520b9c06b827700962f6c10b800b1a221ae47b5872304620ccc243841707fe145c0a3806087b30a6c654846505ce019c06b800d193e09dc0258bdb042e40b41ec8d3910c50f6606b800d193e09dc81683911956022c0258bdb00b20b9c14d8ca9042e16d475a927f194d0e4614d8ca908ca019c0258bdb01ae003464f8217229a328488c85b5072234446538f45007a19a45cd83eb0e3632ba173c29b19521ad465683d91962117c17343d9853632a40338cb108be32ac7ac8455229a1dfc76c429b9962012c5ed80d7001a327c14d8cad04ee085c8168bb507ca32bc198c5671d850a6e06b800d193e012c5ed8281a0f232c2006c28b001909fe02985af209644e2006c0d700962f6c0068ca9066209fa006c00d195a019423280db00561714859427f801a32b4032846701b6119c0258bdb09124a8c3fd400d81ae012c5ed827f19520a042da8cb104f21834006829b066308741108c9d1e96329214dd02d00962f6c2e78035000e00f401d8785194e327438b85af035e1b740f48245053500360258bdb0cd21c3c006428184fe32a406b828d00962f6c8bd8c9d007608742e786710dba4a5c658413184ea0cc206bcca301ae04c464f828304ff17141ec413180962f6c0988219194a422c65141319946035c033813108da3f1a098cca301ae019c2dc8285026211b406d41319942024c4038cab0b8217b465885db1011035e2dc8bb71952035c13f8cb1090e04c432d8661054e105c230804b17b60a046508601085a10f46558ca70bb60f7c1fe8fc9078919861b9836f1d6232aa32dc48702623b221c8c429090d09fe06b8ca90b7232b413f8cab072232840488fc5193e1a2c0258bdb1f6a1c6433983e320220d8c652821900ed0e4665485b9195a1a241c8865b193d0e463448227195216e40258bdb195a09fc6558fb50e221c8c06b806507220a0c3fa8fc50bda0d1c658808f04fa176c3ca8c990cc2051c41e468984fe32ac6548cad0d123e2c64f46898b72012c5ed8fb50e223dac0d48cb1109e0a147d0427f995a420c06b80931f8a327c13f8ca88cb711640258bdb07c6404413d86890cb5035e65480d905521af464f80d7195a09fe658804b17b609fc36d868984321a2236dc04b17b640447d946c19e2e3c8413746bd9962012c5ed80d7156a32b2344c363194918065db864a81af036406b80d31fb5173e1f192928b73) (ReplayFast.packedGroup 6 0x1ad6028837d086a0eca34fc52d1dad035e06b8b9307ca0f841ee8c8281af035c34f83eb07ce322a34fce8507da31fa06bc0d71d0d1a3e8f78e7685170a2c10544218af210846dc8f248d1706441b546898a1a131233ec67d1a011a1629e91228d0314f4781467da3321d0a06bc0d71d1d198624e8fcd2085196e09084ba8c03072c0e68ab08bc7438c2f685f31781177e2c6859104850c462ef84f90621177e4a784f312a1171e44591dd12e9130e29f84c28ae715cc7ca45b98b0a18a22cfc2c9070d149e15882d48a0716ac2e844ef8c4e127c2508ea705bd08062f7820089bb088462d445580860e74802809a884313bc6f9440390b224da1ffc45916fd0f660be8f9287930ac441243c780ce29aa006c45f00190f0e04a8249160d0e46487830f126d0cee1c383d0860703340cc4301883e107473542f1915625e4090890285cf048465b40bd8e2219ac1e180bd00e10a76145835a853727ac79b9034850f043434742818116200213bc0cd06b50956064819e83ff2e34924898283fb177c8cd833483f717cc81f41f9856e2c2c91f41f18a42077c03141d383be06e63248a51036f444416f41af80620ef41204135839e04d416b41a598da39741f48e5882a7054c0d28c330426372a0d2c21d041e30c20a9cdc5185e085c6e1414f868214aa0a6c02d003607a20a3d2070c9504de31391d4826b46dc2cf4133839e1ffa098c5f904e104b6231842f08210476049846b01b5046631691de81af2e4c1f48c8c818b16342c385cc818317e424340bf87ee10846ce407380ca01ca05dc2b103a241041148bb102ce0b5203ec49b245501de09091c70975018e2fb85b280c3077416f404b8bfa15f4367403581ee013c0598ea51edd008e0768062801b0dc48a8400b80a22b12002c403000717c4871400180060b8c03b8c9f00023e8c36540038002000c0008eef00ee327c0028061192e012c5ed8023001a037400581b700fa32647de8035007632747a5825518f901f61a0916f22563c5429b8c8480ef49f40004009a14e3c52002c00100962f6c0028c9f04ee09ec10982191946328464e8ca506c60302002c001018a012c5ed800905f200146f38ca480470004006810100074a746514001801a000401180030d6a0bc2011c07d1946012c5ed82170046327a001c001009602ec6558c9b037232a40308c9717b601dc64f80030cd21a5c7a28ed9223213342da92a70f1102ee22f8cb08007326c03b8c9f00c2325c0258bdb00fa00340838ca3000206e465480dd00de035c0018ca71d6a125c2da84cd22f21a743c4407780ee0034066928f00962f6c03e8ca300ee003406e80cd215a19a436280bb017e328205dc077000206e465485c51d29008e03e8ca30002012c5ed802321a501f6000800d019a046203bc00105c601dc64f86b500c2325c006804b17b632b4178810519361e1c651407785c606e465480c300c2325c00680dd00962f6c0118c9d0d6a32b40828ca3215a19a434b8135099a3ec2011c00d019a36a434f4005801a06bc06580c900962f6c0058bb705f20bf465291390442329c08e8ca28003003406580c900962f6c0058bb70002327c002800905f20bf46528221043e328c64e81af00e60474653400980c2325c00680dd019a012c5ed820504163c8c64e821d1946041408085c5195a326c654802316fd001e15c82de800b018464b8007028e001c03b86710dba19a43878061192e05fc64c8001193e00140048ca3001a0bc409682fd017632a40998c9d026232840db8341225601f46444131801a037486d81308267003417880cd019603240058bb7035e01cc653814f080102ee00682f100c2325c0bf8c9900962f6c5db83c921d202ea096c00d000e01dc33486c500c2325c0bf8c990002327c002800919460374066804b17b6002c0968ca1017e3c8c64e412da2de064489640bf834e074a003c001193e00140308c97001a03740258bdb00b23d34001803b1ea63274171812c800b002c5db80890116021c6508cab193206dc1a0912b19123c542f985270c9500060308c97001a0374066804b17b6002c0038005193a069400086690cde1b147a286b303f60b8c1728ca50266328c0e98ca1017e0d741b28c9b02fa061c3d18161010e07c205fc04b17b6001464e81a5001a03740668007000219a47a281fb05c61b140998ca303a632840fe8061192e02fc89681f902fe3262002c00700c2325c00680dd0266328c09b835d000219a43378671029a1acc36e8c9b053a05f47fb4001800e003406e804b17b601bc03b8001000905367a2869700c2325c006804b17b6002c1b28191194a318c83781fe826f04cc651800700c2325c006804b17b602fc002817d19360bc403b86730e7604dc1408ca8826f00340308c9702fa326c178817f1932001c06580c900962f6c0058bb721d204dc0a68ca721b6171a0a6c05306f606d40194137801a018464b817d19360bc402592ab17b501de0068061192e05f464d82f101ba012c5ed8b8700ee329c94883ed19522ecc65740058266328c0038061192e003406e80cf00962f6c02c875f1eca3d3452286690d760014266807703fa0f042da83d7195102fe0308c97001a03740258bdb0112021c05f8ca1193204dc35f4133800e018464b800d01ba012c5ed8101193605f460186bf194a0b8c1b180090112)) (q (ReplayFast.packedGroup 6 0x2dec34543b98772254a2e6c1171e5d0ee64ab85cd077217b441c91ab10a22ce432a8b010ca62cdc30989df028a1c0424a854d16691c0674e875b069e1c048248ac6907317344ad46138042153c43285fb06a2212a2f6caf315e22ba48d58aec87732cc459d85cd16320ee45a691ab16b90ee659e85cd16320e6c2f683f70c260ee430488388bdb19345af45cd8b9a187c31186270a52174487185e3196617b42f98ef9070e33942368cfa8c3b00b490a45cd8c3a19242e685d10b1a438c75d8b4e8c8f194c5a445cd8c3a191c32485cd0b1a438c75d8ea28c3b187475d85d708d610341c585d1169f18ac751461d8c3a32cc2e8464581f2121a30ec2890c3a19142f990f696632ccc3268b30967b19345a74b1996b219345ab461d8c9618742f24a5d816e20340278200906723d40e889568b2b18a40108594901717d476547e985f23c5a3f2c3a109851f8e52e813c8bdb16342f98b190bd91f7e1ef8e368b7715f42dd47db8bea14ec8c747d1843231ca3e6cca305bd1f1e16f862721cd1efe30d82de8cfb32ac16f40cb9a7a2fec1098d3080cf14e43254021804246ea032c3df1bd1008659e80cb0042193440540218042032c1a787be80431fa459e83070fde1f441718b3d060e3b1c28684ed0f8e1f3424780210b9632743ed8fad0fc5008659e83071d8e14343e687e50fde1f1c0338065238a1f7c33e87db004247443f185fd1c7d19f61cc85790cf9202e405834f062620ca655c6270ff932a62999104994f084c6bc40cb81961f92652c5170295328e31384c897e717dc7d74131815a04c23e2c0b900e11ece87381478c4e0b72065c6550f8900862f78ec70b0e18ac06580670042192c0a3886517e615bc29d85b30f66395489d4ca198de2ef463a4c9f842a310a64ec06700ca326e2c685c88dab087462e40bb8ec21dac37b86d50dd202ea64cc49d1d350d0e314834321ed2d4e3278b52992f0a243fa4a058a82132a41ac835140931fe63f8d12991f323c0b381651a55323e000816319a532263d786630a763fea641c08f01b531fe664816902c632e263ec5310a7212b2631c6d5049d30ce04b8000986305c48998f14985f091c66c4c218cb604844004c178c5214a6294846b154930363278ba28d8f300c363845b04f218343024b1189d648343138b10981714e42654c099d2e1322588d1f7162112ae3268af6895318a425584a9006509d6741860d1cbd038e071803f04e9300e22d860d08f92f6e85580d9170d14662be85fd0a312f6622290f097a30e5c8fd44f989f2262a5dbc3c117c52ed66068c2102fa302a5cfc56709052e6e279897c97271dfc87790c6867f0cfc9324b919f3218fa360c8af0242241a182c03f01c6092413ac10d02ce419a01acb911aae0c1401a8e5d1e1e0b845cd824504b6393c03c8c7b01d209d47918e2f1e8e085c7ee4035860a00d47b782e0860b0b846ab8cff007e361c085803515ae0b2c5cf824505ba0af40ab8db702ce0c1472e80e320cd0c165c98ad7173e3c3c13186c106092e7e5c98ad7173e39740808fe506092ebe7d582dc860b0d9c142835b056e0c125cfcad7173e06c477c4b9f99fe355c01a8ad70596393c5cf81671b6e055c08d82dc973f09240718d57007e361c0859066973700d40278baf015d2e4e6ab8d871bba00d456b82cb1e1e0b8416e8b9b19fe3dbc72e92651b6e058c03c8c7b1126085c5c94b9b82fa042c01f816901c2048c79c86910d623cfa01acad717360b7415e800900f22e6c16e82bd15ae00d4004c00902e100d678782e11e4638bc6ab8c7b00720b7415e816105962f445d780351cba3d1c3358f350246042c09d8d8697372e7c5cd4035809e098486580b30bea00d25d7cad7019a03dc07a8f0f205d2e6e5c88d5718f600e41708f0f02c22b5c1658d8702162e6c09186930cde3c8c7178f47229e39725cdc2dd057a3c3c09d8b9b1b0d2e7e7f082e097370b845cd8fe118f52e6e6ab810b05c23c3c0b082cb0072048c349866f06ce39747a38b939e4638ba5c8c2dd1e1e0af409d4b8d811209d47b24b87820a1222361cb6706d508963618224970b13c477b8b9f07dd2dfe0678198961b0cec2e44b0ba456188c43c4add828a2dcc8d986de951b468c3ac49d5951a27540a28a848f1741248c9878a80fb142403e4abf8ca6201a55ac65515f92ac61138ff0955b00648b94a6b8b0a018a531c08d04d129161039187050609a24fdc6f1241927760a284910a35260e0e783c88a37146c824488b9d762a94275487b80a616bc809486f81be4172431c973024223f241ec49b223920968e38758903f25fc458812112112056158813290130bdc27547fb8ff6250a403c949119e0c54483480395f227740908a86830b26844a48185115d20068d182d48ff7232418a89008feb188431391448faf193c3268b908f93045c09f47ad82ae14ba3d3c11b02b91afe0bd86be8bc716342f147a582f62c323d1c0ef24e91e561938cca8f170c3c6cf418782fa061a3c4c45b19d1005e2cc801686571664195478788ba47d23c2c4191dd11a2629c86888eff1164954474d8ac649a239cc53f24791cce06f90968e2f03e490c470382163ffa188c2c314c5015e18880568db70c3440f46cf86f60e1426446cb81ea43c21bcc0f506f11afe07091088d7b05fc89b46bb8a7615d235cc24922b5) (q (ReplayFast.packedGroup 6 0x286c0e68a3a904715442a246c18d8225f22ddd1c312da16ec4b441f181de40aa030c82303e2018c31280609bc722a46f189428087037c0214d9d8c4e3aa2655c5851b39300e1a58caa81e303c460146b981be1ae2723c0ef1c8d0ffe07383fe94a329443e3d0010f8d393e8008e4e9ddb15043df4a91805e2a4264bc33d192d1f2617f87c88e73127c39c41ff8c7207fa140c0591e9908fe02f828083f318c40fc4043808608fa381c0390e051986317866087870a341e14e4788b2391a277d25b09dd074e3ec81d283e31f640f845bb8c6e16ea544ca8905c13ba65b4813e94a340045284ed5925213cc4954eb38c4a3acc5294ec387320e5c4b04a1d8c9a2872055c0ab00a93b0627f897c964315345904eb3879a1722244c48908953ac605283809d5f189c39c8ea89d2f00bc1e68e969d53216c5294ea78aaa2caa728c1db1d091f1e3e390e703c63942748c32d0d09366e2c7831a999b247c18988ce8557285c130c26105552b0e09f84a10ff928767488a1d06262b0a426c84d0c512e6e5cd898a96b319345ac4cbb8c9e2aba55dc2af15752f966668cbb17ca366a663ccc711693a960178e97894a2072745c627057a2072743ca5305b91b1e07886c690ef21dc4884e8585760b7a741c01f015d288e15a8a229b5336a41354e6b82423d5272fc0f504d939460ed87789c9f150458487bf098a12845784e4d8bf242f2280c501134138fe07c8e549bf718b46f9c5f51d3d37a62fa91ea82eb050c04a81749bcf1a045168a949b970ac44004db78c5a16a46db4dc58a9e036a141d1870505285e0278178937726ec5078145142d370e2538ab29b4f369c4be4283840e0a0c1354dbb819a423a63ecc7d0ae9287e3168587143d36e68c385e69b6f12f43144da99caa09b26cec58913f5361e298864a9b0b00c46bcc01f03d106fe0df85e89a733bb437f4d2b8c5e18a268bc62f093a18a2689c64f07e534461ac80da86a70d4c06d4cfd84d633f41364cb78c9215d2606c2291ca12d6632789ee962304e45884aa18c9a3032188c311154120062478121100212da41ec4a516b109d613a8e808a0f141c41e451b828a125428d4c09981202b465b4cff8a762b2a342c19522ba1a12563cac721c533f602781ea99f346041204ce9870e3b82631d02900412ec618a88f4817715ec05d45a18a6614ba2cec57b0df61bf43b286d30efa16845d8841d0bc102ee05d859c8fdb0abc3f6483980a61de21dcc95d107233a41dc84030bae318c286854d0a923b1c1838957113a0d2c49288f512a2254c45e81cf092a05148f18f7c99d30ee420185d7064e3b1c286883899cb1d843bb922299b3047c42d803299a713243e684a1093e07740eb8032999703348614c6388060d2c6314cc98a82132c0bc8051224d32e62aa80da996f150488684c50942328a658d0a906d532b6158921e98c7100c1a783b90806175c6568c630a4e32c445e4c63864e051c6314cb192ae23d44878f5f12b5289e0838b2a944b289c3298a24995f32bc658841b083233e2658ce71083e33f2657ccff1cfa10747394cad8772175c604850d106532ae1a7925f1655328e78a81769813150488684c50996128424f8f151811327615482689907409c1d94c63a00218bc690885b0e72410c5214c09a39e0eca5ebc05107652dee164833a961b188c3138b0c87730ee41a5840296cf2bb444e4b5f82b2053400348418a7a2102010c02118112d760108c829623008458844a9804212a2361c0210d8513be01084ee8d0b008434241d38042074a0f8c02103e10476010811c8b0700842c14b59804249020dcc021037107e601081f896af00847ac400b8042002a5a8c021227109fe010827e950700845414521804214825a7c0211b092d2e0108dba969300845bd4b2b80422caa59ec02116cd21b6010886c958b00845624a8980422a22417c021105d294e0108a5294a300845284b3b8042491a521c021148529360108a4c9097008442542c580420b1259cc0211f8d2cde010916a966b00848a64b3180422f5a58dc02121f12c660108fd8960300848404af380423f6a578c0211d4d2bbe0108ea881b7008406d4033804200ca3bcc0211d2d1dbe3bc876e95db048447a4ae98b2647da565c5f9231d21060108840958f3b642e44a9b8af218dc91c4a23845207f2428c2fb02810ee61dc883392aa194c4ae43b98a920ee23c5c22118ad1d462fc903e8e0305143c54647926e195c4aa46138b1a2c6a1dcc94f07722572293c5431af90ee64a983b90bae100c42889250c26191c41c8ec709da1c0446d88f5113a20cc0908a8d0a4d1c06248834f0e01191e1dc85d708062144492861312ae191c41c853b1afa236c47a889d12b622f405d8d8e8c8f0c942a18d7d0c8e243c3298a9b144a3d7c5a84647864a124438046138772175c2018851124a255c1a7862b0ea2295c56582b50c262d2c2f88e9f0c8d184e11483350df61d9430991968ea30c9c1a78a231072124429d87ef1afa243c15a8951113a256c31d81450af61d4437d904894471244193834f0f6a3b1c3808a230a1d1c06380890e9447008416e91411dfa155459549df844e179a428c3b90bae17e43158e9f1073194c4aa475b8ca62bba345c68b232d1c060108351032a153c28d814321e91a2e631876a8c27073451143b9877225322f6c0211656) (ReplayFast.packedGroup 6 0x463c0ae856505d222840db88a490c314442a48057241219240ad83650a9e0c841ae857510c21f3424380cd040a3d323fac0630bee1fd43254bd99dea29a23facb2900a211145ec9257216a03343fa45258b76204c2d68c25231e159461285bb102616b431e851100ae463c0ef87db03c602dc31887d50b5e0b647a8834b0a9e149419d82e901ae22727a8c5bb0c7a015c3ea8511184a204c2d6918f0a62077c3ed81e3016e16bc1ae8c511e963d341a5815a9e9b0ba455c889d11420e5444f4edb8c9a233a744d0d9042e3a0671c83df1c791f5617085bb102616b43ea8c250aca463a689c0cd033530962dd8c138c7a344c2ea47d586d616ec40985ad0b5e18f428880571ede3144609918f0aca1f52609cf570c7a144402b87d599e61f545d782e88fab226444e8d710626224a379c31d20421bcc609901b18491cbe2328b868b7716ec18382e10faa175c2dd83070b5a1cbc8dc918f0aca0daa6f7c3871db60cea397c7d50bae16b42d78f6f18a246e4765918f0a62257c39789b498a3175c0ef90070f9a03643ed8b868fab16ec18387d505c1312e110821f043237ba620cc4b18a2176c6204e7b989231341ed8c469b933a0462d47d58b760c1c763850f0faa15a41b54d398c6234e416e86270c4a39ea3eac5bb1d1237223e5c7dd0f9e1f2c8d587d49d13172c18382851d123d346bcc2a705ba033c31282bb1af233ea7a6c3071d8e143c1318561231d3a266798f229d03315c1ed8c589cf73c8c865801f19f6392e2368ea29b9316ec18385d10b5a3672025c95d12b2236c02589249b3b3b1c81f85610a1d340e287856f0c95325610c87df8fbe0fa41f18e348fbf1f7c71d4c91807200dc0004be797ce2fac1ed8be8990f31ac64a85db1921320663783db18e131966328c870bb63202037c31f0dea19bc037886f01d6341c1ef8d0298d30fa41ef8d9295ff2bfc33786f5063d303602982e0860b31cc6158c69060a301257fd0ed10de41dc0004ae189da0fac1f290d9043a383a511c32118c21f9a3e6c10521891bee29c85ad231d04de2dd86fb1446175c09b8a430f9929e6236833a8f9b14e48c785ad0f99290e1d283ad0b5e1fca511c1370a72463c2eb85ad05c11a3e3478f5320ca31ea4ebc3a11b3904de09b89a309ea26323f9c3211486001c3f342759ef60b8209bc275026e17523e9c5f5217904de289832106a20d2c3f387d3026e175a3e9c46d221a155a09bc5850c62372475189d7093e04dc521477b85be189c26342758a263d841a582751eb63a045b884770a7e2bfc5658ae1181a29e23a0c0d90fa51bee3bd87410df51f4e0678ee70fe51bee1a791e70772172c37d895c8ef714341d445a18c6216823a0c3270e821dec7ad83f308ee00d23bdc741064e0d3c8f3912f0ba20184511877b0fa537861c68a528fa739ec1e087708ef717f43b8c65313391d06193834f23ce18c45d7877b0e82168674485c91db211b458685a10aad1d062e8806103de262c49988eb135a08a41e0912f1c9516ee2dd84ed0752015a2ddcf6b0b76257c3a08f6b0b7615242eb8dfb0e5f25fc4c6896f133211cc1ca91c307ee1cba3a0cf6b136a16ee7c18cf323ce16ec1dc85cb0df7256448788bd1ea224922ddcf831f2616ec19388a30fa6153c59e8f4c8b77123c19391e719e63eb42dd85cb0d86153c3ee8967075e2cac2398395032e3e2a2ddc5d1135637ec37d85bb123a378448846fb924e378449845bb856a1d0411483350b761bea3a0c8b31ea2239a2ddc7410ee216ea511c98711c22454495857d0bfa288a7c9cf8323ce33cc489892911823e4c4bb85cb1ea225e27c9c3270f9e33cc2cc85d10d86153c1d7896116562cf423983971f170dac0828e729f0725744be898b19e6479c2478933123e0ad431d8fad134e172c6fd89ad23a625b27b5cf6b064e26d419392509ed7143c7b08ec724a109d61b58ee71eb209d27b0cec713693d6e2338f5896eb11c45ba4f59970e36466c8836a9ea747b41ed8c769ea315f42fe81fe9e9b3d341b54f4f87d23762584cb0913613d361708baf1ede32fa680c39923fa34027a3ce0d18f6084c7174947928e26cc213c42713613d162d685d0884f109c584c653133d26ae0ef82e0884f0c9c76389b10a1a25ec2138b09064e1fbc4c4895b12d626ac6f0c47314992cbe2398b17872a2e12584cdfb0ba1109e286897b0b96269419385cb0a1a2c241d78cf3165e15a41b58dd921821dec1dc8c77175e38a46da88ad12d623340b284730426109a584ccf30d8714ec19387ef0c623b242a791e705ba1ed431386250d862cac24080f71d463b64879844a949b0e541e08b848917148452688748043475c58b83a70a7e17d45848de1009e008492a80af019e03e420a848a9e7f023406480d1055209b225cc6150971319e048808d04dd029e05380da9717077c2fc82df171618946334b8b83be1f6416f8a430c4a2e2a0dbc377071e06da79bc5f710853cce58487cd075a290a741ce8308953cc62bd8f3283a70e9c654406183a61f640ef806122062c241d68a529e5717d49044d9d9b3a0b72545c49d15153b06760895c9e53228427988a29e4f073c7784f038a2a3a2a77fc7b320020e945444efd8caa269a6efc26f1bbe09c277bc08100f24872777c3a514a535de6bb893a9d53082400e807e8feb1fd41354a3b9f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bfc3188ea30ba10ea609f806f0c620ea4289819522ba14f47b485110f6605e4606882913ae449a1d4c06f027e14442898541144618c42eb87c71e6616c4414413f875204fa1e5ce6911a10c8607683af155a411c7768839098904fe1e5813f0bae16bc1704187919e194c463413f80de175c269907f00de0c842eb8e4f07963bcc09f85ab0c62015c41484830b5e0584165835d018a324c6cb8e1b1ad200ec08581230d221a4c358866f030e3fd46f683691cd90f2e679806f0bae134c83f85d700de0f648df831f151213bc06b8385140a1a0427b8d71003e00bc0188ee906ba18c416585d51bde17142b783cb05722ef467c8b2b03220dac07b8c5d018a324a1ecc06f0bae134c83f85d70baa01bc50284ef0d0213dc0b0835d0c62035c2e28bbd0fa2192c2d682df057a04fc1b280c51d1a324c6cb8d691c3637b4023821307b11f4606b86310c92482416c8a7889df175c03784ef08ce1f6c37dc48701f22a52277c06f0906150c2eb85f5231d0e365b08b3308ea2d52076c5410a860eba037c06f01da0c9c1c681db0bad0e3603780ed006200743f940ed80de03b4277838c8cc325744a6847512a9168663f821317c913be1938a430bad0e36076838d00de288c19385d724121924799438d80de288c19380ed0bae078c37d87790a26131a037c27500dd038e1f683e31a1103163e889a108e62592037c2e119e6038c076806f0b5e175c2e88ec70cc213040fd406f81da33cc07185a1063e01bc2eb80c509de17bc0f1856f1d0e0e342028d1f0bae15bc289848301ae20ca37acf17175901be07180ed19e6168433085d103b617bc81f85390e820f5c6ac848314ba3c8c31e8ee906ba0b2c56b8ef910661a3c09b86c300de0b9443b8be68cc33c8c2c68ec70b9614346c2874119f5168667980e30be6077c2e8858d1e462b1a071c0e305c10a7e55c8c54828f0b9409bc82118d20a7a071c0ed01c604dc0a380530a7233cc16e831f14a6275c8c783a50bf50c7e63087b4828f03b409b8539028d0c161429006826f04dc170429f9f36306a0fcc053076501be3618c9500dd04de09b80ed01c607e212ecc610f1907e63a085ad1b0104de2e8813703f216bc4a341f9826e0c7c07641d78d86085464a8c7115260f6c637413781da038c28985cb0cc205346798ad71e4605742d080ec81c7038c170412f8c9a3332071c0e303be1742071c1df01da038c097894681c7077c4a3829f18a21bd42fc848301da07740ef902903ae2ab43bc81f91e46099c12e85b5048a0d7416585130c7a2ebc1dc8137245a1f440718aff060a2faa3e8c47108ee25b2071c0e3042a1f42071cd4519c238940718dae8deb03b431880670de9314614f81df01da3144324836b18ae251c09780ec828f051c2644c57833603246694c5181da18c4033829f0deb075c37a81df128f3b1c2eb46f58a2637746898ee7163609b456b8ab6863f051c263429f81da077c2eb8ec70a1a0a7c0eb834f040a2ebc2d0413786ba04dc4a3406f863e1bd4337831d00de21bc65a46ff98b20f7462b41b7836e316c1f58e36836f0fb41f38c5681db03b40db8f7b04ea3dcc19382010bad03b60768007036e31442eb85d50ade03b410085ef1a72445437f82710c251bfe07681b718a2175c2ea856f018a3a1437f8f850b9134e60db8c510bae17bc673d0e30ba93146076832705c12ae671583e31c5d03b60db86311a7216bc2d68d79064e14442b780ed19ce3722076c1b71a7235e4193856f01da41fa2b7ced9109103b62b78d7910a20c9c02b851106423c8c69c85af036e035c628835d059603b41a08bac81db2ae40768e8907be224c6f58dbf02c6358a076cbb5183e301c63a8c3d185a042c02380ed02c63ce26bccad70add34e62b791e70bad32d601e82e51969340e76d88d08adf15bc2eb85ad03be076c0db80c51df2179a2b7c3271d8e35e4318856f0b5a340a2b7c327036e1744287856f03f634e26bcc1b71af237742eb8e5103be3be45d64ddd864e0daa6bcc1b722c635e428885d718a216bc8348ed91b93035c83f4d79864e3b1c142832722c606dc2878dc919e63c8c5d68d790ba1372631885f3255d1b5636a91d9189e085c70346d59c4e1b546fb4d9d989e386c1f18e1899db16bc06b4ce78ae23f52636ce651cd931960858f3898bb0c7417291531b2d2ef65de8c5c984b382c1f18e0c8de70b943794bbd9c720fa47204b3d9e9e377218ec21920420c7437a866f10de339c1f48cec8a4b16bc2924a9d9be233741258e1c932b13b486c8bbd18c925ae4b58c5b07c231624b5c3e507da38ea430ca9d10c2085410c8c7490c331741108e2690233a0462e47f598ba38f41f18e408fbf396c72c83df18d91b0e3ef8dc8836f06dc1ae881105c2218436181b7004a0d743fa85d703c6077c4b58811860e20444a3496b8fb602dc6798ad70f6a153c5d78b3d05d222b2430c1b70fea26cc327899e8feb0ea4361c511064e0b8436185ad0a220c9c6ce46c399e6070c2e885110a1e13b40db85490d861f564bd89a5132a48144b545bb839a311a292d23b076906de0db80790b7618f402b85111ef601fc04080071d0a006c06680fb01fa090c0ab82e904d22b9489e41b78a4a001c2dd87d5060e18f402b8e790f321cfc61285d5102614443ed85490c6214942c28e510fea21842d58ef3101a) (ReplayFast.packedGroup 6 0xfc47bc857482a333cc0a84a5393320fdc4b74a5187f231641078c70948316345634a258a6a3ff2511c5870bde2b1a505cce5232d27d615c8b5f068927c61d18f2a93cf06d485f49e58a9e212a130c04f04c1278e3278a7693bb43f48c647c794a23bfc72787c705b236da4e2d181156d26ae2a68c1290db089c1fa906890c317cc90b90e28a47148c32547d78fae278c24a89e4901f218416c86d4900b08ec8b08e848fc3012c328476f901e1dbc90d47d98412220c91b47d78922123c4f347d18c9a193c57e41d380960542010c1d300411efe3df8e688f971f5c6cc8b228f7f0c4c56f47b593ea194c4f841518ca205423d9cff1046a0d6a05fc473017d0d7e2f9858d182e438a032c065028e2432032c7ad00ca0d7c34747ad95261e9e3d98c808efb1954457475b915e1d0632a889a8e5f0e544b346fd8dfa195432b8ba28dfb2c743298b248de7195432989408cc3330468d80008bd3125428c45e18bce17a42c9840c8b9f0314330403b8076173a2dec5790b79160e2f88e9e89ab17c485e4065986e13541f480648a8b19243df4515a2321792106c0d9041913be24384ee89f737946f683e91879038e0718bec89df06642ba4421875a3bba207c91512262474488891b084224620a3c68f028e1b0a205d25904d510262f885e4871b2dc41c642ab8e7214cc15587ad08122ee21d4cb3d18690aae017853308161eb20d7c405213901be1cd897e809701bc2a681af00963dec003807f003a0204066863100f203f416f8627084e08ec07d801b00123eac00f80ff019e3dcc511832705560ea41008f2b09f614542078ae505d2271c4e28d051391109e13482710be645120d7c275009504fe1c384ea809733cc025806f035e04fc3f7853d078e04642eb43c79ed20a1418fc2a701ee2a520d7c13f035e26ac0d7831f18c21e343f0802900de00ac02586310bae348400c886d201e1f2c402431f80de06bc318813f063a00bc00f84a50ba2160c1e68ea2863b0b840ee8e86835f06bc18f813f151216240378aef0c620c7415c8628863b0c7c025813f00de0c741b581911d4d0c7602581af09a604fc18f8a89003e00bc170826106ce0022172c47715a106be09f82dd0c4a189c0d7804b0c62175c2e88ddd0322392c60141af827e06bc16e428d9232194c48f41af975e3c8431281af027e01bc2eb84df1d8d09764a7894d0736255a0d7c5c90ba1012e679804b027e01bc3f78baf0de62ebc025813f00de1fbc18f82dd1e4606bc3f785d6835f078c75985d4809733cc2a284ef009637a42e8404b827e01bc1e386430e5e26ac0258c0d0a4a0b82025c13f078e1cbc037864313561d047ac84ef04ba2bbc72882090a8a17d481f8ec70c6246f40e181e30b4e18a415682bd05721e9c52981af02761ed426f831b07ea10dc0258367051a282c172875b15e90b961728229144a0cd437e86d30efa2e0c2f0857d16b50b965208a5514ae27744e2428d827e109c172895a809704fc1ae82cb1bba0a343ec804b0d1e1f4464a831c8fb3109c4668b6911591ed620290688e5f1744277c3c700de04fc763863105ba189c31284ee878f33cc1e34489811a024c06480d309110f1e2ea8545078e1cbc5bb813f00de0f3417082dd057a2ed2397c091011a31843da920115fd0f1e5bb8b550a8a04fc39787d905c20b747b782bd078e112c1c18bb595e2175a3ecc019011a024c63087b508961f648094b879f7e2e1a5bbcb55027e0b74781806e95ff318457f87b496ab151403791010bad2bfe2fc8b768a8b33cc09f806f15fe3b1c26f8544941b2d5410f82191be9282e34782e58d8604dc0eb82e5116d15160378aff027e2ebc2a28a431e46190c2418bb5075e0ee434786c3026e075c1728a0d0ca6282a5dac6430b5a2ed22a2c06f0c8615141318bb5904640fa2a2c06f0c8618c48ca8bb50ba2078c57785a70b5a16bc314903f14a61514291831a976b3c8c16e86250b912ebe09f82e096d32f7c10c8be496ab31341088c5a83af075c3474b3387be385a57fc13f05c21bcc18f85d5027e0b74170806f0bae078c7918eb28de7077c2eb431d8d861a3c09b82e5063a1bca1e3cc0d078d2ae648881f512d106de0db8bbc94872da409d40e381c6342a4ebc9d714860fac1f68e62948731cc1f38c6e93af31b463a49658aea04144a3c467090d17ee2fd8fae90ef45040b8483d934e0e644be483987ca2f8a09fc363027d16862d08bde90430fac5ef47d1826e2ed43e8413f827e0b64511832700de18c415581e303b6169c410483383ea22aa2b7cbe317be0f7c66080010ade059468c48218baa1fce6bf883d00651f6e8f48d5d07be35823e8cbe7186e1a4c0708bdd007e31923d9c3e907c63982349d1e5180916c66b292771ab515be69383df1a5114462c6887489df137c75144d997ee083c5fc43d989b218a209fc13f0a9a01ba1e5c02f076904fe1938a23027e145415583a983723cca155c3270bad04fe318832705be04fc27d8627248a1b541e5413f85be189c5118327098a06e42eb406f827e01bc7bd807f010201e4003801b0322002209fc06f027e0ea419382ab0a860f64287819515ae0b74277817287b340044eb87b2855701bc1d4832707b23da429e819505c20aac54a44ef8a9245021ecc06f07520c9c09f850f0f6612f419382dd0f66303480083c70c4a)) (q (ReplayFast.packedGroup 6 0xb340e683c71d8e16642e8850d09da0d3c19c835913c90ce632d859907720d541cc8fad06ee1d0c39e86550ece1bdc2cd85a30c2e073c4ea8905150a2ac419c465b8922123c4c043c7954e0c1c763850d069e1e7a0e6ca69060e3b1c28684ed0fde166432d83c715462acc0e6879f09220ee4680839911f634948f8479f91f20c5449d465b8b32079c1838ec70a1a1fbc1a78aa3100e0a9444d81cd052634c432d88f911f63404576465b862a35da166c3071e1e2a9c1838ec70a1a13b450a82cd1f72196c55988c1117a12447d688cc8cb718ac19bc79f1ed10b3655383071d8e1434276834f100e2abc46088bd0732196c3a1873d0ece1bdc32a85a314020b341aa8a0f13760cda50ac3071d8e14343f78599069e201c4608655077228ec50a4ab3918a23f418a893e92730c5449c4aaf9136224a553c3071e1e28d254fc98b1266372c4574a35869e2a7a50acd01142928665318a350caa2862551c8d9062a234a54fcabf118e250418a88fe9137226c18a889694c7195c45d42219a6208845fb46939c020884623421b8436087c5fd421184221a4a3edc8bf07362302349cc4b193e30fa108c21b0422087c629425394c622cc0e788d282eb1b9436f86d30dee094c0ba8f7e86271f6c34941b184da09c40d88312951714347864a7d8ca626b2188c6230c4e0c423b1c763224129de82a83b3098d02ee0e880ba94db383c70883e31cf50e361c68ba916ea2d82205d181081529a615b830705b9298e0e892209477166451d459d845216748204a5f81220234136462181fe114a18fc6211a4102a6054831e94b718f40e98966880b120c2cc83af04ba173c74643a181b233ea0d7c53f035e0e84202825b08a129660488a62946f489c1da4a11946e06442f88efb14222caa51bc5f11df60e040528a111805288e0568a94943f00c46ed43bf877e05ca508c5f12495281e2cc881293ff0ac455d49e38a9e34424eec5171d751ece26b87b292cf489418c8eda92af259c4bb839512ad0976761825c928f14cc54548a586163c9a431c2b71d15210e0178dc2904716348a441af8b2606ba3f2c49f0fc91fb639c8cd88fc32d7c0ad459d83a216723e5c1d306591e7e54a826510511e5e324817889ff13fc097478d83a21fb22f3c0971025019e31785f300cd06ee0dd85e68ea70b2458a46eb88ce15d204bc0970ca11a1692d8201143e13ca31ac48f172d0dde25d837710c62292290c3f914a2312227ec64d0c9e2d64591812f155d13e624d83a5156613ce1d683a509150c7e2a0801b19450c4e1a38ab685df17bc3168066812f0d3c3f08b77012e193448f416d8b0e0bba04bc09702da39a204bc313012e1f8427686511f221a12189c0970c5a0c4c2fb88288627193404b83130ca218d431f879902da1f845038a37032a1be429e8173028627fc820834b14210c4e2f78313012d05b618f816d04a31934280416d82da025c18f825117e613e45d7431f812e19440b687e10c7a0cb47b4828517e60c7a177cb550b9105b6326816d09da13cc2fb80970ca22c9c6d389470d0105b632680970ea6194427985f70c5a094429086350c7e1e5c37588290f321cfc157834b0c961e7c1c780630c4618942c5858516521e340b684fd05de047a3cfc63d0c9e2c8c1bb8b988ea7148427985f70b0e080487585e48a4313cc79b809689fb17dc2c5852101522ca2279c64d09e609444f18da709f113ce41180970f3e194412887e10c7a13cc27e84f889e7065429e87530c9a2984279854d14d11d4e31a863f0f321d4c32687ca904709442a4882309f219342a88e98904715245d747cb94fa296c53089dd14d91e7e04b86f504020e3c12887cb14921e7a3e5c5ef10851e7e31a863f09f21e6439f879f0ca629841bb8a6c8f3f296452f46f58bde0c4e316882884a3025c31682510a82477c3f091c1012e19443f0863d065a0f1a128c7e123821f841288905012e194431a863d062613f62768e90862718fc3cc8753012e065429e87e10a9213f437a89dd06251bd63268aaa89fb193454f42518bde025c3f082511f5e0c4e3268aa284a317bc04b862d10521f8412884fd22ed09463f080970bde18b44148201071e18d431f87990e7e0ddc8e48aab0ca62a9a04bc0970fc2331c12880970fc22dc2128c097061a1f8418988b4825f04843088da10c7d025e326891f025e19343f0809715463b043608b68812f1f843268907025e193404b88af0c6a37f4374879f0c7e15345cd40978c9a1bd409786510fc22d6465d863d1bfa048432786e50dce28d45b78ba50da61d143e5882314ee025c0e5825104520d2c57e48238c5a17dc411864a8deb18f42ea82010dea17bc51190e30aa243aa097c12f18252ed607e8270975f193c3268a7689f318d44468f9e825f14e408c812f09f12dde663831316e30c6447744f98c9a1f8444788cf16e21ba43cf84f90c7d2dc647589071f3e247a27cd09b09f12d4e2fb82708a0314045a94b69855e0c341698f111cf12b0632684f989f22572501c64f15812136253884c8cb70ddc32d8a0296ab3aec4244b3d8426499a592c62505bd2c7631e85d4960b024458286491e7d214e04680c910a52bfe30e8f1295df17049064ac793fa195c4fc455d8aba054a549c5a710e907060e086289513024404680c901a232720e0c1c10ef1295e2948cb294ab) (ReplayFast.packedGroup 6 0x12c1978641029905761f981538ca6233a0a6c15305b2012c1978061029a07740dc910d009606742e58f7b0c6208ac029837f076629dc72690bd09421d24223843d13ea057453c82978f9e1d6a115cccf090613d20eec04b029a0cbc030815305b206e42e3804b033a172c7bd863103ba36147cb83f314f2214c0c2c653030907762e3804b033a172c7bd81c30c620774838822b159617e41f98a7901ae214c5ed84411bc639fc136912d1a020ddc450422b833a120c2028de309f50536025832f00c2172c0a98631029a44343448c0b093e14e4029864b076610f472686bb0e920c0c4fa835a829b012c19780610b96054c16c8f7b038616d431883b90a92153c19d814d011e056c1998f2306ae326c3f0815901b6091467f83cb1702035c580912d052e20443ea842104f606a4643822b1d123db2210cc6b1cae0f7c72942978f6e00944ca8421052e230427888c2829b18c42a7833b0a92172c1dc8f7b009613bc0a68d851f2e12b406b9043009e413c1bb875a89df18c42a7833b07723dec0e1804b03ba33fc83884ef01ae38fc1bb8833115113be5bf8fef09e9054e003804b0c620b7c31382bd09de06740a9807901023dcc06680fd0ef6109c0ab85c7100a0ba457289d30ca6272a0a9c04b09de0b7c15d8627065e01842e583b90cfa0a943808545217a120c8d781528e03012c31884d1127119f600387010a8a46bc33e47018096001c2e391af0cfa17e424188068cfb012c3188a41138a26ea277c2df057a189c030804b065e172c00386310cfa13bc03c8081031a3dcc7bc8a55019a03f407d86490a62109c0ab8613100a0ee41e387d70e021df43db470195ca27244e68fad13a113be0258007053a0b7c33e804b065e01842e58007077213bc152870089df153c02582bb0c4e18c467f87b3138a26ec324835b019a13ba4ddcddf214a09aa4a8c08100fe03348d8415382a6201a49cc2a50b8e1b5453183f2921b0a4414b88ea89eb29e406b41538f7206740a983f309ea39fa44dcae1128a0f74637487781b23eea380c7b90daa1c043db406180c2318402580d106b5214e6f28deb07be30f2419c8a11a02228a3fdc2c714951f1e419889880c301842e847419e2e26e413445e980f2020477b800705be03ec29b88768797006c1e5457180f22ed404044a981fe306219cc779098d06e6025864680c7195446c406180c2012c19787fb225e06e43e384d300c63dec2d688650906035c145804b0906171c2e787b9121e3c244ac406389a61f1c0258063054a0a2c8978201164a16cc32483390b8e120c77b86d501ae2cb219cc2df057a001c025912f0c6215241ad8f15194603640b980791f1e035c4ad895912a2254c4ae85e9129906e6030804b0ff644bc31881b903c63dec0ed85a705b212a419c86471da2035a19cc1b903c6076c31885a70c521de42d684a91ef6018c897804b1d3e3a8474d88530ae20ce43a082e90caa1eda429c0d7080506e6031828b0096001c44d81b910a609dc04041b98372132a44dc2a50516302c1ad80cd01021ee436a87b710b21c0632a842192fa13c44c54063a206077c312806280c3012c197828b0ff616bc281912f0c62001c44d84210a9221940ad890d220633fc313806106061b2c75e842680c301840038f73009624e402892570e0126061f08c72928b2944701493980962602380c7b90daa1edc380896b0caa24e2486c04b0b5e001c281889b0842219415285491ee60a2c89787b90daa24343808936921b25ac49c8655121a07d44a24939923e07d44d647018caa27845ad8acd15ea1c045a644218b5e3dcc145804b084201845c585c70b9e324c7208e1b04261ee2403c19d0b9e324c7208e1b167a37b2210c5af1ee60a2c02582a508423bb4403442180960a942d785a51ee644bc403804b033a0a940038f7308420eb41d38d17016e056c2e78939076a1b54453889d09ea228a44dc5030516226c43287170b5e001c2a4815b1ee644bc025904f130324e42d0875a927322f446188cb176e224a44dc5af1ee6012c2418b8b23ae214e15288078b8e1b543dc47fb8096414a3e7cbdf076a0f8c5f147b991761e7e32a88ce8e7b0f5c1ea80cf1a451a4e29e862b1f72400c059465ba3ae025a2cdd0b911d911a66ab8d5307b635520a8ca6902a10f1e3308be307b60ed66478da3191e331468e43778cc20ba41ee8be2862b0d9c18a43178bee162c0ec85b2862b397c6d442218a6a1d4210fc62b1a41054651a834f02a20c1c18b87ef137e0c542e58221100e087c1bb83c1078e2cbc1da43c7946a37ec0a843b5917e24e447b4315918623ec18a893c86ef232c4a2831512050ce6457856f12b905461a781510ff50cde476896f103e02d461988b086330c6446342cd80a600ca110c79f1181087e16688bc840f081c30e84688437086c11041cd958a113a0a8c1cd02a207341a78316839b0c1c78781cd003200ac2cc8307066e087c763850d076a1f3c1a782cd0732177406480191d7e034454482a915461fe4349421f866e16640e685dd0192006475f808d011e0d3c0d08853113631fc10f8bde866f1ee40e6caa70a920732166cbb1126d07361838f0f154e0b340e683071d8e143427687ef0c560f1c19c8807068e0cdc32d86c1096e1cf4782859b06ee2aaa2cdc1cf153d0dde5438b7913b10ce655383070fde))) (q (q (ReplayFast.packedGroup 6 0x16bc6f84043808638ca07fc7491c3902762cc83b8808703fc62a80f919ba00dc06e81830086209c03880431c5611840828e1f04f203fc62a805901f2337404281031b9a0374334809d0ebe05ec6d54043808638c40c18e29020a387c13c80ff18aa016407c8cdd006e040c6e680cf09be44c41e886d71db216d41b685171c5a117c20e920307f636ac3938729013a1d7433f886f0c0a0a4c870404381ba041407f80f919ba040c6e681831c52315401b83eb178606ac33586770cda016470f80cf019a2f2404e8dab02ca05ec02186b9013602645fa8e2d1c3a105c12284610a524584715833d07063b8204ec66b0cee19a40c18e29020a387c13c80ff18aa016407c8cdd006e02140818dcd01ba0a043af817d1af6045404e841d1c5a14b45f7815f02c21ae41a08e1c813b027404d824902c245bc70e428181f233740818dcd0cd619dc230845f1c5638b41668ad8835719ac33b8e1f1be20d8469f4183820a387c13c80ff18aa016407c8cdd006e02140818dcd01ba2f240d58e2b08c20a0471883e5178619a433586710ebe19dc36e817b02fa36ac6bd82bb1be23fac126818304220a6215dc115019204ec78382ff05762d42140c1ab1c5611840828e1f04f203fc62a805901f2337404281031b9a03743d086830cee0a0402985af07663614122844d1a7d0a060428c55006e084414047a1820637343cec17b02fa36ac94f8d7a89af13846bd43b387660b3620b8291910a34fa0d5c497020a387c13c80ff18aa03e466e8037010a040c6e68bc9219235ec0d5845f1c5a10a47568547090506ae0be84cd06f603740648281035608440848291059909de0e985f30826135c9148d6b04ee2cd23cac2b103a2465c11487610dee0cd23bec6410b8e1b52181d0d7062d047e5bf830316ba422408f477b8a86046228fcb730dbe3c1437b851f10da20c225cc745097105d615881cb20460a4c0ba476582a224823adc0e7206d1c065b3894e8df316bc1d7415d82ba1b52349c52d1b1519f623380da8c2f19544834089811242422f4c96b0fe915fe0c880da8abb18f44f8809687230e4402588f524c20544487439190b205441c88a1289eb35ac757806105b907fe0ff8a99009615fc58142df864601820ffc57f160607fc1a78ac883ff2d1416f8b410aba2d0c2be85e915d613d42fe81ff144115762f4855d167e2bac27a82df168228846cf86ed0df2416c1138bac8bd315fc1a58b0284470a4c0fa82231f3d15fe32a8b448abb166416f85d084070a4c1014545839e2e0c36886e30eca408c30b89c289f717cc7f88f17148113d6510815106162b2216fcb450772172c3268b468407072c53241e18b960ee20a6c3e309cd038e6ce925307da0f8462440738b96126c24e84f500e606741f88ff90a1a3b1c250849b095e0ee40a6813d219a0ca417180e304060b7c0f08bed07c22fa216fcc2d07c230a20f0c2df07c2307c0f08c0685bf30040f08c1a8407322c6498c2b17d6307460284cf02ce228a071c20309f60b7c07183e51a0d13ee6de83e51b810b7e16f83e51b2607846b042df9b2e07846b4420387da0f8c0718dbf1b2a358c0f0c79d20723d22039c49b093a150403984cb0a1a35bc2ab407383c201cc43b8b3080e712f427a81e105be1de42e584f50936188c763807304060ca227ac49f0936418a16fc5cb097a402c0298eed0a820b7c6048269068205da16fc4f505be094c77e44f5877210b4277cc431c060f9470341e18b9603240d08019005214e44df850d060e132c1c7814d03d62a240f090870f861ef43dd87dd0ff20f220f0c14d0a1a41620a6c50d137e126c8948073029907660f081d90065139e648807086130544184444181ea3952210c151143a21aa16fca3b14362a3c0e58a4e842308444394007800e074c17082df064e16d4320806110c615342e2914f04ee06840408421245910b60c987b8884328642ae880e880b014c0288dde87e73b84272833a87431394770432f8426083c63c857f1cb50c865bd83d0863f23b411489348577139c0da429189ca06d2133caad2052411c13f422b88963fec0b980ae83e7115c20c87a083bb00f4038910701ce37420dcc61d0369064e0c9890d11b105760ae81b903ba083c52884cf1821077662484cf181d06e61fc821d042e35ca0c9c293052225220aec945099e35d46538c148157195449e406180960cbc03085cb00960cbc0a68061015601ce2a087950c6219043258eed248607cc502910d05b2127c2508053076601cc223817902ee328c899819307421a1c5ae40ab8c6202ac16c915900960cbc32080ab05b205347bd804b0c620ee453c80d702ba120c2a1920b0886413c0bc415d90ca14f482790df142e099c8a140ed84c60a92055c14d05be0af415d86270bd2001c025832f0c62190405580ed0642192c18f900319de111c67c8ca302f215242e381a115ca033410286d5158d02ae025832f0c8201840a685e9000e02ac2e281b90b8e453c36a815c8373018405585c51db2012c1978641029a0b7c15e85e9000e14f41dc85490a9e07dc65183d102e6424c07a801f209e2cd434981b713ae1ee436a820f042e310401240ab80960cbc320814d05be189431385e90f2a06e41dc80d7090602ac905842d1bc106e6025832f0c82053416f82bd0bd2001c29e83b901ae07dc8278172829b) (ReplayFast.packedGroup 6 0x38747168457171909e60b081bd801638a402d80431c5e060e07e80f31c3e337420f8adb0cfe1cec3c48e32801700ec06382ff1b9a0b340218e2f01ba002c62a80fd01e6387c66e8085037a38c45d98e2b00be116407881831a7e05c401f828f013219d43af82791c65060e17f8dcd001631540798cdd01e203f470f80c70076010c71780dd019a1f2419f8d7b1b5640640c141bd801631540798cdd05fe3734078800b18aa06f40218e2f05fe373401d80c7059a27ac35786770ab6002c62a80f319ba03f470f80dd184e026c162841b06fa38b2166c17d0f9235ea0dec0f319ba00fc69f400b85fe373406380431c5e033c1f98d7b001638c40de90f31c5506f626783fe80170bfc6e683f31af605f403480590076010c71780dd176638ac22c82cd01ee387c19e866d171a38740de836d0116021c7168dab0236002a1b6c06905fe37345d98e2b059a03dc70f805907e635ec0be80431c5e116419e866d07650cf602d80dd0c090bfe17f8e290192033c0668b371c3e2c6c66e80fb18aa016c0218e2f067a105c20d8e2d06fa1a4c6d582c506da1e42162c03b019a0324122824d049237c470e81b300a60b1411d42ff819e033458d8cdd01f631540218e2f05fe36ac5e7836d82ce34fa17fc0cd019e2c6c66e80431c5e107c0648b371c3e03ec62a805b051e462214cc51705310a3e01d86250c4e03345e4824504920bfa063c0431c5e13340638e29051e315488386690e1e1a5c3bf8e2b09d211d46bd4299892638b2147c4cd008638bc06e80f301f60a3c66e8dcd1c56137c2748e311af6156c14c428f818e38a40798cdd008638bc20f84cd0efe1c4433b836c818f010c71780c7051d0bfe1a18e1c851f133401d80431c5e0a3c71884df09c238ac6bd8f7318aa1c4c34e844c851f0a3c276803b0c4e016c0218e2f01fa03ec70f8dcd0ab60bfc275837b0de216d43638e3285ff00ec31382ff022e13a440e428f8076315422d828f1af5116e0218e2f08b637342ad80dd02fa11d4350869b0e761ac47f387b088eb1334226803a88b7133401d805b019e033458d8cdd0e6619a434b83f31af6113635e91471b550fce01d828f85fe059608b813a81eb3dcc62a403b808638bc01d80c788b638ca01dc16519ba00ec71880c718aa03d46e680431c5e156c07b8e1f051e1134936428f818e136c62a4165851e032406780cd02ca373459b8e1f018e315401d8e3100b6010c71787330ce61cec7db8e32867b016c19e91888523115c716428f8192033c06681651b9a2cdc70f80c718aa016c0218e2f082e106c20f8e2d1c52390c2ec8e3308b609e430687330cd21c8430141ab9792192a0b2c0c718aa00dc01d8e3100b6010c717855b178619ac33786770d661afc6d581651c520a440c5c41708361b720b2c0c718aa00dc02d8bc30cd619dc0218e2f083e0a42063c0f301f633746e680c701e305a469f40c781e633740218e2f018e38a420f803b1c6203ec6e6855b00b6037456d867b0cfe1acc39d8479018627aa063c0c71c56033c5e4837b07e5031e0798cdd010a03ec6e680fd1c3e00ec71880431c5e03740648bc9035638a402680f1082e106c716837d0a52390c87586930a2e36ac0b2817b018e052c0848594818f116402f855b0d561aa4351873b018e1ab43d1828f031503c60218e2f01f637340798cdd007638c40788e4686db03cc66e80fb052237320d5c0fb1b9a03cc66e80431c5e107c72387370e162f4c69f403b88fa337401d836d1c52010c717841f01fa387c02d8e330f121cd433b81aa813b02741cf436d9ee600ea078c7350cee0a4201dc47d19ba010c717836d1c56016c06780cd019231541668dcd166e03c401d85bd08ea38a22dec1c30192033c0668dcd166e387c0218e2f006e016c1b786710cf219fc7b1870b0e761dfc200839f0f1218dc2de876d224119c606480cf019a2cdc70f8569006e03743c1809b048a09240b08e1d033a0d2c8b04041899a1dfa01dce1f1be200ec7c6804088eb16bc1dc40f18192033c066836d1c5611f41668dcd166e33740218e2f082e106c20f8e2d1c520df4078866d187200ea078c47d008638bc06480cf019a0db471582cd1b9a2cdc70f805b0e6e03c423a895c81e3010c717805b01e238ca166ccdd18aa010c717845900b6037416686b10e6e19c471486b708f21afc20b841b0e4f36ac36ecd0d1c591ade021855f1c5d19c622c841f23c1181603884db807234fa23ec47d00b6257223ec0f71c3e010c2268e2e87f703dc70f80f318aa010c7178e2b00b6037401e80710cd219cc336873b07f611363068e3287f7010c717870f0efe133407a8dcd01ee387c22c805f00b603746eb847d1c5a15641c48dab010e05ec1d9c0231c650db60678bc909be0cea1b0c4db19d10cf6122824d049237c470e80530f510b3602d82bb8cda1cca01dcc55042200ec6f8405b808638bc02d8e3107da31541f08e2b07ce38a4067837b07a2133407d8dcd0ab603cc66e80dd219235ec14cc17d053234fa02dc05b1c650a660b48f411711016e0218e2f08b60a6406e80cf17661c6c26f8e291c5a0f441f4808b083200bc00f8c551d9a03f407991911b9a387c66e8d7b035609e402d817d0d6d0a6602182819c5e0a7c71583db1ee638a20c1c04d0356106c716837d030634fa0d5c0411ef637c20c1c3b306c2)) (q (ReplayFast.packedGroup 6 0x363428b814b02fe35ec836813a804734fc71880131b56043481a869102f60a6c0118e2e81ff2f2442b40af807e33740058bc9230610c442b8e42802700fc66e8093001611ac29680db0026058412b815b005a006c0178ad7016202bc34f843904660a144158cfc802703fc7178e31007e3374235852d1a1e38a41f38d3f0966011c005809301b6046c6bd810b206a1a3434a86c50e1e1c3462f8e2b1d761e0420b839d0026047c0ad816b1b9a156c0f8411f8bb209cc19982390462387208dc52d08d6024c0058109822a057c1a9813a81ff00fc66e800b085e14b4349812d005e007c2c980f59e2a2114059403f9c6234fc0058095007e03d46e680e102d2004423180ff1b5614b47568b571c5212cc0848d7b021640ac38e8559082e222c1c441098a5a2fbc1c090df1b7503fe07a8dcd1a7e05a40088e31021a05ec0118691206a075471486af1d5a1a9465240f59c62024c01d8c5501fe38ac1f28733051e00ec62a8e3101fe38ac1f287330cde1d3c69f852d01ea3ab47fc8e29099a12cc28240f58a5a03fc235801102c23a6c5f780f51dc903fe01d800b08d63154718809301fe36ac29681090022058474d815902b6046c417811e8213024c2b583891d4e413a07fc38301be34fc0b3828708660b14714404d9c6234fc0058ebf0036013409e8e2921fe498a07acbc90a5a095c2b2802f1b16400c76b405b80f23372020c3eb05fd00de7e880708023016c70f804118aa004407a80531a7e00dc0868dab021635ec2d781090f22091412480fe82130774783405b808234fc01b810b1af6004402d824502120a7c0ee837b1f7e0f42084c04118aa004469f8037021a36ac717803f031606f207ac041029a016e62a8d3f006e042c6bd81090f22077409e4037802238bc69f803f006e38c402d80f5008231540de87330f22105c33582451e6a049409184af059605342d78df8829b091404a800b0852459c54e40f587c20b14715405b806e004469f803f1c5e38c4716841b01ea0fb40de4037802238bc69f803f0082315401b8e2d083609e40de4037808231540088e2f07f63b6414f80371b9a039404a83fb1db238ac0a680930ad20e2414740379c5e00442af803680833dcc008ce2f012a38a400883db07ce38ac71884df1db2112c19e80c4802338bc7148adb0cf21a447b18d3f007e11347188011095e12c4020812300b638ac26f8085867a143a02dcadb0cf21c2c7b18675083e021402f836f0efe10041cf86590c6e07241598f70808334fc085810d1af636ac5e68f07008238aa008cadb0cf21a44072803f00b60044092444d95b619e434880e5096640d4008805a8867024c69f803f0e6606f420b8693051f0a3c6d5442998aa37c470f821108650fee38d83fb1c5e0ffe214835a87f703d407283fb1c5634fc01f837d099a01c4339873b09ae1c4c34e845900161af46d5811d0d260a1420b8e331fa6387a1fdc46f1ee60a7a162c00b058a3b64005871b1c620fb47178ead0852151c525428f8cd619dc14743f39a7e36ac0b38c5501be38a45e782871c5e38c42318572851f34fc0b3800b08d62cd4598828e87030e046d243759a7e05a40708d7b02fa0fcc20b888506ea19ec359905687e735ec0be8d3f1e3638a420e83750ab2002c525436d885e0db466e86790cf61a6c35983fb07e636aa1fdc0e11a7e05a40bd90570d7d0fce69f852d0dae13342708b891af50d6e231800b0ace12120eacd3f02c60434718835b206a31540ea8e2886db34fc20b842f06bb221466e402380162d5c01182851c3d008e69f810d02f61a9c0a5851700162d5c7198289004638ac1c18eeb22961634859402382f6021c02f8461004507561be804d03a90d6e69f817b13d638bc1ad80e7050e38a48648ead1c56145c1f287a486b705ec69f810d1af60d6c62a80e70e060a1c3538e290296145c756435b9af634fc0868f1b1c5240d4346869723161af471584cd25350cf619f833c8687105c20d83b100a2337219fc37b20c50cf671485591c5e00ec62a81f31db238b20f9d1071f5207ca17fc4b3129d00f601e8bc2858b020c62a42999e363152148c417086a0a4423c428f9c3a1ae470f427997660a7a0eece2f18aa0fb414f84e31c6105260bf86970d461d7c7a4814904e60b8c199835a837b1ccc06f909e8137119c151403781de00dc399866b0cde19dc359809b22aa1afc20b8726831320644ad418388963fec33141138b9e38ba079cfd10e6503c63d78ec90cc503761a79030818f0d7462a80eb1792192c028800b1f82111c6f89183224e097c70f8211202a3872052c00b0105016e20f84548087002c0418e291e0e13345e68f7b218238ac03c8df11c3e33741268b9280770204005c03b00b6010c06e80c705fe3734166800b1c5203c462a81dd0cd219bc35186b3014a36ac08982ff1b9a02946d581631a7d02960058e2900b6010c17f80f118aa07743348705014a00ec717811b02b2095c14c40f185fe37340798cdd01e206f2052c00b1c52016c0218e2f02c2060c0528dab02c2002c714803b018e0bfc6e682cd00b6010c06e8c5503ba19a433786a30d66044e0c48559058e145c3e4814b022635ea052c161001638a401d80c705fe373416686250c4e016c0218e2f01ba03345e4827918aa01640ee8bcf0cda337407b83fb0146029470f834315b2) (ReplayFast.packedGroup 6 0x346e684cd00923b1414f40499a7e00e40098e2d1c560dcc22e80591c5e03ac03886690ce61c3c382873b21420ff4024847a80b338ac0068dcd002638b47fc80590a2e10fc3c38cdd05761c92023cd3f18aa00e401e8d7b002638b4715837308ba00346e68e29104e011c26680851c5e3fe428b87870e4a1c2c04e4085802638b422e910701d619a433990dd0e0a1cec3c280491bad011e023907b00b71c5438c869d0ce61f1455e403d9af600f4717841700b300346e6800b007f15ac525403d882e004c716800d1b9a106c20c8cdd1c520144365837902c205bc6d5803d01d6402c62a403d82fe11bc69f80131c5a38ac22e805f001a3734045900b18aa0a7c01c8071018e0524334400f8886030488b400d802638b4006845f1c65003601f8e31002638b469f800b00b6119c59a8e1d001e38a402384b306e2003462a805907d6039c01e86690cd619b43828709073a107466e808d1c6602243cd817b02fa145c6d581091af500367198d3f001e38a4023800b00b6119c59a8e1d0302004c716827d001a2c04047808d1b5605c465f8cdd0f561074901400d802638b470e85db1c52002c70f900d1be244d436687291f9e0032007c05b0532002c02d8467166a387401f8e31002638b40458d3f01ce003c1f28e2b1c66125c864827d099a29bc6bd400f81ce34fc01c800b00b6119c59a8e1d178619ac33b800f19ba05a404c86b9048a0c1470f400f8cd63cd433486c50cda039c69f803900b2002c2338b351c3a004c716808d145a1c5c33e8b01048a0584719881904e6387c4278089045e44d4007817b2079016e01f8e31002638b469f800b1c5e02d4077855b19ba38cc02d8c55007207cc1f68bc324da38a433486730c1a0144362873b1c3e0a44059917104c2091470e8df1034e213a02dc0b500b500fe01f8085014a02d402d829e814b002c19840859a7e002c05780a518aa00e407380710cd619dc04284670ace121420b843f06b9021669f80a518aa00e407380710ce61cec334866d015e00fc7158e2f016a337402880851af605f405c4085815e02d466e8051011a38bc04281ff007e38ac0098e2d08ba0dcc69f80a518aa00e407380710cd21c3c1e286370ce61cec336805f09da022c5e480b902f60b346d581151c660dfc2db80330346196408781110e96126205cc0131c5a11741b9870f078a017c045875f0766387c71980890bfe3874061847a814b029405740b59a7e05a400840af815e03840738cdd00f23152057c0b508ce004c716803f1c5611741b98e29017202bc02f808b00161e74341827301be023406d40df8016021405a84671a7e38a402380131c5a00fc715845d06e602e4057866b00e2315402f808b0f3a1a0c139888106ea337205ac0131c5a00fc715845d06e638a405c80af0e6a02d41e2805f011638bc0778dd701be1e7434140df8bfe38ca05cce29002638b401f8e2b08ba34fc2ac85671c5e03bc20c81f308f2315439a8677110a016a05ac0131c5a00fc715837308ba1c447b18737015e15642b38e2f01de106423c40af8e1234fc02380131c5a002c0438e2f08ce121420b809c810f1c2420c809c810b00fc71580131c5a34fc26684e117e2021c6bd40498bfa38ca01fc00b0046137c19e803f0016008c089403f89be11b41e8800b00461ce4042402388da049a009c02319ba02bc6e68d3f02d20044009836d06b5008e011846b016a38bc0578dcd007e38a40098d3f0092133426f84e11c5635ec22c83db20f6021e7718b888093012405780131792021c62a87af161e02e42b0817310ae14b48d240b9810e31543d780af071205cc29b8556810f02d47178459007e38a41b7805f017202bc6e680ef1a7e011c1fa910721ba19a438786a30efe18dc06f8559071236ac043810d02f6058c3c9814b2012196474984950562160478040df816a38bc22c805f015e37340498d3f0016036c13980d51b5614b43498411005e007c1c580f481ab021c0bd81630eb502e601f8e2907b6012205ac35b002502be00980af19ba02d4231842f0ae502d671780b9009202e400580b51af605041ac811c8187105c8b840b588b2004c05c803f1c5202d462a91070cda03ac02c800b0ad20e2408e8dab04e6021c0bf8f64817300fc71480b90cd2441c05a8c548173133401f8e2900261c3c3bf84df1c5502d602d80af807e38a405784cd017202d47158f791c5e0044072841f0efe11641ed81611ec61cdc1a68ece817302bc04a801318aa037c26f8c55099a00fc71480131a7e38ac41384e70cd21c3c34b907b01862af426b40b5815e137c00940af807e34fc0578dab02ce00447bc80b51db2209a05ac03f1a7e02bc6d5816700223de462a8e29008e06f420b83f2815f035400940499db238aa01fc0131a7e00fc66e83fb009200440b481671b9a03546d5404987fe004a01fc051001610d4058918306fa0ec45f986b48027004c01f8cdd004710e421b81aa802711ac69f80131b56043401f8cdd1c62002c0578e29004602d40598b0f02c2007c62a9035050e103434680b90a2e4182011c0af1c5200fc66e800b048a008c00f8049009e473462a8df10bb2047413982351c3a069c11686c90cda441c8688e2e804702bc714852908d634fc0098dab021a00fc66e8e3100162f240588161206a1a3435180231b9a05bc07f84111522)))) (q (q (q (ReplayFast.packedGroup 6 0xc9432140e989fe25d2073cc25188900f61a5803c81cb0fdc0a28f810dbe3c1428e40e185922ba206fc6531259037603c80811ee61882063c2930396089481140c39aae19046b440c1872e073c69a88a4817f2ad457340bd839e1d8a05cc6551aed01c616b82d502a20abc490404d90f2025a020c0411202012602285f5120e01343298dd311fd01160228901008348940208908808b241c02288f70c9a242447a84730b96012403880b9120623d445a87bd11f644bc1e0834f06a20a2c71d8f7915e61482024c5cb120622d40fa88ef069e01c2022c0710696193448485cb11ea16bc7bd8045110622d448188ef03ea16b447b84730c5a02f4024850d0a1623e452688fa817b23c447a81b7090620a42a4889711fa056c0a28c231b5a0fac6d8404582a23c341929131173e1a3a020c041008716643de804712060114483804311ee012403dc53f06a2143403d8b3b0ae9011e2da860680870d2c4838901009a010c01380bd11f20d3c47788f5072e23c415a804711f618ec32988ff0a72019c28684c5120a12347984043809a010c02285d08087240445a8043120e23d41cb84730b461da4398865311fe019c2a48905242223f205ec4af017a0114481404391ea009c46981e7009a0d3c31787bd008623fc29c850d0a9a2954483854f05260d4403d832101b613bc0828574817b15e47928761017a0d2c47840bd869e15e44778639056a197c247849111f6154447e40b98ca648c204cc1511472026448240b58052006468a81e481671084025805a815f1c0417883c120e502964a9895b07ee253204fca53136502767ef8cec81330c2c571408f8b1216ca045c151141102264b7904d1161021e0a2851e810b18b42dc402784a6009a03dc19706a2371203ac47105c901c632a88f280bf207c000400f81f2003a02dc15116ee242436d892080b301e40bc403d8c5a0d4401e4057872e02fa026d2251211012632988fe808b011447c85cb1202012402388fa809323d4266848f09e2012447b8f771a022414129834f09f50126315853b1d92094c68040478a9a011647f80438ca6241a020c61711e500f62f78bad0c2648a45e090f709ca2c3201dc0290122006404981ed0be617aa01ccf7b0ae100de1f583ed1c023ad4702402791ca24040e588c8804714ec2f340138efa0842008c1911d61003610d8d331a9a08745fe400b804e00b458840038016000c714803b18aa00dc69f84df09ca38c42638040801700dc0068dcd001600441e88385002638bc2b58023007a066a009c0131c5a000c71483711a7e00ec62a803907d2441c043866a800700dc1bd8003099a0f44008c46d006d000e01b8bb3009238bc01d8c551c620fb40018043002200dc1bd800d1b9a004c716800b09ca25340cd92430685000e01d8c55009238bc0758013006e38cc1bd8d3f0072002c20b80451c620fb403886730e761e2470f846d0de22ce40018188808b2ecc01b4043867e00da008c037067e010c02480131a7e151c84d804519ba3b4c00885ab02c2059c1e581591b55011684d80430a7600dc0068dcd1792014422390131f8600346e681191ecd010e0248e2f0a9a07fc4b18473131500de0218f79008600346e680151c56315401b83e51c62037436c40379a7e00e4021803702c201140098e2d1c560dcc02f800d1b9a022c5e480f317e202f466e87191e6a05ac3398dab00ea2a0408680e90cba048c70f81c51f8637c40278bc680870a0401b800d1b9a05840088cdd1c5e005402380eb0085011e0098e2d008a38ac5f887190ce600dc0068dcd02c2004466e80151a7e2a04021c07b18a900de0228e2b001a37340098e2d1a7e011c71780431d9e315414f803901d600da021c0471c5e005471580131a7e2f242ac805700b2337400881671b56010c02640598f5e03c42228c8880af011c71780131c5a38ac22e8c55053e0162023c00d1b9a15ac0068dcd0016066a022c00d1b9a002c022819b008e0114266801517920504188805680b300346e680131c5a34fc01c80eb03e601c471486730e7611e420b841b0d96337202bc7fd1c6200346e680131a7e002c0cc81411e0e0d1c7868cf31b56497440f8f290eae051476a4047808a00346e6800b1fe50116266800d1b9a005402281410ad200346e6800b069e0682022ce31099a00545e4814106223b1c9218056807b38c492185c6802b38ac0068dcd001635ec0238015099e38c47f9816100f233747bc8010802b38ac0098e2d06e611746bd803d00b6005434c872307fa176479a867717e2011c69f810b00be00346e6808b00162f2440c8f5d1be2011432e81a300b236ac047808902c2048c5ea81c70666027c120808519b9023e1a58ab6811300346e6800b0111016602f80131c5a022c69f810b06e6011432e81a308ba1c8c1fe85d900b102260cf908d0ad238bc1f08e3080b30d0455b4015802638b47158d7b007a0dcc22e80471a7e042c02f800d1b9a022c0058bc9147a1af41718dab1eba37c4022805907fa1c9400a81a3034e38740a7912d166a0a241a0912b06ce154c0ad8427010b097c7e1405980262f242ec805880b7004c716837308ba2f2438887150e461a741fe86bd0bb236ac02cc819029e0d044e240479af638ac0098e2d1a7e315401c804700b2016c5f84059853e01260068ec51b99011e0238c55007a) (ReplayFast.packedGroup 6 0x172c1dc8007031205ac0a980350a1e03b421684df054a1f7c078821081db074c045804b02fe00d428780ed0aa2172c13b821f160a0c741d791a5079a366a076c03502a6062c0e9808b009606240b58003000e172c1dc819d01da30d410982171b8e37545ed860f10f60ea2076c04b030a060201ac15302d605fc0c581d30116001c02581810a1200d40ce81850312000c61a8213042e371c0768dd4806b44fc0b084830b9e00d20a9c153030105ae0c5804b0302194c0a340079ef6001a0a3c8cf123e0c3c4a4408b8116174209ac135042a3f5a09ac4dd0005022e0c5828b0302012c0b584d30906022c2d78f1f026a191a09bc1ad18f504d613a8a630b9e283409a80e7042631ea045c04b031605ac0bf84d3090609d4521828b237e44c432382a50f5a075c09b868f028e1b0c467808b052a27da0b5c18b0096290c145817f0c6206740cc8625057a09d417081df0b5a16bc152864b024a05ac24487d315e2143c898806508560c6a0b5c04b03a6062c145819904ea060453182e103be06740c98125054a16bc15e82b902ae120c75085cf02f605ac67a83b522320c0444f419982fe066428782db03a618c40ed81e30b4e18a46618778833305fc16d86310b4e0f620c5cd6b03a5062614e8f231db9061e0fa8641000506068fc804b128103b643b80ed1b0105fe0e98ec7064e41d20b7c20f188d05ae0b7816b034905ee34781511d8e40c40ce806482df05bc63782191c4105be10a878a82d7000c10b8c7682c73dcc87f41618a1213d20a7c631029e0b7c28589d702c64364232816b02c238020b5c46505be18c41f58e0702c30b640b0416393ae18c46218c7518de0b641ee8c7108ca05861c383a0829f053c763415fa1b232820a7c7ef029e057c0b08e011c0a0f7c7018fb10422046a0b0c5670f5a06940a881611c4a086402141618b8a220a0afc14f0ace31ca0a7c7ef08de1e9c0d2815f1886053c897415f82a20fa4700814f1106388410c811a829f172c6c29062829b0994658414b819e034c7534149805200640f2413fa36a010a06fc395024901ee0a48043027e24bc025804100f6073c49481251a0224ac499854d01bd04fe499813f126a19543298923125a1534092804b1256010403d892909e2172c1a78125125624c41e0912f0086242c0a0828b01fe07d400a86411c7901ee020807b125e04fc49a89330caa194c491892d0a72046454588d71216172c021810f126101ee03d8935027f1934499407b80820524021807b125a194c499407b8f8604fc03d89268293248c32a8932827f2a2c48580c1024904d63ec800281ff0c2c0214063927a340449d40478bf2374a002c54d008e239c02182cb04a604943dd80631b1e270c2d188e90aee0e3c1cc839711be237429c850d098600143f28a5507a2035c24080ff0b92278c78b406380860b2c12988eb0ed604d43748f7d11ae0d2c031413582a20c2c46a412d8242049e0e782d7026a12e437341258772029683e895f12ba195449b85cb009625640208043014a236c087834f121d02964ae8655126e02944ad865312aa1bd444e804b008215244a983910696019c4928087129d0296092890f0086257405288db20fe195449b83b90096010408785cb12b104964ae8655069e24da052c403069e243c1dc85f720fe2574021862b0bb2194c4aa85491d3e02942e5876f12b1048e5858096823b194c4ba411384ba222202bc2110087010c460811f119e22f432984f1118e15344614043919e044c464811d117e340c02188cb024618bc08f84ed023601043298655118e22ec45e854d0a7215241a583971186131446288b90c4e015c1e488cd06be009a091c11f09da046c1838ec700b5047e4678d03023e047431588bf022623243298655118e22ec2a488c50246010c286854d0d122a2c4658c0b1186189c1a8904714f222f4102805719362332091c549118a046c08988c9118249bc8d592050a7a23340fd8026823f340c08e81131192047c3ed88c109761d1c37487430ece046c020812302a222dc15782d5004e061c183811311921f6c46088bf1e7a233476381fb117a0ebc467856d08e63572091c11d0226232408f87db118212ec3a18767023601048858f54823f047c461909b030d047e0918307023a046c020811f11a218cc2f3863f0386362208fc123060e047445f811b0226054c463911b0a1a302c462811f21d6009c6b383f700ce2332091c1130bae26fc0c3411f8236010416b91b7022623242d18397117904763dc8edb11a2047445985f91ba6061a08ec11d069622e208ec11d030e046c02082b10666044c46481d1048a224c2a4854d118a230c24a8a9b0176232c46683bd0be2418c309411d823a149c681411d8226232408e80171172046c45988cd0f2a010208ec8cf0c9a087c468411b8f3e012c45d41158a7a0462089c1131196061c2a488c5023622fc46781151186125445e847307822c5c4608519119a0bbc0c3411b9bf6061a08ac54d030d044e467864d0b962342021c0431186194c46385391e15010e0c388cf0a92231424a8519119a26fc183865511760c9c0218067151622cc3c688b68223187c586400b8036002a087c30b044504364418740821317e40d740f3893a03ca01fc103007d03fe4118a5681eb129409f40f3805e0aaa078c0530a4903be26983b881d7)) (q (ReplayFast.packedGroup 6 0x1e40628041249a18e415781f50e02024418382ed0dda02f444485f719561b042d9921b0e2e3e2428a85e881233b1c01b83271e1a024417892790082493408786c0812343fc8ff880c806f00dc034c3631d8d00de01b8b530ba100de76383271e1a00dc113806901f649e402081cb01221b947cf924c81231b4c5c186c080d33c3409d862b1e1a3b1c19380c5006e01a45e58091005a006c01781171fda2d3c063c5870ba101a60b2813b005a006c01784a701de08ec120807f24f21c0406c86d507a618a4290858707ca0f7444488910b7500de7638327060e3c3401b8bcb018e059403d813b01de49e43808069008103be253802f003603bc87f40c78b9a0d1201bcec7064e0c1c07d927915ca1c040208069039601ec063862709d61bc400f807f0d822f841498036818f18ac1a280f513f618a42518e9a80d3072c57282b10d820a4c0638cd700d200dc43f40fb893643fc78f84ea818b3c3414540019e1a0a2c051800f1d8e0c9c786862b0002031407d814f02ce3d140a9881d09d6045c0b041538c56189c24d8153207e1d34189812482cf3c3476380fb06c6018a0a7cec706c63c34763832701f618ac031814f1e8a05ac76383271e1a17442d7817b15a62074866816682f7169c7638f0d1d4a0c9c3158d15109a07620b5c62b1d6d059e092810d0f8d05860b0881c829f018c0a7813b094e045c0b0d05f136d053e03184eb0c4e128c24d8e9b02a604940a787c682a716bc8ac414f8626040c2b740fb9ee601e4040807f01f6006c40e84a31d3604941bb87c6818b3b1c1938f0d0c560d2c062410d8cc22084174410b8b62112c55c40c58b3e1bc2000c001018a3ad47b98bf91a8e35141f68124818b3dcc5fc8d471a860f940924001818a000404581248003430403c8f7b1ef234f4000814f049a34ba062c0c5010201fc0679272818b04946a08bf907d6351a051cf0d03fe261c48a81f50516028c39e88370215028e7868915130e07d4062828b03fe04340458f79014504367868915018a261c0fa828b1ee607fc6a38bf907ca350a062c9871e1a3b1c48a81f5001e228c193804103fe04844b880c502fa05ac0b0817b0e2e0434671816702a636c2086ce95110626e40868ae511c105f61ea88371e850586763800f03fe228c1938041024225c4062910d130e3c3448a81f502d63fe40b0416b9e1a07fc14585e882c33b1c0ff88a3064e01040908971018a3c340b581610e2e05ee0458c0b199e36ec105416b9d8e228c19380410242054c4b8416190722f720a9d10d1d364154344848281df34ac2d28a76818b3dcc03c80810e7a3de426380fb19320f1a051cd451a8e0f9c6a040a19ee6132a007c16102360284007821f0c563b1c2e585431dee0d941df80a323423c3474b901f018a207424d852b146e03bc89983491676035a062cec7064e0d942e5901f0286468418383cf004e3dd403d9133105e120434040a38a86129c8ce8edf19ed003e0c4817b0332028c00d802f005a3b1c19391a10c5633dc2e08b4f00fe172c80783af06c62adc3f9919d001e05f43248cfc814705ec2e5900f075e3b1c193816b0a9a028c0f39133018a01e400440a38b9605ec2a684831d8e468480783af060e054c0d180a3024a035c1e7882f033d068e1b18555144d05ae763836302f6172c80783af07721534241816b00f20686899800882d7035c4eb85c5041e06da062c483024a03140b541999e1a2f2c0d0862b033106860bd85cb201e0ebc2e0800f02e2120c03c8184833f01ec91a825d1305062676383650311066609d81171afd06262e5900f001e120c1d78ec7064e06240be807900fe05c4853801b03270d2c78a417d83ce05f20c4c5cb201e0ebc315815310ae17cc29b8181030b035c09241818b1a05fe75d85e482fb120c09280c5004e05ae6268e1107d6386a050c0a102c226b42a6877082c33b1c19383071e1a0584293816b0a8640fa0b5c5f90bea010448a88e1130a1c1c4c4416183fe028476383271e1a261c2e58041122a258c060898482a73bdc324803881433c3431585b5014217443bd85f71f5e00e4414830302c10286050811b1e1a054a050c5b50ba205ac269800f1d8e18ac78685b519b61744193817b014232ac27586290de244cc16440a19e1a2f2c050817082f70d94763416b9d8e0d940b54161841205820b5cf0d0b6a0a2c2e884d30946129c0b5800f8a96003a0b5cc31014301e40b0400f8a7a1a0481f8a95090e02840074161890605840fa828c82c304942da85e91e3e06da0a9c98b122a043c470414f9a8a00046a18b931a81051e329891882373b1c1938040821734b40db40ed83ea0c2c00140d5887a120a065c4f11ce9022e40886ff07d60f9471a406d87aa0f5c018820c80d71b3c1e840638196136410e82171a5d01864cb805d8caa24fa003c1d300ba0c8c003854d00c1017678782e103a6001c02589bf03863dec08d812500ba0a940c980f1029d01760e980070fde05040258ec715ae15a47bd81250a92046c31889bf0372070c0c484ed0ab233fc0ef82dd0df2174415e87b303ee2adc8d287d500c6022c0018efd00ba3b0c8cb8dd91b0631dc7248e711aa636d43b4817d021601b403581a904f6035438f823f08ae0fba045c04b0caa051a031c063128500d61d781d6800f074c0bf8641031605fc0e9808b0096) (ReplayFast.packedGroup 6 0x1b4002809080db3b1c7b9806d1e1a00042668141008602841b4833f02b9028600280a100d2172c2a0862b0c360dfc5eb817881433b1c7b9806d00d23c3400084cd02820014021883702ba3ebc1b48cc880db01b403485ad1f5d02761dc906301ad01b6763832703ce01a42a0862b1f4e45a2007c62b0b8a003a034c039000a00042668f0d0c5601b4299903b013a01a414585c5197a08140f084bf003a1fec03f80d6813b00e403685331d8e000426682c720760d8c7638f5d000a39540e18327060e0d2c05a867d165611b4020807b05623df436f86f7066a089c90081e70b5e035c05240699d8e01b400084cd007214cc1638f0d028201a41a587e7010202b2036cec706c613147638327093e0014315809d00da132c08c8266813b132c00084cd1e1a050400280431ee6418c0ae828b0b9602461a89047040901b60f385af099500e67638365007214e400084cd1e1a00142ba86eb12ca121c066806d01f2046426285d102223c5c6b6406d807214e42ba86eb000a121c0668001099a3c3456180a100d62594021806d0b96082c0ae8091181501b601c85390dd600143158ec7000213347868ac301420c9c0358965008613140f3849d154a0574145834b0bc6484a01cc005007214f40ca86810dd61bea01cc001099a3c340a080050086000476383271e1a00e42e58047875e01040928047013a01b4489409d89e2357c761872e80db25840608976808f0104444924f039e3404060896080733b1c19380050086000426683071e1a00e40c68ed907ae01b441b83d51a5a033c00f80b1008e010409281b703ea493408540399d8e0c9c0028001060e3c3401c804785e201040928969123a25e4157839509e23d5201ccec7000a010c0008f0d007211bc7bc809d024a028c1e0838f21ae011c5c2820903ea22846a18c5919be1be41fc816906d2373a051cf7908de001402180011e1a04941e0804703ea022c665820a813b3de423780050086000478680f90e2e02c400e8209024a0f0404581f5008f244458b89128073001402180011e1a00e403c818500f2435c878820901ee1be40ae40399d8e001402180011e1a00e47798f7321ae082409283c10bd21be429087c706d2259490385a0807300140218ec7064e0c1c020812501ae29547bd83f1010201fc86086490a62033400d801f04e2481c6c5834b078e06fc03d8895115e080c456400f8416036417a40059d8e0c9c020862b001e14ec764800f1d8e028c04e804700723c3400084cd0a7605040218327060e03140138887249e22241578d7d00090316062800f0a76132c007853b0c562ffa062c00f1d8e14ec1b2857481470274007853b0002133476c80a30aea11b4831819721e63a0a051cec70002133404e8047001e14ec0218327060e18ac23f8eab00d60e1c1569003024a009c16886e70e8a001444480cb12ed001616886e50ece049400287ff102e25ea04ec00f0d0245741a88b3a809f1e5403d40479bf6003a01ccec7064e37ec0f3400f8072011c00780430002133476383271e1a171c027809d0146031469d924f05e21c041e081f51c3201b46fb40c5839649e46a8821d041e301c7548d468147172c0138d3b1c0e49e414986c0813b003c0238039009e00042668ec70b8e0c9c860809d0b963efc5c38125004e313c69d8e1b01c61b041f4860921e6385204ec03900021334763800f0b8e011c02790c100860c9c78689b9024a3efc5c383d701c617a40e5821324f2301a027c001099a3b1c1938f1d03ce172c1ea804f014a2e1c04e404f8002133476383271e3a079c2e583d51e1a220c7bd804301e2028a01cc0391ef6011c0078ec71e1a013c2e585af11060d8c00084cd1d8e010c193912f0147171c0928e89180e02bc646404f8072000426682210c56003c76381b90bf20c9c0f5804f0ba221841a58363156e09b201cc5f9007217e46338221001e00042668ec71e1a18ac0a082c701460d8c056c043000205742368b2a81472bfc8d740479d8e0c9c2a1913309a6011c8928221015a0da465189b70261011e2698ec72266149c0218327060e009c03d82b1008e23943ff88e8808f01ec02389a50406269a023c2b1161215ec3fb400f9d8e14fc05087e50002133419384cb074e1d440f3903f024a009c06a906301c50006021811b0146000400785cb134e194c917400f801e000405185cb1d8e0c9c1838f0d008e257448f80c112da47fc360897d107a049a023c1250b963b1c786862b008e126c0e78e97060e47fc87f9029071e20742d183cf1dc21dac1569112808f3b1c1838f0d039e011c2d1876b0dd20b5c778924c808f0e6476189131ebe25ec2f880c5008e0472062c58d11be277c2a240a39d8e0c1c78681ff0236028c0e78915055e0b4406086e512c61d9c2d1838f0732333c4b840bd9c32384c1ed8e1a814700042e58984806f01040e792348003003c76383271e1a18ac0518001018a00dc7bd809121fe0bc4380924f03ea06dc04590b30696167a048c5af0ba100de7868091006e04ec08b80ee806f02440628ec7006e0c9c78682f10e02493c0948ec700f20c9c183862b03ea18e4797804105d6129c08b86ed0dde18a405e87730aee22242df85a50776022a048cec7064e0c1c78680fb05e2010492681f5055e18e404887750cca0bb2048cec7064e03ec1788f0d006e))) (q (q (ReplayFast.packedGroup 6 0x2664027897f00de01c44d78a6b024a23b4021839508e60a4c0e58e010f9a3842038c4910a3101be4cc804f12fe019c00b809f136a20b44a581950a7a25bc4d9838f024a47ec0b991f30e55013e0338017013e26d4416894b032a14f44b7806f071e04948fd872b1e0a43f4027406f905a252c09584a1032a14f40c98172809f019c00b809f0a3a2662019c067136626a4416894b032a14f400b896f152a05cc04a8143009e00cc4bf85491332027c0374033905a252c29e819502e6050c54a8095002e25bc01980a5131a152403389b312de266404f8495084a20ec74e406f8736443c8c6404f905a252c29e819502e6050c54a809500ce26cc4d4857b002e25bc0e9804111da166c2ce807b02aa0cac04f84ed1d72379c502806e802f20b44a580671366074c0208071144623b46fd89a9002e013a038c53b00ea074c02080911bf626a403880a11d9101c603389b31bf626a404881d3008223b42cd80710dca1d9c09f40a1810a2eea048c8b100ce26cc0e98041103e00844d4809100f602ec72688ec80eb070c0e9804100ea1dac3748091014101d603a89a90386019c8cb89b2814b0e5c4af40a180f6016c7be407580ea18b42d681d30c9620a429c881e80eb070c0e9804100ea1b8c038407580ea021e31685f71b0e26643aa80671bf642ec04f90af12fd01d603a809100f501d647686d100ce26cc4da81c3049e0a4c4684067a1ca268c03380a100ea26a42f7862d03a637ec325808914ba14e402f4067814222c4048807b00ea26a42f7862d03a6010402d80671b0e25fc0438998814301d44d489b50dea494203ac82d129601d404ec34b00f501d604e892100ea22c44da8653134615242a689990a36263204ec82d069e252a03ac82d12960d3c0e98041136a248403a88ed013a26bc08788d0813b01d4476809100f620b44a589b503a61fac2c6809d0c920284051cb2b0d0e11ac2f140a180820644021805b02e90276416894b06a2074c3f58075142225bc2cc859b01223ebc20990e312fe08ec8b08529073646047f18bc480eb1f2c416894b0fd617cc03a92290bd901d62f9892103a601d44d74091905a0d2c4a54085839e234203ac04100860cb4076918703760822036c5490aa213da028c44702f100ce0288b210c5e002c019806d00ea001c0704075806617cc26a920f0296014420685f319cd01b601984d50aa200cc11b85f30aaa1782034c0e30bd2083c10986d513021482028c5091d8e01a4003800b065100ce0058033008f1424034800720b100ce019854d10fa002c24d80330ca2393402380070c5e175c2fb832d0696271418a836b05423a9a023c03317e6281c2a68aa0806715347268483001639342a891a5000e1534059832d071a027c73e401386aa2712007ca6d1cf60fa4599400b801e002c2eb400f801e17dc6338013027213cc0194013802621d4655804709820462023c00f0bee00ce0059208801f004c549400b801617dc01985090026126c43a80850b52319c27c400b9e1600cc2848013001e126c31786490a7e1504321887506fe002c2cb89e7003a102a005cedf15de002c7974013802600cc1a78b2080770b4448340338a1243fa009c2c300260234279804700a20b041618013011a00cc1bd803b1641004e84d80130936014416082c300ea00cc1bd84eb05ee01b432185d680eb01b400991ff155901b616082bf001e17dc2d78dde802718bc26080510a12004c0bc82c105860afc007815700da192c16082b7235901b66ef85f901aa179c048405180260b0c16082bf001e426c03a805300a2101403686490a1203540bc85e702ae02461c683b50f6901d624d885a80db126c2628649080a43fa009d09b002606748078b20802703ac2eb86250bee004c16184f30b6639345f98441001e18bc0d881011d6d004e84d80130bee2fcc7ab8a5e8027426c009804781d6175a009d13f04a9003e2f9920f008e17cc00786250936004c42d817e808f004c007803b0c4a33ac2eb4013801e0b0416185f30026189456285e48077126c28488090c85004e00782c10be6004c6338685093618bc19c85090c4a137c75185d28027003c31280070026496c01d4013801e189416082c30026011c15f800700660424079806d0672142403a85d505fa05b203ac2c103d501b600782c10586001c27981ea808f17cc24d854121ce05dc562825b0bd500e616880408027003c16182bf0be63ebc0ab400f90ea144406340059e1a004c4a8800f0026171400280390906172c03483af0309004e0098001099a003c2e58ec71ef6001403483af0072120c1938a1f0139004e01c806d002601fc1f8801b0342003c7638f0d000201a42e5800500860c9c02340139d8e01a4021803900021334009406d807201a400084cd1d8e010c03c801386c6004a007c069007200140218001099a3b1c786806d0b8e120c03a80a50b9e2464007899c80eb3c3476380010086001401c8069099a171c03a865312ba120c2e789ad001f13340fa83c11c82003c74740759e1a2474002806900023c34329895d15aa2b4403a8a4c80db3b1c19380411e1a00040218005007201a4050806d1e1a3b1c19380010086001401c806924660242050cf0d1d8e0c9c0008043000a00e40348a7d012301044ce899b00db1334711876b0dd22294207406980d2281403491651e1a) (ReplayFast.packedGroup 6 0x848ac40e98042081a072c02110ad038e01089c481c300840e040d98042160a06ac02106bd032e01087e2818f008474f40c580423b22060c021067502d6010827e8153008475140a380421342050c0212039027e0108d20813300848bf4097804245b203ac0211f4d01be010837e80db00840da4067804218a2030c0210c95016e01088090c51013e29a802380460182024c3990249008e0248022804318ac00bc021002d013670481131a6500fe58f804d009e0014276803f009a16641dc805b0732001c482806713823e1c0934067800e241409688ce80b70e6400389050ca627b40968a32809f16641dc8399000e00845d389f319a2241404c8a3900b60b9a026cc3b12e900fe043811e807b32fc657889e807343ac42440218042194201ac34b07e201d401f8005006a15a41a7828b06ce010c2e78087026a397201ac351006a0d3c10280291632172c1b285c507e2078482380b30d1d00d61a780050ad20d448af8035009a00f42a986870b96001431580390336143c2fd8623000e066c28780a91906439a01ec007007a036a026c351000e155465c803d9a2a300a01ac3650b960ee4002856909060fc48af862b0072033c0c8803d0b92163c0268509006a010a026c569058e143c4a38ca92052055a01ec007009d00e6003803906a216341a7834b007a033c011862b000a01342e4804f89be0c82026c5e30a5232f201ec34b14fe1634051403b960e019c6178cf080731744316834f109211ac1a5804f0071008e00b8021869e0d2c4d58ac11026008408c8c130076008a01cc00700dd008640980070072134c01e804d00da15340a880211492025a036c8130072134c01e804d0a9a008403640978c7a13f2036c0070169013600388130072134c036865b0696013456089671cf21e64370907d0c9a241c46789ff2046025a036c03d102600e426980210696204c316806d069e169c04f409794c213fc4e9403d902600f458e403980721534560881306960d3c04b803b8386296c01d403980720d2c4098097038602843df80c080730d2c4098097000e070c31680a10072001c569814909da2b0424d81b51696131a050c813012e0d2c0e1815104a2028204fc00715a6027a060ca490141027e0dc809f10e100ee0038e790f321934370803a816f001c3a9841480db281c0368549154100ee01d8906816b2b7c327864d23822d6418680e912b90286003888f014101b631680b700da16b48e4406d8a9202d400380c1016a18f403680b703861524003864f238225d418c82d70c222232060c64f238233544ba404d8c7a01342ea40b78c5a289404b40b58a9218f405a81230aa2144a05ac5af195100e65018007007239e2059c087008502c631b8634815b16845f18bdf05d20f9445e40a180822e443e8409f9e3a2b4c256404d86aa2b0405885f50b0a02840a8809f0f321b840598f7d038616cc1c780ad0ef6013439f80b50c9a2f6453040b583963b6a059c0ad016217d431688290fa102c6050809f0f321b840a880b1012e070c7be84aa816302840a8809f0f321b8404b81c31efa013439f864d15f22bec8e1895c815b013405082cb013e1e6437081510162025c0e180ac8163013431e80b11bf613da058cdfb0c7a02c40268b22816317d42c280b1038616cc1d5838f0aba028404f87990e7e054409785850c5a12d477a848d0fe22a0a058c04d01420b2c0a8809f0f321b84056cf7d05ae1934401404d81421614026809f0f321b840e181511efa01ea052cf7b1ee616ca050c18b2449027e3268151013e140473c409f82a215344478ac10c7d02761b083d0812b153c59a409182422a3416a4089862e080455b4087800e259c020808702a20c1c04485cb072218ac185891d123e02444df87ef122624541e08b2f1be62442048c15105190226185815112360c241dc81cf060e3b1c276830b02a2247c04489130a1a051a044c1510696242c15887c1060e194c1cc8c21123222642a78f69152a03dc595408786161d92042c6410d1d01768a2861d0485012602e8007010a01245544085800a01744c885cb069e264c4628917051603fc0c3405d932e1954021805d000e01044b9893f010a05441858916810b254c1cc8983013901c6286800480bb265c02e80050a1a01c203ac641000900e632787990dc200e2038c653131d017e1f8805e80df1d4c2064067960e0f0c1258dfe80bf43041b5405b920a073c5d540398082215401c404f8bde148c424403b93fe00ea019c0070651005e8dc806703a601d400b80330a92027c02788ed0112016c40f833700be033406780b701ee104400e8d4f1a6e08f41238d4a80b700cc00b804f0112019c2a4809f133225bc45889b3105a252c4da805b0c2a049423984230e563c1474e81450139016e02788ed00ce005c2a4809f133200cc458896f136620b44a5805b071e3914395877723520d2c18f405b936a00cc00b804f0112019c2a4809f133225bc283898d092a049423984230cce1caa027c067002e152404f896f1366013c02d89a90af626d409283970e5a2f4202dc5390231013e2a48999002e25bc01988b100ce26cc416894b03a601044bf881f009e26a402d80e500f6021c3718dfd068e2482027c97f0066074c00b896f1162019c4d98041010a1862019c549006626d400b896f00ea019c4d981d30082)) (q (ReplayFast.packedGroup 6 0x19a007c025024a00cc00a8019008a00942859063003e00c4898800f0032004c32085cb0b8a07a402b400f803200540198025024a142c0598085001e00ac831400f850a153c06d80f700320054012856900660494285808520c600bc01e8171004a14340038015003200cc09280852262003c00986410b96079c02640198a9e217400c8285254900660128079002a003c2b085690a1a004c00386411ef6008400c80b3010201fc01d80cd003a016411e8201009b009c0264021804a142c0c64019804a1904021802500f200542b48033024a14340098007010e01fc234801b24f200f40b84015801e009428683af0ac2455a007c0250ad2153c019850d0026206c00a80cd050a00640078bb3031e020c0108ed30bea289c092800706b20ca40364021812e003e00c8015004a143401985610ad2153c092850b00261524034800f1d9611243318ed90089003e06681250be20d5c0ad800f1db21054010801f02a23afc042400f800e04940c1844b0456014400f83d1004e003a00cc015050a0334012850d0066206c2b0856900320164032405181e62efa00cc0250ac215a402880c6802b00942868033103615a42a780db1d62009428680331036153c06d8015004a19042b0854f006604942858013000e079c00c806d226243cc38d844b01ee03e2036c1e7016600e200cc5491ee601fc0c1801f01b2105200ac5f500d200945d9850d000e00cc28585490b9616bc2d28019014a03a400a4069804a00cc09280131016172c3319131008900e601380e68067159c012c033004a153419f803880c7140c030405d94f628fc4c18a4680733b1c17c80250a9a214401c800500263dcc152804302ba02ac03140258a9a3b1c0038005065200942a782f3018100960218013000a0a94012803900ba0492031c2a502ba262a02ecec7000e001419482f90115014e51f812114c10096012854d031900961f88f79004900f62a4920702f20562012cb7d002632dc2ba853d0d762c3c01c8007240e0094029808f072600f4092405386ee0492012c5490aea14e42a684ad0d76481c29e8013161e32dc01c8007024a0ddc0128393007b02f401e8e1107ba385a01ec3e107ce383a012c5490fae004c5878039000a008c2e582010b660a94312858b01323be401e8ae501ea009201ec9d1138e274c28c89ce8073004c0038ad31e3a079c2d7803900ba06142a68fe118fa028201cd00d0026001400381e7054a04942d78f1d0b9642cc216815e8027004c02980390ac601d201cc0530ac603940098007007201b42a480530a9a3fe401e8563143e3b5c03181f9136e287c0118125181612b40bc815900d1018e01c800700263b1c0368a1f00c626dc2ee80530ac63d2c2fc84510ba202d42c885c880db014c2b1811880d3447405c40538026001c029805d143e018e2a6906280bb172c2a6912e80a700f40098039000a001c0c280530b5e287c0f5806d03660174075856500ea01cc2e8405d8d7615d429c83b6807b3dec009403980263dec2b3850b007244bc2e580130a1600e42a78007143e0f4201cc013007201d429d81250a1a004c05986f9010900e600985490a1614340798125007200f4022c0b3010900f61d78053079614ec2fc81cc8073004c09280b30b5e021200cc50b0195004e009853b0189004e01c850b0026006407b81050202033c02290f31db20f440178847016615240ac86410079011601c8125000e004c00c80b30a16143407b810501fa02141d790d71de6172c08a8a45027a00560598125010a190479d80e7002a49bc057832e8073004c00c80f7020a040407e82a1019e03241428841196e15341378cb70d7600e489790f301fd00e609285750a721aec06b8ef3240e0a5a00cc013050a006400282a88033004c2b0854f024a142c2868039003200ac42e83d1018a0ec40598487010900e614280da802701141348095008a02dc03184a914b2033c066884b00ba018c02282690a9a033c76380dd000e001419480131a5a0d54081854902b617448c38023011200e407180ad091a03d4456401385e603543f48111002501760318ec7000a033c0668045016e15341348549000e0ca403480fb0be6049406b806b01820afc02e40fb80c6011403480dd0a9a09a407f8125225e035a06ec063008a17e424080691d95018e2b48063008a159c0834063808a02dc030854900fe011405b80dd024a0fc42a6818d1ee63de4642801b02b20f1c28680230bee17cc03140dd8bf2037207ac8ab115e146444f40b9821a018e45688a9114246ac44f404581ea192429d853d0a7209ac3d780fb021200148c38007008a010c03180b90d8104262a785cb075e191407fc1250a9e152406b81810b8217142a68111192e019a07dc56101eb031407a80790a1a15342b380fb075e435c2e58a970c82015a07dc1250166021489780f98c82171402b4065824a1534003854f13c6036c2b4903106a20d5c14e832901de019207aca59000a3b1c2a780f5019a001c4f1832881eb2c6c84a80da8117022c36a852111362b841ee816e80d301a409240b78c9209c2034c03306aa00cc2a6854f04d22cd406690f31d8e01a42ef82f90b9101a67b9854d0a9e09a4879918700d2010a019cec7000a00ca010c021016d0176010805c813b008404e40138042004a079c021037103be010832081d7) (q (ReplayFast.packedGroup 6 0x1c73582d3071e012437387450eb2447c02780210b9600942fa8b1308a6198c0054021805a2e5200ec019003e005c0098011003200045b1812106962bdc001800509da20945ce802d16c9005600180150056009a00ac017003a006400880010696004c00284ed002a023404980d101a6219c42f883f006200841588028802b005c0178015006a0dac02c8b48805f005c01b801900260d2c1a789ff005e001427687590e8e1ba400f82d2806f00bc00c801100020d2c0098af916c600544678145010e1e3a017c0190002002400386c0804f00640008009000e1b0400b801d0032001427688cf010e030a00ec017001e120c3a8843b0912005c0078b0108ce364200dc0870032233a008c0110033194c0014011801222ba001c017001e002445380170002003c4ba8013000a13b40088087069624b403b8add0006006406f85cb069e17bc2c3801b1b722b3c0768b6c8033005c007800112ea004c00284ed15ba01dc1c7804901be2dac2f8801d00ca013c02c802e8023005c0078001069624b4009800912ea001427689bd024202cc56e8b730dce1d1425b848f005a28aa001c017001e002400189ed0022021c51940038006006405980108033005c00780091379000e00b800f069624b40048013010e011400889e90b960d3c14589db0005004600b8011001e00041a5892d002625d400284ed02422b745b980150dce00d43a2836b096e0a842478059005a21a45954011802e003c000834b125a004c0048975000a13b400880190b96009c4e58a7513fa29cc09080870afa20945b986df016200b45334027802e00240078001069624b400980110032172c0f782b112ea0014276802713da28cc090808703962094400802d171d009e00b800f00020d2c4968013001225d4114802713de233c09080871a91009e00b82290562003c01e8a310bfa15f40fe401980262e8c5388ba1007a28ba008c01700260ac4000800f007e01344fe822903a202ec3458a0b0c1627ba004c0170012065401a803b043e134c2938011125a266c47180130f2a267a008c017001200d429384d3043e00ec329801300f626c44758795134d00261b580110012098486f848300120dac008826121be02cc00b836b002200247ef80050002143c37c84df0015002600b80110002002400c848300be02cc01b83af21ae16ac2e58283004e000a01bc00900320dac02f8011002e120c05980390b9e010c2e585f71cce3d1a004c36b050a3c6400b8001002200241b587cd1e5a001401b90df0a1d00de00b8001075e02cc00584df000900261b580111e5a000401b8ef30696002201bc36b1e5a00dc3cb85b2806f005c002836b1f7e00443e686250b12027401b40398906004c00085cf007239cc6ae82cf1c21004604f836b050a00441534013800e0102000c017000a000400984c100c5000600b805b002e001405980130c8201c4000912f0ba2002c3e98482806f02cc005402fa146120a011c017040a172c8cf40218bf2319c5a480a6803f021c467401b8b0e01fa00ac04f0189004e00085cb00960014038864100b60054241853f0ea22e1c0f3809b0042004c02b4015802a00d400080b3000a190402d801b00161ce4831401b80020cfc00284c10b9601c402580b30c82016c1c7801f0ea244cc0f3801b004602046224023906a01a4467860100b9006e0f380b30035007e00284c10b9601c402580b30c8212f4823801f0b9e383401b8042802b001401184bd0982005402d8641016601c41b5903f002632c413180031c9a009e02185cf026d008e002864100e2016c00a80010166002c2e285c119620dac01184c900d640fc030862701a6098c12c805501c1008e00085c10b8a014434382a2802b0d2c00a401380260bf4051401b804e383200ac0cf0002012c03880b3000a19042e5805b008e43cc26080c90046006c00a8751005d008e06780010166011c87984c1019a032409e802302ae15fc642802e8047033c00090f3097a13040648067004602a4312858d0b221fb45dc4067819e0a8a023c0cf0002002c1a780ee8017011c005405b800a190402f4047808e31dc0398e6e808f01e40368c788067020c6a940318bf2013c22740298386024200ec04f00ca1122000c017008e000400b85090b9601f40b1801d0a0e3d0c24186f10309007600b85090002172c421849b075a0e942d2848b005236cc02d8ec6801739cc63d80751ced000600380170a12000404285390dfa021400b864309361424005864900a214fc00e85110ba10076312805b13ba1792005c0850a72005c28480010016054400e82ad057e2c7c019804d0081007600e80170c86142424d80670062165c17d8aee806301bc7a1401d802e142424d801d006229da042cf0b002d009678e8024807300e44ab408397fa01d46aa408180e6382a030c36b00c203dc0a6407f80ca102203cc3db024901d61ef812480e70f8c092406d87d20492034c4770249008e297802280cb101c01140598aa6008a028c533004501360438132808b021c40a403d810e080a01dc00f2265000626680008073166412e4033800e00cc32b89f9140232b45074033800e010405f8cad13f900be0f380b3024a3dcc01c402d8aa2008a015c471024900962fa83a3011d008624e8022803f3f2c0f540198a7a046400785d6802b00b463140138b86) (ReplayFast.packedGroup 3 0x1400089a10cae000a002c00f002d000600086f280072524000c017000a190400c801f002e001c00a80090b96079c00180190022001427680010186002c7064001802e00540078b8700020fc41b54001802e001c00a80090b96079c00c88cf06a20044000800d0422002c1a785c50046382c70480751889002600b80190ba2233c0018015001e002400380010d82355c2418b871ef2009400690b301e200ca005c013000e00040908a2900a5000e00c846f000600ac00e801b001600044be400b8032004c1a5800b069e27fa005c0170026004409080150032000c004800509da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31757 : (runProg 6 (evenMask 217) (s31757,get4 s31757 0) p31757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h79 h84 h94 h95 h100 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u111 (R u95 Z3247 95) 111) 127)
  have u123 := (R u127 (R u111 (R u95 Z3256 95) 111) 127)
  have u119 := (R u127 (R u111 (R u95 Z3257 95) 111) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31757 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4160 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5075 u84 84),Z943,Z943⟩,⟨Z1897,(R Z6741 u74 74),Z1897,Z1897⟩,⟨Z2848,Z7514,Z2848,Z2848⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4684 u120 120),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1158 71),(R Z5310 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z6857,Z2071,Z2071⟩,⟨Z3382,Z7759,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4793 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1381,(R Z5588 u100 100),Z1381,Z1381⟩,⟨Z2259,Z7009,Z2259,Z2259⟩,Z3596⟩,⟨⟨Z758,(R (R Z4868 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5771 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),Z7243,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,(R (R Z5129 u84 84) u100 100),Z987,Z987⟩,⟨(R (R Z1945 u46 46) u54 54),Z6764,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7580,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z284,(R (R Z4741 u12 12) u76 76),Z284,Z284⟩,⟨Z1222,Z5371,Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R Z6889 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨Z459,(R (R Z4811 u12 12) u76 76),Z459,Z459⟩,⟨Z1421,(R Z5635 u120 120),Z1421,Z1421⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z7068 u74 74),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3661⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R Z4886 u12 12) u76 76) u120 120),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1743,Z5839,Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),Z7300,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4422 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R Z5210 u100 100),Z1074,Z1074⟩,⟨Z1965,Z6794,Z1965,Z1965⟩,⟨(R u116 Z3117 116),Z7623,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),Z5435,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,Z6924,Z2173,Z2173⟩,Z3506⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4831 u12 12) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u95 Z1487 95),(R Z5675 u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2393 126),(R Z7099 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨Z859,(R Z4917 u84 84),Z859,Z859⟩,⟨Z1773,Z6266,Z1773,Z1773⟩,⟨(R u116 Z2642 116),Z7388,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4548,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z5274 u120 120),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6818,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,Z7705,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4775 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5503 u120 120),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u111 Z2222 111),Z6966,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3564⟩,⟨⟨Z652,(R (R Z4849 u12 12) u76 76),Z652,Z652⟩,⟨(R u64 Z1626 64),(R (R Z5705 u100 100) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u111 Z2481 111),(R Z7153 u74 74),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3775⟩,⟨⟨Z909,(R (R Z4999 u100 100) u120 120),Z909,Z909⟩,⟨Z1823,Z6717,Z1823,Z1823⟩,⟨(R (R Z2744 u54 54) u61 61),Z7461,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4176 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z5089 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1908,(R (R Z6747 u74 74) u119 119),Z1908,Z1908⟩,⟨(R u64 Z2886 64),Z7523,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4704,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5340 u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6863,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3388,Z7803,Z3388,Z3388⟩⟩,⟨⟨Z387,(R (R Z4797 u12 12) u76 76),Z387,Z387⟩,⟨Z1395,Z5608,Z1395,Z1395⟩,⟨Z2271,Z7018,Z2271,Z2271⟩,Z3633⟩,⟨⟨(R Z780 u12 12),(R (R Z4872 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5786 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z7253,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4306,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z5151 u84 84),Z1032,Z1032⟩,⟨Z1951,Z6772,Z1951,Z1951⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7589,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z290,(R (R Z4745 u12 12) u76 76),Z290,Z290⟩,⟨(R (R Z1233 u84 84) u120 120),Z5391,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z6894 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3446⟩,⟨⟨Z493,(R (R Z4816 u12 12) u76 76),Z493,Z493⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5647 u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u111 Z2332 111),(R Z7075 u74 74),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3670⟩,⟨⟨(R u1 Z823 1),(R (R Z4892 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z5850 u120 120),Z1756,Z1756⟩,⟨Z2596,Z7320,Z2596,Z2596⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4451,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5235 u100 100),Z1079,Z1079⟩,⟨Z1971,Z6799,Z1971,Z1971⟩,⟨(R u126 Z3207 126),Z7644,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1282,(R Z5445 u100 100),Z1282,Z1282⟩,⟨(R Z2187 u74 74),Z6932,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3521⟩,⟨⟨Z620,(R (R (R Z4835 u12 12) u76 76) u120 120),Z620,Z620⟩,⟨(R u95 Z1581 95),(R Z5680 u100 100),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z7108 u74 74),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3716⟩,⟨⟨Z873,Z4927,Z873,Z873⟩,⟨Z1791,Z6410,Z1791,Z1791⟩,⟨(R (R Z2665 u119 119) u123 123),Z7404,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4596,Z141,Z141⟩,⟨(R Z1123 u94 94),(R Z5282 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z6824,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,Z7714,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4780 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R Z5522 u100 100),Z1361,Z1361⟩,⟨(R u111 Z2233 111),Z6975,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3570⟩,⟨⟨Z663,(R (R Z4854 u12 12) u76 76),Z663,Z663⟩,⟨Z1649,Z5730,Z1649,Z1649⟩,⟨(R u111 Z2487 111),(R Z7163 u74 74),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3782⟩,⟨⟨(R Z913 u84 84),Z5036,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,Z6724,Z1831,Z1831⟩,⟨(R (R Z2769 u119 119) u125 125),Z7469,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4202,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z972,(R (R Z5112 u84 84) u120 120),Z972,Z972⟩,⟨Z1921,Z6751,Z1921,Z1921⟩,⟨(R u57 Z2940 57),Z7541,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4724 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,Z5347,Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6870,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415⟩,⟨⟨(R u1 Z396 1),(R (R Z4802 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1401,Z5615,Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7048 u74 74),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3644⟩,⟨⟨Z798,(R (R Z4877 u12 12) u76 76),Z798,Z798⟩,⟨Z1713,(R Z5799 u120 120),Z1713,Z1713⟩,⟨(R u121 Z2548 121),Z7272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R Z5173 u84 84),Z1049,Z1049⟩,⟨Z1955,Z6780,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7593,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z295,(R (R Z4749 u12 12) u76 76),Z295,Z295⟩,⟨(R u57 Z1242 57),(R Z5405 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R (R Z6900 u74 74) u119 119),Z2145,Z2145⟩,Z3471⟩,⟨⟨(R Z515 u12 12),(R (R Z4821 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5660 u100 100) u120 120),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u126 Z2377 126),(R Z7084 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3677⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),Z5962,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2605,Z7328,Z2605,Z2605⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4476 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5243,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,(R Z6805 u119 119),Z1975,Z1975⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7648,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5461 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2204,Z6939,Z2204,Z2204⟩,Z3530⟩,⟨⟨Z631,(R (R (R Z4840 u12 12) u76 76) u100 100),Z631,Z631⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5689 u100 100),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z7124 u74 74),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3733⟩,⟨⟨Z882,Z4933,Z882,Z882⟩,⟨(R Z1813 u100 100),Z6550,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z7418,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4631,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1128 u94 94),Z5292,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,Z6832,Z2041,Z2041⟩,⟨Z3357,Z7742,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4785 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1366 u31 31),(R Z5526 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2244,Z6982,Z2244,Z2244⟩,Z3579⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4859 u12 12) u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u1 Z1666 1),Z5736,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2495,Z7195,Z2495,Z2495⟩,Z3787⟩,⟨⟨Z919,Z5040,Z919,Z919⟩,⟨(R Z1843 u52 52),(R Z6731 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2806 126),Z7491,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4244 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R Z5120 u84 84),Z978,Z978⟩,⟨Z1925,Z6756,Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z7548,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R (R Z4736 u12 12) u76 76),Z268,Z268⟩,⟨Z1203,(R Z5354 u100 100),Z1203,Z1203⟩,⟨(R u57 Z2099 57),(R Z6885 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3424⟩,⟨⟨(R u65 Z428 65),(R (R Z4806 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1409,Z5628,Z1409,Z1409⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7060 u74 74),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3651⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4881 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1726,(R Z5820 u120 120),Z1726,Z1726⟩,⟨Z2560,Z7293,Z2560,Z2560⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4364,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R Z5188 u84 84),Z1064,Z1064⟩,⟨Z1960,Z6786,Z1960,Z1960⟩,⟨(R u57 Z3033 57),Z7608,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1268 121),Z5424,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6918,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3500⟩,⟨⟨Z535,(R (R Z4827 u12 12) u76 76),Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5669 u100 100) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z7090 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3694⟩,⟨⟨(R u65 Z851 65),(R Z4905 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u100 100),Z6074,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2632,Z7370,Z2632,Z2632⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4502 u100 100) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R (R Z5255 u100 100) u120 120),Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z6811,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3317,Z7689,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4771 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1316,(R Z5478 u120 120),Z1316,Z1316⟩,⟨(R u111 Z2216 111),Z6949,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3546⟩,⟨⟨(R Z647 u79 79),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5696 u100 100),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2454,(R Z7145 u74 74),Z2454,Z2454⟩,Z3739⟩,⟨⟨Z897,(R Z4949 u120 120),Z897,Z897⟩,⟨Z1817,Z6638,Z1817,Z1817⟩,⟨Z2719,Z7445,Z2719,Z2719⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4655,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z5296,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z6841,Z2052,Z2052⟩,⟨Z3375,Z7750,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4789 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u95 Z1372 95),(R Z5548 u120 120),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2250,Z6993,Z2250,Z2250⟩,Z3591⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4863 u12 12) u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1680,(R Z5758 u120 120),Z1680,Z1680⟩,⟨(R u57 Z2509 57),Z7216,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3803⟩,⟨⟨Z935,(R Z5060 u84 84),Z935,Z935⟩,⟨Z1883,(R Z6735 u74 74),Z1883,Z1883⟩,⟨(R u126 Z2818 126),Z7502,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4128 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4162 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5080 u84 84),Z958,Z958⟩,⟨Z1900,(R Z6742 u74 74),Z1900,Z1900⟩,⟨(R Z2849 u63 63),Z7515,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4686,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1161 71),(R Z5324 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6858,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3384,(R Z7765 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4794 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 Z1384 95),(R Z5589 u100 100),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2264 u12 12),Z7011,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3613⟩,⟨⟨Z761,(R (R Z4869 u12 12) u76 76),Z761,Z761⟩,⟨(R u65 Z1698 65),Z5772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2524 57),Z7249,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4300,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z992 u52 52),(R (R Z5130 u84 84) u100 100),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6766,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7581,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,(R (R Z4742 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1229 u84 84),(R Z5379 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2121 121),(R Z6890 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3441⟩,⟨⟨(R Z461 u12 12),(R (R Z4813 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1424,Z5636,Z1424,Z1424⟩,⟨(R u111 Z2323 111),(R Z7069 u74 74),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3663⟩,⟨⟨Z811,(R (R Z4887 u12 12) u76 76),Z811,Z811⟩,⟨Z1744,(R Z5840 u120 120),Z1744,Z1744⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7302,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4430,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,Z5214,Z1075,Z1075⟩,⟨Z1966,Z6795,Z1966,Z1966⟩,⟨(R (R Z3120 u123 123) u128 128),Z7633,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R Z5440 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,Z6925,Z2183,Z2183⟩,Z3512⟩,⟨⟨Z599,(R (R Z4832 u12 12) u76 76),Z599,Z599⟩,⟨Z1490,(R Z5676 u100 100),Z1490,Z1490⟩,⟨(R u126 Z2394 126),(R Z7100 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3712⟩,⟨⟨Z864,Z4921,Z864,Z864⟩,⟨Z1787,Z6322,Z1787,Z1787⟩,⟨(R u116 Z2643 116),Z7398,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4554,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,Z5275,Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z6819,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,Z7707,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4777 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z5504,Z1341,Z1341⟩,⟨Z2224,Z6967,Z2224,Z2224⟩,Z3566⟩,⟨⟨Z653,(R (R Z4850 u12 12) u76 76),Z653,Z653⟩,⟨(R u95 Z1637 95),(R Z5714 u120 120),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u111 Z2482 111),(R Z7154 u74 74),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3776⟩,⟨⟨Z910,Z5012,Z910,Z910⟩,⟨Z1825,Z6719,Z1825,Z1825⟩,⟨Z2764,Z7463,Z2764,Z2764⟩,(R (R Z4034 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4178 u84 84) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z5095 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,Z6748,Z1914,Z1914⟩,⟨(R u64 Z2887 64),Z7524,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4710 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5342,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6864,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3390,Z7804,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4799 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1396,Z5609,Z1396,Z1396⟩,⟨Z2274,Z7027,Z2274,Z2274⟩,Z3635⟩,⟨⟨Z782,(R (R (R Z4873 u12 12) u76 76) u120 120),Z782,Z782⟩,⟨(R u65 Z1704 65),(R Z5793 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z7265,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4308,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5158 u84 84),Z1044,Z1044⟩,⟨Z1952,Z6774,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7590,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z291,(R (R Z4746 u12 12) u76 76),Z291,Z291⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5394 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6895 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3449⟩,⟨⟨Z506,(R (R Z4817 u12 12) u76 76),Z506,Z506⟩,⟨(R Z1443 u76 76),Z5648,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u111 Z2334 111),(R Z7077 u74 74),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3671⟩,⟨⟨(R u1 Z825 1),(R (R Z4894 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1757,Z5858,Z1757,Z1757⟩,⟨(R u116 Z2598 116),Z7322,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4454,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z5237,Z1082,Z1082⟩,⟨Z1972,Z6800,Z1972,Z1972⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7645,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1288,(R Z5446 u100 100),Z1288,Z1288⟩,⟨(R Z2188 u74 74),Z6933,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3524⟩,⟨⟨Z621,(R (R Z4836 u12 12) u76 76),Z621,Z621⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5683 u100 100),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u111 Z2432 111),(R Z7112 u74 74),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3722⟩,⟨⟨Z875,Z4930,Z875,Z875⟩,⟨Z1803,Z6422,Z1803,Z1803⟩,⟨(R u116 Z2694 116),Z7412,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨Z157,Z4603,Z157,Z157⟩,⟨(R Z1124 u94 94),Z5285,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6825,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3352,Z7718,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1362 u31 31),(R Z5523 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2239 u123 123),Z6976,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3572⟩,⟨⟨Z680,(R (R Z4855 u12 12) u76 76),Z680,Z680⟩,⟨(R (R Z1658 u94 94) u128 128),Z5732,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u111 Z2489 111),(R (R Z7166 u74 74) u119 119),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3783⟩,⟨⟨(R Z914 u84 84),Z5037,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1833,Z6726,Z1833,Z1833⟩,⟨(R Z2770 u125 125),Z7470,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4206 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R (R Z5115 u84 84) u100 100),Z973,Z973⟩,⟨Z1922,Z6752,Z1922,Z1922⟩,⟨(R u57 Z2941 57),Z7542,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1195,Z5348,Z1195,Z1195⟩,⟨(R u57 Z2091 57),Z6874,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3417⟩,⟨⟨(R u1 Z398 1),(R (R Z4803 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1403,Z5617,Z1403,Z1403⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7054 u74 74),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3645⟩,⟨⟨Z799,(R (R Z4878 u12 12) u76 76),Z799,Z799⟩,⟨Z1714,Z5800,Z1714,Z1714⟩,⟨(R u121 Z2550 121),Z7273,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4358 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R Z5174 u84 84),Z1051,Z1051⟩,⟨Z1956,Z6782,Z1956,Z1956⟩,⟨(R u57 Z3021 57),(R Z7596 u119 119),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R (R (R Z4751 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨(R u57 Z1244 57),(R Z5412 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z6901,Z2151,Z2151⟩,Z3472⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1447,(R Z5661 u100 100),Z1447,Z1447⟩,⟨(R u126 Z2380 126),(R Z7085 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R (R Z4899 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),Z6002,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2611,Z7333,Z2611,Z2611⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4478 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5245,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1976,Z6807,Z1976,Z1976⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7663,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4768 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5462,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2209,Z6941,Z2209,Z2209⟩,Z3531⟩,⟨⟨Z632,(R (R (R Z4841 u12 12) u76 76) u100 100),Z632,Z632⟩,⟨(R u95 Z1590 95),(R (R Z5690 u100 100) u120 120),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z7129 u74 74),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3735⟩,⟨⟨Z885,(R Z4934 u120 120),Z885,Z885⟩,⟨(R Z1814 u100 100),Z6602,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7427,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4638 u120 120),Z164,Z164⟩,⟨Z1129,Z5293,Z1129,Z1129⟩,⟨Z2042,Z6834,Z2042,Z2042⟩,⟨Z3359,Z7743,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4786 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 Z1368 95),(R Z5528 u100 100),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2245,Z6985,Z2245,Z2245⟩,Z3581⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4860 u12 12) u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u1 Z1672 1),Z5748,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,Z7202,Z2498,Z2498⟩,Z3789⟩,⟨⟨Z922,Z5052,Z922,Z922⟩,⟨(R Z1844 u52 52),(R Z6732 u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2807 126),Z7494,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R Z5121 u84 84),Z981,Z981⟩,⟨Z1928,Z6757,Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7557,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z269,(R (R Z4738 u12 12) u76 76),Z269,Z269⟩,⟨Z1205,(R Z5356 u100 100),Z1205,Z1205⟩,⟨(R u121 Z2112 121),(R Z6886 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425⟩,⟨⟨(R u65 Z430 65),(R (R Z4807 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1412,Z5630,Z1412,Z1412⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7061 u74 74),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3653⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4883 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1729,(R Z5832 u120 120),Z1729,Z1729⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7294,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4403,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,Z5195,Z1070,Z1070⟩,⟨Z1961,Z6788,Z1961,Z1961⟩,⟨(R u57 Z3034 57),Z7613,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),(R Z5428 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6919,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4828 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5670 u100 100),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2388 126),(R Z7091 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3696⟩,⟨⟨(R u65 Z853 65),(R Z4908 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R Z6114 u74 74),Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z7373,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4506 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5265 u120 120),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z6813,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,Z7690,Z3318,Z3318⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4772 u12 12) u76 76) u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1336 u94 94),(R Z5485 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2217,Z6955,Z2217,Z2217⟩,Z3547⟩,⟨⟨(R Z649 u79 79),(R (R (R Z4845 u12 12) u76 76) u100 100),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u95 (R Z1600 u79 79) 95),(R (R Z5699 u100 100) u120 120),(R u95 (R Z1600 u79 79) 95),(R u95 (R Z1600 u79 79) 95)⟩,⟨Z2472,(R Z7146 u74 74),Z2472,Z2472⟩,Z3741⟩,⟨⟨Z899,Z4959,Z899,Z899⟩,⟨Z1819,(R Z6713 u74 74),Z1819,Z1819⟩,⟨Z2735,Z7446,Z2735,Z2735⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4660,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1141 7),(R Z5300 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,Z6843,Z2053,Z2053⟩,⟨Z3376,(R Z7753 u119 119),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4790 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 Z1373 95),(R Z5556 u120 120),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2253,Z6994,Z2253,Z2253⟩,Z3593⟩,⟨⟨(R u7 Z707 7),(R (R Z4864 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z7217,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805⟩,⟨⟨Z938,(R (R Z5061 u84 84) u100 100),Z938,Z938⟩,⟨Z1893,(R Z6737 u74 74),Z1893,Z1893⟩,⟨(R Z2821 u120 120),Z7505,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4168 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5081 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1903,(R Z6743 u74 74),Z1903,Z1903⟩,⟨(R Z2850 u63 63),Z7517,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4699 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5327,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2078 u100 100),Z6859,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3385,Z7798,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4795 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1391 u123 123),(R Z5594 u100 100),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2266 u12 12),Z7012,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3620⟩,⟨⟨Z774,(R (R Z4870 u12 12) u76 76),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5783 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z7250,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4302 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z996 u52 52),(R (R Z5131 u84 84) u100 100),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6767,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7583,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z288,(R (R Z4743 u12 12) u76 76),Z288,Z288⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5387 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2123 121),(R Z6891 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3443⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4814 u12 12) u76 76) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,(R Z5640 u120 120),Z1427,Z1427⟩,⟨(R u111 Z2325 111),(R Z7072 u74 74),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3665⟩,⟨⟨(R u1 Z814 1),(R (R Z4890 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R Z5847 u120 120),Z1746,Z1746⟩,⟨(R u116 Z2589 116),Z7303,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4434,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z5219 u120 120),Z1076,Z1076⟩,⟨Z1968,Z6796,Z1968,Z1968⟩,⟨(R u126 Z3204 126),Z7636,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),Z5441,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u74 74),Z6927,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3517⟩,⟨⟨Z609,(R (R Z4833 u12 12) u76 76),Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5677 u100 100) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2396,(R Z7102 u74 74),Z2396,Z2396⟩,Z3713⟩,⟨⟨Z866,(R Z4925 u100 100),Z866,Z866⟩,⟨Z1788,Z6370,Z1788,Z1788⟩,⟨(R u116 Z2649 116),Z7400,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4578 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,Z5277,Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z6821,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3339,Z7708,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4778 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1349,(R Z5506 u120 120),Z1349,Z1349⟩,⟨(R u111 Z2226 111),Z6972,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3568⟩,⟨⟨Z654,(R (R Z4852 u12 12) u76 76),Z654,Z654⟩,⟨(R u95 Z1638 95),(R Z5722 u120 120),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u111 Z2484 111),(R Z7158 u74 74),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3778⟩,⟨⟨(R Z911 u84 84),Z5013,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1827,Z6720,Z1827,Z1827⟩,⟨(R (R Z2766 u119 119) u125 125),Z7464,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4180 u84 84) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R (R Z5099 u84 84) u120 120),Z969,Z969⟩,⟨Z1919,Z6749,Z1919,Z1919⟩,⟨Z2888,Z7526,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4712 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z5344,Z1182,Z1182⟩,⟨Z2083,Z6865,Z2083,Z2083⟩,⟨Z3412,Z7808,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4800 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1398,Z5612,Z1398,Z1398⟩,⟨Z2280,(R Z7037 u74 74),Z2280,Z2280⟩,Z3641⟩,⟨⟨(R Z783 u12 12),(R (R Z4874 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,Z5794,Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z7267,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z5170 u84 84),Z1046,Z1046⟩,⟨Z1953,Z6775,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7591,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z293,(R (R Z4747 u12 12) u76 76),Z293,Z293⟩,⟨Z1235,Z5397,Z1235,Z1235⟩,⟨Z2131,(R Z6896 u74 74),Z2131,Z2131⟩,Z3469⟩,⟨⟨Z512,(R (R Z4819 u12 12) u76 76),Z512,Z512⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5650 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u111 Z2336 111),(R Z7078 u74 74),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3674⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,(R Z5869 u120 120),Z1758,Z1758⟩,⟨(R u116 Z2599 116),Z7324,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4462,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z5239,Z1088,Z1088⟩,⟨Z1973,Z6801,Z1973,Z1973⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7646,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1290,(R (R Z5451 u100 100) u120 120),Z1290,Z1290⟩,⟨Z2189,Z6936,Z2189,Z2189⟩,Z3525⟩,⟨⟨Z624,(R (R (R Z4838 u12 12) u76 76) u100 100),Z624,Z624⟩,⟨(R u95 Z1584 95),(R (R Z5684 u100 100) u120 120),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z7118 u74 74),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3725⟩,⟨⟨Z877,Z4931,Z877,Z877⟩,⟨Z1805,Z6538,Z1805,Z1805⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7413,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4610 u120 120),Z160,Z160⟩,⟨(R Z1126 u94 94),(R Z5289 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6829,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3353,Z7723,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4782 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u31 31),(R Z5524 u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2242,Z6977,Z2242,Z2242⟩,Z3574⟩,⟨⟨Z687,(R (R (R Z4856 u12 12) u76 76) u120 120),Z687,Z687⟩,⟨Z1659,Z5733,Z1659,Z1659⟩,⟨Z2491,Z7173,Z2491,Z2491⟩,Z3784⟩,⟨⟨Z915,Z5038,Z915,Z915⟩,⟨Z1836,Z6727,Z1836,Z1836⟩,⟨(R (R Z2771 u119 119) u125 125),Z7479,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4238,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z975,(R Z5118 u84 84),Z975,Z975⟩,⟨Z1923,Z6753,Z1923,Z1923⟩,⟨(R u57 Z2945 57),(R Z7545 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R (R Z4734 u12 12) u76 76),Z247,Z247⟩,⟨Z1197,(R Z5349 u120 120),Z1197,Z1197⟩,⟨(R u57 Z2095 57),(R Z6880 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3420⟩,⟨⟨(R u65 Z424 65),(R (R Z4804 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1405,(R Z5622 u120 120),Z1405,Z1405⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7055 u74 74),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3647⟩,⟨⟨Z800,(R (R Z4879 u12 12) u76 76),Z800,Z800⟩,⟨Z1723,(R Z5804 u120 120),Z1723,Z1723⟩,⟨(R u121 Z2551 121),Z7274,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854⟩⟩,⟨⟨⟨Z35,(R Z4360 u120 120),Z35,Z35⟩,⟨Z1053,(R (R Z5175 u84 84) u120 120),Z1053,Z1053⟩,⟨Z1957,Z6783,Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z7605,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z297,(R (R (R Z4752 u12 12) u76 76) u84 84),Z297,Z297⟩,⟨(R u57 Z1248 57),Z5413,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6909,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3489⟩,⟨⟨(R Z518 u12 12),(R (R Z4824 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5663 u100 100),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2382 126),(R Z7088 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3690⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),Z6014,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,Z7354,Z2613,Z2613⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4498 u100 100),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1103,(R Z5248 u100 100),Z1103,Z1103⟩,⟨Z1977,Z6808,Z1977,Z1977⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7668,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4769 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5470 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2210 u47 47),Z6942,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3534⟩,⟨⟨Z635,(R (R (R Z4842 u12 12) u76 76) u100 100),Z635,Z635⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5691 u100 100),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 (R u111 Z2444 111) 127),(R Z7130 u74 74),(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3737⟩,⟨⟨Z887,Z4939,Z887,Z887⟩,⟨(R Z1815 u100 100),Z6614,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),Z7434,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4640 u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1132 7),Z5294,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z6835,Z2044,Z2044⟩,⟨Z3372,Z7744,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,(R (R Z5529 u100 100) u120 120),Z1369,Z1369⟩,⟨Z2247,Z6987,Z2247,Z2247⟩,Z3585⟩,⟨⟨(R Z702 u94 94),(R (R Z4861 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5750 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2506 u128 128),Z7204,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3792⟩,⟨⟨Z926,(R Z5054 u120 120),Z926,Z926⟩,⟨Z1871,(R Z6733 u74 74),Z1871,Z1871⟩,⟨(R u126 Z2815 126),Z7496,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4262,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R (R Z5124 u84 84) u120 120),Z982,Z982⟩,⟨Z1931,Z6759,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z7568,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,(R (R (R Z4739 u12 12) u76 76) u100 100),Z270,Z270⟩,⟨Z1207,(R (R Z5360 u100 100) u120 120),Z1207,Z1207⟩,⟨(R u121 Z2115 121),(R Z6887 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨(R u65 Z431 65),(R (R Z4808 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1415 u12 12),Z5632,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7063 u74 74),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3656⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4884 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1734,Z5833,Z1734,Z1734⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7297,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4408,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,Z5201,Z1072,Z1072⟩,⟨Z1962,Z6789,Z1962,Z1962⟩,⟨Z3071,Z7614,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1271 121),(R Z5431 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z6920,Z2164,Z2164⟩,Z3503⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4829 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u95 Z1484 95),(R Z5673 u100 100),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2390 126),(R Z7096 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3707⟩,⟨⟨(R u65 Z854 65),(R Z4914 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R Z6138 u74 74),Z1767,Z1767⟩,⟨(R Z2635 u52 52),Z7378,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,Z5266,Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z6814,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,Z7692,Z3319,Z3319⟩⟩,⟨⟨Z334,(R (R Z4773 u12 12) u76 76),Z334,Z334⟩,⟨(R (R Z1337 u74 74) u94 94),Z5486,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2219,Z6961,Z2219,Z2219⟩,Z3550⟩,⟨⟨Z650,(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),Z650,Z650⟩,⟨Z1606,(R (R Z5702 u100 100) u120 120),Z1606,Z1606⟩,⟨(R u64 Z2473 64),(R Z7147 u74 74),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3756⟩,⟨⟨Z907,(R Z4976 u120 120),Z907,Z907⟩,⟨Z1820,Z6715,Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),Z7448,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4664 u120 120),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R Z5307 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2055,Z6844,Z2055,Z2055⟩,⟨Z3378,Z7754,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4791 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 Z1378 95),(R Z5569 u120 120),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2254,Z6995,Z2254,Z2254⟩,Z3594⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5765 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z7220,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩,⟨⟨Z940,(R Z5066 u84 84),Z940,Z940⟩,⟨Z1894,(R Z6738 u74 74),Z1894,Z1894⟩,⟨Z2826,Z7508,Z2826,Z2826⟩,(R Z4146 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4172 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5085 u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,(R Z6744 u74 74),Z1905,Z1905⟩,⟨(R Z2851 u63 63),Z7518,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4700 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5337 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6862 u119 119),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3386,Z7799,Z3386,Z3386⟩⟩,⟨⟨Z386,(R (R (R Z4796 u12 12) u76 76) u120 120),Z386,Z386⟩,⟨Z1394,Z5606,Z1394,Z1394⟩,⟨Z2269,Z7017,Z2269,Z2269⟩,Z3627⟩,⟨⟨(R Z779 u12 12),(R (R Z4871 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),Z5784,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z7252,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4304 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R (R Z5135 u84 84) u100 100) u120 120),Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),Z6769,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z7584,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,(R (R Z4744 u12 12) u76 76),Z289,Z289⟩,⟨(R (R Z1231 u84 84) u120 120),Z5390,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2125 121),(R Z6893 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3445⟩,⟨⟨(R Z464 u12 12),(R (R Z4815 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1433,Z5645,Z1433,Z1433⟩,⟨Z2330,(R Z7074 u74 74),Z2330,Z2330⟩,Z3668⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5848,Z1755,Z1755⟩,⟨(R u116 Z2590 116),Z7313,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4438,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5232 u120 120),Z1077,Z1077⟩,⟨Z1969,Z6798,Z1969,Z1969⟩,⟨(R u126 Z3205 126),Z7639,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R Z5444 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u74 74),Z6928,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3519⟩,⟨⟨Z615,(R (R Z4834 u12 12) u76 76),Z615,Z615⟩,⟨(R u95 Z1580 95),(R Z5678 u100 100),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u111 Z2428 111),(R Z7103 u74 74),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3715⟩,⟨⟨Z869,Z4926,Z869,Z869⟩,⟨Z1789,Z6374,Z1789,Z1789⟩,⟨Z2655,Z7401,Z2655,Z2655⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4580 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,Z5278,Z1121,Z1121⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6822,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3341,Z7713,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4779 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,Z5514,Z1355,Z1355⟩,⟨(R u111 Z2228 111),Z6974,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3569⟩,⟨⟨Z657,(R (R Z4853 u12 12) u76 76),Z657,Z657⟩,⟨(R u95 Z1640 95),Z5723,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u111 Z2485 111),(R Z7159 u74 74),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3780⟩,⟨⟨(R Z912 u84 84),Z5021,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1829,Z6723,Z1829,Z1829⟩,⟨(R (R Z2767 u119 119) u125 125),Z7468,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,(R (R (R Z4040 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4184 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R Z5102 u84 84),Z971,Z971⟩,⟨Z1920,Z6750,Z1920,Z1920⟩,⟨(R u57 Z2939 57),Z7539,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4716,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1191,Z5346,Z1191,Z1191⟩,⟨(R u57 Z2086 57),(R Z6868 u119 119),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,Z7823,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1399,Z5613,Z1399,Z1399⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7039 u74 74),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3642⟩,⟨⟨(R Z784 u12 12),(R (R Z4876 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1712,Z5798,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z7268,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4322 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,(R Z5172 u84 84),Z1047,Z1047⟩,⟨Z1954,Z6779,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7592,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z294,(R (R (R Z4748 u12 12) u76 76) u120 120),Z294,Z294⟩,⟨(R u57 Z1239 57),(R Z5400 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z6897 u74 74),Z2136,Z2136⟩,Z3470⟩,⟨⟨(R Z514 u12 12),(R (R Z4820 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5659 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2346 u125 125),(R Z7082 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3675⟩,⟨⟨(R u65 Z840 65),(R (R Z4896 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),(R Z5958 u74 74),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2602 116),Z7327,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4469 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5241,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1974,Z6802,Z1974,Z1974⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7647,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1302,Z5457,Z1302,Z1302⟩,⟨Z2198,Z6938,Z2198,Z2198⟩,Z3527⟩,⟨⟨Z625,(R (R (R Z4839 u12 12) u76 76) u100 100),Z625,Z625⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5685 u100 100),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z7122 u74 74),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3729⟩,⟨⟨Z879,Z4932,Z879,Z879⟩,⟨Z1808,Z6542,Z1808,Z1808⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7416,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4614,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1127 u94 94),Z5290,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z6831,Z2030,Z2030⟩,⟨Z3355,Z7741,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4784 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u31 31),(R Z5525 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2243,Z6978,Z2243,Z2243⟩,Z3577⟩,⟨⟨Z693,(R (R Z4857 u12 12) u76 76),Z693,Z693⟩,⟨(R u1 Z1663 1),(R Z5735 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,Z7176,Z2493,Z2493⟩,Z3786⟩,⟨⟨(R Z916 u84 84),(R Z5039 u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1839 u52 52),(R Z6730 u119 119),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2803 126),Z7490,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4242 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R Z5119 u84 84),Z976,Z976⟩,⟨Z1924,Z6754,Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z7547,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R (R Z4735 u12 12) u76 76),Z267,Z267⟩,⟨Z1200,Z5350,Z1200,Z1200⟩,⟨(R u57 Z2097 57),(R Z6884 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3422⟩,⟨⟨(R u65 Z427 65),(R (R Z4805 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1407,Z5623,Z1407,Z1407⟩,⟨Z2295,(R Z7058 u74 74),Z2295,Z2295⟩,Z3649⟩,⟨⟨Z804,(R (R (R Z4880 u12 12) u76 76) u120 120),Z804,Z804⟩,⟨Z1724,(R Z5814 u120 120),Z1724,Z1724⟩,⟨Z2556,Z7283,Z2556,Z2556⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4362,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,(R (R Z5187 u84 84) u120 120),Z1058,Z1058⟩,⟨Z1959,Z6785,Z1959,Z1959⟩,⟨(R u57 Z3032 57),Z7607,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z298,(R (R (R Z4753 u12 12) u76 76) u84 84),Z298,Z298⟩,⟨(R u121 Z1265 121),(R Z5415 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6910,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3498⟩,⟨⟨Z519,(R (R (R Z4826 u12 12) u76 76) u100 100),Z519,Z519⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5665 u100 100),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2384 126),(R Z7089 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3691⟩,⟨⟨(R u65 Z849 65),(R Z4904 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R Z6030 u74 74),Z1763,Z1763⟩,⟨Z2625,Z7357,Z2625,Z2625⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4500 u100 100),Z88,Z88⟩,⟨Z1105,(R Z5250 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z6810,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7669,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4770 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5471,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2212 u47 47),Z6948,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3545⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z5695 u100 100) u120 120),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u111 (R Z2449 u79 79) 111),(R Z7132 u74 74),(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3738⟩,⟨⟨Z895,Z4946,Z895,Z895⟩,⟨(R Z1816 u100 100),Z6634,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z7437,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4644,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5295 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z6840,Z2047,Z2047⟩,⟨Z3373,Z7749,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4788 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R Z5539 u120 120),Z1370,Z1370⟩,⟨Z2248,Z6988,Z2248,Z2248⟩,Z3589⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4862 u12 12) u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u1 Z1675 1),Z5754,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z7208,Z2507,Z2507⟩,Z3801⟩,⟨⟨Z928,(R Z5058 u84 84),Z928,Z928⟩,⟨Z1879,(R Z6734 u74 74),Z1879,Z1879⟩,⟨(R u126 Z2816 126),Z7497,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4266 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z5125 u84 84),Z984,Z984⟩,⟨Z1937,Z6760,Z1937,Z1937⟩,⟨(R u121 Z2952 121),Z7578,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z272,(R (R Z4740 u12 12) u76 76),Z272,Z272⟩,⟨Z1210,(R Z5370 u120 120),Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z6888 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4810 u12 12) u76 76) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1420 u12 12),Z5634,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7064 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3658⟩,⟨⟨(R Z808 u79 79),(R (R Z4885 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1735,(R Z5835 u120 120),Z1735,Z1735⟩,⟨(R (R Z2584 u52 52) u58 58),Z7299,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4412 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1073,(R Z5205 u120 120),Z1073,Z1073⟩,⟨Z1963,Z6793,Z1963,Z1963⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7617 u119 119),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1274 121),Z5433,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2167,Z6922,Z2167,Z2167⟩,Z3505⟩,⟨⟨(R Z543 u76 76),(R (R Z4830 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u95 Z1485 95),(R Z5674 u100 100),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2391 126),(R Z7097 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3708⟩,⟨⟨(R u65 Z856 65),(R Z4915 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z6206,Z1770,Z1770⟩,⟨(R Z2637 u52 52),Z7379,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4544 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,Z5270,Z1112,Z1112⟩,⟨(R u7 Z1993 7),(R Z6817 u119 119),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,Z7693,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4774 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5491 u120 120),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u111 Z2220 111),Z6964,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3563⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1623,(R Z5703 u100 100),Z1623,Z1623⟩,⟨(R u64 Z2474 64),(R Z7148 u74 74),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3763⟩,⟨⟨Z908,(R Z4992 u100 100),Z908,Z908⟩,⟨Z1822,Z6716,Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),Z7449,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4666,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),Z5308,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z6856,Z2058,Z2058⟩,⟨Z3380,Z7755,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4792 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 Z1379 95),Z5570,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2256,Z6996,Z2256,Z2256⟩,Z3595⟩,⟨⟨(R u7 Z716 7),(R (R Z4866 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5766,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z7241,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3818⟩,⟨⟨Z942,(R (R Z5070 u84 84) u120 120),Z942,Z942⟩,⟨Z1895,(R Z6740 u74 74),Z1895,Z1895⟩,⟨Z2832,Z7512,Z2832,Z2832⟩,(R Z4148 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31757 ok31757)
