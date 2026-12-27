import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s30408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440941) (lf 57349) (lf 57349)) (node (lf 15100813471) (lf 9150539909450900865052) (lf 15100813471) (lf 15100813471)) (node (lf 118211393167559) (lf 9372026965513663807564) (lf 118211393167559) (lf 118211393167559)) (node (lf 8265145767599913156766) (lf 118757591285786) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1269899) (lf 3457381) (lf 1269899) (lf 1269899)) (node (lf 1333091880732491784) (lf 131952938975276) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 112713566560397) (lf 9372063005305799114848) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 936849889374634032) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 117656804573224) (lf 3422724115) (lf 3422724115)) (node (lf 16174686383) (lf 136353133035596) (lf 16174686383) (lf 16174686383)) (node (lf 5839151123) (lf 828752500516749320) (lf 5839151123) (lf 5839151123)) (lf 202317723467824)) (node (node (lf 10404098780955983101962) (lf 1144024265575612488) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325151) (lf 9150566945342316298294) (lf 17114325151) (lf 17114325151)) (node (lf 12691900407449987498068) (lf 7969732107153134878732) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 140203706269886))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 13422362664) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 8855464092651374805076) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709622460577) (lf 828753601907441700) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251173) (lf 8265096202707324796972) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 5903588682303826657288) (lf 7449731143) (lf 7449731143)) (node (lf 1974507) (lf 999906881764573252) (lf 1974507) (lf 1974507))) (node (node (lf 10182981046450943836164) (lf 13422878792) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 131955757547606) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 91268592222216) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1859795)) (node (node (lf 1946378253) (lf 1144031962425442390) (lf 1946378253) (lf 1946378253)) (node (lf 14161584323) (lf 8265096218100487585864) (lf 14161584323) (lf 14161584323)) (node (lf 16711885013) (lf 108861046964236) (lf 16711885013) (lf 16711885013)) (lf 3260681))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 10773096719422698307588) (lf 1026930672914726952) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 972888033719779464) (lf 9150593984532266614870) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15772475619) (lf 107763145932836) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (node (lf 11879686285) (lf 9372026947921477763116) (lf 11879686285) (lf 11879686285)) (node (lf 53331750395977) (lf 7969660047360073564168) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574823) (lf 7674737355146901635140) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12282159251) (lf 15033171979) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 126459138850916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 936849886690279432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130791)) (node (node (lf 4228128799) (lf 7822194192156302082076) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 8486529204579442917448) (lf 55531042054213) (lf 55531042054213)) (node (lf 120410684874907) (lf 7969930269934786052116) (lf 120410684874907) (lf 120410684874907)) (lf 3277077))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 1117012562409111592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 9150621008329054142554) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029808365639) (lf 8191246172719034187814) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5436088337) (lf 123154362793995) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 119860189937736) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353737) (lf 84671522357256) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485263) (lf 118760544075846) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12416458901) (lf 16644104312) (lf 12416458901) (lf 12416458901)) (node (lf 1564735) (lf 8265042165009354391606) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571222) (lf 108860778528776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712122552)) (node (node (lf 14966579351) (lf 131951865233436) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 8412679180088710447180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025195735) (lf 12349259798) (lf 123710025195735) (lf 123710025195735)) (lf 3293473)))) (node (node (node (node (lf 286727) (lf 3244337) (lf 286727) (lf 286727)) (node (lf 15100813469) (lf 8486484144393913319452) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 8412679184486756958292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9371950412022486253726) (lf 12349341728) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 42334217707533) (lf 3408231) (lf 42334217707533) (lf 42334217707533)) (node (lf 10994736873683535806474) (lf 7527172396562072010796) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027432077) (lf 8855491123045232099428) (lf 14027432077) (lf 14027432077)) (node (lf 1630363545429098570) (lf 7969876242132420296752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10134659219) (lf 136348502523944) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 123159530176596) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 7969732104954111623176) (lf 14295916739) (lf 14295916739)) (lf 16174948529)) (node (node (lf 10537361555) (lf 1026932874287022156) (lf 10537361555) (lf 10537361555)) (node (lf 12819243169) (lf 8855464076158700388406) (lf 12819243169) (lf 12819243169)) (node (lf 14564384981) (lf 91268860657676) (lf 14564384981) (lf 14564384981)) (lf 3227907))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 14630469672) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039095364) (lf 8855491114249139077204) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1013431976446263456) (lf 7969759141945038684196) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 9371900847131911159852) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 7231754255613330292744) (lf 14966989007) (lf 14966989007)) (node (lf 1974501) (lf 999907981276201030) (lf 1974501) (lf 1974501))) (node (node (lf 10537312389) (lf 13690830859) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 125358956118106) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 7453250292487068925960) (lf 119311307415701) (lf 119311307415701)) (lf 2023543)) (node (node (lf 1946329101) (lf 1117015861950873696) (lf 1946329101) (lf 1946329101)) (node (lf 15235342531) (lf 9371900862525073948744) (lf 15235342531) (lf 15235342531)) (node (lf 16711885001) (lf 8781587004781436207116) (lf 16711885001) (lf 16711885001)) (lf 3260685))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (node (lf 125355869642914) (lf 1026932871938015272) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829174317131) (lf 8855473100950141190230) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772442787) (lf 114360215797796) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 117659958689846) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 7010438362724686807048) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324327) (lf 7969930296323065118788) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429905047) (lf 15301640203) (lf 14429905047) (lf 14429905047)) (node (lf 16711622839) (lf 139653278580836) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 7231979435594699227144) (lf 119311441748167) (lf 119311441748167)) (lf 17114783959)) (node (node (lf 6375596059) (lf 8855211860285916020764) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 9371972920119112007752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 120410617757850) (lf 122055723565076) (lf 120410617757850) (lf 120410617757850)) (lf 3227927))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 1117021358502264872) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 9372063002007264231514) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13208400238163494748198) (lf 8191327237512327004198) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11879456909) (lf 10470121500) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966728) (lf 6272613635771236352008) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762366017742) (lf 8191291228506517274698) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14564139157) (lf 17046757502) (lf 14564139157) (lf 14564139157)) (node (lf 11732696719070564040734) (lf 9371846809433940754486) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1777753) (lf 7969930263337716285448) (lf 1777753) (lf 1777753)) (lf 69826438225983)) (node (node (lf 53328528793629) (lf 8043600157037493141532) (lf 53328528793629) (lf 53328528793629)) (node (lf 8412670172895966150788) (lf 8486484170782192386124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025162959) (lf 8191246163922941165590) (lf 123710025162959) (lf 123710025162959)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1138821) (lf 1138821)) (node (lf 1319057) (lf 918828887084204072) (lf 1319057) (lf 1319057)) (node (lf 8486466157489704943750) (lf 9371909876321398472788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332689952801) (lf 8191246169420499304480) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017446539126980612) (lf 3391851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 8855337969871575646252) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 9372063007504822370404) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164155175485482) (lf 108863462883376) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 3691405331) (lf 131955623329876) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 828753600028393480) (lf 14430134419) (lf 14430134419)) (lf 974899)) (node (node (lf 14698111123) (lf 1026937272333533268) (lf 14698111123) (lf 14698111123)) (node (lf 12752191648) (lf 9371999931821271629878) (lf 12752191648) (lf 12752191648)) (node (lf 136903762043081) (lf 7969786150348663422988) (lf 136903762043081) (lf 136903762043081)) (lf 3326211))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 15704342568) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 9372062998708729348180) (lf 119311039013063) (lf 119311039013063)) (node (lf 7181475939) (lf 7305703376888051138596) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187979) (lf 3424627) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 9371927868729675431980) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 76974940848136) (lf 16040714443) (lf 16040714443)) (node (lf 1876141) (lf 13960151120) (lf 1876141) (lf 1876141))) (node (node (lf 954848892909928580) (lf 14228217940) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 136354072559706) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112082825364) (lf 7231916385199915925512) (lf 117112082825364) (lf 117112082825364)) (lf 8121147447)) (node (node (lf 720662262378037388) (lf 1144040758518464614) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 9150548940839411433544) (lf 1613893) (lf 1613893)) (node (lf 52232909840411) (lf 891813891221798932) (lf 52232909840411) (lf 52232909840411)) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642884) (lf 1026937269984591912) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 8412724223781565628506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 195719848542244) (lf 828759099599880230) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1140957193) (lf 3441023) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 8191029983444245594120) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110621361578709332299202606) (lf 122058944790596) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416376981) (lf 15704580202) (lf 12416376981) (lf 12416376981)) (node (lf 12819194011) (lf 139653412798566) (lf 12819194011) (lf 12819194011)) (node (lf 122609976631495) (lf 104462731952136) (lf 122609976631495) (lf 122609976631495)) (lf 16577650871)) (node (node (lf 10805829787) (lf 112160655638556) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 9372026963314640552008) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690001999) (lf 7305649325995941199894) (lf 53332690001999) (lf 53332690001999)) (lf 3195163))) (node (node (node (lf 13490004101) (lf 3375457) (lf 13490004101) (lf 13490004101)) (node (lf 1035927981531652230) (lf 112161729380396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 7969786166841337839658) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 1116978478555529244) (lf 14026940553) (lf 14026940553)) (node (lf 62125695688745) (lf 116561923440716) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906933904) (lf 7305631303900850290696) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762097385646) (lf 118761215164496) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14564139145) (lf 918834388602028086) (lf 14564139145) (lf 14564139145)) (node (lf 2089151) (lf 8265105215404137693238) (lf 2089151) (lf 2089151)) (node (lf 53332287348809) (lf 8191327221019652587528) (lf 53332287348809) (lf 53332287348809)) (lf 1720444884026638398)) (node (node (lf 1297089471455674396) (lf 7896125283639350624284) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 56629748359235) (lf 8634103159368411021388) (lf 56629748359235) (lf 56629748359235)) (node (lf 140202833862815) (lf 8191327228716233981974) (lf 140202833862815) (lf 140202833862815)) (lf 3457321)))) (node (node (node (node (lf 1138823) (lf 3244351) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 1035922479140667432) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 8855446078252865290324) (lf 40136939708425) (lf 40136939708425)) (node (lf 1585320401457250336) (lf 7969930276531855818784) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112710479093893) (lf 3539307) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 8633995055385167888428) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 9150666053121420951658) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962059) (lf 130853695766576) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7748434236364146507923) (lf 1053936880133685292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 7453232278088559411208) (lf 1744981) (lf 1744981)) (lf 1666396739890462770)) (node (node (lf 18143888236557) (lf 1008923973335646294) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 8633995070778330677320) (lf 5033730115) (lf 5033730115)) (node (lf 136904298930389) (lf 7674701295563557027852) (lf 136904298930389) (lf 136904298930389)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1035927976698888232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013001) (lf 9150566962934502342742) (lf 119311039013001) (lf 119311039013001)) (node (lf 6913024035) (lf 999900283352629284) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 8855464070661142249516) (lf 11611234469) (lf 11611234469)) (node (lf 1712209) (lf 7010429355525432049672) (lf 1712209) (lf 1712209)) (node (lf 62129856929895) (lf 15973417070) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10256632915856606773254) (lf 14630838362) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 128657893703776) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 7969786148149640167432) (lf 52232775720983) (lf 52232775720983)) (lf 7986798679)) (node (node (lf 87971467526284) (lf 981870486713860124) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505150531) (lf 9150566955237920948296) (lf 55530505150531) (lf 55530505150531)) (node (lf 1558295504352788506) (lf 107762072190996) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391763))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 1008923970718318632) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221763) (lf 8855464095949909688410) (lf 120410282221763) (lf 120410282221763)) (node (lf 15369789605) (lf 972878685722574886) (lf 15369789605) (lf 15369789605))) (node (node (lf 2214731785) (lf 9060024331) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353743) (lf 6493947543058389352456) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735727) (lf 7969930297422576746566) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416376969) (lf 16107233392) (lf 12416376969) (lf 12416376969)) (node (lf 12752076954) (lf 136355548954736) (lf 12752076954) (lf 12752076954)) (node (lf 135804653068439) (lf 7453376393276635529224) (lf 135804653068439) (lf 135804653068439)) (lf 25233924214)) (node (node (lf 10671579287) (lf 123155772080156) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 8412670172889455689804) (lf 117111478853765) (lf 117111478853765)) (node (lf 69825364451415) (lf 7305703369191469744150) (lf 69825364451415) (lf 69825364451415)) (lf 3178785))) (node (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 123156845821996) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 9371981940512506298464) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071983720075411622) (lf 108863060230186) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7674638256168252833928) (lf 327687) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 125358016593996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 8191075019440519381000) (lf 6107603027) (lf 6107603027)) (node (lf 202317723713616) (lf 130855843250256) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 972878684649324680) (lf 918844284206678088) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 17114325151) (lf 8855401025763917086774) (lf 17114325151) (lf 17114325151)) (node (lf 66526963769429) (lf 81373255860236) (lf 66526963769429) (lf 66526963769429)) (lf 140203773386943)) (node (node (lf 10805829789) (lf 9150503880653881835548) (lf 10805829789) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 9371981929517390020684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699612319) (lf 7305658335394219212826) (lf 140202699612319) (lf 140202699612319)) (lf 3260715))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 8265105201110486532124) (lf 15100813471) (lf 15100813471)) (node (lf 127008023060679) (lf 9372062994310682837068) (lf 127008023060679) (lf 127008023060679)) (node (lf 9371954918371161194654) (lf 90170691190816) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1400971) (lf 3506533) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 8634112179761805312100) (lf 13758980237) (lf 13758980237)) (node (lf 61030076801099) (lf 972878686393663536) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812127763) (lf 123154362794024) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 139651667968076) (lf 11879686289) (lf 11879686289)) (node (lf 6107586579) (lf 7010501413119470108680) (lf 6107586579) (lf 6107586579)) (lf 16175194321)) (node (node (lf 85232590831888008332066826) (lf 954875280248963148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833759) (lf 8412724203990356328502) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709622509781) (lf 90169349013516) (lf 123709622509781) (lf 123709622509781)) (lf 1148553160883421374))) (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 13690830888) (lf 6644097059) (lf 6644097059)) (node (lf 44535120437257) (lf 9150611997831264501844) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709958062288) (lf 7305658340891777351716) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7527046286980976582794) (lf 3408241) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 8412670155297269645356) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 6124949611188743929864) (lf 7449862223) (lf 7449862223)) (node (lf 1925349) (lf 13154844740) (lf 1925349) (lf 1925349))) (node (node (lf 10537312403) (lf 13422362635) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 136353804124246) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522401300) (lf 8781397851398063046664) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1859763)) (node (node (lf 18143888187405) (lf 1080983766396960858) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 8634031099575349706824) (lf 15235326147) (lf 15235326147)) (node (lf 136904298930377) (lf 7969930265536739541004) (lf 136904298930377) (lf 136904298930377)) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3440973) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 1117002666804314152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 972891882211819656) (lf 8486529212276024311894) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15504007363) (lf 108862657576996) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 3539321) (lf 1433735) (lf 1433735)) (node (lf 11611185293) (lf 109963377180726) (lf 11611185293) (lf 11611185293)) (node (lf 62127843418185) (lf 81372987424776) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897103) (lf 8191246189211708604484) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14429642899) (lf 15033524320) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 128658162139236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 972878683709308936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130775)) (node (node (lf 6375612447) (lf 8264916049926136627228) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 8634103157169387765832) (lf 55531042086981) (lf 55531042086981)) (node (lf 122060489244874) (lf 8191291198819703324692) (lf 122060489244874) (lf 122060489244874)) (lf 3293461))) (node (node (node (lf 1122439) (lf 3391835) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 1026943867054456872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 9150639022727563657306) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61029808136231) (lf 108862791794726) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 131950455947275) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 8781343808202534502408) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773485231) (lf 122059079008326) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14563942549) (lf 16643981323) (lf 14563942549) (lf 14563942549)) (node (lf 69823216672815) (lf 8633977046484216512566) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076770979996205891734) (lf 8781541966586139164680) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905708208312)) (node (node (lf 14966841503) (lf 136349911810076) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 8855401037858544992332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025195727) (lf 107762206408726) (lf 123710025195727) (lf 123710025195727)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3260721) (lf 548883) (lf 548883)) (node (lf 10805813393) (lf 9150566931048665137180) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 8634040113371674230868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1843297) (lf 104464342564896) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3424615) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 8043681230626878980140) (lf 11745468587) (lf 11745468587)) (node (lf 13758931085) (lf 9150639028225121796196) (lf 13758931085) (lf 13758931085)) (node (lf 1630363545429098538) (lf 107763951239216) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403094675) (lf 136348770959400) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 125358553464916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 90169080578056) (lf 14295916691) (lf 14295916691)) (lf 132507124760752)) (node (node (lf 120407060603027) (lf 1080976069815566412) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416589985) (lf 9371972910223507357750) (lf 12416589985) (lf 12416589985)) (node (lf 123709622509769) (lf 7969759128750899150860) (lf 123709622509769) (lf 123709622509769)) (lf 3260675))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 15033172008) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 9150639019429028773972) (lf 114912455614661) (lf 114912455614661)) (node (lf 123709555343520) (lf 93469494558756) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 385055) (lf 3506545) (lf 385055) (lf 385055)) (node (lf 3288702989) (lf 8265105209906579554348) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 7305541231908302716936) (lf 16040730831) (lf 16040730831)) (node (lf 1974477) (lf 13289062470) (lf 1974477) (lf 1974477))) (node (node (lf 14295474325) (lf 13691347020) (lf 14295474325) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 126458467762266) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118761551708356) (lf 93467615510536) (lf 118761551708356) (lf 118761551708356)) (lf 8523817079)) (node (node (lf 88521223397525) (lf 1080989263955099748) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 8265105225299742343240) (lf 14161633475) (lf 14161633475)) (node (lf 9150593986187843240136) (lf 118756651761676) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3326221))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 1117004865827602472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 8855491115348650704982) (lf 58829979623499) (lf 58829979623499)) (node (lf 8634112179769926238370) (lf 118758262374436) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695919) (lf 3359103) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 119858981978166) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 7305586267904576503816) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324271) (lf 8191291225207982391364) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7896026205551422750854) (lf 15436144742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 128658296356966) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881991) (lf 7305766411889671651336) (lf 122610110881991) (lf 122610110881991)) (lf 17114783927)) (node (node (lf 4228112407) (lf 9371720694350722990108) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 9371981927318366765128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 7969687076654419230742) (lf 1826911) (lf 1826911)) (lf 3277079))) (node (node (node (lf 9740061023700435124228) (lf 3277151) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819750800901554310) (lf 1144050653250650152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 8486529217773582450784) (lf 1679437) (lf 1679437)) (node (lf 13208400242012120989734) (lf 118758396592166) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 14026940557) (lf 954848891969896476) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 131954818023496) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 6493974564656153624584) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762366017710) (lf 114362765934666) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416458889) (lf 17046683659) (lf 12416458889) (lf 12416458889)) (node (lf 1564855) (lf 8265096208204882935862) (lf 1564855) (lf 1564855)) (node (lf 53332287348821) (lf 8191291192222633558024) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884563640414)) (node (node (lf 53328528777233) (lf 7527172387765978988572) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172896167501956) (lf 8855419052257054507084) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202833862871) (lf 108861718052886) (lf 140202833862871) (lf 140202833862871)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 954857684640038952) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 8855419056655101018196) (lf 1646665) (lf 1646665)) (node (lf 53332287299617) (lf 108862389141536) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 86321394720901) (lf 3441003) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 9150485875051465343020) (lf 15772016811) (lf 15772016811)) (node (lf 5436465223) (lf 9150639029324633423974) (lf 5436465223) (lf 5436465223)) (node (lf 16040943787) (lf 7969930285327948841008) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 900814492802809900) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 136353669906516) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 7010510420318724866056) (lf 14698569923) (lf 14698569923)) (lf 811091)) (node (node (lf 8043492070650799079562) (lf 1080980467862077524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752126112) (lf 9150666024534118629430) (lf 12752126112) (lf 12752126112)) (node (lf 14564384969) (lf 96766418878476) (lf 14564384969) (lf 14564384969)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3457353) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 16107044904) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 8412697199984778100822) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778806339) (lf 7969786163542802956324) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 5534689829625983565832) (lf 14966972615) (lf 14966972615)) (node (lf 1679533) (lf 1071971072872398928) (lf 1679533) (lf 1679533))) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 139652607492186) (lf 135802102669479) (lf 135802102669479)) (node (lf 118761551593620) (lf 7305703361494888349704) (lf 118761551593620) (lf 118761551593620)) (lf 8523800679)) (node (node (lf 87971467575444) (lf 1080992562489983082) (lf 87971467575444) (lf 87971467575444)) (node (lf 46734143692867) (lf 9371909869724328706120) (lf 46734143692867) (lf 46734143692867)) (node (lf 1558297154224275530) (lf 936849887495585812) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1117009263874179112) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 8486511200076538052698) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1603336999258325028) (lf 7305703377987562766374) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 3473791) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 82472499068936) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203907735787) (lf 130855037943876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14563860629) (lf 15704342539) (lf 14563860629) (lf 14563860629)) (node (lf 12013887643) (lf 131957099724906) (lf 12013887643) (lf 12013887643)) (node (lf 122609976631447) (lf 7453367386077380771848) (lf 122609976631447) (lf 122609976631447)) (lf 9372063017957162926262)) (node (node (lf 10805829783) (lf 116558702215196) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 9372062992111659581512) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825498701911) (lf 7969732112650693017622) (lf 69825498701911) (lf 69825498701911)) (lf 3244315))) (node (node (node (lf 13490069641) (lf 3408225) (lf 13490069641) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 116559775957036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 96768432144426) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 1116978478823964700) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 117661435084876) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609772716176) (lf 7453205256490795139080) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9372022478413690945710) (lf 8781623070961850581072) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 828750302433935496) (lf 963870384875814966) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819292319) (lf 8412679167994082541622) (lf 12819292319) (lf 12819292319)) (node (lf 66526963769431) (lf 118756383326216) (lf 66526963769431) (lf 66526963769431)) (lf 14093884494345342271550)) (node (node (lf 10625756950164884652048) (lf 8412634117704157593628) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47834058006599) (lf 8855464088253328293964) (lf 47834058006599) (lf 47834058006599)) (node (lf 122610245099727) (lf 118757322850326) (lf 122610245099727) (lf 122610245099727)) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 1080958476085461032) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 9150593983432754987092) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401054597152) (lf 114359947362336) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 8855355984270085161004) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 9372063010803357253738) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962027) (lf 12752191550) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 125358687682646) (lf 1466515) (lf 1466515)) (node (lf 48933972254741) (lf 7674593206973476683784) (lf 48933972254741) (lf 48933972254741)) (lf 2023651)) (node (node (lf 2214830107) (lf 1080981567373705302) (lf 2214830107) (lf 2214830107)) (node (lf 5033746499) (lf 8855355999663247949896) (lf 5033746499) (lf 5033746499)) (node (lf 15101272277) (lf 107761535320076) (lf 15101272277) (lf 15101272277)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 1116992771199516712) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 8412724221582542372950) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15504023779) (lf 12349374500) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302667) (lf 3424633) (lf 1302667) (lf 1302667)) (node (lf 11611234445) (lf 8634112148975479734316) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434573) (lf 7231790284410349322248) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574827) (lf 108864402407486) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10256777031044682629126) (lf 14630469643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 96766150443016) (lf 48934106488855) (lf 48934106488855)) (lf 7986798647)) (node (node (lf 1302559) (lf 1116978477548240924) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 8412724213885960978504) (lf 55531042021443) (lf 55531042021443)) (node (lf 12765570287405265141786) (lf 7674737328758622568468) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178773))) (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 1117010363385823272) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439491) (lf 9150612001129799385178) (lf 120410416439491) (lf 120410416439491)) (node (lf 15369543845) (lf 12349390886) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473609) (lf 1105931) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 112163608428616) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 7305604282303086018568) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485287) (lf 114362497499206) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14563860617) (lf 16107044875) (lf 14563860617) (lf 14563860617)) (node (lf 11946770586) (lf 139654083887216) (lf 11946770586) (lf 11946770586)) (node (lf 135804116066455) (lf 7674737322161552801800) (lf 135804116066455) (lf 135804116066455)) (lf 206716307161176)) (node (node (lf 12819095707) (lf 125354795368476) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 8855392030659290234956) (lf 125908377247941) (lf 125908377247941)) (node (lf 105784551419033653416149022) (lf 7969786155846221561878) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211553))) (node (node (node (lf 352267) (lf 3375461) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 125355869110316) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920055308) (lf 8855491120846208843872) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1108012517094375590) (lf 118758665027626) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1204243) (lf 1105960) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 126457528238156) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933395) (lf 87970057289736) (lf 5704933395) (lf 5704933395)) (node (lf 202317723713584) (lf 122060286967896) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 972878685320429704) (lf 963880280480464968) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12819292319) (lf 9150548930943806783542) (lf 12819292319) (lf 12819292319)) (node (lf 66526426865737) (lf 6125057699778824273932) (lf 66526426865737) (lf 66526426865737)) (lf 140204243271902)) (node (node (lf 10805829789) (lf 7896161312436369653788) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 8855491109851092566092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699579599) (lf 7305703371390492999706) (lf 140202699579599) (lf 140202699579599)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 9150548916650155622428) (lf 10805813393) (lf 10805813393)) (node (lf 127008023044291) (lf 8043744303011894837332) (lf 127008023044291) (lf 127008023044291)) (node (lf 9371954918371161129118) (lf 91270202834976) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1663115) (lf 3539301) (lf 1663115) (lf 1663115)) (node (lf 10994466657705893576714) (lf 139649520484396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027432133) (lf 8855473108646722584676) (lf 14027432133) (lf 14027432133)) (node (lf 61030076604459) (lf 12349472816) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3422773267) (lf 126452897726504) (lf 3422773267) (lf 3422773267)) (node (lf 16174686381) (lf 117661971955796) (lf 16174686381) (lf 16174686381)) (node (lf 14430150867) (lf 7305649318299359805448) (lf 14430150867) (lf 14430150867)) (lf 16175194289)) (node (node (lf 10671595675) (lf 981896878281670732) (lf 10671595675) (lf 10671595675)) (node (lf 12819308721) (lf 8855446061760190873654) (lf 12819308721) (lf 12819308721)) (node (lf 119311441764553) (lf 7305658327697637818380) (lf 119311441764553) (lf 119311441764553)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 14227767336) (lf 3422904355) (lf 3422904355)) (node (lf 48933166948361) (lf 9371972926716181774420) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709958062240) (lf 7969741127546529169444) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7527046286980775231620) (lf 3441009) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3020251149) (lf 8634031084182186917932) (lf 3020251149) (lf 3020251149)) (node (lf 14027448523) (lf 6493884492663606050824) (lf 14027448523) (lf 14027448523)) (node (lf 1925325) (lf 936857586492899398) (lf 1925325) (lf 1925325))) (node (node (lf 14295408787) (lf 13422911560) (lf 14295408787) (lf 14295408787)) (node (lf 11437260579116744491030) (lf 139652339056726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311307530437) (lf 6494019600652427411464) (lf 119311307530437) (lf 119311307530437)) (lf 1728691)) (node (node (lf 2214830101) (lf 1035951068658057312) (lf 2214830101) (lf 2214830101)) (node (lf 13624729795) (lf 8855392028460266979400) (lf 13624729795) (lf 13624729795)) (node (lf 15101272265) (lf 8191291194421656813580) (lf 15101272265) (lf 15101272265)) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 954875276826345512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972891882211803272) (lf 8634103164865969160278) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15504007331) (lf 111061680865316) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 112162400469046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 6051207670890045292552) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 108864805060676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282224791) (lf 15301640199) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 131956697071716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 999900281473581064) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16712130743)) (node (node (lf 2080595991) (lf 8412490002516081475612) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150469) (lf 8855464086054305038408) (lf 55530505150469) (lf 55530505150469)) (node (lf 122060489244826) (lf 114359142055956) (lf 122060489244826) (lf 122060489244826)) (lf 3162391))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 1117015860944044072) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634058124478226456714) (lf 9150666044325327929434) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13208400242012121219142) (lf 7969930279830390702118) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9731940489) (lf 10470088732) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (node (lf 132505178546321) (lf 6051252706886319079432) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773452495) (lf 130855172161606) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12416360585) (lf 16644137080) (lf 12416360585) (lf 12416360585)) (node (lf 69823216672799) (lf 8855337975369133785142) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076798002144061472918) (lf 7969903241739952013320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16711876792)) (node (node (lf 8191210140627843104918) (lf 139648446742556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 8265123241897275113548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202833862875) (lf 7674737329858134196246) (lf 140202833862875) (lf 140202833862875)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 9150593952646429409308) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466154191170060422) (lf 8855401042256591503444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690018385) (lf 107762877497376) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 8265042159511796252716) (lf 11611234467) (lf 11611234467)) (node (lf 936861435992506508) (lf 9150666049822886068324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1630363545428901930) (lf 7674737344151785357360) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013707411) (lf 11543085063) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 126458065109076) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 8781388844198808289288) (lf 14698602707) (lf 14698602707)) (lf 974947)) (node (node (lf 14698127515) (lf 963886877550231636) (lf 14698127515) (lf 14698127515)) (node (lf 104465954111648) (lf 9371981917422762115126) (lf 104465954111648) (lf 104465954111648)) (node (lf 136904298930391) (lf 93467883945996) (lf 136904298930391) (lf 136904298930391)) (lf 3285391))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 15301640232) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 9150666041026793046100) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859683) (lf 828759099465662500) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (node (lf 3020201997) (lf 8412679162496524402732) (lf 3020201997) (lf 3020201997)) (node (lf 13893198023) (lf 7969624018563054534664) (lf 13893198023) (lf 13893198023)) (node (lf 1974445) (lf 13557497930) (lf 1974445) (lf 1974445))) (node (node (lf 14295408773) (lf 14228185172) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 128657491050586) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118761551708308) (lf 828759097586614280) (lf 118761551708308) (lf 118761551708308)) (lf 8121147495)) (node (node (lf 88521223397517) (lf 1144039658134208519) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 8634040106774604464200) (lf 15235375299) (lf 15235375299)) (node (lf 1794139) (lf 122055186694156) (lf 1794139) (lf 1794139)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 125355399856260) (lf 963886874261880872) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979639883) (lf 9150639020528540401750) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876069) (lf 122056797306916) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574581133446) (lf 3383707) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 123157516910646) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192721) (lf 7674521149379438624776) (lf 62128917192721) (lf 62128917192721)) (node (lf 110620845065368920025317422) (lf 114362363281476) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805764245) (lf 15435874315) (lf 10805764245) (lf 10805764245)) (node (lf 2039993) (lf 131956831289446) (lf 2039993) (lf 2039993)) (node (lf 135804653084887) (lf 7674701293364533772296) (lf 135804653084887) (lf 135804653084887)) (lf 16577781975)) (node (node (lf 6375596055) (lf 100066027552796) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 9150639012831959007304) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690034775) (lf 84672461881366) (lf 53332690034775) (lf 53332690034775)) (lf 3326231))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 100067101294636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 8634103170363527299168) (lf 44535388921925) (lf 44535388921925)) (node (lf 127008828350631) (lf 122056931524646) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715081) (lf 963856091224653852) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (node (lf 8855378520966094717072) (lf 7010483398720960593928) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8855513644349823500462) (lf 8191327257303536304202) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14563942537) (lf 900819985864507399) (lf 14563942537) (lf 14563942537)) (node (lf 1564847) (lf 9150539923744552026166) (lf 1564847) (lf 1564847)) (node (lf 48934106603593) (lf 114358336749576) (lf 48934106603593) (lf 48934106603593)) (lf 1720444884563640382)) (node (node (lf 1297054836638056464) (lf 7822320292945868685340) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 123710025162911) (lf 7969930271034297679894) (lf 123710025162911) (lf 123710025162911)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3309885) (lf 1335429) (lf 1335429)) (node (lf 1843361) (lf 963864884028997672) (lf 1843361) (lf 1843361)) (node (lf 44535120453701) (lf 9150566961834990714964) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457315920) (lf 7969903254934091546656) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293082253) (lf 3457387) (lf 95118293082253) (lf 95118293082253)) (node (lf 15771984035) (lf 9371846803936382615596) (lf 15771984035) (lf 15771984035)) (node (lf 6376005711) (lf 9150666050922397696102) (lf 6376005711) (lf 6376005711)) (node (lf 15772442795) (lf 118759067680816) (lf 15772442795) (lf 15772442795))) (node (node (lf 12013756563) (lf 954857688331354156) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 139652204838996) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7231871349203642138632) (lf 14698569875) (lf 14698569875)) (lf 811059)) (node (node (lf 1286173) (lf 1117009264881107028) (lf 1286173) (lf 1286173)) (node (lf 12349472928) (lf 7896125307828606435400) (lf 12349472928) (lf 12349472928)) (node (lf 16711885015) (lf 936849886958714892) (lf 16711885015) (lf 16711885015)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3490121) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 16643981352) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013061) (lf 8486484176279750525014) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778806307) (lf 96768029491236) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 8855446056262632734764) (lf 11879686315) (lf 11879686315)) (node (lf 16040714439) (lf 6124985639985762959368) (lf 16040714439) (lf 16040714439)) (node (lf 1080992568731861164) (lf 14497022040) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 30238650327059) (lf 14362001419) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642841255) (lf 125359358771296) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 7453277314084833198088) (lf 1761367) (lf 1761367)) (lf 8523800663)) (node (node (lf 87971467575436) (lf 1117024658043895920) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530236715075) (lf 8412697192288196706376) (lf 55530236715075) (lf 55530236715075)) (node (lf 1558297154224275482) (lf 12349243412) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (node (lf 25841275035683) (lf 1144030862041055272) (lf 25841275035683) (lf 25841275035683)) (node (lf 99740291233317385788735498) (lf 8855446081551400173658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 195719848296484) (lf 96768163708966) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 3288473613) (lf 3506559) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 6051225685288554807304) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 7969903275824812474438) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805764233) (lf 15704612970) (lf 10805764233) (lf 10805764233)) (node (lf 12752142506) (lf 136355146301546) (lf 12752142506) (lf 12752142506)) (node (lf 135804653068487) (lf 8191237149027105013768) (lf 135804653068487) (lf 135804653068487)) (lf 2039929)) (node (node (lf 12819112095) (lf 117658213859356) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 8043735291414593568844) (lf 117111747322053) (lf 117111747322053)) (node (lf 69825498701903) (lf 90170020102166) (lf 69825498701903) (lf 69825498701903)) (lf 3277083))) (node (node (node (lf 900799099506311300) (lf 3440993) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663461) (lf 117659287601196) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104516) (lf 8855473106447699329120) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1108016365720846534) (lf 12349423658) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027071633) (lf 1144000076588236828) (lf 14027071633) (lf 14027071633)) (node (lf 62125695639569) (lf 119860458373196) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728595) (lf 7674566185375712411656) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 122059750096976) (lf 1974385) (lf 1974385))) (node (node (lf 972865490509791368) (lf 1080963975187660854) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 17114325175) (lf 8486466144289054965814) (lf 17114325175) (lf 17114325175)) (node (lf 66526426882121) (lf 122054918258696) (lf 66526426882121) (lf 66526426882121)) (lf 140204310388959)) (node (node (lf 1297089471455674384) (lf 8486421093999130017820) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 56630687899719) (lf 9150611993433217990732) (lf 56630687899719) (lf 56630687899719)) (node (lf 140202699612375) (lf 122055857782806) (lf 140202699612375) (lf 140202699612375)) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3309887) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 1116987273641295912) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 9371954912317672259668) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025179345) (lf 118757993938976) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288703019) (lf 9371864818334892130348) (lf 3288703019) (lf 3288703019)) (node (lf 7449731147) (lf 9372063014101892137072) (lf 7449731147) (lf 7449731147)) (node (lf 131407411765419) (lf 891820490707484740) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190509587) (lf 12214919222) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 126458199326806) (lf 1499191) (lf 1499191)) (node (lf 1531272257522516036) (lf 7969741112153366380552) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023635)) (node (node (lf 15944730714125) (lf 1080981567642140758) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 9150503904843137646664) (lf 13356277955) (lf 13356277955)) (node (lf 136903762026697) (lf 7969885229540465754124) (lf 136903762026697) (lf 136903762026697)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969251) (lf 918844280247222312) (lf 55528088969251) (lf 55528088969251)) (node (lf 7969930299079227113608) (lf 8486511197877514797142) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369789635) (lf 7231979450987862016036) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433739) (lf 3449251) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 9371981911925203976236) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 7305577260705321746440) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929871) (lf 7969930293024530235454) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10256777044239291965446) (lf 15033171975) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 136354475212896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 882806691161735176) (lf 47834326425623) (lf 47834326425623)) (lf 7986667575)) (node (node (lf 2214846491) (lf 94568469331996) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 9150593976835685220424) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066907) (lf 7969885233938512265236) (lf 122610245066907) (lf 122610245066907)) (lf 3195157))) (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 1008926169741606952) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314800843) (lf 9371972930014716657754) (lf 129207314800843) (lf 129207314800843)) (node (lf 125909249589412) (lf 7674737338654227218470) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5435957257) (lf 112159246352395) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 116561655005256) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 7453178234893030866952) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994831) (lf 8781587036667273412678) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14564139159) (lf 16107266160) (lf 14564139159) (lf 14564139159)) (node (lf 368669) (lf 139654620758136) (lf 368669) (lf 368669)) (node (lf 9076798002144061571270) (lf 7969885227341442498568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 25233924184)) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 9150539935839179931724) (lf 117111747289221) (lf 117111747289221)) (node (lf 105785658228184424395685918) (lf 891813891356016662) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244321))) (node (node (node (lf 614411) (lf 3391845) (lf 614411) (lf 614411)) (node (lf 1333091880732508196) (lf 126455380754476) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082885) (lf 9150666047623862812768) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108016365720617126) (lf 130853293113386) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1543675923) (lf 327691) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 128656551526476) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 6272631650169745866760) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792661942320) (lf 130856380121176) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 972878685320413320) (lf 1026930675263766600) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 17114325175) (lf 8265123229802647207990) (lf 17114325175) (lf 17114325175)) (node (lf 66526963769417) (lf 7231862344203410636812) (lf 66526963769417) (lf 66526963769417)) (lf 140204243271870)) (node (node (lf 123705863954589) (lf 8265096193911231774748) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768159698950) (lf 9150639015030982262860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699579551) (lf 12349292570) (lf 140202699579551) (lf 140202699579551)) (lf 3375405))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 1319069) (lf 8412697168098940895260) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 8265105231896812109908) (lf 127008023109831) (lf 127008023109831)) (node (lf 9371954918370892693662) (lf 96767761055776) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 10994736874783114616842) (lf 9371765739143089799212) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 114912724033677) (lf 9371981942711529554020) (lf 114912724033677) (lf 114912724033677)) (node (lf 58830516477995) (lf 7305793455477668479024) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 82814444134824463330082835) (lf 136347495235591) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030833297) (lf 119860995244116) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 7674584199774221926408) (lf 14698586323) (lf 14698586323)) (lf 132507191877809)) (node (node (lf 120407194837147) (lf 1008918475777507404) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308705) (lf 9150593966940080570422) (lf 12819308705) (lf 12819308705)) (node (lf 136903762043093) (lf 7674593209172499939340) (lf 136903762043093) (lf 136903762043093)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 14362001448) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 9371981933915436531796) (lf 48933703852041) (lf 48933703852041)) (node (lf 123709957996704) (lf 91270471270436) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 253969) (lf 3457393) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 9150539918246993887276) (lf 3288703013) (lf 3288703013)) (node (lf 14027448519) (lf 7010393326728413020168) (lf 14027448519) (lf 14027448519)) (node (lf 1925293) (lf 972886383511928902) (lf 1925293) (lf 1925293))) (node (node (lf 117108525670547) (lf 13690830855) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 123159932829786) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 7305676339897124077576) (lf 117112149942421) (lf 117112149942421)) (lf 135255098540210)) (node (node (lf 2214830093) (lf 1080987064931844192) (lf 2214830093) (lf 2214830093)) (node (lf 14161600707) (lf 9150539933640156676168) (lf 14161600707) (lf 14161600707)) (node (lf 16711950553) (lf 114358605185036) (lf 16711950553) (lf 16711950553)) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 94569074278532) (lf 1008918473160097832) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 8855464093750886432854) (lf 1663051) (lf 1663051)) (node (lf 15772442819) (lf 7969930278730879074340) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418129) (lf 6493929528659879837704) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574767) (lf 111063828348996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429708439) (lf 15301927012) (lf 14429708439) (lf 14429708439)) (node (lf 1515703) (lf 136354743648356) (lf 1515703) (lf 1515703)) (node (lf 122610110882003) (lf 12349145096) (lf 122610110882003) (lf 122610110882003)) (lf 17114783975)) (node (node (lf 4228112411) (lf 8633850931400998748188) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 9150611991234194735176) (lf 55531042021381) (lf 55531042021381)) (node (lf 122060489179290) (lf 118757188632596) (lf 122060489179290) (lf 122060489179290)) (lf 3211543))) (node (node (node (lf 1368199) (lf 3473755) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 1117018059967332392) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 9372026973210245202010) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13208400242012121219110) (lf 114360350015526) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10805715085) (lf 10469212171) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 6125039683181291503624) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452463) (lf 7969930299621600002122) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14563844233) (lf 17046683655) (lf 14563844233) (lf 14563844233)) (node (lf 1432179319744348190) (lf 9150485880549023481910) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 9076798001593970114710) (lf 111059801817096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089087)) (node (node (lf 1318945) (lf 7527091322972686172188) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 8412697194487219961932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025195679) (lf 7969885235038023893014) (lf 123710025195679) (lf 123710025195679)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 11543085096) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489772093574) (lf 9150548947436481200212) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 53332690018337) (lf 7674737335355692335136) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000833945388945089052676) (lf 3359083) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772000427) (lf 8412616112101741101100) (lf 15772000427) (lf 15772000427)) (node (lf 1695823) (lf 9372026978707803340900) (lf 1695823) (lf 1695823)) (node (lf 1630361895557480490) (lf 7969885249331675054128) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161191059) (lf 11543085067) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 128657088397396) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 6494001586253917896712) (lf 14430134467) (lf 14430134467)) (lf 974931)) (node (node (lf 14698143899) (lf 1008922873824018516) (lf 14698143899) (lf 14698143899)) (node (lf 12752191664) (lf 9150639002936354357302) (lf 12752191664) (lf 12752191664)) (node (lf 15101272279) (lf 828759097855049740) (lf 15101272279) (lf 15101272279)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3260743) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 15435874344) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 9372026969911710318676) (lf 110514274869385) (lf 110514274869385)) (node (lf 6913040483) (lf 7231916400593078714404) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 8855419034664868462636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 8190984947447971807240) (lf 14966972619) (lf 14966972619)) (node (lf 1876173) (lf 972891881070067792) (lf 1876173) (lf 1876173))) (node (node (lf 117108525670533) (lf 14227767307) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 131956025983066) (lf 101717107957927) (lf 101717107957927)) (node (lf 972894631594852500) (lf 7010555456314998652936) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121147479)) (node (node (lf 88521223348365) (lf 1080990363466727526) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 8855401035659521736776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909905995) (lf 90169885884436) (lf 52232909905995) (lf 52232909905995)) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 1008922871206674472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 9372062999808240975958) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 195719848542276) (lf 130852890460196) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 7969669054559328321544) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 110621361578709332567638062) (lf 118760409858116) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10134659209) (lf 15704342535) (lf 10134659209) (lf 10134659209)) (node (lf 12819259547) (lf 136354877866086) (lf 12819259547) (lf 12819259547)) (node (lf 135804250415303) (lf 8191210127429340741640) (lf 135804250415303) (lf 135804250415303)) (lf 16577781943)) (node (node (lf 6375858207) (lf 109961632350236) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 9150666034429723279432) (lf 125907571876035) (lf 125907571876035)) (node (lf 69825498701915) (lf 87970996813846) (lf 69825498701915) (lf 69825498701915)) (lf 3162395))) (node (node (node (lf 9731907717) (lf 3342687) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 8855464099248444571744) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 130853024677926) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 1008892087498440732) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 139651399532616) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 7231844327605877866504) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372026984762365821102) (lf 118760812511306) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14564139169) (lf 900819985864507403) (lf 14564139169) (lf 14564139169)) (node (lf 1564831) (lf 8043744286519220420662) (lf 1564831) (lf 1564831)) (node (lf 66526426882133) (lf 8781587002582412951560) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884563509310)) (node (node (lf 10625756950164884652048) (lf 9150485866255372320796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47833655337027) (lf 9150593979034708475980) (lf 47833655337027) (lf 47833655337027)) (node (lf 140202833862863) (lf 114359276273686) (lf 140202833862863) (lf 140202833862863)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 1008900880973791272) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964805) (lf 8412724220483030745172) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401457315872) (lf 8191264183819008819232) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112710479126669) (lf 3506539) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 8412634126500250615852) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 9372063008604333998182) (lf 7449747535) (lf 7449747535)) (node (lf 15772246187) (lf 122057602613296) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161240211) (lf 1026915282369413164) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 119861129461846) (lf 12282388627) (lf 12282388627)) (node (lf 8043744303020015894674) (lf 7305658325498614562824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 679987)) (node (node (lf 18143888236565) (lf 1144030862913814612) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 8412634141893413404744) (lf 4765294659) (lf 4765294659)) (node (lf 123709622493385) (lf 12349177868) (lf 123709622493385) (lf 123709622493385)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 17046683688) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 8855419057754612645974) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181492323) (lf 882806693040783396) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 9371954890327439704108) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 828743704423596040) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 14899675230) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984211) (lf 14630469639) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 126458870415456) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 7674638242969750470664) (lf 52232775721031) (lf 52232775721031)) (lf 8523800631)) (node (node (lf 86321998758028) (lf 10469310492) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412128323) (lf 8634058121173113978952) (lf 46734412128323) (lf 46734412128323)) (node (lf 1558297154224209946) (lf 7969876226739257507860) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239321546787) (lf 981902372551442472) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416455883) (lf 8486529214475047567450) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369789637) (lf 891813892429758502) (lf 15369789637) (lf 15369789637))) (node (node (lf 5435957261) (lf 85770966892555) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 6272586614173472079880) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 111063962566726) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14563942551) (lf 16107044871) (lf 14563942551) (lf 14563942551)) (node (lf 12752142490) (lf 139653681234026) (lf 12752142490) (lf 12752142490)) (node (lf 122609976533143) (lf 107761266884616) (lf 122609976533143) (lf 122609976533143)) (lf 206716307161176)) (node (node (lf 14966595743) (lf 119857237147676) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 8265096220299510841420) (lf 125908377215173) (lf 125908377215173)) (node (lf 69825498701855) (lf 7305658333195195957270) (lf 69825498701855) (lf 69825498701855)) (lf 3293467))) (node (node (node (lf 106507) (lf 3490145) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 119858310889516) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104460) (lf 9150621011627589025888) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1108016365720846502) (lf 107763548586026) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027202705) (lf 94567060045864) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 123158993305676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 7969714090555602108424) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 8781650092559614853200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878685320429716) (lf 918844280247222279) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 17114325167) (lf 8634040096878999814198) (lf 17114325167) (lf 17114325167)) (node (lf 53332287332425) (lf 130851011411976) (lf 53332287332425) (lf 53332287332425)) (lf 140204310257855)) (node (node (lf 1297089471455658000) (lf 8633995046589074866204) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 56630687883331) (lf 9371972922318135263308) (lf 56630687883331) (lf 56630687883331)) (node (lf 140202699612367) (lf 7305649328194964455450) (lf 140202699612367) (lf 140202699612367)) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 12214255656) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 8634103163766457532500) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025113761) (lf 122056528871456) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7526974222789667537028) (lf 3342703) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 7896161321232462676012) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 5534653800828964536328) (lf 6375989319) (lf 6375989319)) (node (lf 1071985919098699946) (lf 936856486981271620) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1243008891726479364) (lf 12214255627) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 34638307680279) (lf 128657222615126) (lf 34638307680279) (lf 34638307680279)) (node (lf 1531272257522515988) (lf 8191102041038283653128) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2023603)) (node (node (lf 1946378261) (lf 1117010364392734806) (lf 1946378261) (lf 1946378261)) (node (lf 13624713411) (lf 7896161336625625464904) (lf 13624713411) (lf 13624713411)) (node (lf 14564368585) (lf 8191246158425383026700) (lf 14564368585) (lf 14564368585)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 55528357437477) (lf 954873077803057192) (lf 55528357437477) (lf 55528357437477)) (node (lf 936859236700815496) (lf 8855446079352376918102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15369789603) (lf 8191237164420267802660) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695883) (lf 3473785) (lf 1695883) (lf 1695883)) (node (lf 11879686309) (lf 8855491092258906521644) (lf 11879686309) (lf 11879686309)) (node (lf 62128917192783) (lf 7674512142180183867400) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929839) (lf 118760007204926) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84023517546408279781031942) (lf 15033491552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 139653010145376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 891813890416492552) (lf 52232641372183) (lf 52232641372183)) (lf 17114800375)) (node (node (lf 2214846487) (lf 7527046286976412385308) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 9371954905720602493000) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245001371) (lf 108861583835156) (lf 122610245001371) (lf 122610245001371)) (lf 3227925))) (node (node (node (lf 319495) (lf 3227993) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 1026940568519524392) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314768067) (lf 8855473103149164445786) (lf 129207314768067) (lf 129207314768067)) (node (lf 1892455) (lf 7969885243834116915238) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 117656804573195) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 7969687068957837836296) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411994799) (lf 8191327255104513048646) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805747849) (lf 16643981319) (lf 10805747849) (lf 10805747849)) (node (lf 21206761500) (lf 7822320307239519846454) (lf 21206761500) (lf 21206761500)) (node (lf 8191327264458147414166) (lf 8191246156226359771144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712122584)) (node (node (lf 12819095703) (lf 128653330300956) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 8043744298613848326220) (lf 125908377182341) (lf 125908377182341)) (node (lf 105785658223678075989245982) (lf 972878684648833046) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277089))) (node (node (node (lf 1155211) (lf 3424613) (lf 1155211) (lf 1155211)) (node (lf 1333088032240467976) (lf 128654404042796) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082829) (lf 9372026976508780085344) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870067985174806694) (lf 891813893100847152) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 116557292929064) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 131955086458956) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151171) (lf 6493992579054663139336) (lf 5839151171) (lf 5839151171)) (lf 1657386792661942320)) (node (node (lf 1269787) (lf 1117002667811340360) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 8412697182392592056374) (lf 17114325167) (lf 17114325167)) (node (lf 12691792317210438565960) (lf 7674584201973245181964) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140204243140798)) (node (node (lf 1319071) (lf 8412670146501176623132) (lf 1319071) (lf 1319071)) (node (lf 118210990497987) (lf 9150666036628746534988) (lf 118210990497987) (lf 118210990497987)) (node (lf 9371954918371161194702) (lf 8191246166121964421146) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p30408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21164548844906722a44194881915222023dcc8cd0f7121be466888e90db2334443481f903e227a435c81f10dd212e40f884a904f207c413479190da1e42411c86d11391fa643687e8902b226c43547df91361f7a3c3c8c70f0d204e46388228fcb231c3f2471991661c623dcc8ad0e310d7e409835e8f2320541af41078f72041a006c79100191e2e3c5800c8f131e2400647878f0e00323c2c7850019409e0de90269fa7019c7e94f918e823e427a9c0831ea53d3e0418f4e9e2f01a478b4461810a1182052c07f0149028603f80a084d7019c1354463810a118a233c08508cd09ce033827284df019c137426d80ce09b2138c06704e10a5e0418296881701a4205414b80ca052a04fc07f013d027603f809c814701fc051407580c601d261fc081187d064e0408192881b01a4206440f80d2103a204c069081140be3a0875e9e5f0e94797502d808e3c7a782c0671e0940ae3ee81eca0530a64123502780f203fc0cb8180a04b191c0154fb981b63ee2811c591100f1d0c3af47f5900e1fd2793c61f1e4d10460348410a0431f2440c501f8c0a181c80ec50d0b912076436881c907b207c41e501b8f461f3e46287cea03301dc06a82a90072023280bc0fd0271405601383e8a02702040ee9002a023074c066500f828e158a806c4030ac5402e17386f2a013018c02380748f6712cc33f40af8f6602ba803c58f0c5540162d2862aa00703dc800c4a901993ffe08f87c191361f027fec3230f193fee414879a9fdf0e6c7f74ff9905620e646388389fef020c16d80cc88cb02142324307860e0332406c0af101a04ea234c08508d13fd610a83929fe712a43044849805e0242268c84909a11ede3db80ae9fe3016c09d4fef8d0a11523d6c7ad015d22be46488af0e313fb602d8277006601aa7f5c76906d1206e44d881a9fd31f243e94fa7801a02bc7d387868ff721b43fd4825916a2092418c81f10610ade02682b71fcf08a412347af8f5e02ba7f2cfbb03d93f8e11383309f7b01447de4fe189fa17342da4fdf89f21472142c07b05093f767e6827d0fe222fa7edc05b01b206fc0f681390f921f727ecc84b103e1eaa7ebc20703653f5610a862a9fa70b7413547f191521fc27e8c16107253f3e0a683908f2b1e5442a44f389e6185a7e6c72b0eb13f2e46788639192218a7e4c6b70ced3f1e30b84f30eb522ee45e88ba8f6b1ed4057484f9192213a7e2c20f07253f0e39a85d30edd232e46688cb1f113f0625580cc9f7f12dc3024fb181ca3ec27dec227048d1fbe45a87ee9f771f743cfc8b50f3d3ee602f82791f7104fe02e80af101a04fa7dcc03100d51e9646387a49f6f3c2443d4fa18e323e8443d4fb5918e1fd27d9c20f07293ec603f804301391ec63d880ae905b22d44164faf895e1822403c8c7100d3eb604284a501993eae40680ae8f1b1e3405747c9916a1f22406c7c9116a1ec23c6c78d0f651e3e3c7880c9f531b2453e47c5918a1f12198c2e900ce0cc413547d591361f523e5c42b07c91e363c687cb02711fae46287ea8fa3231c3e84829918a20a27d3c8c70f5d3e963ec81ee914f037c0f680af114e1f627d1c1ed023e1f6c3dec8c70f793e8646688ac9e5b02147964891919e094646488908493092400a8250900b0bdc0578805114f23143d647938f26229a7cfc72b0f321db27cec0170052091a21bc049086d3c2e3958f0a9f3715a43ad4f998daa1df27cbc751068e052418a833e9f2b15f42648f4890230f5429547978f2e20427c9c23104661c9a7c8c59d0ebd3e3e42a875b0f2b1e5446047998f32232a7c6c14906813e2e39687569f131cac3b747998f3222dc3ad4f87899218527c2c73907ea15027c1c72b0eb53e06116802a9eff185c27b887510a2147a7bec7370edd203e466880e9ef7185442788c910e53de61028f77825606ca7bac5050b123dce095852c9ee313e428f4f6f8e8616543af48b191621c62428c8bd10a13db639f877c9ed717bc7ac4f69870a1c2a7b3c84d10c323344304f6590c2233445b4f63842e03327b0c20f0c553d7e2a0884d10af233442b4f5d86ae0d6418c82969eb70e4c7acc309060203327abc025004e192a7aac097041a06d27a9c23705ce0a5a7a8c20b012e06d27a7c2e3052d3d363b58f4b8df2232c46688a09e931d5c7a3c61509e722ec45e887489d313a405c84f29e8b15b47a1c4f70a393d06009802707c53cfe115822906b53cf61ab835b010608a417282969e770dc41ab4565874a159279cc085095a0e942344817918a205a79bc41b1ac13cd6034840b0e9a1022417c82f1e67226c3e54f31817e0314015422d845608b43934f2f80d212b42044f2d895e11a2795c4b701993ca638d87210ac13c9e2548f2583ae1802791c5cf0c313c8639f87629e3f018c07780749e3b0b843784565810a12b4230455f8aca1c742af4f1b8ac2157c3a686029e3302141cf8f188c07129c034842b073a102a2ffc603019217fa21bc06301e210dc03a4f1988fa12942304f17894e10cc2044f1588961a32789c7590ca23c4645c887d919221f2787c44b0b713c3626b84e301993c2e3ac876d116e3c2646688ca987f045c0c94c199e1230642b78c3e9e1315cc2bc8c0c9e0f1cc43ad450b8a12142c0154f05845e0b8c1394f038b9a13f42d94f0184b609f25f7c4c309922fba77fc3f50851) (ReplayFast.packedGroup 6 0x18c4328517d88961a228bdc44b0b6545e62c38806a2ef021404091758a0e17228b9c5cb0b69230e008879780420932194c73106521d6c3cb88c2a05b40b41ca517190aa45be4608f06a2db17ac312516b8b9e16d28b4c085010240728b3c2070721459603f808122c708240da516185de1bf28afc0bd01620c2a2cac7430b2a1d8a8aec2e3045e09b2522c04f014128fe5288a45077e28fa11ac235046e1c9a8adc727046e0d6a3dac07b058e1ed222ac49907360ff47fc8454a2b303dc277515780be086c3c24eed80fa126c3d64ca181aa037c6504d6b8c1e184c6b54e178096455270ace171dda184470a4e178c1a184c70b515581d20acc05051538e661db28a8c0f3229f0754066514d81e6075c066514b85b60a5c8a4c6a10615451e6cb80371b69232e46588b6a28b18c4789514389f216d28a0c655227f3c443ac432d80ca0cb24c4c50d217d194e318865292fb44b4066808106b525e64be8979078226224bec3c3077a25f289ed09f0d1544ee37d91398f2622fa89bcfcb0b6944d634f86a508c144ce41e800c865b01a42af4325864a1c441965131838a040c0c04fe9807e3fa2897c6850d9d44b604182e50199362613c8d88a2570ba413551298f0e1e72406c05d1019449e02a802aa24b02e405b87790ddd1fd616382f70fea0a12891c0cb017209b400a8074a2430764088814aa23f152c87ac4b3081d3eae25690f4827b06fc7d5813ca17b42f430a511d86c20a0c1aa511b90d22354433888d0d761a2488cc70d0ed5445e16080e9014144561b5831306a9444e04d81b8a223189431385a509d944368868394a2170d34885510f869a16843b250f3842a43ca886d04d0c55442e2d387649eff15ac7bf51098c5e1942883c4f70ad6147a882c86d10f543fe27b90fea20715ac2e98fc30c2e440643b88d4a1ff15ac7e1851f10a2234287ec5a70c4943ee35d876ca1f3141c40850f78a0e14aa87ac3a5081543ce3158625072a41341c850c98c9e217c44943eba19211e21f0c3e1002e0faa878c0eb014143be2e78616a1db141c29650eb91723e0a874c84f10fa193c389851ca1cf13dc427851ca1cb141c29850e3831a06da870c84110e5437e3a8833ea1bb0f5c86dc5050a5d43661eb8532a1af138431550d58b961daa869c88d0d1d4346282852ca19f1d440a4833ea19b1aec34650cb841e0e42864c86f107d431e42785d3218b21cc30a50c38b9e16da860c8b90eb542fe0c685c4a17b21cc43a884f1176147c387875aa1770ec432750b9825e14c285bc63f0c7a00aa183c5070b850bfe17f8306a16b1b64066420d841a07f406650b391763c1a858c3710f0142be1828392a15b0dc43bf50ab82d206ca854c84510cd429e1148296a14b01f403b909ca1471adc84950a180fa01ec847509f9176224a84ec4c508ed426e0f38392a1331ddc1ab50979fc2425643288bb0eb5424e1b8877ca12312a427380cca11f18c4347508d89f216e2845c07d093a1eb2844c07f01ce0332843c013048d42160f690430119420e028824ca003075c07a9000a10300dc02e80d31d1222747fdc7c50f453a260d1808c903b1ed440e836687f700d420c83fb1ff601b2743ce891d1e10947434e898832107c744507f85c21c1c25586eca0fb02042f785e5019a006c0c9507b8be641e628685c2a0ef16f461f4fef817202dc7f786410ddd41d63a4877ca0e716943145071811a410c0f7506f83960c8c09c506d8a1a17842e1506b873a155c81e50698616409606584ec8c93192481250678c961c9a832c411087d418e2f5862287530ea41d38726a0c3129c205505f8a0a14aa462c2c11189417636b877aa0b713e42d9505985c21df282bc4b3082141563a485eb0efd3e963e28fa4a02301948085053838e0602828c31306b5413e1b780cca09b0b7c0f190029e57078c795504b8b0a14144085049872e0fe2823c109029541160f7808f20871e943ed503b896e40ea795c2ed1e5541063df87a6a07f3eec0f7503d8966102281dc7791fdd40e6239808ea06f0f94014824ca06b129c20450338c2607ba818c13b1e661e2a80bc4a709d53fc601483e489a31eb42684fef85da1bc27f4c51b02413cde79f8246919b04ec7f481828f831f043c548c9873a1042463c39707f5231624480a0917b1d243bd48b590b61c623e7c7a30f9e0602459c0eb090e0282458c3a307421c9a245c04d0586122c05048ad8e9217ac3bd48a990ee18521a1c4f9077a147219dc33b0e3e0d0a3fcc7f910360d9a17dc2cb05f5227e03e8fee913b06fc80b489b837e3fc2424c077109122560288246911f109c79b406b80b601aa036c05b00d9060603c8180812301dc048428980f60a220c1c07903050fee03083fa811b01dc046445180fa11421fcc06107f10ff603083fc84c7017c131426180be098209dc05d027504f602e813c8273017409c444f80fa113a229c07d08a5023e03b808e9117131423a445580fa1152143c07b050d21fe45e88b090f322f44454859917a216242fc8bd10fd041e46481069083232442047ff91921ffa3c4c8b50f1120de45a885e8fcf22d43f347bf916a1efa3d6c8c50f591e1646287849043231441b48039042200a3f9c8210fe521de43c887690d321e4434485b90f2216a42ac87910a9211e43c8846906b21e441a488d91522252443c8a91119)) (q (ReplayFast.packedGroup 6 0x1b46660841b197d0c863058321242a182c90186d10642018c6a381690642262e0318d7292131c8438d856291ff47e469048dd906a2302424c1691a811b462be896086430af4190841300d2480476d4321883e104c19086d102d20af49008ef08da30af420992011b8919f60348dbe8cf319f438d8678864336d41908163057a104c36892011d5d1b4603482bd0826107c9008ea48a4b3ad420f8eaa86430194031817b0642104c90180690b5614a427fcea308323aaa265cea508323a7a190c569057a16247588413018a02cc278832100ce396c13c87091d090c8615e9203121242f447f42bd80d2264c755899300d2019415e86d11bd10af64c984ff00d236fc15e84132406132c2608993064221242d5851902de108c06080b300d2006c007803101fa1b447088ec3037e149439c8d9f11ba06540cb809f1bfe1204471c5c3032523760188121119b1efc815473983464102368c321057a104c90184c90982264c27f88490b56108c21380c50182180428385310e720f6c3684739803e003c39c83e49093109c0348ee0903f1d743ca8f448e231c5c38885408e731abc354898a8da31aac4d989b5135618c48ed875c857b0c844c984c1099613fc29a842700d2019c032800f003a398c6f58ee11b7e05bc07e8e1311361f1c79987a50f423fb47dc8e431d22091c14c82bd10923682367c72b0ed513fe1908427132613fa09ec32305aa04f227fc06902d23b82190c993240601a403183210ad215f42bb86130ae2267c4ca8cf102c24342190c4c90982264c03180691abe23740338d1700ca332c25e84cb0826480c06280c100b2007c6ae816902de32f467880fd037e233429a85ab0c02181c2d685070ece14c4471878d0f621ebc3db8321064620e440f8d4b0ef2358c36786d10d0218dc12f873909fe1e2422780371ab232ac240846291c7019c03480631a2e0b5c16a8d630ef2352a466c06300d2019466581bf01fa019c68b80c50182203416b82cf05aa358c6938d4b0ef218142d68351119a336a46ec8dd0d56238a4c9d203099248944da841b0eba22e4427841d097a132c0318ee31a8e35cc9098169198603f44c9806300ce10746909213083635cc47180c5018201a42c4816f1336181c90883f5037e26bc90e87470cfa0b54911499380c6106c20e8d73082a12f426084c90826480c2d589930a6a147490f84f91345489620a841d0826018c9108d56a4471de46a85221803e003c35586a907c9487e20e8063083635cc0b48cc324263b8c90f816f2421487e0df85ad01fa233409d8ce10f8e16fc41c921b1acd47ce3a391f2a43b1d9c03180671a4201643c687b70646207c6a886d10ef235da90cc0c5003e486290dc39b089d410604790410241486635586a108c5485e0318d46a42b018c661521380ca018c669521180c633ea4d9c6ab0d4a26ca907c73f0ec148368fa8600a4070d343b092031d6d482e317864e9d3b10742118e9ca4131d141a487609dc701a40318ee3083a35d2729c6b104990fee1cb83fa9c47388c13d8e52a40b0314060806900ca181c9028604a407031406087432405204e40983c8a40f1cfc3af52058a1a158a901c73f0c0d480606280b309e2353e35584ea99a301940318cd10646353a8fec73723f947fe8fd876ea3fb1dac8fdc8a911a947e613a8d3aa3ef003c00e86af0d66093a8fac18d0365382e1918e0aa3e701a403386d50cf9381e7038cfaa38b0dc41c9501b80ce018c6b68e6704ee3922716c27904ee38b27c2c63b0cf539fe03480631a7e09e473f48b5a38a431239cc739116a3e120e4c31306ad060e06b81c9033a16c481c901b030547c61cb841707f147be10d82d704c147b6320869e9c0f381c13c8e04a2930b8c11782b522923d3a0c1c0ff033a060a8f5c74b0ef920ee7c9826a8d9b1144366882310753fae0e782d91fd547a602983e507d214a422151e788ae41ea466c1c50206065c46651e381ca01d28e5c81f0d9926764ce919b86e24152625c58b0c460cb47864c49842e137c313469989621a641d6846296f3160c8c1916d029a466a4cec72f0e621ca45bc899d186e17948e5499d8e5e1cc45bc837d13392f8e1068626933b1cbc38787290e621cb46248b790efe1df42f885ef0d6e1b9c36d8313189616b44ce899b06aa0d5c141817f23c62f8c7878f1523cb223443351e3a3c61acc14b51e3819a00941338193068a0cf4106809702a206e28f0c3470721477e032806323bb08540ba51db917221f432751d98daa475e3a3877aa3ab14148e9c7510e4d47461e091cf8c62193a8e6c74b23970dd43bf51c9877e193a8e3c5cf238e1c4c387868911221daa8e3c5cf223646da8e2c57723870f0487451c1836a06cc02580a0a37f18bc3278475237b211c44151bb8d7646e631890c9a1921a228dbc5cf0b6546d6318887b10de1a228d9c6b90c6e1a2280ac013202946c62cd90eca35f013c05251ad85de1bea8d5c85f114946a612d8e5a8ec716843b146198b9618628d3ce751b2e0a7c74251a590ae150a7ccc7471f31468e11f8654a343130c37c519f810a02042e3519d8e821d828cdc5050bd61d242b05199842a0e528cbc4db0c554656784876ca327172c35b8780a3230f0c8c7c719231b215428e518b88963c0a8c4c6b70ef9461e2cb852aa30b1d3480651838b0643428c0c23f22ff) (ReplayFast.packedGroup 6 0x1a403380651ab239746f28e8d01fa3ee413c82c90f3624043e2860b113619f476c88d90ba1356665d813d01b201a403382bd03de1f743cf8d591f72398a6acc0691d21235e28c81208f43352c1c287a0857b182c15e47a19976235c09e8d3f01fa02740348fdb06463aea368c4f70e5e1b443ab45d1837e03f406c803100b21e6c3ce87a10f8a1eb43de87df113604840f785350a32182c2e892030b55027609e8195034601a46d080b3001e027c359809c91df0af44774d4b827a046c032806302e5088611081bf1a7f01940348dea8443104c11092009a7b1f2407e889d04ae1e2246bc06900ce398a2a2c2cd21150ece13b8e30844334fc3788cbb027a00c43ed87a50972046c034806700ca018c02c81b91a7a235c0ba85690b36163c2d388eb11da23c427b872f0eae22fc45b883310ae10a42a283bd076603f467a87870442361269fc60b197603640f78d3d80d204f437881a31b411bc620986f0857b184415e4cf5834633d2699c07b043e1e1a682c03719eb034c0474cf1931e15f44ca4ccb806e067409047d38f7e1f4a0c1c03f0305330e0d190448e7300dc06987389977018c0348d608cfb14e42b88575240626a209ec13d0cfa330c0318cba998719f490b499180d2018c6b08d57082a35b2378c0c5016612244c884ec8bbb01a4033874d0cf50b3e0f3806300b20b3c3db8ca101a63292167c2c9059d0ff624f81c30c1603140618063106221ac1fe85dd0cbe198c3b386f11aed25e620980c5016613b4354841312f132ee0b48cc2996f44e437c42cf859e3492480d03f00d519f665d8901196e19f2480c90100d213fa660c8bf0eb932ee20c8901027a01a427f81691b712406480813d02d232ec2098d171b8932ee65d8063083a330a65dc67d120232de0b4813c93171b0433248dd91ba10a2480c9011207104c68b4901827a01a403188df0a5232dc6d8841d1b65237e2098d268f2b1cbc3ad46d18f2a1472190c01b001e04c209ec3210b9604f44818d050da224044c58cbb0c46058446f4cbb9316172c1968063083614dc311899902c233d24c5c06900c6172c19680651ab63574665860d0a72188c4cc4901920201a44d749018b960cb40338065083e10747328ded12023a4a481c0651316240c20f8df3064204f44c58903083e32ec2e5832d12023a5265dc0671cd5240e03480671cc601a40328deb027a262c20980691206345c7434903931609e4190813d19e2240c2e5832d197601a46608dbc9207172c196890300ce01946998e951cd624046f94d338b960cb44818413018a02cc275806900ce019402c8e8f1bce397c4d580db039a09e4164847d090e3b546ce8eed005e1e6c035490380d2107c48189990c1e36fc0b08e129207107c034806700ca14e42b88dd91206375a678c98b00d204f419085cb065a019c0328cf11d4e377c72c8e83120314fc13c890099e301a419085cb065a019c032841f1bba395c73f8cbb8a7224024c5c0631a8e32ec19085cb065a34f44c581611a6601a4032806319e134f61908cbb0b9633060b08624997b44e47e64cbb882601a40318cba827b104c0348063027a1b4469e8cbb997a330420b8d17197534f609e86d1082619f420c841f1a2e36da368c0690da234f46de84271b7534f620f841d1b811b4603480630da232f267ac60f19e933c66658cf10a72183c4cc4d3380c614dc4cc860f19f504f6209806900c604f46828d331a7e350c20b8d171a7934ce03485249a0b01a46828d33083e10747574d339d4e109c752413d827a0c8267bc0630996262c20d8d6c93573b142128ee091ef106420f8ece827b172c0b086250279132e20f84ca827b104c9008063070a26ac09e88df083623da46fc5cb065a01940318cf71ad2333c308853f133104f624f85cb065a019c0328059083a107c70c8e651bda3af406c853f11be04f24d5c413240201a44d785cb065a01a4032806319e235746b58ccb0a72266247bc41f1ad9132e20e8ef0864323dc6a589ab0642132c699841f0832104c68b8ece9a67107c20e8d331d5d352e4d58321099623dc0348d4b1ab2109c6998ea49ab301a46998ea69a97132c0348ee111ee109420980691d8a345e06280b3090a345a47bc4cb064226ac47b8d331a0935064658fcc9a6705843154d0580d2018c69f8d430836350247bc4cb11ee262c68284130166031468bd22109d9341603480631957352c6b04991801e1ab487848f78642132c24280631ae647dc26e8d5900c601a468280671a2e030c059801d0d661a94244830b052e32ac699899104ea23da6acc0631a97105c6ab4d45837e07d24d9cd05198a14ec6844991853e0aa467e49838db61df2424c2a31a49132e19089ab00c6132c424861d02d23512424c9ab0642132c4d9841300c6212420a81690b36349c69e48498996018c42489aa92f325e44c183bf132126ce26589b31355132e19089ab1a96106421183b100d2132c30e8d58899701a42654d4b864226ac20980691a9618740b4859b1a4e3a7474f4d5982d23aa26a5c4130b36349c0b48ea09a4f007c00789b4899705a426549b587ce1abc1f149b380d2018c0b48d3e86430c8449f49af9db6109c77049ab8cfa104c90a841d083e371c6e28dc90c3a4802481c2791205268e2cd83e284471d0c2c6875e8443088c11087b893371d5c4c9c7b9116d))) (q (q (ReplayFast.packedGroup 6 0x39d2310c3c30ca516c61ae8a828443107411044cb8e9e18ec33a448b891635b44478d728917132c4d743fd87860f0451e43f3a3561bea1f8c9bf138a0f0c4e043b38a0e171219cc72711620b3e322802a82731cac09c42bd873a40d212fc22f1e9d09767118279076509564db89bd047e276a121c6790cea0ce43a6814a832f1ba406586ea827b1cb431791db0eb102a6054898f0ae62632054c5790ade266204ec0a9013a104c09e81970832019468b8de2832f02a4909413d8152484c04e80a900ca10746f741398f321daa055c037198502a620980a904ba02ac2cd8d268157097405480ab0b12237a055c13904ba09540b780ab242104e604e80ab015204e406280c1057a26641fa853f134a04f426189a71dc647cc303413d813a04f405580a902720af447080fd00b2090c3108196848704f404e825504ba02ac0548139057a261c07081bf092605bc08d81a511de07bc88987e301a2212c37a84d2832f03840df83f303e904e62098d1700c635b2056c5bf032502a6055825d04aa05bc09e80fd013a104c06280b300ce018c02c8243091616c40cb9211037e097c275846b08fe02a468a8d3119520b2406f81a31a0a1e941f840a98826031405984eb08fe11ac0df80fd00c601641cb803f027202b405483f10f4a33d46584139818a02cc275847f00c632c406280b309d611ac033806300b204e4690425f82de16c490880fd0c1618742cd825f072e00fc4bc81bf00c611ac23f82cf0152127c6618cae859f019c0318059059e343c09c8ca4859f06fc07e806700c6037c6618ca30cfa32ba12fc1bf00ce018c68a8d311aaa0b2406f853f093e20320cbc09d04ba02ac24585b1048609540b7813d01fa019c0318059032e0b3c24c839b04be34546778d311a920b240df80df1ff9097e07e806700c6016401f825f19ce33ac67682c9039641bc191878d0f8e32843c38d33043633a415b8ce484bf00fc07e806700c601640df825f1a5e343c837832305aa1f1c3c687871a66034c10d8d25194a0adc67f425f807e104c03380631a42037c0df80fd018a0304059805905921ec43c683fd1a7a1e2412f85350a7e334430e860709e23e6448242cf80c6359a0cbc09d04ba02ac24585b1048609540b7813d01fa019c0318059059e33cc68c8d531a6a06fc1cb803f01be0b241f887d11a6634a41a88cdd032e44c21fec1bf01be2032167c09d04aa0974055848b048604f420986f1240216c40b780630c3a166c16781bf039a33e2167c0c300c600743ce846b0d661374352829719f6019c0318d2107361264031805902720b3c657853f07f91e7603189791aad19f60e6853f01be0b24406462180ce018c69d82c91a4116c6378807700c632c21f8c7c707e21eba245c0ab1321121e14287fb0f690fce3ee87d90f921eb41f8c3f30275090e055824313210fbe01b82598346095e069908484871c2420980c5016613b435980d1818602cc18540ab81a202ac04e841904ba09540b789031c190346055809d083204f412e8413240203f430e860b037e036468b80d10f921f740fa40d18ba23b42055c09d083a04f412e825502de019c24380d10156399c12b80d9083a106401880fd08260164766901b1c9201ac10d879b0f3a090c3e2848111363bac1f7807d0f0d095e20c841d0166122c76640ab883a02ac6d3841d00ce399c0d1807701b200c402c800f003a0fc403582570f8e1e94814808c84af06fc06c803101fa227444d825904ae0fbc1f98fa68157036420e803101fa019c02c85b11cce02ac72445b181b2107406280c100ce361c6bf82771fda1e6c3e287eb0ba2226c8378da50a6a0fd46cc860723de1de46d443f1834606fc06c8fe4815701dc05540d1883a386a055c21b01563fb41f791288157086c13b807701a23fb43cd87c50fd6455c09d83f101560982292c4191d9913fe49983f51295121e2cd841d0832104c6938ecc84bb027467b890304ba23dc04e425d827a097404e853b0236477c499806900ca157c86885cb240633c42bb857b1351097609e811b00ca018c0ba809d19ee027409e8413240203f406080b300c6006c007860b0c3e0cb46b881cd093e14fc2e887cd041221ac47685db0b5a064c66f819d0b6232b46b2847f013d095603182551a8d04e601b807701fa06fc67a80d30f4e1e8c3e487890f5a097409c4255813a104c06280b300d2107412a80d101b213fc2928eb11b2e3824243862109d5090e059801f001e0f94050867d0c9a0a643e187e90485095604e841d1d6201a427f8413018a02cc034801f001e149412a8ead08fa268c2754255813a1e8409e80671cb63ee474280651bc203f4018806b00b201f424c839b04aa1f1c8378e9b0712382444e81bf1a7a09643d8425580ca37840338e5b00b21e1c12b82550f1a06fc0e58e0907123a6a3d0c09d083a04f40188413018a030c059806900ce019402c801d0f361e7441087a509fe149472d8de11d62352c31080fd09d611ac23e84871d5a365c24c839b08a20244699868105320a5c73a45d1839a14fc09d409d80d23aac04e806907163a4404e813d0ba232ea33ec0b3003e003c04f83e3032a235a2e8cd3f01fa01a40338e631f721e6c3e2906f070e3aea110cec508463b6a04ec09d00d2384a04ec06900ca088404e87a10ba206fc6f545d1997604f406c80310826) (ReplayFast.packedGroup 6 0x2ce45aa8b5709f215e48db8d4b9ece147269fc5d9187934f61b08d409a771b2409c4d358b9e3502699c86110e134c600b824c9a5f3d943ac4d298c62434c4334d2783a20e4a374c4030dd134967c785229a3315e42914ce799ce1a42465c8cb0eb534561fa86648d2318dc36486909a1f1aec09c4d058ba6185a67fcf830eae33e63978b2499ef0f047a24cf590aa23047c14cf38b46188a678cf0919a133be42a88c11f1533b635d8f9e99d72d5c7e18b1e99d322ec7e64ce790fe224a672c2150c4d3346360915299970d1c19d4cc3813a248265dd09f1f151fee3fd8892995f1cac7894cad8aee15ac56f4ca98f021dfc3a386f0994b21548834431886219e2650c73f0efd28f60858130938b15dc2bc856b17612706114824c935f0b9c37749ab8e561cc456c49a78af215ac59149a59f063c1c56c49a38aee15e457646cd893a1b324ccc0d320e102ae06980aa93171ccc4c54991877e46fa4c7c1dd20f9088625c8220931b03fc66548f791ee26aa4c3c6bb238d25e610490fc929b035c81c493585be4542497c0371d110bee06f82fa913f126444f432f84620cba056c1dd015924a601b8cf492470d343b148c581d6231244ec05d1139247e02191e2920b077483b469b8d363d4a481c6ad0d421aac47789030172028c05088e1002e119a481c6ad0d421aac477846508c6238400b80a491df235c47780a0920311942318507073e14c2477c015002e0a5c065846291cf06342e348e1831a237e2e288d98e4a0d6a46bc0b701720a5c0148462913712dc17380cc9133141c447c12b0a6121ae1b08fc49097131430a483f8e3e0d52401c78107261adc8b047fd85de0e4a3f4c2150c491f8e2cb86228b77224c1f5c8bb0eb10ece1078626855f06341d9407b86260cf203cc7fd12b60abc2dd8079124601f403b86b10d4e1acc4a4895312520efc1f590a080f31ff44ad82af00f224a435985ba80f301e43f489490ffa256c157807d00ee11dc41f886f2142254c35385ba80f31fa44a480790ffa256c03e8077100624a4262894100f6211423c83b107861f8c4974803855e1acc352890f12a642843188893054e1fee42f865080f7234c45f82af0ffa256c37b84b900f601e23f4c7fd12b60abc35885bb921e0bcc47e407b80f6188c2b485a30b161fea03dc5cb0bca17844b589350e6a1daa03cc7fd12b60abc03e807700f624ec2dd892900f2219c42284770dee1fa4446886a8fd3200c4a0893b109624bc2cb85bb125201f403b807910ce211423b84b90c561fa444b90a112a61a9c487820f06ba239a03cc93b10062504425892f0b2e01e403e85b90b6e13d427e85cb0a5614b449a88118c4618940a68f1a8fd316ec4948803128201f403b884710d21fa423c45bb9006250449d884b125e165c03c807d0d5e1a9440884db1292254c27a86232142172c44b88690b75212e03c807d211a219c446884b00f201f48468867111a21143fe895b055e01dc03d847908ee0f0c37b886b92923c543518952900724ec03c807d10d6219c401908d125d200e49d807900fa21ac43390c312d63c0c49a87490b6e172c2dc84f50ffa256c40188110a5624a42ae84c5080615943018eea90d71ff44ad8845111a4294425c9290d5e1a944a490a112a5200e03e85690b3a16144b189350e5e200684a8f028ffb01e403e80770d421aac3548953125225248508897108e21a423c83b1077e0f0c491892f0fd225043fe893b0b723c0c27a89350fff161429547fd8d42254c35489492142225c423807d00ee1aac4948479077e248c1e1892f0762224c45d85070a5615a42ce85850ff7258c3ca89348fc7165c87b42af80ee01ec3f1895b0d5a1a84354890f12a62524850889910060abc11f88fc8fd301e403e83b1078624bc2cb886b0a551f8e47e87fb12c61f8c4a986a70d461a94447890f129224a4400823f10be442432a884b12991f8e3fd89630ffa25343a087ff12d61aec3f1890f0fd21d823fec7fd04a2228c35c86fa90d713d428385b912751ffe3fe889310be1fec4b187ff121e1ac43598949125218c4327884b877e0f0c4918f91125d1ffe3fd89630fd2483a3fec7fb12c601f403d90cd214225ac4a486b1241e1fa448747fb91fa1fec43586b70ffa247c398875911721ffc44789530d761ae4425488f80ee01ec44d486b80fa01dc03d87e30df61a3448788a312a61ffc351888e8ffb1fec03c807d00ee01ec43587eb12d643344a986a70d461a944878949125208fc15788010ffa22ec42f88610eae468c328856907620f0c38985b9125e43dc49d489b8d4e1a8c487888f929208fc157486b8e521cac4b583750ef91fee44988bb0ff61d64398891e8fd31fa44b1807d00f60d1c48f87310eb222e4128868d2366433435b884b929a25ac3a390928ff7224c12888bb11463f3437d896b0d6e1fae1ba91ea8fd323f403e807700f61fa444c88971006211c157835d047e239c4a486af125211dc85284b909862504491820f0b4618aa3f4c07d00f61a348d990cd0d6e25344b5874121251f8e35886ad0d4e25244ad89532142094445186fa8f9b164c2af47c3847e44223dac2dd04e11e86012801304990cbe197826e8f3b1c0489c875c8f0f03ac05146f189620b9c34e86ec8dd712dc0f187790c091ba63a4850d0bea157233ec051026119167568eb90d0a)) (q (ReplayFast.packedGroup 6 0x28da900cf110ead47e6283852b21da0e7c02983e48fc713843f150c38e9a1c9a6d8c23f145535c62cf852c99cb173c43288d12186240e6d88f8889cb240c58786ab19ca240c2728f39088e119423384a5096235541d6839f1afe1aa46b891f8a2a71b247cf889122a547e658a8b0b15e22c3456e8f9f077e39727a9c36f06a933963558ce51206139479c844708ca119c06584a5096200a41d686ad052e44543568b0716262c543958f5313a60ecc58485cf22c22c3471f874d10022c122ddc72b0b763e7a7a3cf471f0547de1d891f3a27e473a400c573100146361df8eeca2c33e7c44891da9207240c672c4e506e21e043558ce49e373c6c8e7508b8782474478dd18d11053bde0c9835a987313dc61c4ce589621192481c4e50d56240c23284a519c9240e27286ab08ca119c354839f075a12c42528f39088e240c6bf8ef71ae2422a77bc4e50d56119c1d6846509623ce44818d7f0d520e7c25284471ae23bda4c8caf5164e2cac4c88ae09aa7081c0dc490389ca1aac354844712062d0c6a98d7d87862bf2481c44709ca1ab448186a90d56119c1cf80170052093c6be91f29c7f09ac33f4d7da2c235f459e8b0115062cc469485cf07860a8471f4d7d8c6247dc78d8d6315ee0f0c156908f05420a946be51f794f2358c53b5161a2c22d1a8f9c44716ba2c0c5a48b3f150a2ccc1e1857909f214741568853211e22041508620a3df0d745424b9987860f045cc515189823b2a845cb4316722bf45a5899115d11a4627c86370d921ccc7cf86911126233c43f91510ed93bde8f58ef7211621ec8e791d107862b6a845c86110de422a77bcb3515f22ca45728b410b9e13043648ef6a3d72cfc5a48b0316a226445775129870a38da864c4a522511a4631b84f910c60944457908d21921a428f1c8d523b71b24399876aa38f0f0c8744d6389f218c43958d630b9e2194433886910fe223446a830d211e44747c451bf8c623e0c45c887d04a21944150908ea37b08fc7894f1b964e2bd42bc8f1aa2c32ca46af8b34a2a30d841868354a253137423250c985064322889c17f06b143f60c990d3804a0a5a864c17f061a0d6a845cf9f1656358c59b44e58d5a1aac84584e5217b29cc1ae89d289cb139483b88d786e21aac90c86ad010a1e0474684b10db2235c06650b98506423a815c3711d19139635586ad21161394771c9df11bf1ab47a74349862644541b587450692097c19e44e58d5a1aac84586a9088e139483e88df07860ab484782a505423b8a156c3c305593ea600a8fd291bf1aac3a0c35d13a11a661ae89cc89cb1ab435586a9088e29ec5388a850d320f0c7d484e5150617063a08d9e89cb1ab422386a90d5629ec5388631063a0f0c27286b72191139635686a914f61aac538863107863a4c90c84470cf2097c46f85c1031e42e438584b9094a11d42318843075a217c33a91d10e3e29bc1aa84e5205542e635686a914f61aac53883c3060220ec3a68a750ade3bb2849c5d30ed5422e7b288e0a10b0d744ee507d86ba276a34cc6ab0d521ab42238a7b14e229b41e183131f521d3c83e84b10d32118c1d58726a0fb1aac74986ad0cf2097c88a4fa98d5a1aa453d86311f52432283bc18f0702171438e877ea0e321b445b50458c5e1cb4789504184b6389a81fc23f146140e63968ad09abb15e459b4d158c6e1b2468a485b90ee216c42a873509ee174c6ae434186261d3c1a0502b86da25f2814c25f00f5406e3a881490ac13ff65ae86c9169d3fb63a684030ab93ea67d48a849fcb3d0c58f4fb9a37a473a052c04d01493b6632782a51db133ce2708cf29f4f15bc2bc8c3a9f3f18dc36486889ecf0d7453d4f6591de063410381b49ea70d7453942ad9126225c42f88470c420ab423c4f4f86ba29fa6efcddf11a13cce075809e9e370f0c776c64f1e223e0a771c6211db346f423c4ed5a1d243aa4c8c4c113213b0e1a3838e9d7b1c7c79d4ebb894a118a757c4c108e93a9e38f875e9d4b0f0c7a14ea18b26157274ec74d0ce93a4e1d284ad08c53a3e39283569d1b20fc3bf4a038ade280a0edc35503b6064a234c47d094a14ac284850708d13a260a6855e9d0f1d243934e7f8e8219fa093c0850a1614ac296839f024e00aa733c5d90b65399635d85d9027130ce2e98c329caf0e7c72b4e6387ba42e272ec89310be473a72bc5a10a5525fe04e897e9c63218c8624e23840e0e4a70cc50f0055384e0a487cc9c232d646df8b3c9bff21bc4504def8e621d620fcc1f9019934a65a38b5d1a522cf26f6c74d0ab9379e3a1855c99cf18dc3998ce69bcb21544414d87960e361c5874de39b3233a667488d09bbf22ec7c141d9867e04460ec8111032537767ca8ae89baf3d9478341c986d607226e2c4b10ddd370645c87589b0f361c58a4dbf9662261c5ae4d299a52358a6dec8bb0eb936de45c875c9b6715e47834ca986e232a265dccbb236536c61b0817f06ad36a67b385209b4f09446d2c8a30df1367e1a687609b3b132437c4d998e661b043b54d879622261c5844d85a2121bec13a866686f70dec19f4d7f8e8219d26b8c5a9087535ae35d86c918e9359635d86c916992e7e2b9857d173d358e27c91b69abf13e48db872b1a5d357628e8541082a1852656ccad0ada2c626adc02b0636356628887269aab1cfc82e4d4b89f2352c8464d53965a) (ReplayFast.packedGroup 6 0x173c7ca86a915fd4a7e35783db25321f544d18af115ba2c1c5878a730982112c94f8713254222e4420825108ee0a94347529f961e112c9168b0512624a7c58a8749254222e44318f0f02fe4912950cf07158d4a7e2e78e31236d1f564d18af715c62b3459e8b090faa2c9a7c7c3bd09823e3a934c44b24d23c3a94ec3bd0982112c7c7c51d08ea211442947d5877a1cc43c5cf8f1fbd06060c087d50f154236947908d1606112c5ab5299868e4a6294dc1b3036e039c050529986d6459a94bc4f91e1d4a5626286bb0df10f8e00a802907c54a4e88a825f0e964872948c44b1abd4a3e27c916aa51b17d44c4513da27a1d6260ecc1d0afa2ea2945c2f323d549ce18c8354a4c72e1c2bb8b66a4bb1c8c31f91f69347268c5768b3d0aee2c4a4d1d25d134615f456e525d95c615ec5844b6b96d615ec5b052379f863df45bd5151817645421d5c3ab22a22e861d58b9f895e181a5c6cb0719d62c1200cc081003249aa4e2cba1138a2e7c5c64c419de238743088efa9837495c1aa4bab803a08e414880cc97432e845d58c40980f49cc92e4ba1980e306c2ba8ba0975715bc2bd8baaa44f102433c4cff810200848fb4c41977a15b46204b8d981e15c45d349238e561cc43968b8c8b43168490343db87b6226609585a10a5a1c7449143db91320f6c913926319fd489e28382af031a1724257923699ff22641eb83d307b6119c3548f751c2213a42ff902924ee4a1491392890c2a21d445d8cfea51313142648adaa50f2d5c2e78b2ca50b4a142be857116454a1657692838ae62b7a940cb310ae62c5a925c73f06e242b47b684b70c0202ec9254ceb9fc217347184899913233ac44752698b6648f60bf926899d748f4675527f8c6e1ae4345527d8e621cbc564523d8e3a0dc491e90aca4f7185469985b6a1932cb42e68b1e99d733ac2839177055e063429585310b92454409784af0c0e153491891f70e46432293cc6bb0e6e3d32675cee319d5489e57f8b2f16a62bac2259226a4ef49d459985cd164949d62e985cf162d33ae7ba812b19d540a65938b1915ee2ce459f8b3b089640a2939c0c3052d49b67838ad49ef347dc0d981b7002a082c0504e65964e2bdc7878b389b7f2bf49368af499d714c4392872109ea14cc2b486af0d523de40bf8207037239946df865d24460d846758cfea4e30d541c9926f85b603a41854ceb916e3c2445c886319d649b458b8fc3166549b67f08f0f15e536fe5ac8b5516622c042258dbe9c232d545988b0108963842732cb2716322ce459f8b3d1cca2cea935c35706b2020c92b52698b964942933c08101060d6292cc3710a5a1c74856877d24b2499625b8f24a4c704ac930c371040e06e41c980e91489497e2828e86a4bb495c015925b831247da92cc1b9036629140c280b90c01495e18c831b0055495610281b901ca05d2923c35906ae020c9235253819602e418552519d7a42b2927c37107213de609581b723ee3de400a80a0a49b0b6c14b524b83ba4542924c28306b148f6282923ca48f1c7c922c3711eba0d64921c2e70ef92dc6397873116e149063a490aca47f0c4c1be874b24260d1291ec7250e3a0d5c0ee923b8c0248e625b877c8d370d5434d8726a3fb1aec8fe523787b648d61cf8462a4671aec3675231863218fc393522f869a1d92916c5cd1c623c0a272c56909c932de65b8f829523130454851138e1e0d8434585b50506444a915c5d30ae647ec36752298ad232dc3ad522789823ba2912c12b0b3e14ca911c04d0142445c910c20b0725487e39586c11e99354e0958d529d67065c759521d86d60d1c03d51f98d76112c78a8e570d120a0c1b0871306b205fc78751eba2763f328b0c6c10df1454606381e31eb94326123865c9f370a0c7cd502b8ba615cc09c502989fa176488d85b29e9f08b41234e6789fa399a771c5a109c9395e35d86890e1a1db271fc11b03ce06ca6f6c5d30c29238647086af1ec9379e01583190671355688a836b2051216642c8864995332a48154b918e561cc45c844e5825614ca1d5c4e5055e0eac77148d79e9e277a1d5c4e511ae0eac2cc8623094a11a486484631323141c1cf852a8757395c27288d70d56119423383ab073e14ac2ce84a509621aa41d68f391afe379c6aa84471c7e47ac6f689910b9e458457d8ae7077e4542619c5cf1865395e272850711ae1aac7498e5708c61294354921d0b4247e26f6cae3166e37b458c521d8b3a43b43b28165088538fe5a48b35168238fc58d4de78b0e379a71fc5d322c1235e46b86ab08ca12c485888d70d56119c1cf83ab09ca223c23280cb08ce00a425886ad052e44541d6802701923ce4042844703263d7471f8361242a454c90bd08514f94856542835d13c9484e12f83549c7f47dc38f867f1c7e097c1748358a3ef0d6c1ab82e5052d47be2608614a31b0c4c8ea4f9b86c20d627b3c8bb1f3530ee2ec8c3a93c715d461d48d789ca0abc35688d70b6316c44f14ded8e6a18c43648f9f07ea224c43c866491af139428385c5031e235c3558e930d521ab415784471ece276c4de89e50b7627748c687e313b246fc2b485731bda27528c6c9db088e484c8fc4f6789ca141c2e2818f11ae47bc1ae84e50d5a1aa435585071ece18c48c6872b0b3e47dc295518d94e247e453785692319484e2b491bea3df1ab48f75211847e)))) (q (q (q (ReplayFast.packedGroup 6 0x18c435d877122261daa14ec6310df60a7415387fb245548f639a873716e548b639a8737159148ae318868aa4471ae45a851f9a3f2495a8add15b23ed3d960c68f650b8d47f60c690bf0b9245445cf51f9825202640db51e3890606d245ac4c91169478641d86789e370f0427c8f1aa32718dc39d86b92313096c33351759eda12dc650517187aa489242cc8590a85454e2578600a19b479434445178052145a863c4010dd943162908de5239d34ce6999142a17306348ba50aba1c211d2846c44b08e940a61e08ada9a97112c1e18fdf1a96214c0bf888d21720d6a750c8e1031a3a827bdc3c31fbe379432a4f6787863c6a37fc2f30dfd3d1626184748d230bac41d42a58172181a044c6af01123b9c34882a51ede06348a88f158c0e3bae05c820723813b9e0c688e09d7b1cbc84b408981120a94750cf6f2495399606582e71cc93a760c284b70c01399683a86010f0122ae455861487b71d1c3be408987b60222718ce310b650f6e65d83da9caf12bc23243db87b60222708c2f30df5371628787269b7f0bcc3ce4d878d7647aa656c17f252d1b2e2bb90c71e890f6e1ed86af0d962cfc5718af716122c9c1de8d870ad2201c6564d8796723f7c429884d111a3c2443086a923f22cea365d2090d962c0c5628adb15ea2bc457e85cf0aee1aa457f84c923f91b2e6c3923d1b7e1b2c5874dbf8aee43126c3cb33160e2b841de84c10aee3dbc58b92751ef63d12548c4c5152134ce43288511fbd33ae1a6920e997716a491749438ba63662455c877115524c643491e2925705bc85546fd8d7231e21e7c2db06a90a96044818d11c202240c686af0d520a945ac8b3d160213145aa8a8316ba1a4435d85cb03922b5c5c688d30f261bf41798a34854b02240c688e1054a0f6c044818d0d5e1aa434885cb03920f3c2bc892b1262343c5818ad9098a1cc47a4493183922bf45c889309257063492e8b5b0e561e645a98f8923b61b3c1b0894316990f3e2e58af1161e2c544958b10854b02240c683db0d5e2c2434882a50ad2268c2b78b19040e14342f981b3036a172409490f11d26118c05083cf01ca10f2152c089031a238415288d1117607247838acc854b02243548b3b16721a441528b3e971b1aec39b876a92870d641ab86b704be1c9438f867f1d261722498c4c51e9124ae39586bb098a3d321f5c72b24660fac46848e186e2491a422c4af08c5200e1de8f448d23063447085c6854b172c91940898d5e0f6c04482a515ea2c1c5938b310af21a441b8929315961aa47838b2f117e2304262879310ee185430d85cb03ce200a348c579165a2ccc3548b2f0d7613149158b170d1a2cac31d874d080619ec74e825f05d61bbc31d84031d3a12dc3a68ea106c233b2346d16122723e2a152c69107b61a3458984f916aa1abc580844b15062cf41b885b90d52219c5ac8845111a13148d98477169e0a943a391891e291a4634686af0d523842346c6af07b6022434686912526250c49884f90af20ca422585b910ca219c43188bb10a22114439851f02361aa493684c508ee186c04381e703710ca62bc84f912562b1475e873102fe1d6c45c886322860ca46df493186e224c4578892d1d7a112c0bf86a9162213145c68573160a081c3a49075072642b417085fb202611947754b8d971a0ca493d4943961e255457e84f90af23af40bf86a916a613146758b1f0e9242b42e586151a6616d2438c63b0fa91a46357808907b61a3434888710af21aa44a1844b25222d6c262922d164a32ec5a884030e9a18ec33d8e9d05d61bbc6e284ab0b263b9a4a1c57916062bfc2e78d0e8f830c3c3e0811e90e30f6c57886cb88961aa46c34691961e2bf45ab928709f215e43548b53098a185490f887310e22d2c42788631e1218ec28f8fdf211a3e2408d83b102fe0d8432e9223036d1a361ed894315ee2c2459c844b09f21a441b892931d7a16e40c28867111a1aa459d91b3166e18ec3a390ad0efa1adc25b86e70d1a1804141840306aa19ec392883a8d230f6c58484f916722bdc2258b3f0d5240a459d86bb1cae4974348836122a61b2c59b86eb0fa91a4659c894306b23d741ab825f05ce0c3438f86770d222cda365c72b1672454c3b68b3711a23d9c3654e57967205fc732886710d2446c44688d50b963e7c72b90cd166e0d84141874d08063a861aa87251d413af675e924488931d34224516f85d609aa859c149247d1fde10e87890fee0a127c7c2292499339e31d865c901b0d1c86747d588063a72348c4f90d220a0c67346cba4ba100c3a6867b0aba097c46c44fb86d64782224c4030cf5022635783db13464a643ea808916022bb45898b3116aa13e494e40898d5e0f6c94c87d513464a7c7c78af515c22b2c53b8b2d077a13040448b331e0e22e4460884f10ee3d1430a8b170653172c920408995ea2b8426083bd127645c428e8f450e261c5c27d90b308921cc43ad88b911822104128887708f6185404482a50bae1a2c3658769101a0ca2859cae1077a11d485988429f1f13e48c992a31f1e2ba4561844b0e6242542dc4f8f89f20ef47c78fdf089621548b78ad2a547431491ecaef15d2112c4c386a915d5431627c83bd09823e3c7ef844b109e4a1c862519395b62b1439892a316060dc43ad88bf0f261aa457f92891f2a464c37c45b98b6648f42dc52a38e62) (ReplayFast.packedGroup 6 0xab41a48b311a5306341ab8507055e47f43bb915a927715cc75e49398b0a4342194c2ad001a0ca45ab8a850af248442434891847e49f47804329801a2c52156c32906922cf41a482ad15051fee0c6835b046e00a41ab836f131214342f985c917563d4423142ada316003449c8313061a1c941a48b5d06922d5456b86310e6e0ab459884f90b9e21fc432889311a216cc3fd8fca855b0d245aa8631031a47f485f85c90b9645442f9844711220ab4580489192c225947a886ab019a2d641b69249112124e68c58349001a24ec5aa834916ba18c449c911504be07240bf911505062cc49478867111a1a2c7fe874f243924e61a48b5d0692022456b8b310b9e42540bf928f127221a41b088d506aa2e341418b591a52112c4b150958b9e18c41ad82831a5240764488fcb88962d644b1c6ab160124ee5ae8b550c6206341ad825f06ae0d848fb8f3d19fe24ec7bc811b040e43fc0da8b2311de407249dc18d03922b5c1ad823705060d5c1b78f511756115c47385cb0d5622445ac46218d76188249cc5cf251e3f2c7be48918d762e34448868a801b02240068b351272003404488e102fe063449d92930af2258c3a490ad0b9642543988acea12b15e46d88b2892c7258c5bf8ebd16e5258e3988b29212e2c6a49dc089001a2c2a49cc00d06530d240448b46801b00343a4832911c20dc48569075010206142fd8a7916721adc14e8b3b127e1b62194c00d251a1d2449d89630652238485690b302fe172c49c4dd7a28634ce6de8864927315e453b8a6d1bae450a194c3711276258c006928d0e9242b485990750b9617ec470818502fe02042bc893909f2450c699886510c60f0c45d885110e60ca428f86170236079c1c981b905c2025c3ad80cd0e62247249cc6b712722cb436c829d165d258e1a48a83127600341b8909509f20d243a488e1215a41d40bf85cb0b6a2194433885f111a1adc4b18b54a12b0d249468b309dc721848a14ed990421e8a660c881198139768e388b89b6342548a14b71853648aa156c3c3055a3b64347493b801a1d244708371215a02040c2877d0bf629cc35b893b161e0a7614e88a310fa09444b1d17f05430a84915493b925a1b6458849379cba48aa243cee30eb904061638486801b003458c8101252600343e0856f16e22ce453c883d9b623c023e0c34916790406584800da32a1f042bc929311c206340bf837124fa003458f8b170c6213e4860886304a222bc2da830d0b960d543c082830d6e1a2a006c579212e2cb4565863109ee15e41b8893712763c1c45c884f04a222bc883851d061a0c3c08083c307760f1c1aa800d050620f4345868f093a113a3e0d195252623840c6817f069206545918b3112c6257c5aa8ad7134e13dc2e68fe10c621cf4699885910ca0eec1e3813710a221fc3e09106a32b23840c6817f23162c1c58284fd0b9a1cbc2b98fe110b2219409988bb247e4a828c5c3491625264e4c98f069e2308fc780c7571dc73c448bf48018896200236cc6d91eb231fe91080cc97370f0c1e08b9a90b321642da43ab910a1fcc780434981120eac1a48b348dfb4654450434987560d2459c45db815e20542ed43499ede0d22329c4030cf101ee189921300f50d2637e83ab24960d2459f8b27163213f42ec889914f22bdc584844b078616cc1568865211e217c150865286931bf4925834907561aac59f8b2714f22c6459d918b0bb21aec1508ee318fd462e58c8b3b245a176493d4f158e6a13f42ec91370edd399e2258e669cff16745714d6b804a496a04cc09903711bf67b786fc98ff2b3459f8b8d16752e860c6845923f11bf60c683ab011223845d091fd0d6a1c843928f5119fe0d5c1ad91f706c20dbc1b6828304be0074066845711ce172c25b84b31cfe1bf49228b3e8dfb35ac37e8c7e9dc722449154ea1a34628c25d0c18d23fa1c941ab836f17421aac78a88e69c7305fc0d943ab9ede0eaa45ac57711692dde5148737047e49ea310c23f22fe46ac14e43ab86923a8404483ab169248f43108c3316520d34103839106c21dbc467884f10c62c6c7f0817f0366046c09591071615188675091fd0e3a367a1d5c3491d42491c1d586210b9e2ddc310834d040e0e441b085cf069248b43b788cf10c6094471c8ee314ea462c5384ee3847e0a84511844b211d18865ab8631164a2a14581844b1e062194433885f111a1a3c15086530c420ec47718b148757491c750834907562d5c2e78b77869a081c1c8836116ee233c4318b1f1fc205fc7bb910287571aac92383490756173c1a6820707220d8471c922d0ede234c3c9929d0d76367492282a1197629ba71cc34d040e0e441b085cf069248b471c876ea53b2a0411f8a32a4f71aec3b58e399f6e45fa1d5c3ab1d4217fc044927724da0d341248e38a4db48445424b779f863df45bb52479d420eac2ff8089166649d4923525d8f8628a2923ca77049228a411f8e4ca25b2c5c5838af5223315ac7524f659f863df45b74eeb869a459a6b2d1ad07290eae7508089031a47f439087250a0e33fc1ad835723ee0dbc00e8d650d6a3d941d58eeb203d35961b7836104be0a0c0c68f510d5644b422b88e70b963cac2598e7f22323594881cb1f161e38fe8818e3f21fd35966b29245a45622443b8511996b62d5c5428b510d720a746ff922aa227446434547fb8b9e)) (q (ReplayFast.packedGroup 6 0xc64392818d23fa42fc2e485f3088e12040978f83024e00ac45c858508b221045748afd077e3aba233c329020a0d245aa831315a61cc44a8895503021c7c0448ee706e223848568e150efa06142e585fb0db22d4c35a8f9520962ba20c0c329055a06042bc8b0e878f2e844774181820a0c4c1568329001a2e44186819512a6253c5ab8b0f08ce2cb494384f9134a22e445b884f10c622bc8748f090a3e4a3c3198635078e3e2407f81c70301119e0828329161e0ab4006831312a22554392818d0b922e8457e8e5d13490ca61948f751ad6003438c857908ce29ca38cc00d0e3235ac0828313061a264c53b8a8514e6173c6b18d0f089622424c9c63113261cac7888a29144a13e445790ea93272b6439884d1146d1c661948f750e3120067ac83948e33063408287250b92111c19489890b964a346b5831310022a145398a6d0e3236ca400c329251a35ac400857908cf2c54395846690030414194928d1ad60c4c4008ad90e563c4450f4801820a35ac0c68329251a1c942e484470e6213448df8a368e3322e445b82511e12423c7cd8f888653041438f8725120238546b5863106260c341a4927d24ee1c6453b8a7514da0ca427e89928e33041439289010e3e385493b8719062635ac93e8631061a0d2454f83291e222c5c687812b040e06cc0bf8800962f49f46948b24953f49f494087919e2228a238cc1050e4a24046b58313061a0d240068a9f24ee1c6453b8a851a1e1e446524719a4fa18c47888b17146e0a7465286ab0e31329693e86311982216627c899a8e3349f442c8b11164205fc27c820703661c6408d8ca4962f18c45838b33162e0a7427b8b2f0e321aac42a912c9ad735ac7ba82ac9d3b101433a4d6b8692041418683130c620ab439289011ad538561b888e1215a3a743be4d6b95ae2c8c39e8b311a5313f443f88651fc205fc0958fd69203063447091fc890314c40db8481120124c63a68727059f190c16743ed8ff634a2082c10507da2ce241ec18d06ad1a3e395883c87db041453c868f07da1cac3e0c4d1145513962ec87d687db1f042b4868f020a35ac67f8931127e2cfc1f687490a0a4344295812f07620ce409e8b3687db2c64272857502560fb45714db18e6213423e0c105167204143e089310a0a3cf459f4931820a003459f47d38b961e023e0c68f020a29e458c872f10791a3e08287c087db45c493041338fae1d6a082c68f020a15cc2bc8133163e3dd4587413387da04cc2e7868f0e561d9c08285730af224c41a483291eea119e2688a24853b1aec14e43298ae615a42d68a9f250a13942ff8207025645c41e683d903722bcc23390f10896385477441338d1e04141f685ad06920ca47ba85730ad24a142728b25025645c492c410587da1a3c08281330fa6173c7ba8b0f1f06240e27c87d7917222dc4318f09120616d23e9c68f07da041409983291b622d5a099c5ad032a2c7c864879916ae081c7c1813311722c3c431812b1c723f82099c4fd1f0622e4460884f10c643a443b851f1fc20f1c30b80ff023e1f4c813410587da1a3c099810514ea24c475e8d4b0b9e343c44847918d562a02082c631032a173427e872f0f322a143ab88b9116e1e4443188af1e121f5c7f0810520a63e2275ec329150a36c62828f3c8f331cbc3cc4891950206f63558a7082670fb434781bd02563dd410381b302fe04cc39585cf1a1e3c44400c72b1002216649d8b208267081c09581b302fe06e47ba85ad11220dac88a8347252601ec12f9277164a1ca419d84fd02662162448d27d112236c4400c6ab144620045134db19a760dc49384d3b92762c923ccc9631e7511361418251245506f61f6868f06521cac2e78f11089a06f450f444d83921e6451241bd8b9e343c39584d1144a23f447c8d631a9611340de875a89a318c48de41bd917222dc460887d10c63c2443b91d1251e3e2430b8615037a0d8c07084d099832c144008af092c705fc84b493194ea3dd453948cb8e220d841ab879982fe36c2388c72b119519e60bf893a87db0fb47ba86788ca3330432846798d1e0fb419487fb165a18c453b872b237a28a21f6c68f06920fb469492810cf249dc5998b2d0c6229dc3889233165e1aac57a91bf1f063bb4460846d11511c4658b872f0f3119e65968a7706e24a4c1aa8acb05063c1c45c887d04a248ac35b877d0e8e497459543ed8d1e00341948963126249dc59683ed222a097c90e874f1a762caa1f6cb2d12621cac56587991eca2e3436791db06c22cbc35b8b2b06aa097c3558b2d0c622c1c58b84f715ea44b41e1884d231e19e442b83ed0e21258e3478329031a0d5c4b1835a9bbf377c7e14963831a0a0c1a48963153f15cc4d38b0492c70d8439591030eb622e445b82511e12423c7c484470b96171a498c5730af23012446c5730af22a7a433d1a5116d1a3e1568f751d7a0d243479293222a072412f817f243a1d3c5ae85cf16aa2c8c5a789311fc11a3e75e834912c63d440bf85cf16463c547f0836110ce0d5444682830d1d3d462e7835706b60d841419237119e0944347cb5515ae18c480e868e92c73af415683491ea205fc5aa8b2316ba18c47f0837110ce0d54446812b040e0a0c34781b90896258c9384f519e762d7275ec3491d7a1fec5984f3d86e21d2434d90748ff733fc0c68f3d23ee0d6c12f87fa9d7b) (ReplayFast.packedGroup 6 0x1c7c85685cb1bae2cb2093c00d041e0dc41c988e1031a06141aa82db052e005400e80290d6a4594107810507663cb4093834907cd0f1e1078a92846f00341078bfd0e3e2a7a0dec631001a083c1f681bd0e4a0c3438f8313046e1aac54f8963078e1134542872b10b229da226c6ab0f2213e4318879909f218c456c8ba116050f1e38f820f153e11345394237801a06f438f830d0e4a083c1f686b5148608dc1e3820f0e7a13e42358631134a1e66395899a846f18c48cd837107261df417786b70eba22e445f87930df626744578237182613f4606423789f213dc61b41bd87da1a1c11b879914e629dc6a581bc8f332ff4343844d0f221e643958f111a961aac51147998d0e2ff422687911a961aac581479196661cac3c8444d962a1cac7888a24853b007414b42378d0e003410783ed046e0f1c14e8a851562352c27c8a8114e2113468784db0f310a7634388ef078e0034107873d17562b6414e8ad49757352c39889a5053a2bfc3ad84f911721f5c43e85cb23a20ecc26d8aea934b13e41078b0321160d24577473d965e1cf459943c7878e29ca477c00d041e13ea1e3c9a5162108de0069165041e0fb4341837106aa0e4c1c8828304be0b6c14b875d003a08dc11488b904a248ac35b87810bde400c5d5862b078e1ad2343c18d0d0e23ba5fec00d22ca083c341837106aa0e4c1808709052e0ecc00e8f6a95632abc558873d99da1cf41b087fc97431cc48c84b17a23a48aa4d2c29d16291cf635d913b1f050fb600683ed0e4a0c3438f8313134a1cf4355820f153e2c4c4b18b16891b0f0c2464b778b4a435a58bcb0116aa2b5c5988b5d078618c427c8737231d258e0c685c924324594107818d217e179c2f191c11002139c4b14a9f86e20e4c382877c8e7b0fb44d286b5001a1cf43fd820f16262a7c5aa8b311e362bb254fc58b232d1cf6189830d0e7a0032549c1b9036612240bf91730765290e0c691e30b911cf61078b1316aa2c8c56b863109ee1cf43dc887b23a20d2457649a5801a169c753499396662cbc53b8b77159511665888ac724f22c52226d08b14dd0fb61f68459089a2d524bcc58b21ad113600683ed089a11643fd897907da113422c800d0ff630ac5ee8c150896264c25c89a5174e0efc7dc8474934b138435a47fb8bc22622226c3ed08b22d543fd844d001a2c4c4d284dd09b62a7c27c908b0c432f4c5498bcf0c42290a54fcc690d1e2ee4632911507821aec1418936934b00344c9c20f200d1a3e6348c6517021aec34784b909b62ee48e8890190fa3692347c20f076618ac2e5858b171a2ee4467887d23a11166111800c889b466c00643ed87da1134347890108b225e46268bfd1936318c27b83c30bb2147442688610b6a05fc47749799602352c5984963925618aa22cc00d089a083c0c6845892030fb4226868f162523be006820f08b347dc1ad8f79036a00548aa90f108b20e52347c00d0d6a083c3478185031a25e42d3860909b218aa473c5a321ad1a3e006820f19fe0d5c8fb91c106de007405c834d100111361f6868f0d561132448c18522a111365aa889111ce2c8c39a844d0d762d62473c6871661232e2d28444912300341078c4f186213dc845834917a51e662e583b28d1f003434785ad041e1e640c289790b4e1f0630484d50c551e66006820f036a12243b7c5a70c5511362ec87190ed605fc467844d06b51c6639a85d909fa44dc3b5468f8d561a1c3478b2c8db302e4304468f94ee2cbc14e8b328d0f06341ab836d06de33fc006818d23ee3d5400e80cd08ae178c4734683870206141ab448d87822e72240c3bf23450fb60068cff07da083c4708371072606141aa82db052e007435a87051eb2119e2f7878088b305a431543ed801a33fc10788e106e20e441c9818506aa0b6c14b801d020a0ecc31585ef019a0f1e04b816903710d2626d9004865313e427e8c0e83030dfc9218354824f041424681ad012e189c2f780cc820b137c26a80cc81134794787400d820a00340448b34801b02240828b4303023dd40448329061a049c082800d16920d241568b291616173c27c83ec869302240938105055a02240828127001a0ca45a481811312172c8b4872b0eb61c940c685c9116e230478488770ede185c1b081e706b23d740da80c3078d060604483290e3e0c343928127020a24040c08e1508b22ca45a48b1b0e5630cc3ad84fd117222dc4318251115e3c241a48f028303041404483290e4a2404093871f1c2a2d24619818116520c345858b1b09ee0fb6395875b1abe22e445b8251115e3c241a4c6870d06444a194c3291eea022419483ed024e04141a4857316350d265948b1b0e5e1e642e684fd02662d22194c3290ff60034093810501122d241568b290b9e1cac4658b0a865304140448329024e00340c08b4918662ca43958b0b163613dc099432981120414006818d06ae0d845a48b0b1c7e2c6a156c579161506067d385731811049e044810506922d1a082c12716720414392818108b20ca4156812714f21a3c59f43299dce06041948104855b0d240938b3c83030ab40938105062629e456687310f81049e08287250302049c22cc5691ee50ca638f8f751c29049e0c08329020a0d245aa81271eea2cb41898ad30e622c7c095820712c606ca093c1050652119c5ab834916aa25444aa81810636))) (q (q (ReplayFast.packedGroup 6 0x24fc19689330ae637a43a3894b0e96247427f89210eb622dc42b83f711b601642a18137128e38fc4964947865a24cc714893f0ae637a43a3894b1c66031406080670b3e39a430090f70762251a71fc573117222dc460884f10ee3d0c30b803501b201b43cd8785061e18e43dc4e338e9624743a3894b1c5b096c47d4de99c5224fc19689330ae60314060860712d2174c716806700d239840328de90e223aa41918347123938b649f832d126625a42e980c50182181c714857300ce39b43948e2d12961d3c48e886709ee14f449680651be2167c6614e2d8cc604e2433c7110646219c3ca4e29865a24fc4b0893324061cfc2e989689c2b03640f689819f7601b24bdcd7d1a3d027604e897b0ba62602196c74312c238543a4874d018a03044a58589065a181487b83b11986251e1eb813d128d38563a48743127e03140608e15065a172c302896112d224b42bc87290e3e0194031801b001e388438881e706c205d441e81309c4315e47e34e158b26330a6ebc5cf120537163a4806900ca14342fa85669b671bec6d2d1390eb136467c190e7117136161b88ca0935318bc46788d111a621f443c87931b09087e360872d236618dc345916123d6126c333821f01c604024cac535015226542b589a8948719c4521401980220062497c0d3125d1e3602e878c9b1706fc5b54d7d884600d40364d6b86060bf40664d6386e20e4c18188e09abf1d1c373877c9ab31d6445f87931a971ff43804d43a0fe1e02696c5f10c4d207e1de881e83031df4173818106b204540c94217842e33fa694c59b0a59344636b90b49a1f0e3c680c2e1229933fe1bc8377019933b61bb877d05c23f12674c217072533062cd87e8994b173c7be4c81810202142e44c7791ee35ca632c563162e158218bc315062d06260a4901b0e4a437a08cd2570056048c0c485110231039607280a098c705b40dc4c4f989e2f4c2b68c309873163c4844ab1841e06e24bfcab112fd30de015818924d530763a88dc4982b392c6b982771cd5304e71d8d97054639d2607c07502e9302e09591b0981317843124c078e9a35625fec08101060d6a5c8c08517212efe0f1835689bb13747388d91054638ca26ec4dd05360aa46c544dd9b020a7c714418b831613725d6c50d23a52eae0de92269747407c2e34ba186c23c2a4a6c03b12992e66012908697230e7c0154b6b81fa04ea558cb6b0afa2ac21d7c7250e460eba5b6cd431d0609e472c46d9816a1b625b0c1491336437c174826c96bf2e7c2e446f385da1bca58bc4b3081504660a1811886530ca461c8c1495632d7c5b0857916cd1b363668d011c5a388218bc7511ab10c5618a83169167013c4594a9381fa3f6a477c0b701721bca366c8ef0d990c5e18b802a89d712a42754a4385d609b24d2c70f0a392676260861a91df09ec13a8d10912323bc4488c1c93371d447c6499382920cea4bfd26316d923be5e98c310aee3202448c57b0af22efa43fc2090c511b367288e2d1a591886086810f0e4d08160eb860683f308140fc44df94ca096c63b4095812a06d226ec5150b89136e57f84c115d5116667486ce887b0db4827429d801e007c031806907d210f20d5c00f003e018c03483e90881049e477800d026615a4107862b09b606ac3108127053a2ba42bd8b0e853b00342b4820f0c4a17ac2e5862b09ba12e40d5829d0af6116214ec00d0ad2083c31285eb0ff622442e5862b09b6135426f84dd097206ac8b286cd053a0c3424481b5037205fc08d887e853b0e4c1aa82db053a3fda4b1c6bb1e991b3626d836106da35044c08104824f00341078625112218ac26a84df09ba06ac4b1800d041e0dc409383930e3e1df4170830a8c4304cc36686210d1f3dbc5aa4621801a04cc2b4820f0c4a1b342f587fb0c5613742e584db03563dbc589868f091213e40da81b90c4205fc08d83c112fb36a42da487f8c62264c22c84f90b6a431443283c110fe2b0c39b8aee8d9b00342b4820f0c4a224431584d50d9a258e304818d091206d2366c00d041e1894448862b09b613740d5916506e20e4c903812712fe1c7c82c86cc915f2c842ba8aea90b32c5c87d47c18966110a3c8cf7516491cf639e857b0ade2eb239ecba30aea302a11bc569100d06f63a686768267003409981bd0d6a08dc10787910c56139c8e0818d1eea1cf20dec79103570034107862b0c4a121424488910a5606d439285070a0a06ac1b881bc8f3318c48e447918b3600323c5c18d0b911cf600686250c56224426c860883571f040d546838c461c0c3bd41bd801a33fc3418355037a0a44173877d0e3a14ac73183d1180d06f614e86cc835706f40d586248d9b0414343c6230c5617bc10643af875e495a226c39d08190fb626c84e712f90f1e3188688837b14cc2428622826723bc1e38237089a1bd40de800d07da2e445878b2d0d0e0ecc2e58133061a2d5c27c8757027222e445b886321d222bc78485b307860eec3178f8905b21b32343c4dd09c22e643c5413397222cb427c813316ad113600686870e4a1aac4b143c791de06f4006820f07da2c3c2268b910eae22e442788630e7a1c9435a8a43165a13e428f811b078d1cf65c8875711722c3c3438b2d0e7a35f4874473d89f22e44006875711722d5c87487d70782172c1d984db15d111361f681bd161e23840bf818d024e) (ReplayFast.packedGroup 6 0xbc35d8d0c800b021c16283d30d6a1a0411a87a51f6a0234002802f051233f226ecd17090a1aa484882bd80460f9211ac08709ba342c20f8e4281f7097429485271ee500661d181e704ba14a431586250952149c0438069073a3cd4301801922ca03ec0da401980320e8c1ce81e704ba14a4315862509523cd4293860300a6034c0d3860b03ee1f6c3d2802f011e11ac1f2863b0c420e742548f350c0601a44748de68033079c12e85290c560e8c15e916d0a6a0e7430581a701a607dc3ee88370f920b1c31285cb104e146411a808122ca23d42a285811a7a006211ac1e704ba14a4312862b0746180c1ce84a91e6a01a430581a701a607dc3ed87a50fba1f241638527104e03ec09282bd073a12a479a806900a6034c0158235037e195a11ac39d00d2014c01582bd09523cd411a822d198a3a9c17c46578a6a04ec0018103011a08d41168cd7054633522a2cccf19be06fc19cc103027503ee029810b1bcd01b61d1860b034e034c0fb87dd106e1f243cf82c703ce0974294862b0c4a12a42938053104e1464036833900d20e7479a8603057a14d42bf8ccf037e04ec07d8103130202046f3433981a6182c0d381f70fba1e7c0368837058e097441385290c16146419c43a38c16069c06981f70fba20dc3cf82c703ce0974294862b104e1464209842b00da0ce66698d731b963582132c1e7010e097429486250c563c642df81b50bc211f4731839f0c16069c06981f70fba20dc3cf82c70a4e014c413817b068e09941d18e330a8a0f5c19c822d21050ce6209806d07ae182c353825513660ce22a2c47d1cc60e7c2a243a38c820e8c2a2c6a307c90e8e215867b0d2219d2132c25d0a520b1c41381e702f60d341a38125010e18943158f190b7e06d42f285e100a6069c3a988e50e361c7c0f386250c563c642f3847d1cc60e7c0428b910d4e1a8c34b83e504923c341328238858f079c12e81a701a6209c30581f70fba1e7c0a882c68673146420983d700da15fc12a8d0885f300e480c884901190b1e294862b0c4a12a41ca84851d1e104c0368d4684bb209c0f38e68849706fc70a406b82a2034c03581f5037e37cc20f8dea80d700bc06980870fba1f6c3cf883900d6014c209824b04ba0b1c32d82f91d2209ec72142f9883e3bbc73d889f1df90b1e02983e50d6a00a484182c484bb1a8c34f83a307c9092e209903b224a0ce435186a70cde0f94014824b04ba107c60a428782a2104c68b848503c612a402980d30c16373402e81bf03ea1f743ed87e10fb21e7c7da878f050e336c1ce8f350c060f9441d86570d461aa43778676850f12142548cd9050e335c041909105f21a5c34982c685f3398c37782c799ba1514671428780ee0a7c16382870f5a0be434086bd0dea1bbc6714cdb99c200bc0358dfb19b609e47f18df89bef3eec0354ce19c02107c6704cdb99b637dc6fd802f1d5309ec0354ea7890a3a3e3848e8381ee13b273ac2d50f59372e29d857e80db00bc036498181a6337c6e5802f037e26040fa4e71816a03242764e69a306166c0be862502ea14b41a381e10227044c0a54e63894a48d272ec0131cb9398610e829b0fe9397e35586a52249397601383e4904f079c2cd84370c551eae41387aa9cb31ac412343af875e0d52728c0e1206538fe11782e304d538ce25683a5082138b607b843300e9128e25184970c2938a636285d50ed537c617582709bd30bbc3804ddf829205ea127c5cd0c2d015602a824e9b4f15cc6ef4cf589ee15bc67a851e9b231cb4364876a88c312bc2304d718e4a1c7c2b04d238d761b3c5c68b869a3f130c1df8d138df246ac3274ccb8d7647cc1e38ba188da1be25b5c1cf092a20724d7c88711a5237646e875692f7117c2e147f9839e0d8c4ba46658ce21102142c347040e0e3210fc6bb0e5618dc7e68f0b08b24a2c45c88bf039e094444387930cca018410f4225844a1fe4142497581c6125440249718d762e841c982ef23d5252e6d38688928f15bc6c849218cc63aaa44ec35901061a943598f5c846b15542a8823490cf3e4c1374777839a14e45b54715893e47c2335c49907360fe22d4c9291ff6227221cc43901e2187427543f78d3a26ba04ec93f018a030430383f7013a24cc4b485690f2a22dc7848fc30ba604e416c8cc311b6230443b88571172213c397806700c601642cf892d09ee441c7a18e210c2a150c2a084ff037e038424987b10f1a1e7c433897a813b25841fb893f240616a404e43f787ee25a2330d0bf0a7b063474743f7927e0314060860700d2019c0328661240624cc39a89610ae63b7c7348df10a7a219c1fb891c8cc324fc2e989328a7f1c7c38e818d213242fa280c18d125513fe07e85010a850fde1b5806700ca332a196c6ad00190cae0958d70864b25d42628970826f0cb4499893f026e37a471485cb0ae61ca43ad88bf116e221c40783f71c661d2c48e874712961ca419583250e2a0d843c086b70ccd0fde394874712961d2c48e85cb0a7e38b42b9875b117e221c1b887810d6e19aa09bcde91c5224fc19689330ae61ca403480671c6604dc72f8cc30f2a167c45b892d10ae0c7e27b8540826f24fc1968e291bd238cc3a5891d0e8e252c49985730e52019c031875b116e203c42b83f70a8604dc68f87750eee348c6898661063e1ee21fbc7170a7a0caa09bc7291c52)) (q (ReplayFast.packedGroup 6 0x42b23b9c5f52159186635b86f70c321e0a3b8c4c515110f2601d83c90f56023a33bc5731e010cf619e86768bbb15cc3ca45478d5a092217dcdaf1c06360c6ea8e451c9211bc2d4406b80d60bea085c5dd1bd6078c3bc81b50372042c08d817f01020d8425b86b70b9606341a786090dd6402c3a68e5f1fde1c9c6fd84f50a8e18ac25c84e309ce01b4351877317361dc45e48c2517ee25f462e4b9b82361dc47b78b9b0df2228c4528863117616d474e8758973731a45e98c03187230c23b8cf4b0ee11dce08d8bd10ee62fcc5e28c2118b225f61de897c8ee71dcc5cd8ba5077e2f6a3b9cb1108b2046c3b98f6f17fd1dce2908853109a22047848fa70e1a1dca5e8cc6717a230046478c2f187316d41df8da88bbb06d43bc81e30bba06347df45dd80d201943bc81e3096e06343048c390bba402a806c18d0c11402e3bc84b720761a843794fef859e3fbc02287030e0a03e20f7c1bf03dd37ae6f58f2a897b15f425e85d51e8d401e67f88491a2129263a385ef0dca1dea51fc391071e227c3be43fd87fa28fc52443a9875210221f3c02907c61abc1f34ffd95ca3fee56d8a4187862b7251fca3f07fa0ef452043fd87fa28fa073c0e701453fc65c68fb7239d217635d922a8da70d1c8b3457f8da61faa24fc49f0c1e14dc1fc885d0afd38663a3877e809706d402581b2836f014402681b6821f043c70c4fdb8bd218a4253855e9afb402c379835493370ffc3a8850507b210bc18a8d7d13363e4c0154fd78216064a799c04b1e65027e073804b013d3f2e2c9900c9f931b4c83a479d89861e727e1c4c1215626727e0d2010ca90fce36083f30f853eee26286f89f7339bc72782771aed3ed65948a2914ee1f0c5954fa98da61df21bdc14506260dea7d3c3c30c9d3a763958b32880b143c20285628c87190c74e4fa18c7646327cdc4031f09364e10990729b1b097c1a24c358bd6473214fc29f1b26360c14d8d8c85c730d42e98c5284db0cfc171822f0e9e09b27c6c1dd22a53df638e8725067d3de6182838e8b6f112c88d85b69a2718bc6894f6b8b1243427b2c3d50a653d7e27e84e49eab0c8c6f94e738ade3a925cfd0bf0f16209c5cf4e2b8d4a1acc006433d8e461c6c19e42a385da453a14fc29f1ce60a8c71a429f85520a7c7154f51816e09aa7a7c39d08113cf635984ec9dbf01d48918ede918f124c20a88c69e7303dc79c47b18cda19cc3934497892e0b643d84f3985c23f0206dc4152091021e06d80869e5b03cc8084f1b866e0e4278ac06301de0332378c8b1224d1a7605c807485cf0b9c258869d0de2118c01486ad052d398e7d4807488fb11f47314f118b7e3ce2035c1c100d53c1e13d8e4a9e0715442aa8f928cd318bc3344ee989fa2e8a773cf17002e38b276fc01708153b5602981309d7b0b4c8974d899c76396c13b8d46840308043124cb19b2636246584eaf82e2202a705cdcf1c163812754c4f7078618bc753c51d0f9f214c440864e8207040c3e74e8f883a10546ab4e55809201d26fdc505218524461048b7691d324444744df9898a186a28fc4f70ade147a488c35d122137de03f8deb810206d26edc59721ad37661eb85269ba71ab46e8c6a100192e8e22590cd0b6502fe05f80bb010a02045d148d991b232026e6c085010647b26e5c0830102414246cc083010223626d2c6bb251535f609281430b1205e269ec191051a306a0c8c02b032249aa22bc4570bc6170a45ec5f51179345e6fb81f69a1f0f0c8e74ce399c62c4a686c58b0bc2188a680c58b20c533f625885c299c70f0c5804ce194562cd411f8a7890bb20a442e4cdf831a072263fcd6b18fd11fe23f80eb094a13b266ec20f0c490a3e147911499b73e8432742618592098266cc0dd1af9335e2fd905c815302a44cf4cd5842618aa1a2c74f06891cee39d9188999f396c6f083231d35331e31b86b922792efe0eb81d124a12e861b8917519422e847b6435386a6241434d4ba19a1e493a4e5c6b9174246ca310c621005527261b8838e938f43a486049b3851a0d6a4c0c0151fe123fe1298fc891eb1b6c3f548e589861c0218bc3170055227e25b8d0090931d242fe877e906f0ef476a482783ba2efa405c80b11fe342a405c80b04f209dc71a480b9c4e09ec72a48098a0a1ffe3a881490ac51fbe2e786ce8f6f1cbc2e68f488f1f166c29940e580860392349c04d21e11a460a890d08cf747442bd92008cdf460c2c1865780a614aa301cf4309ee3d7a2c0c4fd22f5151635d868a80db12dc03642f78fde202417b45278a0a1ffa26ec6c10e663d321d1c1c101c21eda199c1970dda12dc3bf42f9894e103a163ce3b1d0a09d472d428999fe1dfa143c4170a3627b2132c23f168d09766d28700846b2b3c11f8a6c83e7011c7a740fb81a6068c494904303ed021e0198ea880db0bb4377406b83e61f7c405401984e209b41998f92800b03ec00c806d0746099430581a701a607dc3ed87a50fa20b1c0f3825d0a5218ac31284a90a4e014c41384851a2e3a9c1ca839303c60dc41b5836d09ba13b40588087000a406411a9131050e042c0c9834f06a216b403582f8846b376c663841f1bb1001624284a900a6078c26e84ed0fa2149c29480d3000a0d4414391311ba6331420f8dd0810f014c32d9036800b1e9404382c5000a0f943519125046a02344e389c91396) (q (ReplayFast.packedGroup 6 0x2d4c02a80db16722d5c7ca8b550657015459c84c9069a0cac46a8943233a2d2a195c055167215c445441e180aa036c29a85ff16722d5c4a7895309ba367c5aa85731b4e1e5409c88df117222dc46082d913be213c42b887703c22ba41958b0f09ee251c710851f0c2a128c2a181c101fa00fc0708fff015d0cae283832a83c3015459c8b550ae61e544608b570dea1aa45a1885b161e141c44783b100aa2ce44a78953027a078226ec0db0e3e1c7402a85350bfe237c5cf89de897b15cc75a40db80aa036c120c6ad1925085e09683d90a5d07862be8f83118221dc388813905b23d1c25e861723960e8a06dcb1f01b62d0c10b8b5516a62d5c02a8b3903c22d2c36081390ad215f42bc8ae9161e14141eb852a83c3085c5aa874d048218ec7c281e10ce909065a980551672100c6ee421796a62d5c10b8b4b1b32235443b880700aa2ce42b485911f0e2ba210bc743042e152c3af42178c763e146bf81e185d61ff206dcb1f16a6036c5a5874d042e2c3c0f08ae900aa2ce47ca8b550b0e1d7a0f0c05516722d5c8258afd098a3d3435b8f7500aa100c3a685050b0a158c0f0895112aa09043028111019607248f04241a1da43dc08483d9079a379a10bc05516722d4c5ab88b515d2085c2628afd0d66324a10bc05516721d3410b85690af21d7c5aa421780aa2ce47a3902316a9036e02a8b3916ae366436082170c5e13744d788cf11a2234c25f887d10f21e4c884864f0cce1bec02080db043620ac3f282a704811dbe104876e842f1b044d48d988227044c823852c80ab085c2f58b550b9601545a985a7069a40bc10a8f2116962d5c3608d9911a61e4c6b248e7a21a432a41dc3cd0a551e762cd8f728bd7085c2e5895112aa1e745ab85eb0bca17c42f78b1f165a1cbc27e883b0eb222e443185b502fe35ac1b8835907260a2c7b1483b8f3a2d5c10b85e5165a17ac58f84fd0e5e172c470817f1a5e16d2408c8110d5e1acc0938b428ffb12dc377479d80aa2d4c10b85cb1f9a22fc3c988b910c6213c6a083610f3a083c3fe8701097218ac2b4883b0b362c3a41dc2170b9620ec59685e123ea2c7c08d8cf4907713e47b885b50faf046c71c479d842a01545a98fcd13be0d7453f82170b9611643608b4b117e1e4c6a083610d6e25444aa87fd07261c0417e84b90f3a2c3c3eb8b2d0bc6179c6b547d79172218c42784f90fae16d4392871f0e460c4c0cf883b19ea3dc433f8b1f0af6100c574479d80aa20443158afd0ad2165c3ce481f8d823c2a3cecb530f3a2ba226ac4030e9a14142ae4217842e2c7c111c58f0fd1085e10b8b570e6a088c57e881f00aa2d4c62482150c4e189426a85690b4e2d543ab88bf0f26352c4a88955087922b66f4839488fb43dc23e830684470854660862504462c3a41ac36b07210d0e2bd8342903f085425c86269023277c3f1c35d0d6629fa341c62f0e75088e2b485a50b4e163c5748b55103e2c7a10bc223042e169c5aa4217844615a402a8b530fc612e43138811163e162c82a8b7915d22c3c2618afd042e29243418cef1695085e4a88955042d1a0e8f38b2d1fbe0f0434148118fc6088c397805516a615a42d2859b15d22c3c261875715fa22e44278cf70d051f8e3f191cd15a51f8e11187e30d6e1cc402a922916a51f8e1118569115a475c58f8b4b1f1622e445f884f106616942cd8ae9161e3bfc40183c115fa1a0e3578b42854712ac1514223842a18a41b887811c3241fc1c94055a2160152035c8110a5501565aa822315d2015435486ab0d5a2d0c57e8a7f077e1a0c03588b910fa3a82341c22315d21aa45a186ab15fa0efc02a91d9169618bc8e48883106a1f8c311868309721d2458f85751dfd1f8e3548b430d562bf41118ae900aa47645a5862f2392220445f85691f15088e02a84e111ce2d5411191d916961aa435587e31a02188c5a18afd161e2c7c2b48ea88f9f0f0c3e78ea491cf0154679422389c2015435486ab0fc6088c3118b4315fa2c3c45c85690b160f0c4278fe484471ab464986ad14fe0154035cb570e561d5c2b48c970c4901562e586a90d561ab45a18afd14fe325464c8223163e01ac5aa88e715d20efc4bc862b205e1c242738b4b21ea0fd47628e91148a26046d080550552390a4bcc599161e33dc4298881090228c2035cb1f16ae1ab453f86ab15fa1aa45a1806b12f22ba42cb8b0f0786251a4bcc56916ae2c7c39a83bf207e3f02035c7350d522d0c3568a7f0d562bf430586f50c56435c3848ae9077e15d41ae8fc10e223a5470e823f01be01aa111cc99192a2d5c3548b430d5a29fc3558afd12f22ba41118b5506ba277c7ba8b0f106f15ec41b4c998d5a29fc64bc20f06ba277a64ac2150bde17c44a889551eb24712649ca7f06ba00344ef4bd397a63c141aa4c698c5610dc0ba4c6798ce32543648c9898cf1aec3608c92926b325c64e86b919350bde13a82a901aa0bda219c433094e03c403182dd1c5a3b9c76f8e6300221d3449a90011efa158262ec1c303821c4261cc23f16890fce17983f2935f18bc6cc89af1315240635d8901239d1bf637e86f898631b04689467d973219f2617c63b2185300e1388c0185d20d525edc34d1c752f4e174827297a333c443d4089889602243444bc98c5e3e9a5cdc86310e6069430b4a3f8626433a4bec37120e91eae1b88783947e) (ReplayFast.packedGroup 6 0x1c541c9422f80c601d405880b9081208bc012851112aa0c543d8422f82e201d405c80f101de02d4058891f02d61d14031802b04621ec411782c50462102433686710a1a154489a8629001a30fc1ad4049809210bc1ce831700ea02e40b28171161e102218bc42f00920e7418b869d1e0a113458b840b1f56032c0648273004a08c41f389b58b220d6a34ec42f062e1c54024874500c61a741ce89b50ce619c420485050b122c3c0928f9300562e44041807f1b9a0b1414f864512312c3e86889b4862f01242178075073a10bc0248063016202e418a840b0812099c336831689a73b3c77084151de1024604884d2899f124423784cf01233f640484afd8b2e14ca18bcc1d062d261e6388c91191a322c4c38c5a95d3201c29746778e5e19da52cc5150a2600aa3a2c227008e1d1412347638ade15e452c4745844e011c72942a38efe1894151862286970d2c3a2876285371d6445c82511b660a6c34542138e5a331a07cc21301f12b4e6378c470ba6323a53fcf290379226e041889a946302dc065911093bf2cfc2ec8b18938f30ec63949af88da1a224d4c37106a926467c5909f24fd25f67698e770d0a3b1a4a1c94308163eac83d485b90b63ca24a9c1c3039a373a306c9531c36183462049798462300a4aacf5100e9188603180450c41254e3078c4081f7372477d8ed11c3e36b477a861308e603ea4a8c23f1509253e286856092433ae44908e5a928f2c942b78b149287191c22f869e913f1df444f877e926b319c49a466b8f5a3fe433548e38c5e472246fc74b0bca1dfa46ec59f1ec9223e2628700821b164c0a48177111e0094288810d0fca2d8246ac5051ed616243738807073a14aa466c6a300a90af600882bc918f01fc16248a9886e377a0bcc00f0036018c0bc488f829205dc6ef80450261216e58b890882f304c40bc484381a60242418c6c11f7520ae72e8530903b1c7c2b148118c62336a404c4c909862f92403c125025a00aa3fed2671eb90a8e07a82a28fcb1d347e5449d893a3af23f1c735212519a639686688f97085473441278c9a049a099c64d02651a36063868c8f5b126490d42178b3e085a3afc4e31b251d6e159926e8c871d34321471581de398a036c77900d91b9e2c4880887ef12c41fb46d58a6e1c520d7c58521b9027e0d7809e8d8b1d2466b466f8a0a19ba0c0c37f03011a3e2cd90f28d1b0ddc73246678bf241da2c8c5051eea238a27fc4ad1f563cbc2a487b117550d7e2df8f8c867301447c041c5838a0ce2195c2e904e1093e1ce87ca84830f0c2bc89c6846f167c86c41e18c5e44646f28fa681b7174c8ff405580aa2ce406d8b1f03c2015459c80db163e08dc5ab85d306562d54120871109fe2b4c1b28b5302721cd43ab88c110ee1b14363824f129e254c7a38f950c2e133457487ad19260a643af835f034a167c67a8b0e89ff09045a9823716ae0cac5aa80551672036c58f85d302721cd43ab88c110ee1b143638711129e254c18e8f470c2e133462e881c8657036c58f823716ae015459c85d304822d4c1958590846f08dc5aa895112aa0d345d04237846e015459c824116a6131427f455d8e4a1c7485685bd1e75093e11b8055167209045a984c5049d13fe02a8b3904822d4c06d8b1f0ae61cbc3ab88c110ee18542e588bf0f263eec35b90b0874732a42e1424f80aa2ce406d8b1f0ae61edc596423790222bf206dc055048225444aa824f0ad213fc57483a3161e141411b8b551eea199c06d87490aba17f42fa85fb0dd61a347e586e7022203341088d628d1b0604376455d8e921dfc7f6855d06ee431a06dc0db1fda065a333c24f046e2d541d18b0f0a0a15a43338ad30fd6036c80d466787462c3c12785690a0a13fc5748055167208dc5aa821704822d4c8258afd098a25444aa873112fa2d5c06d8fed16961b0490f86fd0b9e0d846498b2d060e264469e4237846e093a1d1c24f00aa2ce42bc868e849f204457e868f00aa2ce41208b53098a093c4ef875d117e23043c988770c2a172c1d18b570b9e262459643a384822d4c02a8b390e921dec35b8fba849f093c5ab8749032a01544a8895519260dc485688490bea17ec6b5818107260844066424f8ece015459c824116a63dbc5aa80db0fc62bf426283a30d1a173c5a5824f1659159e36a87ea89e713cc3ca424180aa090227fc055167215f4347424f8e9a1434127855d0b261d348568b570a1a093c2b3855d0cbe16b457484ff077a199a27fcae90ad2015459c84c508d614d427f845511163f0c42181a510a2148c333c589161d13fe37a805509d22ba42b48ec109fe2c3c2c38b550e56237227fc1950a323d0476a8dbb034a055c707424f88d6143474985c2823f3f840cd824e807f13dc39785790eb6388445c88b71182213c42b88770a3e3d0c2a184ff0c2a00fc0df811f01c2233206dc5cb16ae1cac06d44dd888a232422143a396a6015459c8b57098a3d1a0f0c5730ae216445aa40db80aa036c29a85ff16722d5c4a7895303c22d4c26e8ae90cce2d542b98da70f2a04e445b88c10d8a1b04363885710ee1d7c2cf8b0f09ee251c71083a30c291d7e02a8b390ae61e5446088770c2a015459c85730f2a22dc42b81390d8e1b043628da7129e254c2628afd21f22c3c27b89471c420e8e2a083a31062231a333c4dd0b2332ec57444dd83c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3e8e390c0833717341878f711efe21340cd8ee2861f067c5cd914285cf112c8dc429d8b96475a133c0250a2d06ae8e38db682f31d1c4c14173831a42e434b8358826f14f43c540dd974e12345e340d1801e29644bd802a818b003c32440c38b1243b2060c5e50ef502ce5738aeb15ca3ff457184c51a2502a61bf86e30ef90276007837124ce09a44e4924f0e3e453414989a880d342b438e83711c321e0474685c319521aac173406786ea459a032c6db23ad018e1e8852a801f003c1a6800f0cda3dbc90185cb1b0a0272007c00f11f501664ba86f8807b1c9440e40318b963372007c00f1985007e0bf8f3a803b15cc3db400f801e03442cf80c5016601a403380630882110c1ea84ef003a006e384880a801f006c00f8387068e003a00fc01d0036019c032833507120cec007c0d10866006c14e81e7001e02a449f8413026e02743bf85cb003e00c401e899f04ce3f1a00dc0d1127e0a74007839d086604dc04e801d00360d1c0548413003e00c4499803d92c224b43ae88b710ae203c45f88871172213c3978fc703d2037402c84f706f6441c2a088db123a00d41cb8cd9023a124c3cd879f07f61e1412d8639061e0c9c24b873a806323c447588ed0e5e1d7427b8337117222dc4278857220e150c018824a803f185443a88bb0eba258200dc06700c6172c0d5877e801f00740b9843301a2030449f80c30166007c0078179068e05a409b809d0a72006c8e283850efa1c1401e830b0d621acc1f4403d818602cc0338063070a0c2c14c86b305820c9401e81bf064232d41f78ca2807b01940318cb3198a332464f803d03820962190c063037e0c8c65c8d491a06329c020825882f30e740b9c0c102de019c031801d1b110306068843301520a740328063080e00740bc8d0907161492054c9950151006e219829d01a2031406083210c0e006c007813102e50b560f5878c82e7079c06280c30166019c032806302e604dc00e82d51a36202c384836885ab1d9c06280c30166019c03182d510160e143be870706d30c2c35984ee85ab01940318cbf199a341c0df80fd04ea34dc1c28d4d05aa0c8c837902106d10c860f3843301a2019c0328063064205cc09b809d0efe00740d54321853a0c82203c06500c6006c007840688670344219829d0182006c6e281930e9201a40328f3b0e4a164c2b1429d840e0344219839d026e031406180b3238a0dc4856877d0c1a38ac38284ef06161ac414e460d818a03042c98169241906ae1c2880a803b003c00e81ab048d14962928d38873b0344927843281a30e7406841ab801e007472940d181a224741a3862081a3019c031800f003a1884068838503561ac4123880a83ef1cc412e41f185e609720d5c0d10c420e140338063001e0074126880a814f07dc05381f081a319cc2d2860d042a0d2406180b30726034415a835506b21c944c7879d0d6206aa339c5a50ce6172c306ccdd19821832339c5a512c2085431589590e6212e410a89691a820d846ac467185de0972310c5a50c4119b62d3862180ca018c10a817a8c1b006c007813123bd14e603380631c0633ec13b8e048a4b019c031827b04ea347227fc6b900a913c62b984f2886704dc0348065013a164c90287cc880f04c40ba439d8b4a1384034806308850dee2b786d0866f099c710433580ce018c366409584160252198c29506b50c5e83e8a7a862b141c61f42fba43a4482134c37124ce1eaa133c72f0e6225ca110c2211ada149476d42318e5a1cc451c422184423a3c6b0422f935e1be20e6d2311ab506268038cff20e904fe4468aab0ade2a8203fca7900ef15e45394049845e01dc0e6823101e201240228074809308bc03b81cd046203c420386730ce201243a2826702aa05b421981890042004403f80bd027d06261178077039a099c203816d04620bec0788063062a09a48a78188862b08bc03b81cd046203c403a801504ce05b40aa82fb1ae238fc600826a85f708c4078861f053f1aac2754267845e01dc0e6823101e2099c0ad85570d56189480b4267845e01dc0e6823101e2101c0bb858f1a9d08c633986710e161c5403180ef080e0b7403a801106f603320e6c0771e2e102405c86710e161c548a49114827f339c031815502be05b486d813f010602146e682c5053e246448b8913122a0f044be413f8056033428881d70ac103567fe8b0b077a2be203bc22f046201dc0778075008a03540b6883481f749dc4ef8b2681ab08bc33980d51e3605da06ac15507120c5a03bc23104d20c7448f822f0ce2018c07d833704ce03b40af816d03aa01d400880cd091e129c2598eb91d0a365c6da8eb51bc2035475b82cd00ee03f40e68539027d099e11882670cda19cc1ce823101f60cdc48f822f0e8a05dc17d80f1206a129c2c784f085f70cdc0bb8671066a0c7433682fb1d0a365c6da8de11c120aa484042fb89fe0bea06ac0d51b2a038c6c740d581aa035c74040fb8e8a08c43108409017201d4022802d0966123c78b8049123e0cc43388673045e03ec0ad831681f703ec3068ea31c763ae47428d971d62038c37b82a9062918861178a3f04610f9e6cb81a31c110e760228621016201d2198c22f04620554339831786260cfa118c22f0e2a0e3c117871505d209ac00a807501da0e52117c16b045e0054198834704610c5623980908463) (ReplayFast.packedGroup 6 0x3dc1854763816e032c27743dd8ec60f724b0c433100234a244fc1e30c090dce1eb9224828b0d1c1b981450675216e50189fc8c7b18f442d43838e960e0c44f4959825608242cd85330c561ab445981b892ab46bc07284448db3167c87686d921ed24fe10a8b769267271c6284931829a0cea0c3c1fb030e4702496c59b1fa90a9605a82a4809f013c0dc492586260dac0e491150222363248ec5070e4d0f765268573149d0f461ee852d0a560f4440043dd8a1210cc40083dd0a6519d639085510ce920d633788348caf195c29649138e56173c7a448eb8cde160c41ac3e520bd1e6e22383068753129c1d44771868e085441a475fa39a12dc3f541d986260dac0ec81c8807f174c01f4067868e019a100c5a504021b7624688ea8db30f34400450f8db21d7a19ec74f05be0b8419e445d868e169436f437f86fe18942f8848c88b716941bf82010919115e2f185c308ae0ecc22d845d1d750d4e1b08da685970dd448942af88061b9a155c50f0f3506ae1658ae5122e2bac0d588db001a04cc2b4886a835702a448b86dd118221dc45b8f09117221041658ae50356236c352872b055e2b0c56d891d15c6131412e82ef0556427422390b915c23294791836121350abe48e8ae30ee20abc30a8f7506a50abe2e585cf055e2a2a48ec59b10d506ae46d891d134606aa48ec86b0ad206ae3528adb03562b723b8c771151921ae107872b006218ac338c361097219c47e2482b85de21aa165caeb0d661a9c48b8ae501521b7445f8793059622dc78488b904a221f414c80550e561aec1f591f322fe217487d83c70df61be424a821d06ca038c2368977020117ae10789710bd50b2e5b2896d12de20ac37d8f0b08b21be416580e316d5246621e86cc922f02a4577482b8d761a9c5b1406b8a0a01aa3f4c58320bd01ae8c1858300d5026e04d81b48f6317843f446df841e45943d88cdc806300c46a046dd8eb23f343988b6887571b7436f80cc81670eac3e140a9815202cc48b882b1ba6236a415c6ab06e2499c03486a111c224641c58fc5187e064c7eb882a92330dc42f88bbf0f021c141c949178d5a02a2100c5f104010fbe2b983ee91ab1d242fa877e815302cc2d08ae501522bb457589cf11aa24941b8891315861cc43ac88b9117e094444387931442245c57387470d4e1df402a86b70c6247cc37c89af0d662b6a48bd193122b1a9c02a49138e960d1c3c1490586661df247dc87b10de48aa478c74704d123ae66a80cc8ef714143cd42a385461dea0d6c0b7204902a6054836915c902a605981ad0d6a02a46a942bb8bf60332054c207015247120d6c0b31aa60dc416082bb238a06b41ac4807847e2b921c4c389100d239e2f886ed0f01227e2f8877e8f3b1dfc932877c874743c43154353a5062b8a14fc79d041a033407581b881670dc40599267069a1eda059cadd06e202cc1d1829f0e923f249209075109217d41b886ad11c20d4c0c9831b13510a7e05983a306e2227c14f81ff215e0e4c473882703ba1c7c7d488e091cf0dc444dc7050f010a7e1b89267053e0c2418284970d0e1df43c0871f0bee0d5479d8193004a452a14fc39304221a1c3c0829f0e151c1e2fb878087170c241c544678e0e1e021d1c39d1ba506263628188873b0dc4933820f21960e4c184830109e624ac0c2838b892e1a1c23340b391d6268c47580b31c56239a0e0c371247642b2070c55d074502ce475837124ce02cc0708749248221242e585f50bf606040e0889b019a08441c9869d11a9038647585ab073a0e2c57240b391d613a41f0837124ce0654103839301c216ac9209075109217ec35b869d001a1b6c0598ada838323c45e340e19d7e3b3c7788e1d01c207040f687dd0fb61e7c3d28cd9129a35cc48f8daa91e32f145dd8b97176a131427c8e311e92112c3968bc302f22f02475d19b113f23ac44f48ed8e3e26a2475caed0ade2b7a44fcae5113e0da4473c6b311b7273c46ac35d14dd1a6e482819306361a6a44fcaed15ca466c1c5c38b1ffa0dea054c75b01d226a4185871f015113ce66e84f306fd226e4f781ab13d513ce2f884f280d31794034488d81d2028a007c00f113521d60078a5884d3003c13442a3801e0a8a426c00f15d1073600781cc901f003c46a4339801e0ce2403c00f113d200600788068f6f003c5d047b1801e239a3c1c00f0f051eae007899a821f003c087479d801e2f8a167c00f059d1e6e00789308f1b003c7ad4189801e06223a2c00f1f591bc600786f08e2b003c79c470d801e31fa37bc00f1a79064600781908da3003c85b46cd801e306a1d7c00f075d1a760078d6a8d1f003c67f4687801e3442339c00f186d0466007811883f3003c0fc443d801e10f2082c00f02090fb600783ec8cdb003c4004649801e495a31cc00f24d518860078ff68c1b003c8a64563801e1a3a17fc00f05fd15060079088841b003c106453d801e424229cc00f200114960078f2a8a2f003c826450b801e404a279c00f2005125e0078f58819b003c066448d801e3c32015c00f005510ce007850a880f094444443fb8d5a1a8409943ef8b9a13ca1cec4e907c20c865e78b9d01ba0c845de438b976206ac5ca437f801e1a1a1b4c6b3066f1a940934335801e03247388be2864f46b41c94289801e1d1c5248288864b0f0c120870d0e1e3a9a190c4c51d91)) (q (ReplayFast.packedGroup 6 0xe2c69685f108cd1b46354899b0b361b441eb87208da31ac44968cc10972172c35186d100aa27f44d5875904ba22dc7849233150a0bcc51b46d18dea24b466084a909da02c405b80f101ee1f2c09681250da21974138880b076208c43ac88b91082288c5078a21173626da2a0cbbf0a8131261b88749248241d42fa869a988f2eac58a47738e521dcc93e4c4180aa1adc35c877d0e8e25d261fcaf70afa2b6a61dc8db0afa30de4ec8c3386ba29e2616c35d14e1309e3a4877297ff12ac25b862297eb17c40664bdd83ba033217fcd7d05fe1c2a148c29112312f5e2c58f6094ab1f4c543464b984e309452a87c3155110fe110843f0151099e1338f9280470084011864a96730f8426980a881cf039c3c3862a94a312ac254878086470c8c6a84a4b9376292c0458a1c8e0f125c3828706942f2fd462d844b191528465088a1b1f76285a50aca511fbe297a47dc8fb22fd284e50a851f14251eb6116906687370e6c89987ac94cb09d473546e18dc61b840664289a2ca083c1d9828909c6138426b8b3906e23f143c086e30615294e35c844b1295293e87a8220948f0ddc6af48ad83ce22b2203d1b3080e464a3e9cdef20e2464a30bc1e7070e1f4c30b4a0d82ca30522b5c3dd14ca296c2b58a52940b298c523830f149d28065068a010ad628125dec2f31b65239e06380c906f2239a3e0c7c109b903765de80dc973f2f5c5ff45118a222e7a553caa717ba022c5004bb98762461a5d7c09f1e6618aa068c71d19021c6c2f285c301a21a5c11c4ba58c5a42ea2eacba50ade15ec5d744a3876214c209cc4a30baa04e25cecbcd173a112c5dc4c23894e3a0a60bc4850d6921d68cf88750b892fbe0728c6289a7134c5f78ecd08363b125f7c421082e3b6a5decbbd18460ef41e08bf4977b0efc1e08bdc93432fbc5de4997932e15bc4d04c078b96378a498c9310719191e323869e951b1ae45464b5f96be17125f6cc211ee231625ebc3c3185927e60228f1e9163305c1de8bec906b0efc1e08bd68b07160c3f488b110690b3e3a682cf0cfd27de315862501ee1c244f9c4a909d9279e2f685e9092d26fe4f989f7137e27e46d889e691ef23dc63b42ab8c820aaa190c4e907c20c82155cc07055600aa213c6411bf510966198427084a10846b644279aae109c7664321986606ac274832098673b3c77884231ae52ef65e78b9d098a2ef259cc68f16710c8e66983231a4130ae16f830a983b3ac475184731b2d306e7e9912b0725304607e8fa28e7b1cf46268c2b0ada2f3217ccecf1ae631dc21182f91de1303e1588f8e981b46d48bf4c0181b207d2342cd671a561a146bb48f791ee32aa5f1c4a90c490016703800519612f1e07b9068978b3b9476b86851cf12f0e7588d4708463a8a37ec6bb0df910766a38eb1083a3aaa5e0c4c117fd22ae4558700977703d42774bb585c21bb246fc15f20590df61be88de8f231cbc395879090ff1aec43f9232846f3dd411b4ac7958e2b341928ac48a4321f4427864f0e261482453c5790c351cee2628fbb1bf2212c38084a3059a070c45346c98c6e1b2439d487f90fe1be23fbc50305a742841e3908f05a61fda5d9cbb30af615d45824bb395be15bc56e4ba5981a15d45d24b4396862c142b98b0893230a0c4c84bb182562ff45d3880097571aec8d04ba9834a37e25d3c319051a0d6c7a98fd687bf16fc0ee8fae846f0824095859b046e06cc299912107be49546074ba187860b9a5cdc08b17352e7e7ab8e869737130c23d4b698d723eea15dc5fd05751b6620c8d468c7b166c5b4433d8c7618f216ec2dd067906ae3aa81aa8ceb1d3433a43258af20c9217bd1770db10b2616482f6838f036468b4103838e040a1d7d267075d06060638180858f3abc1634191a4ce0642112c2d104491bde93386f68d9b499c3664b97a28a01524fdcea31d561054758485b90b615e42b989fa80a7014c1f44b95841a06ca5c8cb91176615bc5d44b918aea15ec608490586e224125bbc43d1f892dd635d87e296af162c5ab4187816a061a5b5ca5922de21c25b4c12b1ec22d9621b87ca96c716941048349156206cc89081750d62039221ac3b3086a337226ac58509a92d862d28fd496af14342f08fec96a708541a44b4b945615e451249d386e2386203fc07f06ba274c2bc89d8968715e42b78b189673350c1c9428989ae138c34782890be2357c24642a38b961c741514b2d8e5e1cc45b94a8d8d76321a41dc3d900a214ca219c4330a5b167c296859f10762002499cc3312650ab61568b348f9b100c2c98a8d0e4a051c41387cc87030e044244b1f8e6240e251fc72d147d0b8e17185cf1a7d2c3e613857918f12ba66ae8b0c955726dc1ae8a0e9543078c0ef855e951b1d34201900e9517167c87b4a598e9a3e6a526c35d136d25563c38954947f1cbc3988b7480d717840354a39887a0e4a3cdc5cb0f35280e00688da8cdf18ec3a685050b0619bc82f83d3039927f63a3837111c201a4856877d0d37077434d49eb90023daa43fc5cb097221fa4efc1691561271e7b088b31561267e2c786de93372a041ae89e0932b083c0064983871e0e440ff849682c7058c0b4839092f71a746744977809a01440dc497594fa0d7400689dc92e72bfc02a844b165d1c8632e87210a5525be1eb865d0e42167c295496d818e02d4185496985ba) (ReplayFast.packedGroup 6 0x28e216eceb51c3a392c6d58255034606646e38e01147a283400a826e827f3a8c7208e0d1d9e366c12a8169034636e2029c88d0f0e028c38586a111dd013e16e83b100b2014c0278923085a0f7489f82ad234604fa027c05300b20ec41f18207009e0bec1f443e392460f8c1cf405385ba016402983e10762169410a850f148a133c21a81b51ec2077426b860887430e8418b84cb11723f344a343a192460e7e3ab88b909960c5a029c2dd00b20f8480a85a5042a18942f3814b18d2014c76a82fb87420e7a16ec05905ba0ec4491842b0eb222e443e82fb0cba10b217dc50d00b20b74491842b0eb20f842c982fb040e013c1f4839f873e1e2a17dc8b910fa016480a83b11daa46bc17d8dc71b56392c0d4825488570f841d8858b0f62133c2c58cdd0bda2f5c78c842b09ae138c36f89c722ca305c0a8843d0dba24247e282931e3a1a7a267c923099d123643e848c85bb0ec4491805905ba138489f865d855a482c57444e180b20f841d8891112460164267c3171b82132e43e920b0caa09541ae8a7c85bb0b741d88059085b248c3ab88b910fa213c216848da41643a4586442d96523f7c58542dd8d4201641f0842d07620b7400683e285bb01641f086a1085a003449187570eaa0b72216c4e11a190b7616e8a23185a26fa1f1c923227e0bee17d857921790bee6708655062d0b7645c8317238e42f20bec0d7099d013e094804e828b2f8c31541418a0a1624426407ba2ca12345eb405980b20dac02c86d300b20dac17d896f00f504c688a81c922ba0f8a03dc059068e01ec35486b1071e457c165407b80b20d1c17d86a300f604c43548ce70d6210b41c784cb05ba494c377413180f601641a3911522ba0cec0ab839080f701641a386a302621d3c358807a8263016435486a30cba0d1c6e5911522ba051419d81410d620b6c929924d1e2a3cb400a813102f919767618058821b0d1c10a810c8c0f3d843038cdc8c770d1c09582071aa603940be42fb80b24a6417d4333841e470217dc6b1066618ec35182fb00b1181e07b89f2868b08540a48a9b0b1e27e40bd43338d6226cc35180590666016435189b3068a1dc4354834706260dac88a81c9219e493412f8025005205140c992530c0e118c18343e382220cea1a2c6b106890cce1ba874b0fd60b843548332868b26cc3518059222a49341f1863f0cb90bee3a7831306d644540e4892504be2eb417d8344936726cc02c836b071d2ad61a39198955f08541a3838c953708542c7814902ed2a461ba874b0f0526ce1a38058851332f494a40598d621a8c02c800d0d62016435482010d461aa402c820f05122b5402a897115b10a26358828900b223f6351800c85131ac4354805904021a8c354828900aa28dc0f48a3291f3132448948ed956a2a6c5578a9112262b02438c69d238920160d882b3072508061078805238a494c10042898d6201643518289001a08dc02c42898d620a221b2c64913650a263518059001a1aa4351805906ca016443882890bde08068b2820f238a080467682db11d921c602c8805841e0dc48e289f702c62ac43ad80e913520c2c1bdc71f19d90d9610780550e621d6445c886306f623f41b285690af63d8440284e310e2470465688f886cb0154398837b041e23f43ac88b910c6213c1b287d710e223e247ecb1112e22c523ebd2970fae3dc247ccb2f12e22cca438c20f031a11de0da804b21e22d821b2c05506f61cc43ac88bf0f2622e44278841041e11dc40283bd0d320d92402caeb12e22bba34cc7fb23ea046c692851f077a2b7a23bcadd188e2c421bdca7115fe3694581436598c60d947ef844b15ba3d14588436595c22cbc5d58b3286c7059c5f740598d52016214ec58f0f61016602c81eb8d62266a02cc0590d621a620f4c21512e101663988759117e1e4c351805508ee01640f487d303d627444ec89dd098a3eec94a85791e921adc14e89e483d71a8c02a87310eb211dc02c81e90fa60d740f583b106c507ae1b281eb17190d963588c3683d7230443b88b9109e15e45d48d1883d301544608877117e1e4c47c88fd136e28ac511835d0af23eec4478df90d7a1afc0f581e910090166351805500b231443e9836519ce27721b2c35d06c7339c1b1405988ee1a8c02a8731076201643e9836513ba1ac44de89fd1b4a27921b2c3b10d460dec1ae836506c61ac453a89fd0b16296443882eb17fe1bba1b2c6a306ba0d8c1b28b8d8d6229c21b2c75906ba22fc3c986b100aa29bc4fe8bab15090d8e3588a7c80b31cc43ac88b71e1222fc3c988f911fa26dc1bd835d144e466c51b90fb171a361c35d836306ca016223bc47718e31ac485e4c6786ba29b2631caf11fbe2bd262dc8db0af642f262cca7706ba275a628c6b1155511de358847696d32cec3e98b368da3288c519805516d228ba23bc6d108ee0f5c35486a30d322aac6738c508d331a645364c5180aa266c3e9897488ef1ac423b4c4d8afa2b3223bc6a908ed1c861ae89d888ef2aac368847718761c825cdc4c325122b8a390c4e90eba22fc460899b11b61e4c43b872109921c047238dbf0c3609ec4de81a71ad23ec46d144778da22aac2b4875d118221dc45c88631082266c46d87212512186c30a8dbf0b9626f453881a708ee111c2c4830714ea047c53b4721967629e457b84c31b7d1b4635886d088cf))) (q (q (ReplayFast.packedGroup 6 0x213c43e8a7b006642f42d28091185a01c47398c0914e9024612a83f10ca901c67e688b910c621046168c59078613e4290819f035216d423d85cb097241ca019cfcd1172316c85e91c311b5006e02c8091003628dc7e68a2d155622fc3c98033145e288c5159045001a0a9c44780578d4228ca019cdd300e1006e02c801b169225448228b5080373f3445c887d0036024402c813f024606547ba812b1aa6081c8fa85ff0366039489081750ad2015c6ba8e4d1c3e37246fa803301b2317460841239f9a22fc44388b910fa048c53e8a6d0d061b2436088d702bb1a844cd413f80b20c5c7ba812b1aa6081c8fa89330bfe03946ba8e4d04f609dc74b87b51cd9048e3e19084818b15f48f74091818a024451b40f993ca022c581409180360244496856323321c248af4091803601de496859b01ce01dc1c2809081cf10dc0b28532818b006c03ec59b1982172c6a0836100ef013c660892d09520854933839313ee03dc384896d0c420d641aa8315063214b2027c12b0dbe03143e5401b8036248c02c804f227e0ab403e8077169501f68848ae880ef338411f8076809f016400d807d12461d5c45f8793009e281451b800d0d4228cc5178831144501c650d8a190d822842027c059003601f402780710246039a038c9230eae22e443e864b085a2d241e1807081cf081c1ca83930656081c405817101f1013e02c801b00fa0654491804f01ce25b49298f1d040e04fc216860502ba3adc71d8eb90ed2071a09fc05902471ed4091813e838f1d5c45b8f09117221f46708235194a3ed202bd27505c624cc6709108809f0164073801b00fa0654027820700ae071c2c9824b02e20e52125c80b04e209bc0658763005241920e3ce951c963b3c70e8f07054e010462e8d7304ae03946d5405780b2006c03e800d0eaa013c0d584e9038e10b402b824b0b560f8c2a4854f10ce0b1a125c4e91d2a392c77882a7099223b20e3c4e9040e071c2d583e30a1a3eac88f85c2838f13a419080f909a6448c71f8df11286103a0aec0590f6a04fc1c2816902ba05c40e382351c0637546d78a931a15071e3ab88b910fa3ed4705832318ba00d470a80570846244a09fceb51c9639ac60a8385046a05647aa8ebe82470d8c2808d8881f33ad460a8a0d01ca06e2073c0590036374403ec07f12461d5c45c887d073e0c5c85e83c3185a095488489f480e325448848bf880af20d4458405384e20ba41c7401b80fa013c02c801b00a6015c2d28b610dbe337425484e3066607743048071018b03940b28ab080e32d8427185a519ba0ccc0ee84a922ca10f47e286210e2a085422083ff0aae05d435a81230252031489a405780b2248c0d580570ad215ec3038fc50eb20d8445c803110fa192a02bc0590356013c49187571172015c2c7836301f2039c03840f9978e494c20783e281cf3f14048c32b1015015e7b08cdd0c0e3b3c2548e9507fa13b478380f11ae5014e00d9165042a014c2b48f6119ba139c26c833303ba0bea029c75500b2006c4888195042a01f4305804f00a6163c1b1875300ae02441fe8e411c1a355c01981c681230d8c2c789111b12202c0b483091562028400b840d0e120f8c1fd8ae480e3213c1fe848d1429014e37a81950c163d8470e84e709b227dc35080a706661c0c7e284650fc20d4477e83611dde208c73d80310939006e10a804f1246016400d84cf012215a462d899b00a6085403884d70bd241ca038c95501ce0bbc4b6915f04ba12e421d844507fe01c403986211231039e10a88e9072610f4271807301f1024602c80910b4a255470e8e4b034e36aa048c1ab062e0f0485e401b803624fc62d4053862e42f42b783c3185a27c200dc93f0eaa04fc3a9805900fa085402780e707420ff402b801b0192103c46d83e30e120b1a00dc3fd042a014c27384d90035015e133826e80370bec010801104de01d400d405380a61bd410a860b0c4e43d430480cb091e12bc25b80910e161a840b88169070a015c1d790fd0ff9024671d8e091b2e307475889fb0082201c069809083cb0bb41c9413f8b1e08540278059127e039e029813f05ba0ff203ec75500b2013c14e875301ce07941258f6100fa2ecc271818d0665092e2d283630356092c30e8a4e8497169410a8627178e14047d9407d80b2065410a85ad0c161b7c7b08cdd1c3a3b3c72584a9014e010435a87db0fb21a0441c82f90826138c19991210b7a16fc6f988671dde092c735807d0732114c6b9915708e203940b280fd1af10be60d584ed01e20be20f2c0e7009e0a7449f8bb300b224fc0c39165042a07941ee85e30a0219b21eec21522ca061c31384e709b20bea0f2cf6119ba3b3c72584d90a7a27dc1fe878d1d2a0ba453240e7842a013c14e81e501ce15a47ea8625097212a42e58bb309c60f741b0843d1a82265a1eec92307260bbc12e899a834f069c12a40e780b2248c3ab88b9109e0f742d289551c3a392c6d580e704aa068c1ae8a1287bb01640d583dd21ea10ac1fe80e70c3a0f8e1f1822081cf039c16e442b9d463b3c0b8861d04410f76312862714622f1c3c38271027e0b1c1fe41e5809e0a7449f80531766016449f8215027e0ff416e81e50bc6179c30e83dc87c705c44fd43dd91b2085417d84970cda05c407c41e5842a189c27384d9233e10f417d8983031e05740f242fb892e) (ReplayFast.packedGroup 6 0x22fc3c986ad168a4a5448a4033803601643568b45003b07a448a401b803600740198035146e2a144a8803f167e41145a8835d062607244f2817f19be003459984271a7500fe019801b003a00d409f8033242900d651b8b15150a2c0c4a883c3064a468c59f8883108e21547398b25006a00fc2b483470dbd00fe1e189a5061d00d658a8b03064a2cfc1e18a8501f211e4223906d16663dec0868c5a806700cc28c801b1f9a22fc3f888b910fa1cac00e831d009e01f401f8a23047e468c8c087c31e26015431986350d422bfc179928b0d8e3f74140825d04c6108c01a88130fd900fe0918fcd118221dc45f88331172210443e80c5145600fc0488a20818b048c7e688b910fa1cac11f91810f86120478980550c5a1a8404880c482bb3d7c59741239f9a22e443e872b15561c841ae823f23021f0c789805513ba0c4c0e4862d0e9e2474213817f13ae24ec4ea407d806604fc03e40c595ce2bac3a782f3251623fc7ee407d80b2006c00e8033009e1d047e688b910fa1cac1ae89b704aa468c2408f130762273c38987e9230e2754392850709ca275a027c07d009d02462cf863a809f3f3445c887d108222fc41988c110ee29c453c803f14de0c4c1b58a79068e167c40684bd14e900fe47181a68067006c00e805900663f3445c887d0e5600fc02780911446048c51240919f9a22e4431887d0e5608fc8d18f130e2602441e18af70626337c6eb8af481232c240e48cdf02fe45ac583404f807e00cc7e688b9009e08fc22e81f080e32bec1e18b0c807f00cc7e688b910fa1cac5388a73033e1174091403395563f3445c803f14e229cc4de8033064a30ca01fc87d00e100ce7e688b9109e29c45398e73033e043453a401d80b22d2400d8059003a00fc18b8033145a024410780c50b2e376c4358b44818b02443a78fcd0626337c2c18b291ebe2c6a019cfcd1172218c18991150392337c6e5818515f22c2c0bf8b29252e4a3c4818f5f00aa2cd42e58b1b0526312c019403f862e3f34189836b19be2ca47af880d1559007600d805914f600fc02b801d018a28b4048cfcd117e1e4c0488af8818b01642cb820f10d6435c5a2401d80b23f3445b8f09117e1e4c44388b910fa1cac5a08ae515f200745a286a100aa36442dd8d150b96111c2258b1b20f23ed202bc059062d00fe7e688b910fa016401f831700ae3f3445c887d06260dac88a81c919be06147e28fb505b63d7c03d8b1a807f01647e688b910fa0c5c01f80578626337c5858b351bae3ed201fc05915f200ce18b820f1f9a22e4427872b038e2c2a00ec6c12341006e01f803300362aac5118a2b1ba63dd45198a270466131400e8a2880370164019803f00ae006c5428b3f046a22fc4d58b030f26134412580550d422d6a00dc059006600fc02b872b1f9a22e443e801b09a2468c02a83b1018a2bdc1ae89d1244a30fc0ae86a115fd05769448dbe818b1cac02b8fcd117221f48d183b109a201544608877117e1e4c2408241049603140ae424195c64894390401b803629c20d3c57d23de13041df87990b9e174c23a84550851006e02c801b006600fc02b8fcd14f2230443b81a7018b374c06242338a0e061c0c68b5e818b3dd40958d53040e03940d991f5224249d40ba80c50b3e06aa0d3ca7911d23f3445b8f09034e30ec2b9824114da29dc53a87ef194a14143f284030d6e0d8410b814302220b3c71f8358834f3f344608877116e3c2445c8863108221f40d388db048226f453b87ef023e43bc35b8a7503ce14143f287cd0806194c0a182430466306a120c59f11d23f3445c887d0a0e43dc17b82170762009418c91cf0ef6235c14a8a7506a60d520d3c4c1133a0efc32a81a708f5015e5168b4915f23f3445f879300ae0c5c048cb350496374c5a2405795660c5c7ba812b040e2ab48fa81b30cf22ca201fc03300b200fc5168a2314560c94512403f8066016401f8b49162a2c0c1928b3e807f0164019801b0e56015c0488195048208fc2688f1300aa18b41338af715e21a8457f82f325163f7435b8253037a00fc57942678e56134402a8fcd117222fc3c9887d02462c243508b1104970bcc447424180b23f3445c887d0e5629cc538812384820f0c670865481233f3445c887d0e56048c85e809118660904616405780ae06547e688c110ee22fc3c98af9055a003459a894512921cec3508b4480af048c53d40338066016402b807d146d015e51b804f9f9a22e443e8aab145a289451191c71a1e15a402a886b00ad00ce019824b0b36013c90a424b806601645a4895104ce092c8d18b1507862c0a133ca87153a2aa439883c32281092e44088bf046b26ac3ac41f190fa08d432a403380fa00ca09fc59b009d00ce02c8fcd117221f4395813f0066468c11a824b078624fc5b081f115fd092e395893f16c207c45884235846a40a4578423589022902019c033041e3f3445c884f0e562be458581c7127e2d845a281f1897207c20e3cae50af60ef434c8fdf165104fe019813f1f9a22e40e3872b127e16945b0803109720d847e282ef04ba2a020e3ca73033e2a242bd91c2833f20dc537413f80662a8c54b8fcd1172213c395813f151e24fc2d28b61157219c4018413f8af60ef44018fdf155a1fec59440338246085401941239f9a22e443e831700e3468c1ae90bd07862742019cfcd1172)) (q (ReplayFast.packedGroup 6 0x29d43e18b1c8273212c5f8411f917222fc1288793045d04362cd88a90fd103e608683452331036e6cc85371315034653a835d13a903161b881788183248c5bc8a3e813b03c427640638a12018a038c45d16c5015e3d586e6807f02c44bd4035801a266a019d16509e5006e39a80da801f006c019806700360dc400d8059006600fc02b8e2306060bf404e80c1001e01c435b82ef24ce03143a38e190dca0e2415d8601030a0d647bb88050506046c93e8db30eb2306445c884f04a22fb49158034818b006c019803f00ae388c17e809d01821bb425b82b51d19003e2ae818d217e199c007835880e3388c17e916509e616942cd807101520f843868715096a0f8a060c01b0066015c711877d0e3e0ad41aa409d8d4e015a038c45b0be20cd202bc03f003600cc02b807106e2388c8af82e112da1c5418580e900ca0032038c01b06e2015c00d86db007e1adc0198e2305de01c411880919b6628ca038c01b006600fc02b86e31c460c2c074915f12da1c5403286db00ae37c401f80590d6e006c0488b1f177a054a032cf6102c62ac202bc01b006600fc02b806506e2006a032ce2320ea1e044b692530402180202bc03f00b21ad400d837100360164019803f00ae388c92991590efa1d1c38d8781117a081c8b3806502ca04ac0b487c121ea2ce2032c1b903661d6c1af869e80af061c8b285e5018201943c0818b0e3a1c7c195837708ae0344094829e807f1ab401f8dd1006500fe00d839d0067006c03b809d00ae006c0628033146628ac50f8a23098a1cc41b8825d0eb21a9c17788bf11820e4c3c9887703ce1b440388fba8067016404e801b00ae0dc435380c502720154318803f01f200cc5668ac5023e1c3c3948773215a1df456585cb0d6e2e8a08fc4c50eb247cc12e88b9117e230417782510f2621dc1c989cb1f76079c56880718e8e1862019c63106e20a643988def0fa647cc78988b9117e0ec411e82510f2600cc4938af715f61d1c4e9877d0b961adc3728f951b661be491580a905ea12fc0808071151606ec30040339bde230443b88bf0f2622e412883b10fa618c41b883bf015201c411786b70efa1e043a385cb16d200cc58e40f98d4e015459d8ad515fe2784398875923e622e446083b1077e218c43b80a900e22c842b9811f01f22cba038c37124ce1d249208505109241d42c28269096e14bc34e8fd0807f00fc56383710e6237bc3e991f3117201c41288747148e274c3be84b70d6e36cc91582ef05060e4c2a082c4807f00fc57f413980b22d1459a8acf15f213143988def04ba22fc46082ef0f2621dc7dd837113921adc83a8393163615cc30b412381ce24b2062c123013a015c00d80c5233601a435382ef02721adc93e80551b6618c45908b2f12e613f434491e50b71048e02c801b0246015a09cc37124ce1a9c1ed878111ce17bc34e4123959e2be46f788b910c6466c0348b1b165213f42dc86a70896015204ec6ad00af006c02b80779b960b2a02bc01b00ee015c555809113360d7417989d1139a04fc4ec409186e229b45408a7914e21cc46f784c5117e230412e879310ee0bbc7dd89c907261adc30b90750ae629d202bc07700ae006c55583710d420154470817f1f3204d451f80910272134453c8a75127629da048c4d114f229c41928a7280ef2aac00d80c506e20164083812302f21ed48cd8a3f05de01dc35b8db302a501de0838371024605e4062925301221e0403b809c82a72a0456a8b4d1872410209fc4c503ed04e61b89267031e1c1c1c7839302c205bc876413586e2499c36281890702125c108839282470dc403488e1018a25b40c980250026009c92686cc820f0dc493380c507162efc23340c586e23fd2048c06923360dc43c0877d0be21c7c1aa8f3b0526064c10a898f004e40541c980ef20ae03dc21f407d86d60c4c406404f97e23114019c5731095006e019801b00b22d24581807d009e2cfc1928b15032a259c4b58f750f222c943ac8573117e23043c988770d5a1cec5ad407d806601645a48b03146e006c4f2804f167e0c9458a82990d4e01543568b5b00fa44541a3831306d6072414190cf02fe084c5928b510e5e24ec3a791f316660cfc1d890f702a6439203ec4c50c620c9458a896713562b643ac91f31e26097445c88bf07620ee41df83c5047a0bd442082510f262bbc7dd8a8b0d7a2ccc225908f213a0b4c08081a90342140c1888135020d013e019801b0d4e015458180591692085427d89ab23e60ec41e183bf162a2bbc8c38a8b15fa1c942848bb0806b31ec5fd8325185100ce00d80331f9a22dc78488bf0f2622e4128887d0e560a6401a804f0d4e01548bf86ad00fa288c4938af715fe08f41f5885d1b0e38a4048407d90fa01548e7917f00820ec431882510f320ee403e8b3b018a03e65458aea818b255c02a825110c625cc59787f7236d013e01a8fcd118221dc45f87931172094443e82990d4e01548bf86ad009e288c4938af115ee2bfc11e857902720fac42e8d870123175c17a8100809f343c01f9295161100fe59d8325162100d602c86ad006a1a9c02a804f007d01f635d822e809f445415a8ab4807f3f3445c887d239e0ec43f481e915fe2c843cc81ab0b2e461c87b872502b900d63568fcd117221f4353805503d22bfc6878b108067016457c805900662cd400d80591f9a) (ReplayFast.packedGroup 6 0x61c206cb4506fb1dc409f4187830e15a41fc895d00b20df44578fd519821ac441d84a909c60e0e7ce8fe712310df61fc80590cb61fa20c3c187165e0fe41be80590cb6166c87b437d830e2cbc5a2837d181601021becb45030e2cbc3ae88b910fa0e0c1be8b5a8707061c597850707f22bfc1c1862d0c5e2d343a7831312390e0e8e48eed17722baa0c3c38316b610345a28f83027e22e443e8313030e3d7c590440d87062d6c7c188b910c609441fc8aff0b5a2574351805512e63e7c5a6866f1cce2c821c1c3f907062de459084fd081a2d1469985ad0d4625cc2dc440d801e08ec0c5875d090e22e402a887d11ea44245a6438387f225742068b45027e1d2c1c1875f06ea33b4007870d049110361078b79164213f41fc8aff0d461ac402a875d1172218c787858102fe172c1ffd1c1036a03ac31343fd866a04fa1fcc6af168a0da4359899a87e31acc09343e38d7632da1eed25307b909b61c68931029a09b21eec30b0d1e41621edc00d0b610f661ca8c2b0721076e0ed8f3e879312dc3bc86f2878b187c27543bb88e202aa155c5bf1cad045e35680e4822b0e942568f2f1e6a0454056894f032504561d284ad1e6a3eac7978085004a004c08b81150ac20aac788439b8eee20bc36a400b929a1e9c3df80d70a363fa4005839a8773155c79743af81fa17421d4ce890c5108c65a1823083eb1f640fa43a1896e03321cfc8290f8a0fe4005813a873b11ac80b41639186058a1cdc473079108fe0d18fa51b1502ce179823f01650e2e28380630cae1bda1c0c28311f505f675891471d5a05f46cb43778ba647ec3f143538b7e11821a2ced9011d0ad627e82b4867f2e4c09f8b88866f0cd400641998332365a19ac6a1051d09961328a34848f25dc123428fa22a0a4c147834706d60cda0ecc36b0e9e0cd41a386d303b10ce612486a5001d09961328a82866f0e3c19b830a866b337c14792090d4a1a8c19a4337842213ea19ac249001e16c2098c36b068e04c2199c80b15550cb64b68d26859308ec007427590b62802130c21b059209d413043278d422564196427784ee2882191cc611702096c5304321884a418447b4235846a366218ac3c312010c462c58cdc861f04ac3c742fb8aa6156411642f98aaa154411642ed9722313a174c55722410b8e0ea81d719410b7621283a911ed0b4e1958df11ed90b3e25b87b2858f285c4c342c58dce0ffc40042b58b9a2e8a07cc2150b1e1b7c07c42ad801a485214fc6af00b10a6e2e982818c2a44046cc427b832e24d474c410d9f9e0cea07cc0f9021a24b2098c1310e9e076213bc23f14dd09c645188ad0c35099e514823f14ed04be09783d90a61098e1e08af084bb2f44905425389ee15b484542438992006a117c4e907c216ac11742418aee1ccc1fa85d30c0508d67db920a846713043654231967a269c589422f81ba2714764821d934231f45e08bce842705243f583751f2e264c7be8a430ffd080607b80cd09b20c2a0fbc6b3057e003a0f8c14908061f94709850d1efa1bac33a41c9851a49ca06dc889119e036a041c083118d071e1049004838304a401541bb881240d425983b2837312cc25a8780834f17dc37291d683431a94006416383360ce209fc13f0d660cdc020413f8082193400780e302c604fc1b88e2324ce0c0c17e82b113523a341ac871f03ba0aec0c681c0827f058c326800f0082083c4bb824d045608a44d44033827e0bf4019419f89c624620b1c00f047626ac789863102c5066e0148d3082c7193448a80e2827f083c8e24135918221dc45f879311722104852873a80ff01fc339410189b210f2071c249001d01fe14a86cc8083062c359807f0082067c34080e3242a23840bf8c4924fa1d648f988b90762218c0808c3701a23f8462c410186e20306872816321ed01fe0c586b300fe01040cf868103161aac4fe806911c203044738fd7062a128c8f9407f81c64852020c18b0d6642f40cf81a10372319c39881a706e218c43408f130eb247cc02088b9117e30cc03f83bb10fa213c12888870f2604d44cd8c4102021be437d868b242e13343e98e60826b0d74487890d06e2062c2358f99141e04d490b813f047a096c883819b0cd204741cd82d28373067c4e689bd1b6226da0d3c18b01c61acc90a41a18316068435990bc8343062c071819f0342193433d8b53122d067e0c586b3033d04061b889d30e8e172c3be8e210d6e079c19340e383161acc0d38fcd116e3c2445f87931172094443e872b0372067c318917f13361aec1f58d8721f6151437c80e3039e087424a890d0201067e0cf88d68373067c0d38fcd117221f439580550c6245fc2688a330e561aec14d41a78d56062a0cfc6a5031719340c54027804e064a0c5c18b158a1cc44e8800f04763c4c31880550d4e30b20c7c547001d062e0c7819f001e08ec1ae818b0376245c12481b9034e1a9c02a863122fe121c789887b0ad21c3c398927d10c21ba49348aca83770efc32a8881117e1d643ae87311899069e58f81a6837326ac54281a79e2618c448a418b801e08ec0d08f130c62062c02a41a1a4fa466c4d5419f831e27944e68731001e08ec5cb800f0476411406289dc831f1cac007823b172e003c0c5c6a7049106262ec8ee8830f1fa45d291d482f315a486d415d96122a2c593415390ba37fc94a413f944e)))) (q (q (q (ReplayFast.packedGroup 6 0x14142c28057024a230c0b1871f00d6412c22180830abe05ec29c861f0d5a1d8a041c3d70a0a085c1268585079a0bec23e8bb080d7015c2c285051272054440e83cd07ae14143d687431fc6161402b8361042e412c011829902ca054422187970abe12a405e85cb0792145c10c82290a8e2ec403584ef019e020c49a827b1aee39bc73e82790fe9020e09f8d411691015e1e6858520963a4c217805701060f5c8258505042e3a4c3cb80bd004a08ac17c8229136902f6282852c810710bc201904b0046003c0a48021017a020c1399179070a362448541498802052420186f30a0a085c219840108060f5c8258505042e093c1e6864905fe003c2178e930762008c14c8025051a0d6c2c891791e062d3c49a80791f72241c5198a6b14ce109c51d4149a09610bc74983cd0b0a015e0ea81e303be0c1c6b88bb102e9008e353837f0a0a052415e87e50ea20c4c1b98023068e015a1bfc58920bd0af6359837313020af4407402380461c9a1beced11dea108c6ba4373862647546ec81490b120cf2197c1971df10b1611682c48393072400642ed83f60e4a159c1d70741076e115822903b509b602f8e7484bf3c141978c0284870e4c8e2889e833f25b4145410b82161a7a0cdc48b089a1092073c0ef072901c62b8824280a301440868cc1042a01c4063828b03ba0dbc0fb87fc80e315a40868051125a0c3c66084a900e2039c3e5812d033608547f98fd7238a07dc470419ba2ee43dc242800f0cb609240cd83e50572067a038c051021a33044968215249e158c05d91771fe50146038805104be15bc585425f86fa0432038c051021a085427d825e80a3014413680510ade31c2028c2b3021a15a47ea8b5322ca01c426b84e3001e0144358838285670acc08685690d521d5439e82ed08aa1752159cbb3021a45940868209069201642b4837f041218ac27186250bde1ac40388f9d00a20a4444a410d968604342b9831e821b0c7c2be8adf021a0dcc136c6b101a10436086825f827e2c6a098cae50afa114a086c569021a44541b58131001a354c1598284826343b4098410d868e44541b5826d04be0432136c38b001e0d1c88a8313056209b21c5c56900c60dac189838b176111567e688bf116e1e4c784887e88a7278c572443fa2fe01521c0c38119a107ae5fe81ea84670ef411943c5866a355207ac0f5078910ee08e8b58852302f4148443782ca237a073c17101cd00fe05a803e861f18f41874435868e3ad2216c34d0b4e1b7a1b4c3690d5e2b92215c7a10325103e26f8b86878718dc8be431f823e2cec356813c82bb3dbc07d411f827a245418f815d07862cd418f813d0eaa1acc08f43c38d6204f218fc13d063e1ac459a431f959a04fc59e83c3163210ac18f85a1167d0c7e2168af70c6204f414c893d12821aec68f818915c62c9c7c8840f166e0c7c213442b963210ac57b842d8d6604f2215cb090c62343c3e7887b0ad221b4817842b14550f0e09f8f6f16790e0631786c1119e2344469887d10f21e4c905898b082a1be209ec13d145505769048b3c827b04f41c0815d0d4633821c0c13d05931a8c124415d85922cec53c82f31c6a057459e920907022cdc56687b520810e061c0815d233a2cf21c0c15d069a2cf211dd19310f22294708415d986e057411d8b3485931a8409e423b866e04fa0aec6a3027b003461b411f967a2bdc09e815d167e1cac08f83fd00a905763f586b7001e08ec8228b3711ea44541c08054827b2bdc59e842d00aa0b243f585670d6e2cdc09e83b1077e0f0c571800f04763034225815c859310b402a8631167a2cfc1648cae823f2cec08f86b70d761fac59f442d87fa2cf209ec13d1679103e1d883bf1cfe43da08fc6310d021d6408f840e8857464c59b442985de0d847114427a41621f4451887b1e121b046688c311b321fe437d441384b6396c029c7b500a50b6659882d91645103627f8b5885b30b6458043f988d6003a192c4c9034a229a06dc3c30c5e482c3e7887d01b50c7e341910524150b662c0805485ab1a8c2f5408b81162c0215bc25b171d06666fe81991c110a2e1b7839283d710f41aa41d984ca38ea0e5c5f3131105e60f1900c823b047446681790d020a2c08e41798d02072c08e86af12e607645ad872b15fe05e45888b2f09f207ac10787591172213c43185b30fae172c2b48cdc83b305e458881cb165e13e48cd85b9164221942b78dbc839704740f581d9167605e458881cb023a01640c687fb1e7e06dc43a8b210b9617942b78b5b19ea1c4408d836121c60adc1ac41d983b20474305828b8d6200d20ecc6a30239072e357811c83170a2c1b68358823b07645a2818b164205e4588856f0f2a22e4427840d1676441c09f831d118221dc45b88570e5e13dc4ad89e1023a0d1c1928b5b0ba640ac6d38d05063e150c16c84a103960b52192cb45027e257454841d982f22c440c58b210ade2d143ca88b9109e3a941b48afe83172d140c58b3b027e03e61a380f8831705e4588860b168a0c9457f86a50d6600d20c3c33500a905e64ae83f9030e2cec209800f0476109c5a2818b208a2d340ec874f062644540cd87a100aa08a401586310cee1bc4028865102f22c82213c6b11336104e0c38413168a1ac4351803488270fe40c38b3b1eea2c84326800f04921a9c11d867700a9103e8f98054830f) (ReplayFast.packedGroup 6 0x86c0478eb502b605b46f089531c1203f46c590310f8e1e943de8929076e0482047ce3b1b2e197c72d82611d0a3adc2b4808f1c1205dc0e1860f028e26643108c12811f07e40aa82e114fd002e03a80451caa005c0098011002a247c056808f00163aac81e85570a9616540a081771d6a08244d1400b923e395403a80110026005c02280ad011e36d4751800b1d6203fc75a816d013210e207fc5690a36105c2998adc81eb1ac457240ad9b6a3a8c6cb819507ce06740b6815503ae37f475a8de1032602b42d690e51d5a11c407a8eab082e14ec33540f583ae05b43b28155096640f458b80cd20da01241a0836d199e25fa047c07900ea01146da8e551d46402471d802d002e004400a81b1011e3aac20485570a962c5c0a08de11d6a339c024805d01fa146c7f489ff1cb627b43dd821b076a1e12047c075008a36d472a8ea3005a004c0088015123e365c1cb800b1d6203d470480d3011e37f40ee8193015a16b4756849908e20d14227408f80f2247c6cb8075002a004472a8ea3008a36d40058eb101ea38240698397201238ec01680ff038a3ad40ad84391bc211ac2d4808f063a1e8c08191571d3644ac72d41c58ad2146c20b87650e720fe44f740f582da03d475a83d1050d06c625984a91d56002c758416380ea01146da8e551d46247c0ca81631bfa06c407f816d02aa082475a85331bc23fa43dd87c5038a14d43b289c482c706540658075008a36d472a8ea30022247c6cb80d71d56002c7588163094a3adc756847100c21e9c49482071c11018641687c90daa3ad40ad83af1bc1002e03c8e551d460e5c0308075008a36d48048e3b005a247c6cb8473129a10543d38a210016209475a83cb02b6378411e80fd0f11035e03c848f1d46365c25684b50966129c7568eb91d6e3ac460e839901ae25343d188171042114432283511d36073c7f5826d063a38fc72d4197923e059c6cb914704b236d2051c7490326022e05186a70226028c359808b00d21cfc048874724ce1c74358813d032e0e4c0b0816b02de2eec87681a789ba08ba0cbc2fd06061bb406685f90f0104f62fb8cfd0f01044e05186b3001e1c7c15c83548147022c051871f107a266a051c0a30226014408980690e8e1c7c4ba853f06aa264446b41138d4a0b24007410d96b22d5456b823b150503ce35c8b5481471cfc29f85b08117022c1c99267113617dc2fc849681171d2c39f809104221d1c0b0816f21da081c03486a90d561ab412480a3001e2d3c132825f032e2b5c12d8a831c4a35ec04582748123499c1c8838f012204f40868391071e03cc38f86b1079e0c2a086c10d012201a43a3874b00a60e4439f8ccf02ae05540e9814b1d6a044c3d08d890ad504f618087050f0217dc306410d8e961cfc56b874b021902461c882150121043609f8ace81231d1c3a580531cb60e3c177873f0e5204f42e587810d6e069c0ea8f79021a02446d98b84812302446d98c74812346a404841db98d6298c12d8b82821b07543a587470e7e014c72d813d034e04fc2e5878107220e3c07981e724ce07fc370810d0d62076c0ab8eb483b7333c5bf83ef16e5075609e838f0b961e04170839101e6499c18586d71305069e5a78323081e17340ea413d8e7e077c51a87470e961cfc0298e5b03be0e440f381a703b604f412d8ad683bf1d2c3a3839103ce076c278831e827b1cfc3a38b4f027a0fbc59541db80a62c7472d8a2704b62b220eacb7b2352296a0d3c74b0e8e075409f81db03be069c62141df83ce1d1c39481a7187a3f1c351805083b71d2c0ea81e70e8e076c2788b7d14ba46a462941db8e96075409f81e70e8e0fbc35881a718d5075639f8747169e069e0d38eb703723c920d3ceb70eea24820cbc56b149636020c2ca47034e03320b1c4a917b9031e063836f030a0a2c0d981b5113a385c1ac414d86e21e0438a91c4829326548b28f6119ba05144f384e716ed009e0c98013004d050e1e3879b0ed5027e04f83a280cf04fc033835d053219340a189e51f9a22e443e833504aa10fa0a1c13f05320cda033c31f06ba04fc0a185dd0eba15a40338347042627520a1c755027e050c21d87eb0d6e22e445f887d04a21e4c70886fb029223d40a69045145d053609f87eb0d6e1d540a1843b117e1e4c15386fa829301545b8843e828704fc3f586b70afe015431881430eba194445c82510541050e2bf8569021a04961a38212822309246d740bd9eea020e3a4924106e217d42fe85fb24ce060434e82bb04224712013c6cd004e0d6202bc5270d4e16149178f752096020c0078057079a0f5c1d88505042e008c93386390d9a192437b811105060a348c28bd312c200ac5a785110d5a0b1c0cb8935126e39bc15b8a688107015c1e683d70a0a085c4e086cc80af0dc402b406b86ca00aa02bc58500ae01ac49c904b001e020c9178964810704942c28aa1079a0f5c28282171eea412c01188010c920a345d3877b01061a440a6814f06da0e5405e830320f61d148f440bd8d3a0e52041c909065608e2035c58500ae2a841e683d70a0a085c7ba806b0e9a1f9426a822d02860bdc798860523062e9c126406b87ae01ac0618505042e3dd412687a103b501ae2c2806b00ae2a841e683d70a0a412c09281630e3e230c041815f00e6053c2af8845017a0b7c1ca40bd819a41ec5d8408387ae)) (q (ReplayFast.packedGroup 6 0x2cc420680550c6e1abc580801f0111025e39f80131625020e0098082812301248e2408381061cfc589809108761d2439f8b230e8e2d3c3558b010d523aa45a340918e7e1d2c3a38b4f146a2c4c3a48b2315ae0c7c0488a8305e6025c58080a3114a1bec35280f2814728d45a7885f10f21f0c8c988cd168d025e0f0824b168e229443c91931199024639f831f16261d2439f8b230e8e2d3c3588b4703c21acc58040838e921cfc118404999d600b40098371177e499c10a82110596012446a8185169e020c134877d006605bc0b581610d6e1a1c27790ed146a069c358810c81070dc402488d5011501261b89267059608441038215177e33ac016801300921c7c3a4874713523cec5a7868d0326033401281b914a20a5c356809102de05ac2458443179a2bac5108b9d080e2d9a024c37124ce42b43be8181056500b606286a3005a012400986a700df09240ec4049870e1a8c024877d20ea1e04045816b02de3c9c3e0819b015101261c381ff0422499c370402d8d461cfc171920906e2499c169877d07121b8435380ed041609241994013805a1ac401686af005a016402488fd005a004c1b8877d215a0294037404980260dc43be90ad005a0294024806f8d361a8c4704013805a1c7c354808300b201bc1b88f3b012e0cb400980a280df00b40418059009201ba04bcfe71351020e357802c80df00b4351802d053e029438f89a90d1a429a016c06f005a01de0fd80c6805b01dc016806f001a1a94071807780de081c1b886a700de37dc1c9869d00661acc0078c0f107d00ce91c877e805b01bc8b2820f00ee00b401983b30bde21c2019c06f00ee00b4019820f22ca18740a6402d841e459405a80c906f20bb46968467005a3cf203bc37100de038c04b8083041e45943be87811f8a119c38f85ef00ee02dc16d81ea80ef3f148b2810500ee0c2a04bc20f22ca0de4176846712d9020e107810322ca04141d985ef0ef2033403bc09700c901be03b86b3014a020c03b80ff0d4e044c38f8f3b1352003c607806f0855044e0c0890482070b840f240ff8d5a01de03b80e1827e0c5a060c0030839020e06080e10106159c1ba80ff22be2aba07fc2cb01c304fc18b80c1810600fe5248a4706e2274c933803f17e9020e1b8874700ee04fc18b8e19014a1df425b80830f3a07dc12140a5814a0dc493382cb027e030403480e303420c5a060cc27014a0dc493382cb027e2cb408990ad0bf217dc2e5877d018201a434e83930d4e079c108816f056601440c282eb1cd63f1c0ed40a58d6201a40528c2706e2499c35485690d46044c060875d0efa05bc45f86b7238a1e4c17786fb006903060898782814b309c35886af00b22e643518051086a196c76786a9018201a41b8855d0cce038400688e1027a044c0f9814b06be029433e81751dde36ac5dd8471084a111456d40c1853e0dc432d80c081fb2b5c12d8a3481f31f7c05740ef8e9e1ac41a383c481af2dd494a8af280471d6439780230eba014406b872d11ea2c7206bc0231f9a33e43ac402381f2035c5bc80231f9a3dd490a40d781f2008c7e680fd01fe03bc7d080d681df03fc07e80f900461d747e6857d02060abc077410381fe3e8407c40ff81fa03e401185050eba1d6439687291f9a26c455e8c7900ce15f46438bcb053e0b140d740fd8eba15a409240f9868e03e43ae85690eb21cb47e68755024a22440f88b0e81df2b940338a9481af31cc0338ab6804f1d2492088e106e2309c00681810bfa064c869802680f301e42ed40af80f202ba067c0790f5d02b675186d91d5502ae94484da81333fec1df8262811f33ac599406f977e4712030c6ad18b101261b886b1002100ee5bf8c572352297a016c5a5006500463518fc5041e303c9398246801711a42314007874a0eb433f4003923e365c00580b50172033c07880ef01da3ac4742804900de00b40b3814f002238246f08eb50c26365c001819503323f5c08a85ad1d5a124423780070fb63512003c8390f4a113c0038842800706fc4cc81ef000600ec3ee8ea30f923d3c29a813a805b002c037804901da382407780f1123e36d401683e700c237840bb81bf032d01866cb8db5125e1ea43ef8eb102b63ad43098e5103863adc83583b91d4610840be40499d56002c0788eb1092603b470480ef019e247c03780491d6a184c20d8061029e378429d81bf073e07d2030ce090c26365c6da802d07ce24bc3d487df014d0126005806f01da3824077891f02b637840df8197005b3a146cb801185320aa48d38fe71c75002e48f8d9700ea39540228ea31b6a002c75b80111d5601843ee802d1d6a056c0b689531c120f9c06981ec805b0e5c28d84170736127c6f081551c1100460058eb700ea011401680131caa402448f8049011e0654008408f9d4636d475a851b1b2e023c0aa8de10eee1f1c41c87bd131a37f40e88193022a16b475684710732126c227408f9d4636d475a851b1b2e38241f381c30c1e02ac4cc83bb08d60fe414c8ead0aca1d948728aa68093002c75b8075008a36d472a8ea3002e247c6cb815b02da37844a98e0907ce01242048f2f1e2e035c7568eb1030637f2024c0d30a6a163c6c5823f0f8e18443d28eb1073a24a2008c07900163adc03a80451b6a395475190091c7600b400b8011123e365c0b1840b0812012429a8e5b00be) (ReplayFast.packedGroup 6 0x1445f084c507c5018e16682d704f9014e2d180b3002e40f41104045808a16749174047852607aa022d171008a1abc35980e10d6616c2022c6a5008a167c357904b06960d1c0378051086901162cf83d500c62a2c46e852b0e4a2ec2020c0530082000c05986af0cb62f0c05684e918464662012c0250106014c00180471cb1009604780530106011c038800301660094014863f045208ac03a80b5017203c402280131dee24743578f3508c60c1c152858921a20594060408f80a6020c023807501e224b2041c0030d5e014c001865b0166020c2cd87e90a561c7439282dc8107010427480b30106162421240838082004c2748083016643dc87281691785020e02084e9016617fc07d837c80e3000c35180030d62000c11b800c80a70a7c00140458d46000a020c6a9000500760c6801a800700dc009813f169202cc5a2801d161615ec001820712e201543538338803b04fc5a28013169202cc7e688b71e12007418f8cc1061e172c001923308b2378c2ba80550d6e2d0458d86430d4a23aa00ec13f168a004c5a480b31f9a25142be84c900060f8c0ca80550d4a04d457c4003816604fc0018b45159e1cc40098b4913b6010408d801d16161f2c08f88f91f2a006c2e980c3163500760098b4906ba29ec022801d063d01167e688c110ee0c92020c13f168a004c5a480b31f9a22e4427804116163dc400d851f0a462c6c1de829d15f2047c26486a507c60152020c13f145a2d140098b490082011418f892d09720f8c6df80550d4e29ea022c0b30c1613241f18ef100aa1a942744041827e2b3c3988013169202cc01b8b450b12166c58d811f0ba63e5201bc6ab031d000e04180450082247c001815902d600da020c041008b0594022815f01ce01d2020c0b3000604fc02090d1024604c2020c57b027e2c2a01bcdab1be6371c70e80370346034c0df825703da0a643ed80e30f4a03b201dc0a90321006e0908071020a48bc2b48115008202cc01d910f1ede3bac5848c0506c2130400d808e8077014c01d81051ede295c0908071022a02cc064823314b90326047810480a704840388105022604540598b7d1ede2dbc119808e807700ec08281131ede0d348ce80c9163900ee038811501660ef428c846b020a0104089880310a6081c1a68793072a0bbc09283e102760c148ce824900a600ec1338e3682770484038846b022a02cc2748e9f0982130c62a412580e20414089811501661aa48ce80531cb6096c4728c5e82430414216804080e30414020842d0242041408a80b3008238ac5f28bd500e21aa45f38ceb07822ccc0928bdf069a09048ce8be8824b3dbc0824071808204147158beb1ede01040828e2b17ca261408a80b317be0d3477587b706c201c45994121820a2264020411599760412089d2090209043635d8054820b2cc4082813f021a044c01188b910fa099c21f411396620ff4082410d9662041409f8041222a0dac359800f05620a12082cb290d462ca43588041020a00345988013166617ac020410596521aa459741038d56038a07fc4b9062903ce1078cdd1ec2031c7f940cd898602ca030c3c10165010662c80410d622ca2020c0f318b20104598922f19d615a40308b2f197602cc07f85990d66161c18f8af5101213a42ff80fb077e033476585291b8503fe0208b3100c233ac65d80b3165e48bc58385a7063e057445a40418c9a03fc02040f38206282c1a680f30206282c082919d141104164f489b9069a0322081c0f318b201043588a0681e7482450580f301ff316401188b904a21d54594801307fa445459980550506217407ac6ad087503ce3588c588177020404280bb203d03b62358928819b13040d281a9133a438423d40c98cbe104a059c0b301922452059ca210192015453786a50d421a8c4038aeb15ca092448b835d05e6273c066836101660f8404c8e4081672b6c059922f0ad216642c38173063e2e6c93a88aa819b2b94059910f07c2026471791291c79032605980c915d61aa457286ad04ee09245ed40c9816603246758aee8193032457286b10d0202cc91785a7140503260648ac30c621aec39b80ed019a0d843b686fd119e21f41288adb135e473a076c6b306d2236a066c0b3245e15a40668717061a2b6c1aa8f6705062b740a98599063d033639b80b315b603b406685cb12c611b47f840ed8c621aec91791b9129602642cc8b9a819b2b6c223844b15c2170c18384f501322042064d20901672bb405986a10d460cd40d540b380aa2bb406680c911b602cc09f91150506008c45c825110ba1ab457540cd8166193448b40c981660fc457680b3027e008c45c8251019221f48e7872b117e1e4c56d809919960c9c57540c995da02cc09f802319be0c4c5db8f5f00fa2b7a059c0b301ea280a059cae50d522bac5768055002607a457740a58d760292054c29506a9029644988d110b1028e0748064812f007c134408986320cc2041c1710005007e0098083003e025c3a587470e7e2d3c01680890d4e2c045a38bc9110a1fcc8e282ef01fa28d4132827c81131a8c00f40838d4a007e39f8013003e1d240418097011210ec02a8b471646094c49f8aec81131cfc3a5801300aa007c5a38747169e020c0348b3115ae1ae404486b3150602cc51a408999c60b9c580401f810601a439f874906521d1c5a786a90e3e))) (q (q (ReplayFast.packedGroup 6 0x15c02c85070082019c1d8918721ee0c7c2b480c280cf010435880010dea030405f80b300ae016439a86a700ce0092052c0550d6200040208047010e1a9c01280c700b21cd427b80a50ad208c407f8fd4818f015402386b100021a9c01280bf016601045ab831f098a0c52052c6310a3a463c428830d0149030e262837681831a9c00840bf898601041df89010d4e009205ac66706e2012405e8032815f3c24437814280cf18c432791bb10f6111c78490d5060d00ee283806706c245dc2cb91870cae0ec41e68649241608d443d85cb10de0c1c22391b300760092033c38100ce0972053c6ad015e041c39f86a1014d02be3558049153d02b67218e270cc6393a000c001168d02a600080fc80df000403740a780020f6a04dc00105b102560008b4e811b0004132408b800216c2043c00119c501f6000821c80f700045cf407580020372038c001126901b6000896480bf00044af405b800223ca02cc001164501560008b0080a300044dd404f80022b5a023c00116250116000891a808300045ae403780022a0a01ac001143900c60008a34804b00045aa40238002049c3578b468027024c88b401180022d74086843a801f38fc4bc826e8013032c02340018002003c00440018d4a0002007c6a70001002607186a30001000e2748eb08003000435880031926000c046800d001e004c7e688bf0f26002405980351b4a1aec6ce80868013004c7e688b71e1222fc3c98003001e000400880090d5e0a7c011803501ae0c7a011cb6b044e2962009c01300060ab2008c0010d6200240018013011a0034007892312ea235c4cd8023043e2952007c6a90001002600080ef222a45741b58001011a0d1c03e833b00a20a7c607838d02ae05545b640079f764a5491140038006000435880070026485400780010d620022007c00f004a4a64012801101ca2ac41b181650dbd0046012800100b2004c32c865b0022169405980411f3a05a42c78ab103761a4c1104011841e25dc3548f6119ba051487881b5156207747de8895002203cc7ce808b00da01ec0de83210165009600380132429008e35c8bbc800f0854007800700021aa446b89711335003e3588000800f00043588fcd117e1e4c0468007001e008c17987010972071a011c00f0006001c00080591f9a22dc7848023004a0bbc7d98fc506c23f8c0188f891e16207c2e586b7157610c41d940259f9a22fc3c9870109722d82011c0071f9a22dc784872b0049003e00180071f9a22dc784872b011a003c01180259b0e20ac87d4023800201640598fcd1172213c54c80a72532006c01283431549003e6d280548013029c02c400780021aa408e40038d5e0006000800300460c5a000c07500aa1d54356843b03d21ab47e688b71e121cac14c808d000e003c18e811d1c5248cc6c390fb0bae0bd41788fcd117e1fc401183671032206c3f380af00be016c0008009048a09fa007c75500e210ea003c0231669000e94c8003000e083c017834901c5001e0068023000601d47e688c110ee00dc0078c8918da001c00d85cf012a307c0228f75009d025601185790d6604e2003c023001e004c01b807518da322404a8361107a001c3928c83180e42fa04acfcd116e3c240118f891b4e172c4c48c44801f008c03a8fcd116e3c2445f8887002600dc0468755001e006c05f80a900e20cfc3648c85031a02540038361087a3e240e58ad2800f06340c5883d026e07241ac87250e3e1c8c1fb826b217e0b3c0de8007040a026c42240718d6601c2054c72b00461d546378d2321f6172c1b08660801f01d47e688b71e121cac0118037001e31bc6c3842921f5003e011800300ea3f3445b8f09006e1fbc69a86bb06c20724359800f17e602a412692910e4a04bc61040758046004c5a44071804601d403840a99176008c2e78f5f19ca240c0548f7517c2112c62240a9983e112c5ec408d81521ac4054808d0c1623f455540a7831a029a054c0231459029e0db8f36811b004c0118a2d063e28dc3548a33011a0b54555408d80461ac45164067977202ca011c13f00ce008c00782b92229019e3598023804619340814023827e008c45b8f091172094443e831d0026019c05380a90c6245fc936872b0d760fac42e90fb078e172c0e78225088e1ee427a85af011902a609f828f00a9029e033813f004622e443e929d22fe0a3c55f408d8b86006a033c067023a04fc01188b910fa1934071808d0d4a10fa046c13f002649b435d818680cf1d5421d8067027e008c45f87931c22004c51b4067827e008c45b8f09117e1e4c36785cb023a384437c84b900ce0ecc52640879866270a041c3bd016500e62d1922e805f10b418780830d621acc01780dd0006003c15f8ab4805f1ac4041830f0d660f84107860b0532065470680a70fba1f6c3cf87a5010e2ac46cd80d3011a00e40178e41086e355a043c91f05860b046ab8e41010e3a2a041cb6109c6135c8b2820f018e10f4041408f8ada02ca019c0332389022e01480b70521020e1078fc521961a7416089df028900ce34e808b006501d629a8013000601d45c589ad17ee1cc40418757117222fc460884f10c61e4c43b8fbb111e212c6fc8a8d0d7a1afc2e581c301be135406780af184a1f4440a85df1ee2409c94b40838ad215e461280570a0a3dcc90a407585122be2038c6bb2056) (ReplayFast.packedGroup 6 0x45e400bc0010115005605b860280231a8c000400f80660004351800d0046083c23b80010d5200cc351800d004a008c0bf801d00aa10ec00880410e3216dc02c85cb062100260668700800300b4000803300120cdc0078dd3040e04ac6a981b301ca005c890859f02e90006016800f00660024006800104620164043804700aa3d0c42788730d420c7c21d81e1098a02540628ded0081003e0198009001a0cdc00786a10c82081c7ba802b005a005c3e6859318360054010802907d21f541d580730cc900b60048e2a805700cc004800d001e1a8471586410892005e03e8052801f00240198337001e025404682490152389a004c0330046012c00b86a1001200b43209165041e088c2c7899f008604a40a8809f009206d408c835300fe0a5408540098046012c00b802b0d421d9c1078077066a00b4028864100121c7c18c8c1b005e0ecc16780b4805f01dc10780330c3a00bc1a783fe805f4594107839314620802004c0330046012c00b808d04921a8401686410ece00ac03b820f00a245940178039001201741d98201072a05a46d7405d8d4202d41ef84b724a61a7c1a88fc480a3017c312404b808200cc011805d014e03140164039806600e4031820f036a43c41d9403997fa0d6c0198767002e00ac0448695104e08240da81b30096470404f80b9016a043c2a6872680570074028808900562ff41ab835b05ca1a5c01c80a500f2019c0e08b948057007404480510e4a0c6c05280850056018e107804a802f000401981330ad2018c00e86b500ca1c9400d80a5108a005c94d809f22c5019600e8bfd06ae0d6c8fb82e5002a4a6c04f81b503fa08341f680790c45018e0198767000204cc2b486b5041e33740a4807700bf051405a405d814e1ad2011c0330d4a008a009c20f07260e447b083b300ca24ac009805e80a713a404682491c910146034809b0149013e041905b2152423201cc01d015d00b601686b30002025401c8031006e10ec1f98040807300b400080950062023412480370876442417988851c6a1fcc929827d0d4a2ed43f580a8805b00cc04a802f00a210ec01c86b9005a009201cc02f000202540469109006210ec037887d114621ec436824900a21a0c01b804f07e60bcc37f80411c6a02cc61a8165007100b604682490c16014c0168e03006200040469109110a1fcc124806300de10ec0a886c31baa059402e81bf1a16300406c80f880a710ec360804080a30234088401f803e1df201cc039012a014402985a5088602344b480ac80a725b48af92530e2a169426e405192da457c92988c900a21c544654051a4a623244b680510c4203dc4654051a4a610441d388c9230e38cc01c8001012a191c012897d16a601ec04686b91c9d0136101819e805f442c019802f2216022a017c42d041e013408d8ab119ba014c11181b300a21694107862701d600bc24480a1002e1a4c66e80c302e222cc23f8bc709da40d47e284ab06a201d404940b38876033402a404d82362ac402680e9244202e4021820f0366163c8e28178809b046c10781b300a6010c0288ab1018e03242d2802f009a163c1a880750166120c15540b3805e013448f91650a4a01d406580b30d5e028452280170376024a03ac02f0d461a940468a4500e9032e21e85ef00210326021861d0edd0136124804d0d5e0282063c053041e046c0d98ab10086017e017820f07260c2c929875b0b1e017a059c08d1c9d01d603a8e40812700945e28685016625f202fc1dd003a07ac1bd80b48087083c0d98ab100be3d840498393118a122402189f723ba1174174844081272ac47b080eb041e05148b2843c80a7046c8b280c700a63f1404984e70201024e08d8ab1041e031c02983951f8a45947b080c9012614947b440c982362ac4017820f0366031c35580a1017215a40ee86a9014e0fec00e80010b1a02d2029c301041e06cc2858f610ad245944f383090d5200bc55886ab022e291405083fb00a60002063c20f0c4e1c24107862709b2139c8b28b7681870e5407482c107b1014608d878f16ca24b201ac03506ba0142059c4190165030620f80b2817f132405940b787ea02ca05ac5ad0c11006e2e2801a815f171c00d40a58b92006a04dc45f003501e62f1801a80db178400d40698a26006a033c515003500fe286801a804f466c013400b894a002a01dc03f0075017e01789c6801302dc00440498e9a101201dc0c513f900ce359800700be1d1c8518007014e10ec02a803b063e1a9c01286b1000218c468f80b300660f1c44b884711160ec404380bd00b20ad4545801a8067001c02a86a7004a01b4225801b00920dc43338c270065017e00380a70876015401d831f098a1a9c01286b1000218c403680950d72344c5298087016a006a01dc6b1000201543538025000e029c21d806d00d2006c225803b012a1ae41e18ba12372225c02383b1077e21a405e80b30136167c1519186807700fc003c0f50d66015401d801b0dea1ac400080070d4e011c0128011174100ee01d86b300a900ee2d6846b00ce010404a86c10d62000402a805f000e1a9c0238087004a036c618823504ba24dc26284bb098e073c1688078800f015402086f50d6200043538025002218c405f80b300ae016439a81890036019c057809500762284003831e80cf015405286b100021bd406080bf0166)) (q (ReplayFast.packedGroup 4 0x228a009c033011500460198010801700cc00580118d5e005a006c43b0d5a1aa400b400b8066022c1b892670122029c0088005061e004c005907f003d002e053804d06e21d1c523803b07ba08040514005802200cc0064001800a011c045800100220034013800b004a1abc2c782231faa172c00780550972112c027400b807e01b400e801a800b45e40028017017a001a002cf6b0d521abc005802322f214142c4833d0052497c00284e900fa30bc3518071065d0016005802322f21624014802102ca05841bf8f750a0a3f547ed8baf035a13b407b86b1006a30bc00c800480530dfc1e9812d0b12008c0058d71007a12cc0148fd509da02c43244029801616246b8803d09661414011837f07a61c7c632812d005602f4062802680430dfc1e9812d0b12008c00585050052008438f8d71007a319425988f1005702ec32440218016008c2c49179005201f427480230b120cf492f91790a0a30bc3518020805308547ea8fdb013a05ea010c0711d65002e7ba86a3001618fc014400b86fe0f4c0a3812d029e16243578109004645e42828021010219240e6925f185e15642ad85910d52118c00584b100e20ea403e8edd1ade03047794021a2f20dfc1e9812d021200a4010806b011500a61bf83d322f227ac02d835d0d620112011c0571bb2) (q (ReplayFast.packedGroup 3 0x1404c80d4800f0004003910b1c55001e0008cbb000e170400040078d6600040028007069a025a003c00b000e1aa418b400780020024068910b063e485c90a8001245e15a42e980071335002e355800119760004004922f0ad200141a6910b063e002c05f800d160a483c8ce8b1505362c32006c001017e48bc2b4806121d221cc138400b80020d34885831f000a2c440308001000a2c440048b21245e15a4907919d0ec22d6c5a687290ba60052004cf6f0001001e05f8280800b443c000c00b000e022c000830f000e00140454001801a002c019803700620bcc023800100b2004402a8013001e023c004808321ce) (ReplayFast.packedGroup 1 0x232ec000834d000a442c18f80070d5202ac00140058012001400383e100020d347514009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30408 : (runProg 6 (evenMask 217) (s30408,get4 s30408 0) p30408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h76 h84 h90 h93 h96 h116 h118 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have good : Claims4 f s30408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3530,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z791 76),Z5019,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1796,Z5751,Z1796,Z1796⟩,⟨Z2449,(R (R Z7393 u52 52) u116 116),Z2449,Z2449⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3780,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5205 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨Z2719,(R Z7692 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z395 1),(R Z4154 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1217 96),(R (R Z5371 u26 26) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2099 57),(R Z6796 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z620 u29 29),Z4510,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1595 93),Z5486,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2265 u12 12),Z6955,(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,Z5776,Z1829,Z1829⟩,⟨Z2498,(R Z7491 u28 28),Z2498,Z2498⟩⟩,⟨⟨Z296,Z3826,Z296,Z296⟩,⟨(R u30 Z1081 30),Z5270,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1996 7),Z6716,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u118 Z2800 118) 126),(R Z7745 u28 28),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4266 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1355,(R (R Z5387 u26 26) u90 90),Z1355,Z1355⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6816 u52 52) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u30 Z660 30),Z4620,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1694 65),Z5665,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u76 Z2284 76),(R (R Z7020 u52 52) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u26 26),(R Z5132 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1868 u116 116),Z5800,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2544 121),(R (R Z7544 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3863,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u118 Z1118 118),Z5311,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2041,Z6744,Z2041,Z2041⟩,⟨Z2830,Z7798,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4287 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1391,(R (R Z5403 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2210,(R Z6843 u28 28),Z2210,Z2210⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z713 7),Z4927,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z5693,Z1726,Z1726⟩,⟨Z2339,Z7163,Z2339,Z2339⟩,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z5170 u84 84),Z940,Z940⟩,⟨Z1919,Z5830,Z1919,Z1919⟩,⟨Z2625,Z7615,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z343 7),Z3947,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R (R Z5355 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2073,(R (R Z6777 u52 52) u116 116),Z2073,Z2073⟩,⟨Z2865,(R (R Z7828 u52 52) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4306 u26 26) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨Z2238,(R (R Z6867 u52 52) u116 116),Z2238,Z2238⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z749 71),(R (R Z4949 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,Z5719,Z1759,Z1759⟩,⟨Z2428,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2428,Z2428⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z797 76),Z5031,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1813,Z5755,Z1813,Z1813⟩,⟨Z2453,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2453,Z2453⟩⟩,⟨⟨Z263,Z3786,Z263,Z263⟩,⟨(R Z1048 u29 29),Z5247,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u118 Z1966 118),Z5857,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7708,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4182 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),(R (R Z5375 u26 26) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2117 121),Z6802,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u118 Z2920 118)⟩,⟨⟨(R u93 Z631 93),Z4530,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u96 Z1640 96),Z5496,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u76 Z2272 76),(R (R Z6969 u52 52) u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u52 52),Z5783,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2505 u128 128),Z7508,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z3830,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5276,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6723,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z7751 u28 28),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4271 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1364 u28 28),(R (R Z5391 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2177,Z6823,Z2177,Z2177⟩,Z3018⟩,⟨⟨(R u30 Z669 30),Z4666,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1701 65),Z5671,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u76 Z2288 76),Z7030,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5142 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1874,Z5808,Z1874,Z1874⟩,⟨(R u121 Z2551 121),(R (R Z7559 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3875,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5318 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z6755,Z2047,Z2047⟩,⟨Z2836,Z7808,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4291 u26 26) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u96 Z1427 96),(R (R Z5407 u26 26) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2217,Z6848,Z2217,Z2217⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z720 7),Z4934,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z5697,Z1734,Z1734⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7170 u52 52) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3739,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z5188 u84 84),Z961,Z961⟩,⟨Z1923,Z5837,Z1923,Z1923⟩,⟨(R Z2637 u52 52),Z7627,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4060 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R Z5359 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2077,Z6781,Z2077,Z2077⟩,⟨Z2872,Z7834,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4310 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1578 u32 32),Z5453,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2242,Z6874,Z2242,Z2242⟩,Z3231⟩,⟨⟨Z762,Z4958,Z762,Z762⟩,⟨Z1763,Z5727,Z1763,Z1763⟩,⟨Z2432,Z7275,Z2432,Z2432⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u76 Z801 76) 96),(R Z5062 u84 84),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1817,Z5760,Z1817,Z1817⟩,⟨Z2463,Z7471,Z2463,Z2463⟩⟩,⟨⟨Z270,Z3803,Z270,Z270⟩,⟨(R u93 Z1060 93),Z5255,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1981 7),Z5862,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2745 u61 61),(R (R Z7716 u52 52) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4192 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1251 57),(R (R Z5379 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2125 121),(R Z6808 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u93 Z644 93),Z4566,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5505,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2276,Z6988,Z2276,Z2276⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,Z5788,Z1849,Z1849⟩,⟨(R u57 Z2512 57),Z7515,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3837,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z5291,Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R (R Z6729 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u118 Z2816 118) 126),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4276 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1372,(R (R Z5395 u26 26) u90 90),Z1372,Z1372⟩,⟨(R (R Z2187 u110 110) u122 122),Z6831,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z699 u94 94),Z4708,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨Z2310,(R Z7130 u28 28),Z2310,Z2310⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5151 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,Z5817,Z1894,Z1894⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7578 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z3883,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5322 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,Z6761,Z2053,Z2053⟩,⟨Z2850,(R (R Z7815 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4298 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1487 93),(R (R Z5411 u26 26) u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2226,(R (R Z6854 u52 52) u116 116),Z2226,Z2226⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z733 71),(R (R Z4941 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z5706,Z1743,Z1743⟩,⟨Z2406,Z7208,Z2406,Z2406⟩,Z3443⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3758,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z968 u84 84),(R (R Z5197 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨Z2658,Z7639,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1189,(R (R Z5363 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2081,Z6786,Z2081,Z2081⟩,⟨Z2876,(R (R Z7844 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z592 76),Z4326,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5474,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2247,Z6878,Z2247,Z2247⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z5003,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1768,Z5739,Z1768,Z1768⟩,⟨Z2437,Z7287,Z2437,Z2437⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3609,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R Z5068 u84 84),Z811,Z811⟩,⟨Z1822,Z5771,Z1822,Z1822⟩,⟨(R (R Z2478 u46 46) u64 64),Z7479,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3809,Z291,Z291⟩,⟨Z1076,Z5264,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5869,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2757,(R (R Z7732 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨Z436,Z4240,Z436,Z436⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5383 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2136,Z6812,Z2136,Z2136⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z654,Z4594,Z654,Z654⟩,⟨(R u1 Z1666 1),Z5659,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2280,Z7004,Z2280,Z2280⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R Z5097 u84 84),Z859,Z859⟩,⟨Z1862,Z5794,Z1862,Z1862⟩,⟨(R u57 Z2522 57),(R Z7528 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u118 Z1109 118),Z5300,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2030,Z6739,Z2030,Z2030⟩,⟨Z2826,(R (R (R Z7768 u28 28) u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4282 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1387,(R (R Z5399 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2196,Z6835,Z2196,Z2196⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4913 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1718,Z5685,Z1718,Z1718⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7150 u52 52) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3403⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z922,(R Z5158 u84 84),Z922,Z922⟩,⟨Z1902,Z5825,Z1902,Z1902⟩,⟨(R u118 Z2593 118),(R Z7593 u28 28),(R u118 Z2593 118),(R u118 Z2593 118)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3903 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R Z5326 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2064,Z6768,Z2064,Z2064⟩,⟨Z2860,Z7823,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4302 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5415 u26 26) u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2234,Z6863,Z2234,Z2234⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z742 71),(R (R Z4945 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,Z5711,Z1753,Z1753⟩,⟨Z2413,Z7241,Z2413,Z2413⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3763,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R (R Z5201 u26 26) u90 90),Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),Z5846,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2662 u116 116),(R (R Z7671 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z386,(R (R (R Z4125 u26 26) u84 84) u90 90),Z386,Z386⟩,⟨(R Z1206 u32 32),(R (R Z5367 u26 26) u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),Z6790,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7848 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4470,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u96 Z1589 96),Z5478,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2254,(R (R Z6899 u52 52) u116 116),Z2254,Z2254⟩,Z3257⟩,⟨⟨(R u76 Z785 76),Z5010,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1787,Z5746,Z1787,Z1787⟩,⟨Z2443,Z7325,Z2443,Z2443⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z794 96),Z5022,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1799,Z5752,Z1799,Z1799⟩,⟨Z2450,(R (R Z7409 u52 52) u116 116),Z2450,Z2450⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3782,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z5206 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u118 Z1960 118),Z5853,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2731,(R Z7693 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z398 1),(R Z4162 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),(R (R Z5372 u26 26) u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2102 57),Z6797,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u118 Z2907 118)⟩,⟨⟨Z621,Z4514,Z621,Z621⟩,⟨Z1598,Z5488,Z1598,Z1598⟩,⟨Z2269,(R (R Z6957 u52 52) u116 116),Z2269,Z2269⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1831,Z5777,Z1831,Z1831⟩,⟨(R (R Z2501 u110 110) u128 128),Z7494,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z297,Z3827,Z297,Z297⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6718,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u118 Z2803 118) 126),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4267 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,(R (R Z5388 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2162 u46 46) u58 58),Z6817,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2962 121)⟩,⟨⟨Z663,Z4638,Z663,Z663⟩,⟨(R u65 Z1695 65),Z5668,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2285,Z7027,Z2285,Z2285⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,(R Z5136 u84 84),Z887,Z887⟩,⟨(R Z1869 u116 116),Z5802,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2547 121),(R (R Z7550 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3864,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u118 Z1121 118),(R (R Z5315 u26 26) u90 90),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2042,(R (R Z6746 u52 52) u116 116),Z2042,Z2042⟩,⟨Z2831,Z7800,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4288 u26 26) u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1392,(R (R Z5404 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2212,(R Z6844 u28 28),Z2212,Z2212⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z714 7),Z4930,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z5694,Z1729,Z1729⟩,⟨(R (R Z2342 u110 110) u125 125),Z7164,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3418⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3735,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z5172 u84 84),Z943,Z943⟩,⟨Z1920,Z5833,Z1920,Z1920⟩,⟨Z2632,(R (R Z7616 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z3963,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5356 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z6778,Z2074,Z2074⟩,⟨Z2866,(R (R Z7830 u52 52) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4307 u26 26) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1571,Z5450,Z1571,Z1571⟩,⟨Z2239,Z6868,Z2239,Z2239⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z751 71),(R (R Z4950 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,Z5722,Z1760,Z1760⟩,⟨Z2429,(R (R Z7270 u52 52) u116 116),Z2429,Z2429⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z798 96),Z5034,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1814,Z5757,Z1814,Z1814⟩,⟨Z2454,(R (R Z7459 u52 52) u116 116),Z2454,Z2454⟩⟩,⟨⟨Z267,Z3787,Z267,Z267⟩,⟨(R u93 Z1051 93),Z5250,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u118 Z1969 118),Z5858,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7710 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4184 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),(R (R Z5376 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2119 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z632,Z4542,Z632,Z632⟩,⟨(R u96 Z1649 96),Z5498,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2273,Z6978,Z2273,Z2273⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,Z5784,Z1845,Z1845⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7510 u52 52) u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z3831,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1090 30),Z5278,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2013 71),Z6724,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u118 Z2812 118) 126),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4272 u26 26) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),(R (R Z5392 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6827 u52 52) u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z3019 57)⟩,⟨⟨Z679,Z4682,Z679,Z679⟩,⟨(R u65 Z1703 65),Z5673,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2289,(R (R Z7032 u52 52) u116 116),Z2289,Z2289⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z913 u84 84),(R Z5146 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,Z5811,Z1879,Z1879⟩,⟨Z2556,(R (R Z7562 u52 52) u116 116),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z332 71),Z3880,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5319 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,Z6757,Z2048,Z2048⟩,⟨Z2840,Z7809,Z2840,Z2840⟩⟩,⟨⟨Z545,(R (R Z4294 u26 26) u90 90),Z545,Z545⟩,⟨(R u76 Z1430 76),(R (R Z5408 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2220,Z6849,Z2220,Z2220⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z722 7),Z4936,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z5701,Z1735,Z1735⟩,⟨Z2401,Z7184,Z2401,Z2401⟩,Z3427⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3754,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z964 u84 84),(R Z5192 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,Z5838,Z1924,Z1924⟩,⟨(R Z2638 u52 52),(R (R Z7628 u52 52) u116 116),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z364 71),Z4082,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5360 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,Z6782,Z2078,Z2078⟩,⟨Z2873,(R (R Z7835 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4311 u26 26) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5466,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2243,Z6875,Z2243,Z2243⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z773,Z4991,Z773,Z773⟩,⟨Z1764,Z5729,Z1764,Z1764⟩,⟨Z2433,(R (R Z7276 u52 52) u116 116),Z2433,Z2433⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z802 76),(R Z5063 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1818,Z5765,Z1818,Z1818⟩,⟨Z2472,(R (R Z7472 u52 52) u116 116),Z2472,Z2472⟩⟩,⟨⟨Z284,Z3805,Z284,Z284⟩,⟨(R u93 Z1064 93),Z5256,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1984 7),Z5864,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u118 Z2749 118),Z7723,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u65 Z428 65),Z4208,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5380 u26 26) u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2126 121),Z6809,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z647,Z4578,Z647,Z647⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5506,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u76 Z2277 76),(R (R Z6990 u52 52) u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,Z5790,Z1851,Z1851⟩,⟨(R u57 Z2515 57),Z7518,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3840,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6731,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z7762 u28 28),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z493,(R (R Z4278 u26 26) u90 90),Z493,Z493⟩,⟨Z1376,(R (R Z5396 u26 26) u90 90),Z1376,Z1376⟩,⟨(R (R Z2188 u110 110) u122 122),Z6832,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4710,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1714,Z5679,Z1714,Z1714⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7132 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z5155 u84 84),Z917,Z917⟩,⟨Z1896,Z5818,Z1896,Z1896⟩,⟨(R (R Z2585 u54 54) u58 58),Z7581,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3884,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z5323 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,(R (R Z6762 u52 52) u116 116),Z2054,Z2054⟩,⟨Z2853,(R (R Z7817 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4299 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1490 93),(R (R Z5412 u26 26) u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2228,Z6857,Z2228,Z2228⟩,Z3069⟩,⟨⟨(R u71 Z736 71),(R (R Z4942 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,Z5707,Z1746,Z1746⟩,⟨Z2407,Z7211,Z2407,Z2407⟩,Z3445⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3759,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z969,(R (R Z5198 u26 26) u90 90),Z969,Z969⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨Z2659,(R (R Z7641 u52 52) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,(R (R Z5364 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2082,Z6787,Z2082,Z2082⟩,⟨Z2877,Z7845,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z593 76),Z4334,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 Z1585 96),Z5475,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2248,(R (R Z6879 u52 52) u116 116),Z2248,Z2248⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z782 u32 32),Z5006,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1770,Z5740,Z1770,Z1770⟩,⟨Z2438,(R (R Z7288 u52 52) u116 116),Z2438,Z2438⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z5070 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z5772,Z1823,Z1823⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7481 u52 52) u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨Z1077,Z5265,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5871,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2758,(R (R (R Z7739 u28 28) u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5384 u26 26) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2151,Z6813,Z2151,Z2151⟩,(R u121 Z2955 121)⟩,⟨⟨(R u30 Z655 30),Z4610,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1672 1),Z5660,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u76 Z2281 76),(R (R Z7014 u52 52) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z5100 u84 84),Z864,Z864⟩,⟨(R Z1865 u116 116),Z5796,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2535 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3860,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u118 Z1112 118),Z5303,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2033,Z6740,Z2033,Z2033⟩,⟨Z2827,(R (R Z7780 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4283 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1388,(R (R Z5400 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2198,(R (R Z6837 u52 52) u116 116),Z2198,Z2198⟩,(R u57 Z3033 57)⟩,⟨⟨Z705,(R Z4919 u84 84),Z705,Z705⟩,⟨Z1720,Z5687,Z1720,Z1720⟩,⟨(R Z2321 u61 61),Z7153,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R Z5163 u84 84),Z926,Z926⟩,⟨Z1908,Z5826,Z1908,Z1908⟩,⟨(R u118 Z2605 118),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3911 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R (R Z5352 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,Z6772,Z2067,Z2067⟩,⟨Z2862,(R (R Z7825 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4303 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5416 u26 26) u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2235,Z6864,Z2235,Z2235⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z745 71),(R (R Z4946 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5714,Z1755,Z1755⟩,⟨Z2423,Z7244,Z2423,Z2423⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3775,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R (R Z5202 u26 26) u90 90),Z982,Z982⟩,⟨(R (R Z1950 u46 46) u54 54),Z5847,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2663 u116 116),(R (R Z7683 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z387,(R (R (R Z4126 u26 26) u84 84) u90 90),Z387,Z387⟩,⟨(R Z1207 u32 32),(R (R Z5368 u26 26) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2093 57),(R (R Z6791 u52 52) u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7849 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),Z4478,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1591 93),Z5479,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2256,Z6946,Z2256,Z2256⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u96 Z787 96),Z5012,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1788,Z5747,Z1788,Z1788⟩,⟨Z2444,Z7346,Z2444,Z2444⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),Z5027,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1805,Z5753,Z1805,Z1805⟩,⟨Z2451,(R (R Z7421 u52 52) u116 116),Z2451,Z2451⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3783,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5207 u26 26) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u118 Z1962 118),Z5854,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2735,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z404 1),(R Z4170 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 Z1223 96),(R (R Z5373 u26 26) u90 90),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2112 121),Z6799,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u118 Z2908 118)⟩,⟨⟨(R u93 Z628 93),Z4524,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u96 Z1637 96),Z5491,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2270,Z6964,Z2270,Z2270⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1833,Z5778,Z1833,Z1833⟩,⟨(R (R Z2503 u110 110) u128 128),Z7497,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z298,Z3828,Z298,Z298⟩,⟨(R u30 Z1084 30),Z5273,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2007 71),Z6720,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u118 Z2806 118) 126),(R Z7749 u28 28),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4268 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1362 u28 28),(R (R Z5389 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2164,Z6818,Z2164,Z2164⟩,(R u121 Z2963 121)⟩,⟨⟨(R u30 Z664 30),Z4654,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1698 65),Z5669,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u76 Z2286 76),Z7028,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z889 u26 26),(R Z5138 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1870 u116 116),Z5803,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2548 121),(R (R Z7555 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),(R (R Z5316 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,Z6750,Z2044,Z2044⟩,⟨Z2833,(R (R Z7801 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4289 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1393,(R (R Z5405 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2213,(R Z6845 u28 28),Z2213,Z2213⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z716 7),Z4931,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1731,Z5695,Z1731,Z1731⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7165 u52 52) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,(R Z5176 u84 84),Z956,Z956⟩,⟨Z1921,Z5835,Z1921,Z1921⟩,⟨(R Z2634 u52 52),Z7623,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4058 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R Z5357 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2075,Z6779,Z2075,Z2075⟩,⟨Z2868,(R (R Z7832 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4308 u26 26) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1572,Z5451,Z1572,Z1572⟩,⟨Z2240,Z6870,Z2240,Z2240⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨Z754,(R (R Z4951 u26 26) u90 90),Z754,Z754⟩,⟨Z1761,Z5725,Z1761,Z1761⟩,⟨Z2430,Z7273,Z2430,Z2430⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z799,Z5040,Z799,Z799⟩,⟨Z1815,Z5758,Z1815,Z1815⟩,⟨Z2459,(R (R Z7466 u52 52) u116 116),Z2459,Z2459⟩⟩,⟨⟨Z268,Z3789,Z268,Z268⟩,⟨(R u93 Z1054 93),Z5251,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1972 u110 110),Z5860,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7713,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4189 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5377 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6805,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u93 Z635 93),Z4554,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5502,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2274,(R (R Z6980 u52 52) u116 116),Z2274,Z2274⟩,Z3324⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u65 Z847 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,Z5786,Z1846,Z1846⟩,⟨Z2507,(R Z7512 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1093 30),Z5279,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2016 71),Z6727,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u118 Z2813 118) 126),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4274 u26 26) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1366 u28 28),(R (R Z5393 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6829 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨Z680,Z4689,Z680,Z680⟩,⟨(R u65 Z1704 65),Z5676,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2295,(R (R Z7034 u52 52) u116 116),Z2295,Z2295⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5148 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1885,Z5812,Z1885,Z1885⟩,⟨Z2560,(R (R Z7564 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z333 71),Z3881,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z5320 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2050,Z6759,Z2050,Z2050⟩,⟨Z2848,(R (R Z7810 u52 52) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4295 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5409 u26 26) u90 90),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2221,Z6851,Z2221,Z2221⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z4937 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5703,Z1740,Z1740⟩,⟨Z2402,(R (R Z7186 u52 52) u116 116),Z2402,Z2402⟩,Z3430⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3756,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z966 u84 84),(R (R Z5193 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1925,Z5839,Z1925,Z1925⟩,⟨Z2655,(R (R Z7630 u52 52) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z365 71),Z4086,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z5361 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2079,Z6784,Z2079,Z2079⟩,⟨Z2874,Z7837,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z590 76),Z4321,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5471,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2244,(R (R Z6876 u52 52) u116 116),Z2244,Z2244⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4992,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨Z2434,Z7283,Z2434,Z2434⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3603,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u76 Z803 76) 96),(R Z5064 u84 84),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1819,Z5766,Z1819,Z1819⟩,⟨(R (R Z2475 u46 46) u64 64),Z7475,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3806,Z287,Z287⟩,⟨(R u93 Z1067 93),Z5257,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1986 7),Z5866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u118 Z2752 118),(R (R Z7728 u52 52) u116 116),(R u118 Z2752 118),(R u118 Z2752 118)⟩⟩,⟨⟨(R u65 Z430 65),Z4216,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R (R Z5381 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6810,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z652,Z4582,Z652,Z652⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5654,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u76 Z2278 76),(R Z6996 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1855,Z5791,Z1855,Z1855⟩,⟨(R u57 Z2516 57),(R (R Z7520 u52 52) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3854,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u118 Z1106 118),Z5295,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u71 Z2022 71),Z6735,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u118 Z2821 118),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨Z505,(R (R Z4279 u26 26) u90 90),Z505,Z505⟩,⟨Z1378,(R (R Z5397 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2189,Z6833,Z2189,Z2189⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4722,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1715,Z5681,Z1715,Z1715⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z918,(R Z5156 u84 84),Z918,Z918⟩,⟨Z1897,Z5820,Z1897,Z1897⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7586 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3885,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z5324 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z6765,Z2058,Z2058⟩,⟨Z2856,Z7819,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4300 u26 26) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5413 u26 26) u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2232,Z6860,Z2232,Z2232⟩,Z3071⟩,⟨⟨(R u71 Z739 71),(R (R Z4943 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,Z5709,Z1749,Z1749⟩,⟨Z2409,(R (R Z7213 u52 52) u116 116),Z2409,Z2409⟩,Z3446⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3760,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z971,(R (R Z5199 u26 26) u90 90),Z971,Z971⟩,⟨(R (R Z1945 u46 46) u54 54),Z5844,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2660 u116 116),(R (R (R Z7650 u28 28) u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4120,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1201,(R (R Z5365 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2083,Z6788,Z2083,Z2083⟩,⟨Z2878,(R (R Z7846 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z594 76),Z4358,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u96 Z1586 96),Z5476,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2250,(R (R Z6881 u52 52) u116 116),Z2250,Z2250⟩,Z3254⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5007,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1773,Z5741,Z1773,Z1773⟩,⟨Z2439,(R (R Z7290 u52 52) u116 116),Z2439,Z2439⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3611,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z5071 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5773,Z1825,Z1825⟩,⟨Z2485,(R (R Z7484 u52 52) u116 116),Z2485,Z2485⟩⟩,⟨⟨Z294,Z3824,Z294,Z294⟩,⟨(R u30 Z1078 30),Z5267,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1993 7),Z5872,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2761,(R Z7741 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z447,(R (R Z4254 u26 26) u90 90),Z447,Z447⟩,⟨Z1341,(R (R Z5385 u26 26) u90 90),Z1341,Z1341⟩,⟨(R (R Z2157 u46 46) u58 58),Z6814,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2956 121)⟩,⟨⟨Z657,Z4612,Z657,Z657⟩,⟨(R u65 Z1689 65),Z5661,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2282,Z7018,Z2282,Z2282⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z868,(R Z5127 u84 84),Z868,Z868⟩,⟨Z1866,Z5797,Z1866,Z1866⟩,⟨(R u121 Z2541 121),Z7531,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3861,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,Z5306,Z1114,Z1114⟩,⟨Z2035,Z6741,Z2035,Z2035⟩,⟨Z2828,Z7787,Z2828,Z2828⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4285 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1389,(R (R Z5401 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2204,(R Z6840 u28 28),Z2204,Z2204⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z707 7),(R (R Z4921 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z5691,Z1723,Z1723⟩,⟨Z2334,Z7154,Z2334,Z2334⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3725,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,(R Z5165 u84 84),Z928,Z928⟩,⟨Z1911,Z5827,Z1911,Z1911⟩,⟨(R (R Z2610 u116 116) u122 122),Z7613,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z3931,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R (R Z5353 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,Z6773,Z2070,Z2070⟩,⟨Z2863,Z7826,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4304 u26 26) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5417 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2236,Z6865,Z2236,Z2236⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),(R (R Z4947 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5715,Z1756,Z1756⟩,⟨Z2426,(R Z7250 u28 28),Z2426,Z2426⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3776,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5203 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1951,Z5850,Z1951,Z1951⟩,⟨(R Z2664 u116 116),(R (R Z7687 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1210 96),(R (R Z5369 u26 26) u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2095 57),Z6794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7851 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z598 76),Z4490,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u93 Z1592 93),Z5481,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2259,Z6951,Z2259,Z2259⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z788,Z5014,Z788,Z788⟩,⟨Z1791,Z5748,Z1791,Z1791⟩,⟨Z2446,(R (R (R Z7360 u28 28) u52 52) u116 116),Z2446,Z2446⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u76 Z796 76) 96),Z5030,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1808,Z5754,Z1808,Z1808⟩,⟨Z2452,(R (R Z7442 u52 52) u116 116),Z2452,Z2452⟩⟩,⟨⟨Z247,Z3784,Z247,Z247⟩,⟨(R Z1047 u29 29),Z5221,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1963,Z5856,Z1963,Z1963⟩,⟨Z2738,Z7705,Z2738,Z2738⟩⟩,⟨⟨Z410,(R Z4181 u84 84),Z410,Z410⟩,⟨Z1224,(R (R Z5374 u26 26) u90 90),Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z6801,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2914⟩,⟨⟨Z629,Z4526,Z629,Z629⟩,⟨(R u96 Z1638 96),Z5492,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2271,Z6966,Z2271,Z2271⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,Z5782,Z1836,Z1836⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7499 u52 52) u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z3829,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1087 30),Z5275,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2010 71),Z6722,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z7750 u28 28),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨Z473,(R (R Z4269 u26 26) u90 90),Z473,Z473⟩,⟨(R Z1363 u28 28),(R (R Z5390 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,Z6822,Z2171,Z2171⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u30 Z666 30),Z4662,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1700 65),Z5670,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u76 Z2287 76),(R (R Z7029 u52 52) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5141 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5804,Z1871,Z1871⟩,⟨(R u121 Z2550 121),Z7557,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5317 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2046,Z6753,Z2046,Z2046⟩,⟨Z2834,(R (R Z7806 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4290 u26 26) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5406 u26 26) u90 90),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2216,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2216,Z2216⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z719 7),Z4933,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,Z5696,Z1732,Z1732⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7168 u52 52) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3738,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z5181 u84 84),Z958,Z958⟩,⟨Z1922,Z5836,Z1922,Z1922⟩,⟨(R Z2635 u52 52),(R (R Z7625 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4059 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R Z5358 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,Z6780,Z2076,Z2076⟩,⟨Z2869,Z7833,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4309 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5452,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2241,(R (R Z6872 u52 52) u116 116),Z2241,Z2241⟩,Z3211⟩,⟨⟨Z758,Z4955,Z758,Z758⟩,⟨Z1762,Z5726,Z1762,Z1762⟩,⟨Z2431,Z7274,Z2431,Z2431⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z800 96),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1816,Z5759,Z1816,Z1816⟩,⟨Z2461,Z7469,Z2461,Z2461⟩⟩,⟨⟨Z269,Z3801,Z269,Z269⟩,⟨(R u93 Z1058 93),Z5252,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1977,Z5861,Z1977,Z1977⟩,⟨(R (R Z2744 u54 54) u61 61),Z7714,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4191 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R (R Z5378 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),Z6807,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u93 Z641 93),Z4562,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5504,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u76 Z2275 76),(R Z6982 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,Z5787,Z1848,Z1848⟩,⟨(R u57 Z2509 57),Z7514,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1099 u54 54),Z5289,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2018 71),Z6728,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z7759 u28 28),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨Z484,(R (R Z4275 u26 26) u90 90),Z484,Z484⟩,⟨Z1369,(R (R Z5394 u26 26) u90 90),Z1369,Z1369⟩,⟨(R Z2186 u122 122),Z6830,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨Z689,Z4698,Z689,Z689⟩,⟨Z1706,Z5677,Z1706,Z1706⟩,⟨Z2306,(R (R Z7093 u52 52) u116 116),Z2306,Z2306⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z915 u90 90),(R Z5150 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,Z5816,Z1893,Z1893⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7566 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R Z5321 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z6760,Z2052,Z2052⟩,⟨Z2849,(R (R Z7813 u52 52) u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4297 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1485 93),(R (R Z5410 u26 26) u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2223,Z6853,Z2223,Z2223⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z725 7),(R (R Z4940 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z5705,Z1741,Z1741⟩,⟨Z2404,(R (R Z7200 u52 52) u116 116),Z2404,Z2404⟩,Z3441⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3757,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z967 u84 84),(R (R Z5196 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1928,Z5840,Z1928,Z1928⟩,⟨Z2657,(R (R Z7632 u52 52) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),Z4094,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5362 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2080,Z6785,Z2080,Z2080⟩,⟨Z2875,(R (R Z7838 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u76 Z591 76),Z4323,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5473,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2245,Z6877,Z2245,Z2245⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z780 u12 12),Z5000,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1767,Z5736,Z1767,Z1767⟩,⟨Z2435,(R (R Z7285 u52 52) u116 116),Z2435,Z2435⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z804 96),(R Z5066 u84 84),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1820,Z5768,Z1820,Z1820⟩,⟨(R (R Z2477 u46 46) u64 64),Z7476,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3808,Z288,Z288⟩,⟨Z1072,Z5262,Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z5868,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u118 Z2755 118),(R (R Z7730 u52 52) u116 116),(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u65 Z431 65),Z4232,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R (R Z5382 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2131,Z6811,Z2131,Z2131⟩,(R u57 Z2947 57)⟩,⟨⟨Z653,Z4588,Z653,Z653⟩,⟨(R u1 Z1663 1),Z5657,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2279,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2279,Z2279⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,Z5793,Z1857,Z1857⟩,⟨(R u57 Z2518 57),(R Z7523 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5297,Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z6738 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,(R (R (R Z7766 u28 28) u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z509,(R (R Z4281 u26 26) u90 90),Z509,Z509⟩,⟨Z1384,(R (R Z5398 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2194,Z6834,Z2194,Z2194⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1717,Z5683,Z1717,Z1717⟩,⟨(R (R Z2319 u46 46) u61 61),Z7148,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3390⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,⟨Z919,(R Z5157 u84 84),Z919,Z919⟩,⟨Z1899,Z5823,Z1899,Z1899⟩,⟨(R u118 Z2592 118),(R Z7590 u28 28),(R u118 Z2592 118),(R u118 Z2592 118)⟩⟩,⟨⟨(R u7 Z338 7),Z3899,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z5325 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,Z6767,Z2061,Z2061⟩,⟨Z2859,(R (R Z7821 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4301 u26 26) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5414 u26 26) u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2233,(R (R Z6861 u52 52) u116 116),Z2233,Z2233⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z740 71),(R (R Z4944 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,Z5710,Z1752,Z1752⟩,⟨Z2411,Z7220,Z2411,Z2411⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3762,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,(R (R Z5200 u26 26) u90 90),Z973,Z973⟩,⟨(R (R Z1948 u46 46) u54 54),Z5845,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2661 u116 116),(R (R Z7665 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4122 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u32 32),(R (R Z5366 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),Z6789,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z7847,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z595 76),Z4469,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u96 Z1588 96),Z5477,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2253,(R (R Z6883 u52 52) u116 116),Z2253,Z2253⟩,Z3256⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5008,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1779,Z5742,Z1779,Z1779⟩,⟨Z2441,Z7313,Z2441,Z2441⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,Z5775,Z1827,Z1827⟩,⟨Z2489,(R (R Z7486 u52 52) u116 116),Z2489,Z2489⟩⟩,⟨⟨Z295,Z3825,Z295,Z295⟩,⟨Z1079,Z5268,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6714,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2771 u125 125),(R Z7743 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4255 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1353,(R (R Z5386 u26 26) u90 90),Z1353,Z1353⟩,⟨(R (R Z2159 u46 46) u58 58),Z6815,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u30 Z658 30),Z4614,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1692 65),Z5663,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u76 Z2283 76),Z7019,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z877,(R Z5128 u84 84),Z877,Z877⟩,⟨(R Z1867 u116 116),Z5799,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2542 121),Z7543,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3862,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u118 Z1115 118),Z5307,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2038,Z6743,Z2038,Z2038⟩,⟨Z2829,(R (R Z7792 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨Z519,(R (R Z4286 u26 26) u90 90),Z519,Z519⟩,⟨Z1390,(R (R Z5402 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2207,(R Z6841 u28 28),Z2207,Z2207⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z710 7),Z4926,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5692,Z1724,Z1724⟩,⟨Z2336,(R (R Z7156 u52 52) u116 116),Z2336,Z2336⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3727,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,(R Z5166 u84 84),Z932,Z932⟩,⟨Z1914,Z5829,Z1914,Z1914⟩,⟨Z2613,Z7614,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z3939,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R Z5354 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z6775,Z2071,Z2071⟩,⟨Z2864,Z7827,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4305 u26 26) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u30 (R (R Z1521 u26 26) u29 29) 30) u32 32),Z5444,(R (R u30 (R (R Z1521 u26 26) u29 29) 30) u32 32),(R (R u30 (R (R Z1521 u26 26) u29 29) 30) u32 32)⟩,⟨Z2237,Z6866,Z2237,Z2237⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z748 71),(R (R Z4948 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,Z5717,Z1758,Z1758⟩,⟨Z2427,(R Z7253 u28 28),Z2427,Z2427⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3778,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5204 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1954,Z5851,Z1954,Z1954⟩,⟨Z2665,(R Z7690 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),(R Z4150 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R (R Z5370 u26 26) u90 90),Z1212,Z1212⟩,⟨(R u57 Z2097 57),Z6795,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R u93 Z1594 93),Z5482,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2264 u12 12),Z6954,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z5015,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1793,Z5750,Z1793,Z1793⟩,⟨Z2448,Z7380,Z2448,Z2448⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30408 ok30408)
