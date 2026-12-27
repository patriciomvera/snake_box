import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s22964 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900819990092513334) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 16644522104) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 7305793433487435923464) (lf 56630687899719) (lf 56630687899719)) (lf 1071983720075411622)) (node (node (lf 1269899) (lf 139652204494859) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 125358016593996) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 882806691967041556) (lf 1679437) (lf 1679437)) (lf 136905708208312)) (node (node (lf 10403111059) (lf 954848888681562140) (lf 10403111059) (lf 10403111059)) (node (lf 101167217803412) (lf 16644784248) (lf 101167217803412) (lf 101167217803412)) (node (lf 8855378520966094717072) (lf 7305658338692754096160) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3309873)) (node (node (lf 120407060603027) (lf 116560312827956) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833759) (lf 12349423658) (lf 140200551833759) (lf 140200551833759)) (node (lf 1008926177527169180) (lf 114361558171728) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3187075))) (node (node (node (lf 1335443) (lf 136351925198968) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 8855464081656258527296) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 1071931485487693832) (lf 44535120453701) (lf 44535120453701)) (lf 13503521126143398363182)) (node (node (lf 7527046286980976582794) (lf 125358956404836) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 139652608196692) (lf 11879702695) (lf 11879702695)) (node (lf 13758931085) (lf 909808495569223700) (lf 13758931085) (lf 13758931085)) (lf 3449251)) (node (node (lf 12147925139) (lf 8486529180390187106332) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 8855473108646722584676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368581) (lf 7969786163542802956324) (lf 14564368581) (lf 14564368581)) (lf 3211591)) (node (node (lf 1279039888305635340) (lf 126455917625396) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115624272032) (lf 5682227753418909384712) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843297) (lf 7969930296323065118788) (lf 1843297) (lf 1843297)) (lf 900805696441352220))) (node (node (node (lf 11074117765) (lf 119860189790219) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 13422477384) (lf 15503581351) (lf 15503581351)) (node (lf 57730333810761) (lf 7231862344203410636812) (lf 57730333810761) (lf 57730333810761)) (lf 1657386792662138960)) (node (node (lf 1695879) (lf 1035953267681312868) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 136353669906516) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972615) (lf 936849887629803542) (lf 14966972615) (lf 14966972615)) (lf 3260687)) (node (node (lf 10256777044239291965446) (lf 105564659515436) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515701) (lf 76974940848136) (lf 1515701) (lf 1515701)) (node (lf 66526963769431) (lf 891803992664358950) (lf 66526963769431) (lf 66526963769431)) (lf 3490133)) (node (node (lf 10805829787) (lf 14631223350) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 7674512142180183867400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101206689) (lf 999917871512141912) (lf 15101206689) (lf 15101206689)) (lf 1116978477548142603))) (node (node (node (lf 9740205138888510980100) (lf 1117004867103031372) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275464) (lf 126457259802696) (lf 101166882275464) (lf 101166882275464)) (node (lf 936859236700815496) (lf 891789699013197836) (lf 936859236700815496) (lf 936859236700815496)) (lf 135255098540210)) (node (node (lf 9731940489) (lf 7379472334386467536924) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 139653278367830) (lf 12148170915) (lf 12148170915)) (node (lf 101553901283135817486237712) (lf 972859989864153110) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3440925)) (node (node (lf 14563942537) (lf 9150666019036560490540) (lf 14563942537) (lf 14563942537)) (node (lf 35738356211759) (lf 90169885884436) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070875) (lf 936845486496284720) (lf 14967070875) (lf 14967070875)) (lf 3539301)) (node (node (lf 10625612834976808796176) (lf 14228602964) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377215173) (lf 7674566185375712411656) (lf 125908377215173) (lf 125908377215173)) (lf 15369781412) (lf 954862086109429812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920779659116598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 109964048269376) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 7674737322161552801800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 66527500755045)) (node (node (lf 42334217805837) (lf 123151745466379) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 136353133035596) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 999900282278887444) (lf 44535388872717) (lf 44535388872717)) (lf 140204310257855)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170428463505430) (lf 125359358771296) (lf 170428463505430) (lf 170428463505430)) (node (lf 14295916739) (lf 792721502327144480) (lf 14295916739) (lf 14295916739)) (lf 3506485)) (node (node (lf 120409073901723) (lf 139650057027636) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588751483038) (lf 14497022040) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12913153249393488019486) (lf 122058139566174) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 85770966892555))) (node (node (node (lf 872488965) (lf 954868679756480523) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 7674512144379207122956) (lf 48933703852103) (lf 48933703852103)) (lf 140203907735759)) (node (node (lf 647215) (lf 136354072682616) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 8855446078252865290324) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 999880488116797460) (lf 6376005711) (lf 6376005711)) (lf 3178761)) (node (node (lf 12147990677) (lf 126454307012636) (lf 12147990677) (lf 12147990677)) (node (lf 106115288719541) (lf 136354743648356) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232775721031) (lf 855785095410728998) (lf 52232775721031) (lf 52232775721031)) (lf 3162443)) (node (node (lf 88521223348365) (lf 136351522422836) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 7453115184498247565320) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 972885278631592004) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 954848891969896476))) (node (node (node (lf 13221798021) (lf 1035937874518523976) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 14631370824) (lf 11879637157) (lf 11879637157)) (node (lf 99135754527527676485877828) (lf 8191102043237306908684) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507191877809)) (node (node (lf 7600842271574581133446) (lf 139653278367755) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 1144050659022012500) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 1071957876451164182) (lf 1712209) (lf 1712209)) (lf 3227925)) (node (node (lf 819742003734659206) (lf 9150485875051465343020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 87970057289736) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 972868785957175334) (lf 66526426865737) (lf 66526426865737)) (lf 3490135)) (node (node (lf 10671579287) (lf 12886425664) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 5903633718300100444168) (lf 46734412161093) (lf 46734412161093)) (lf 15369789635) (lf 139648446849052))) (node (node (node (lf 1122437) (lf 119860995194891) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 131954818023496) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 8781587004781436207116) (lf 1663051) (lf 1663051)) (lf 17114783975)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 16643981398) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 7453205266386399789082) (lf 123709085573321) (lf 123709085573321)) (lf 3244321)) (node (node (lf 972865490509791368) (lf 1026922981702271028) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 140200686117051) (lf 118757322850326) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610245001371) (lf 104465953521726) (lf 122610245001371) (lf 122610245001371)) (lf 3342703)) (node (node (lf 12953329823) (lf 1786042) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311429) (lf 7674593206973476683784) (lf 125907840311429) (lf 125907840311429)) (lf 1892455) (lf 1026919680147488820)))) (node (node (node (node (lf 1335429) (lf 139650191646774) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 116561118134336) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 7674755336560062316552) (lf 127007486189767) (lf 127007486189767)) (lf 66527500755017)) (node (node (lf 81000834017453136196747268) (lf 1106006) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119165653132) (lf 1026937269984608340) (lf 95119165653132) (lf 95119165653132)) (node (lf 1495237412451287052) (lf 7674728321559367811092) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 140204243140798)) (node (node (lf 46732801122323) (lf 1026906483659030556) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505339063) (lf 8855473106447699329120) (lf 135802505339063) (lf 135802505339063)) (node (lf 981901281160872082) (lf 101165808025632) (lf 981901281160872082) (lf 981901281160872082)) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 8412724202890844700724) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028272) (lf 130854635290686) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612367) (lf 7674737351848366751806) (lf 140202699612367) (lf 140202699612367)) (lf 14630838283))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 675616916899020812) (lf 48933166964745) (lf 48933166964745)) (lf 1144046262788341966)) (node (node (lf 1302673) (lf 17047437323) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 7305631311597431685142) (lf 6375989319) (lf 6375989319)) (lf 3293449)) (node (node (lf 14295670933) (lf 136349911810076) (lf 14295670933) (lf 14295670933)) (node (lf 12953526455) (lf 131956831289446) (lf 12953526455) (lf 12953526455)) (node (lf 1540282755513507910) (lf 999900283486847014) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3440973)) (node (node (lf 2214846487) (lf 12483739702) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 8781280757807751200776) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 936857581124190278) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 119857236639755))) (node (node (node (lf 319495) (lf 1117002667811340360) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 8855446071655795523656) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 936849886958714892) (lf 114912455614661) (lf 114912455614661)) (lf 132507124760752)) (node (node (lf 3288473613) (lf 16107233392) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 1035951066443415638) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395977) (lf 7969876227838769135638) (lf 53331750395977) (lf 53331750395977)) (lf 3227927)) (node (node (lf 12416376969) (lf 123156845821996) (lf 12416376969) (lf 12416376969)) (node (lf 105015911276699) (lf 111059801817096) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 101166479114282) (lf 14564368585) (lf 14564368585)) (lf 3440993)) (node (node (lf 14966579351) (lf 1035937877941076040) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 7453160220494521352200) (lf 55531042021381) (lf 55531042021381)) (lf 1876069) (lf 1008900880973791243))) (node (node (node (lf 13490069641) (lf 1035944471588290644) (lf 13490069641) (lf 13490069641)) (node (lf 837765199746654346) (lf 1144046260170129480) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113813212455107) (lf 675621314945531924) (lf 113813212455107) (lf 113813212455107)) (lf 2039929)) (node (node (lf 14027202705) (lf 105563585773596) (lf 14027202705) (lf 14027202705)) (node (lf 20669964324) (lf 15034171488) (lf 20669964324) (lf 20669964324)) (node (lf 114912724066449) (lf 101165405372442) (lf 114912724066449) (lf 114912724066449)) (lf 3162407)) (node (node (lf 972878685320413320) (lf 900818887292551220) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 140200686117039) (lf 118757591285786) (lf 140200686117039) (lf 140200686117039)) (node (lf 1794253) (lf 936857586492899398) (lf 1794253) (lf 1794253)) (lf 3252619)) (node (node (lf 12953329809) (lf 1035953271103864932) (lf 12953329809) (lf 12953329809)) (node (lf 8412634141899923931268) (lf 891813890416492552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1612349146718330950) (lf 12080021515)))) (node (node (node (node (lf 1597575) (lf 14631256075) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 8486511185782886891584) (lf 15369281699) (lf 15369281699)) (node (lf 1035937878814244998) (lf 936823496263729160) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 66528037642313)) (node (node (lf 112711552966797) (lf 136347495612427) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 1117009263874195540) (lf 3154468903) (lf 3154468903)) (node (lf 13758980237) (lf 7969885233938512265236) (lf 13758980237) (lf 13758980237)) (lf 3195139)) (node (node (lf 46732801122309) (lf 1117012564825276444) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642742935) (lf 17047486560) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531272257522401300) (lf 7969885240535582031904) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3506497)) (node (node (lf 18143888236557) (lf 8486529193584326639668) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 118761215164496) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144037465621479582) (lf 7674737355146901635140) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 136348502523915))) (node (node (node (lf 9463472261) (lf 918844284206678088) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 116561655005256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 828750301761896460) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762097385646)) (node (node (lf 1433739) (lf 15033491552) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 126458065109076) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 7969741119849947774998) (lf 16040730831) (lf 16040730831)) (lf 3293453)) (node (node (lf 1237015) (lf 7379508371979579588652) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 1144046262183395430) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 7674728331454972461094) (lf 53332287348821) (lf 53332287348821)) (lf 3375445)) (node (node (lf 4228112407) (lf 981901279213813814) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 828743704423596040) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 936859780147445834) (lf 123710025179345) (lf 123710025179345)) (lf 10469212171))) (node (node (node (lf 1368199) (lf 119860458258443) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 125357748158536) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455598217) (lf 7305793435686459179020) (lf 114912455598217) (lf 114912455598217)) (lf 2023603)) (node (node (lf 5435957257) (lf 16644137080) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 139653009899606) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192777) (lf 8191246163922941165590) (lf 62128917192777) (lf 62128917192777)) (lf 3162395)) (node (node (lf 14563942549) (lf 1144040760732860460) (lf 14563942549) (lf 14563942549)) (node (lf 104466155389082) (lf 87970325725196) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711950553) (lf 7305766433879904206896) (lf 16711950553) (lf 16711950553)) (lf 3391845)) (node (node (lf 53328528793629) (lf 119860459159628) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907840311491) (lf 675614717875765256) (lf 125907840311491) (lf 125907840311491)) (lf 195719848296484) (lf 102266662084660))) (node (node (node (lf 221195) (lf 1117009264881107028) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 13690912844) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 720657311219318804) (lf 927853687049044106) (lf 927853687049044106)) (lf 206716307046488)) (node (node (lf 10134659219) (lf 8855337961075482624028) (lf 10134659219) (lf 10134659219)) (node (lf 101167217918116) (lf 139653279334500) (lf 101167217918116) (lf 101167217918116)) (node (lf 132505178546321) (lf 7969885237237047148570) (lf 132505178546321) (lf 132505178546321)) (lf 3162411)) (node (node (lf 1270031589404983306) (lf 9150485879449511854132) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 140200551866551) (lf 118757993938976) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843357) (lf 1071965575314260038) (lf 1843357) (lf 1843357)) (lf 3449251)) (node (node (lf 8265006124671624773776) (lf 139653279072356) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 101164197412872) (lf 1630279) (lf 1630279)) (lf 131407143297191) (lf 1116991672963498036))))) (node (node (node (node (node (lf 286725) (lf 954863185621057590) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 2080954) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 7674728314962298044424) (lf 56630687883331) (lf 56630687883331)) (lf 1108012517094375590)) (node (node (lf 1400971) (lf 139652204945492) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 9150611993433217990732) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 891813891221798932) (lf 44535388921925) (lf 44535388921925)) (lf 16711876792)) (node (node (lf 12013723795) (lf 8265096193911231774748) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 2080986) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966672) (lf 747685506053357600) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3391797)) (node (node (lf 120409073885339) (lf 8855392017465150701620) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084410014100092207262) (lf 12349472816) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1826911) (lf 1071971072872398928) (lf 1826911) (lf 1826911)) (lf 3219847))) (node (node (node (lf 1597587) (lf 17047175307) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 1144039662563393600) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964805) (lf 828743704692031500) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735783)) (node (node (lf 7527046286980775231620) (lf 126458468032614) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 8412724220483030745172) (lf 12819243183) (lf 12819243183)) (node (lf 936861435992506508) (lf 7969930269934786052116) (lf 936861435992506508) (lf 936861435992506508)) (lf 3482023)) (node (node (lf 14295408787) (lf 125354795368476) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 9150621013826612281444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 7674737337554715590692) (lf 119311307415701) (lf 119311307415701)) (lf 3260743)) (node (node (lf 1279038238836817932) (lf 8855473082258443518004) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624206496) (lf 5903588682303826657288) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690018337) (lf 8191291225207982391364) (lf 53332690018337) (lf 53332690018337)) (lf 900805692213133323))) (node (node (node (lf 13221601413) (lf 1008916276754251848) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 1080973869248593992) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 7674584201973245181964) (lf 48933703852041) (lf 48933703852041)) (lf 1657386792662138928)) (node (node (lf 1433759) (lf 1080989263955099748) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 17047388244) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 972878684648833046) (lf 16040714439) (lf 16040714439)) (lf 3326223)) (node (node (lf 12282159251) (lf 7822320301741961707564) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 81372987424776) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 7674755353052736733222) (lf 66526426882121) (lf 66526426882121)) (lf 3539285)) (node (node (lf 10805829783) (lf 123157516910646) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 7969660047360073564168) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1071975465952804952) (lf 123709622460577) (lf 123709622460577)) (lf 1116978478823964700))) (node (node (node (lf 9740205138888510980100) (lf 116557292945492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882259080) (lf 8855473093253559795784) (lf 101166882259080) (lf 101166882259080)) (node (lf 972888033719779464) (lf 8191264172823892541452) (lf 972888033719779464) (lf 972888033719779464)) (lf 17114800375)) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 1080990361923141718) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298487312) (lf 999881587628425238) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3490077)) (node (node (lf 14564139169) (lf 1144046258291081260) (lf 14564139169) (lf 14564139169)) (node (lf 35738356211743) (lf 108861583835156) (lf 35738356211743) (lf 35738356211743)) (node (lf 14698569931) (lf 891817192172601406) (lf 14698569931) (lf 14698569931)) (lf 3457383)) (node (node (lf 10625756950164884652048) (lf 1523798) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853765) (lf 720650714149552136) (lf 117111478853765) (lf 117111478853765)) (lf 125909249589412) (lf 98965106901044)))) (node (node (node (node (lf 1106053) (lf 12214951990) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 8855337980866691924032) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 7969885227341442498568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731273498697)) (node (node (lf 80999653353768227677749252) (lf 123154631229526) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470564) (lf 17047322700) (lf 96768634470564) (lf 96768634470564)) (node (lf 1495239061920104516) (lf 101165002719252) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 140203773386943)) (node (node (lf 1220629) (lf 8855392004271011168284) (lf 1220629) (lf 1220629)) (node (lf 170427993604118) (lf 8855464099248444571744) (lf 170427993604118) (lf 170427993604118)) (node (lf 14295916691) (lf 891813892027105312) (lf 14295916691) (lf 14295916691)) (lf 3522869)) (node (node (lf 120409073868947) (lf 14631206964) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588483047582) (lf 14899675230) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862875) (lf 1071978769453793374) (lf 140202833862875) (lf 140202833862875)) (lf 109960223064075))) (node (node (node (lf 1409359877) (lf 105562176667712) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 136352327729216) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 666609717644263436) (lf 57729796874311) (lf 57729796874311)) (lf 140203907735727)) (node (node (lf 81605370723245044590002182) (lf 136354072559627) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 9150593983432754987092) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 1071938082557460500) (lf 5302214727) (lf 5302214727)) (lf 3211529)) (node (node (lf 14295474325) (lf 8855473069064303984668) (lf 14295474325) (lf 14295474325)) (node (lf 12416639157) (lf 17047519332) (lf 12416639157) (lf 12416639157)) (node (lf 52232775720983) (lf 891813892429758502) (lf 52232775720983) (lf 52232775720983)) (lf 3195211)) (node (node (lf 10805813389) (lf 17047126068) (lf 10805813389) (lf 10805813389)) (node (lf 4765294659) (lf 7674476113383164837896) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 7969903275824812474438) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 954848888546885643))) (node (node (node (lf 1105927) (lf 13422878792) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 1117012567778066504) (lf 12416508069) (lf 12416508069)) (node (lf 99135164195684672269221896) (lf 7969759128750899150860) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16175186128)) (node (node (lf 1187857) (lf 1080990363466727526) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1785942) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 7305766419586253045782) (lf 53331750412365) (lf 53331750412365)) (lf 3293461)) (node (node (lf 10805764245) (lf 112161729380396) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 93467615510536) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 7305703380186586021930) (lf 66526963769417) (lf 66526963769417)) (lf 3318163)) (node (node (lf 12819095707) (lf 109963645730888) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 828744803935240200) (lf 55530505183301) (lf 55530505183301)) (lf 15369789603) (lf 810742494416699403))) (node (node (node (lf 13490004101) (lf 1008922873824018516) (lf 13490004101) (lf 13490004101)) (node (lf 102815948431523) (lf 136352864600136) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175202411205714526218) (lf 972854492306014220) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17114783927)) (node (node (lf 14026940553) (lf 1026922980091658268) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 2080854) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595529) (lf 720660609754202138) (lf 132505178595529) (lf 132505178595529)) (lf 3277089)) (node (node (lf 972878685320429716) (lf 12483723316) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691372719) (lf 10067181590) (lf 106115691372719) (lf 106115691372719)) (node (lf 999919527894007962) (lf 891820490707484740) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408241)) (node (node (lf 15100813471) (lf 136354073100408) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182341) (lf 7969741112153366380552) (lf 125908377182341) (lf 125908377182341)) (lf 61029942616103) (lf 1035926879402246196)))) (node (node (node (node (lf 1597573) (lf 109963646132296) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 8855392024062220468288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486173379) (lf 909801898499457032) (lf 127007486173379) (lf 127007486173379)) (lf 66528037642341)) (node (node (lf 95118293082253) (lf 1138774) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634421388) (lf 1035944469373567060) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082885) (lf 7969876226739257507860) (lf 114912724082885) (lf 114912724082885)) (lf 140203706269886)) (node (node (lf 29139004465157) (lf 10469687324) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642841255) (lf 1144040764222521440) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 855771897110446112) (lf 1744981) (lf 1744981)) (lf 3375425)) (node (node (lf 8043618172539877081226) (lf 8486511179185817124916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 118760544075846) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699612319) (lf 7969885257028256448574) (lf 140202699612319) (lf 140202699612319)) (lf 123154362793995))) (node (node (node (lf 4630618117) (lf 1116998269764829248) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 9150503904843137646664) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259986953) (lf 828747003226963980) (lf 57729259986953) (lf 57729259986953)) (lf 1144046262788341934)) (node (node (lf 1433745) (lf 1026943869403299936) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8855464092651374805076) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 7969714098252183502870) (lf 14027448523) (lf 14027448523)) (lf 3178765)) (node (node (lf 117110136348821) (lf 17046929436) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 136354877866086) (lf 12953526455) (lf 12953526455)) (node (lf 1540282755513507862) (lf 101166210678822) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3457357)) (node (node (lf 6375612447) (lf 7822320307239519846454) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 5534689829625983565832) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 8191327255104513048646) (lf 15101321433) (lf 15101321433)) (lf 1008892084880637963))) (node (node (node (lf 581639) (lf 139651399606344) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 9150593976835685220424) (lf 11879620745) (lf 11879620745)) (node (lf 119310502125765) (lf 972878683977744396) (lf 119310502125765) (lf 119310502125765)) (lf 16174940336)) (node (node (lf 5435957261) (lf 16107044875) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 15033172054) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 882787997316579350) (lf 62127843418185) (lf 62127843418185)) (lf 3277079)) (node (node (lf 14563860617) (lf 8855446056262632734764) (lf 14563860617) (lf 14563860617)) (node (lf 105015911211163) (lf 118756383326216) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 7674737340853250474026) (lf 16711885013) (lf 16711885013)) (lf 3490145)) (node (node (lf 14966841503) (lf 13423296584) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 7674521149379438624776) (lf 112713432342723) (lf 112713432342723)) (lf 57731139018789) (lf 1116987274648551468))) (node (node (node (lf 1646729) (lf 14227767307) (lf 1646729) (lf 1646729)) (node (lf 837765199679471754) (lf 1144050658216706120) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410282221763) (lf 828747003763834900) (lf 120410282221763) (lf 120410282221763)) (lf 206716307046488)) (node (node (lf 1543675923) (lf 8855301932278463594524) (lf 1543675923) (lf 1543675923)) (node (lf 20669964308) (lf 1035953273251348580) (lf 20669964308) (lf 20669964308)) (node (lf 132505178579089) (lf 7305793443383040573466) (lf 132505178579089) (lf 132505178579089)) (lf 3227943)) (node (node (lf 1269787) (lf 8486403092794760036404) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 91270202834976) (lf 140200686117023) (lf 140200686117023)) (node (lf 1794205) (lf 972886383511928902) (lf 1794205) (lf 1794205)) (lf 3375481)) (node (node (lf 15100813457) (lf 15302344804) (lf 15100813457) (lf 15100813457)) (node (lf 8412670170696942895236) (lf 936849886690279432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1612349146718330918) (lf 12080734260)))) (node (node (node (node (lf 1204363) (lf 1523719) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 123158187999296) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278150) (lf 8191327221019652587528) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1957999)) (node (node (lf 6346382602072256233604) (lf 17046757462) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 139652204511316) (lf 4228243495) (lf 4228243495)) (node (lf 14027432133) (lf 8191246162823429537812) (lf 14027432133) (lf 14027432133)) (lf 3227907)) (node (node (lf 10182836931262867980292) (lf 8486511165991677591580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 9150666047623862812768) (lf 135802505322663) (lf 135802505322663)) (node (lf 186922681532436) (lf 936836690403262496) (lf 186922681532436) (lf 186922681532436)) (lf 3522881)) (node (node (lf 15944730714125) (lf 125356405981236) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 122060286967896) (lf 106115691323553) (lf 106115691323553)) (node (lf 9371954918371161129118) (lf 7969885260326791331908) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 810733703893778460))) (node (node (node (lf 11074084997) (lf 954873081225707592) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 8855392028460266979400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 7305631306099873546252) (lf 57730333745221) (lf 57730333745221)) (lf 1144045712428351662)) (node (node (lf 1695883) (lf 1117015861950873696) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 8855473099850629562452) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 792716004769005590) (lf 13893198023) (lf 13893198023)) (lf 3162383)) (node (node (lf 47832447049751) (lf 98967589650476) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 136355548954736) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 7969876236634862157862) (lf 48934106603593) (lf 48934106603593)) (lf 3391829)) (node (node (lf 6375596055) (lf 116560447045686) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 7231790284410349322248) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 972888577166475338) (lf 123710025113761) (lf 123710025113761)) (lf 10470121500))) (node (node (node (lf 1630343) (lf 1008918473160097803) (lf 1630343) (lf 1630343)) (node (lf 101166882275492) (lf 8855464086054305038408) (lf 101166882275492) (lf 101166882275492)) (node (lf 119310502109321) (lf 882782499758440460) (lf 119310502109321) (lf 119310502109321)) (lf 1859795)) (node (node (lf 3288604689) (lf 1117024658043895920) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 1035953265466703958) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750363153) (lf 891795196571336726) (lf 53331750363153) (lf 53331750363153)) (lf 3244315)) (node (node (lf 14563844233) (lf 131952938975276) (lf 14563844233) (lf 14563844233)) (node (lf 102816283967642) (lf 12349177868) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711885001) (lf 7674737344151785357360) (lf 16711885001) (lf 16711885001)) (lf 3424613)) (node (node (lf 53330676293663) (lf 1026932877709574220) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182403) (lf 5903651732698609958920) (lf 125908377182403) (lf 125908377182403)) (lf 1603338648727093284) (lf 864790093561856052))) (node (node (node (lf 352267) (lf 1117009263874179083) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 14631403596) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300426) (lf 7305658332095684329492) (lf 981897982156300426) (lf 981897982156300426)) (lf 16712122584)) (node (node (lf 10403094675) (lf 9150485866255372320796) (lf 10403094675) (lf 10403094675)) (node (lf 101167217918100) (lf 15436824678) (lf 101167217918100) (lf 101167217918100)) (node (lf 132506252353681) (lf 891797395594592282) (lf 132506252353681) (lf 132506252353681)) (lf 3244331)) (node (node (lf 87421711769747) (lf 1144024268595068980) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551866543) (lf 10738270240) (lf 140200551866543) (lf 140200551866543)) (node (lf 1745101) (lf 972888582535184458) (lf 1745101) (lf 1745101)) (lf 3473785)) (node (node (lf 2617548835) (lf 15436562534) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 7969849198544423469064) (lf 47833655337027) (lf 47833655337027)) (lf 135805189808295) (lf 139650057429044))))) (node (node (node (node (node (lf 286731) (lf 100064618528822) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 139654621249656) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 7969876220142187741192) (lf 56630687948871) (lf 56630687948871)) (lf 1108016365720617126)) (node (node (lf 1663115) (lf 14630838358) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 1144040762880344140) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 936849887495585812) (lf 44535388921869) (lf 44535388921869)) (lf 140204310388959)) (node (node (lf 14161207443) (lf 8412670146501176623132) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 139654621511800) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906933904) (lf 765699904562872352) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3424565)) (node (node (lf 102815008776339) (lf 1144030865664933940) (lf 102815008776339) (lf 102815008776339)) (node (lf 9371810785588751548590) (lf 13289062470) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 53332690001999) (lf 999917876880851032) (lf 53332690001999) (lf 53332690001999)) (lf 3416479))) (node (node (node (lf 1597603) (lf 900825487650652224) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 8855473088855513284672) (lf 15369412773) (lf 15369412773)) (node (lf 57729259987013) (lf 7231790286609372577804) (lf 57729259987013) (lf 57729259987013)) (lf 132507192058063)) (node (node (lf 385035) (lf 1785867) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 8486511196778003169364) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 936830093333495828) (lf 5436465227) (lf 5436465227)) (lf 3514795)) (node (node (lf 117110136283283) (lf 8855464061865049227292) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1144040764490956900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295802005) (lf 7969885242734605287460) (lf 14295802005) (lf 14295802005)) (lf 3408201)) (node (node (lf 1279039888305586188) (lf 1144040761269731380) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 869299194036617376) (lf 6124949611188743929864) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 936856481612562500) (lf 53332689952801) (lf 53332689952801)) (lf 918820094950866972))) (node (node (node (lf 11074183301) (lf 1008916274136809483) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 1117002666804428872) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 7969732107153134878732) (lf 57729796874249) (lf 57729796874249)) (lf 1657386792661942320)) (node (node (lf 1695903) (lf 1117018060974129252) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 9150666041026793046100) (lf 16174686383) (lf 16174686383)) (node (lf 16040845519) (lf 999900282413105174) (lf 16040845519) (lf 16040845519)) (lf 3178773)) (node (node (lf 12282224791) (lf 900814489246040108) (lf 12282224791) (lf 12282224791)) (node (lf 16711622837) (lf 82472499068936) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 936839988938145830) (lf 53332287332425) (lf 53332287332425)) (lf 3359063)) (node (node (lf 12819112095) (lf 125356540198966) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150531) (lf 8191020976244990836744) (lf 55530505150531) (lf 55530505150531)) (lf 1013431976446263456) (lf 139648446816284))) (node (node (node (lf 1188989884648439812) (lf 116557561380948) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 10994466657705893576714) (lf 9150620998433449492552) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 972891882211819656) (lf 8191291194421656813580) (lf 972891882211819656) (lf 972891882211819656)) (lf 16712130791)) (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 139653412601942) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 828750302701420570) (lf 114912858317001) (lf 114912858317001)) (lf 3490079)) (node (node (lf 14564139145) (lf 7379517383576880857140) (lf 14564139145) (lf 14564139145)) (node (lf 106115691405495) (lf 91269531746326) (lf 106115691405495) (lf 106115691405495)) (node (lf 14698504347) (lf 936853188446388286) (lf 14698504347) (lf 14698504347)) (lf 3285391)) (node (node (lf 10625756967207516225552) (lf 123159933567072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907571875973) (lf 828753600028393480) (lf 125907571875973) (lf 125907571875973)) (lf 125909249589412) (lf 119858848129076)))) (node (node (node (node (lf 1138821) (lf 1080963975187660854) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1144024269400375360) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 8191246156226359771144) (lf 113812943986883) (lf 113812943986883)) (lf 66528037642343)) (node (node (lf 81000833945388945089052676) (lf 125353386082390) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 9150666036628746534988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12248998395249496195084) (lf 7305793440084505690132) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 140204243271902)) (node (node (lf 29139004465171) (lf 1144030864054321180) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396149973036613654) (lf 1144039664710877280) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14698569923) (lf 936849888300892192) (lf 14698569923) (lf 14698569923)) (lf 3359031)) (node (node (lf 6862900449933387776138) (lf 1117012566435889204) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371806279240076607646) (lf 1507432) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202833862863) (lf 130854232637544) (lf 140202833862863) (lf 140202833862863)) (lf 116557292929035))) (node (node (node (lf 2483101701) (lf 119859653435456) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 17047224384) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 828744804203675660) (lf 44535120453641) (lf 44535120453641)) (lf 140203773452495)) (node (node (lf 1187979) (lf 136354072715384) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1144037464882282580) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 828747003898052630) (lf 6375989323) (lf 6375989323)) (lf 3227913)) (node (node (lf 12147925125) (lf 1144040759659118620) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 9150666049822886068324) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 936849888703545382) (lf 48934106488855) (lf 48934106488855)) (lf 3244363)) (node (node (lf 720662262378037388) (lf 9150666023434607001652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 8190984947447971807240) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 909835983359918150) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 85770967367708))) (node (node (node (lf 73735) (lf 13422911560) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 139652608098376) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485877768) (lf 7969786150348663422988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16175186096)) (node (node (lf 1140957193) (lf 1117019160485757030) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 17047437398) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412361) (lf 8191210135125922136086) (lf 53331750412361) (lf 53331750412361)) (lf 3162391)) (node (node (lf 14563860629) (lf 116559775957036) (lf 14563860629) (lf 14563860629)) (node (lf 2039993) (lf 12349145096) (lf 2039993) (lf 2039993)) (node (lf 15101272277) (lf 7969786166841337839658) (lf 15101272277) (lf 15101272277)) (lf 3342687)) (node (node (lf 14966579355) (lf 119860190724168) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 7231799291609604079624) (lf 55531042054213) (lf 55531042054213)) (lf 15504007363) (lf 954857684640038923))) (node (node (node (lf 13490004101) (lf 1008922874092453972) (lf 13490004101) (lf 13490004101)) (node (lf 6862972516324592599178) (lf 17047289928) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1486229663507824650) (lf 5903633724897170210836) (lf 1486229663507824650) (lf 1486229663507824650)) (lf 16577781943)) (node (node (lf 11879587985) (lf 12483526684) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1117024657037197398) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 891813891624452122) (lf 123709085556937) (lf 123709085556937)) (lf 3326241)) (node (node (lf 972878684649324680) (lf 105565196386356) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691372703) (lf 130851950936086) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843419) (lf 972885284000301124) (lf 1843419) (lf 1843419)) (lf 3457393)) (node (node (lf 12953329821) (lf 17047437498) (lf 12953329821) (lf 12953329821)) (node (lf 8412670172896167502018) (lf 747672311913824264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 57731273252903) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 116560715898964) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 12885606464) (lf 11611185315) (lf 11611185315)) (node (lf 927851487757353094) (lf 7969930263337716285448) (lf 927851487757353094) (lf 927851487757353094)) (lf 62129454227529)) (node (node (lf 95118293049477) (lf 131950455947350) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 14227783764) (lf 3288719399) (lf 3288719399)) (node (lf 14027432139) (lf 882786897804951572) (lf 14027432139) (lf 14027432139)) (lf 1148553160883421374)) (node (node (lf 46731190509573) (lf 139648446414876) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841239) (lf 131956428636256) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922882998340) (lf 7674728328156437577760) (lf 186922882998340) (lf 186922882998340)) (lf 3408193)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 118760812511306) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621479630) (lf 891817186803892286) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 126452897726475))) (node (node (node (lf 2483200005) (lf 139650862735424) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137507) (lf 954873077937373256) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852101) (lf 7305604284502109274124) (lf 48933703852101) (lf 48933703852101)) (lf 1080995317645164718)) (node (node (lf 1695889) (lf 1026943867054456843) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 9150611997831264501844) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448519) (lf 720658410730946582) (lf 14027448519) (lf 14027448519)) (lf 3195149)) (node (node (lf 117110136283269) (lf 9150666010240467468316) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 17047535718) (lf 136902151184567) (lf 136902151184567)) (node (lf 1540279456911376406) (lf 1071957877524906022) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3178833)) (node (node (lf 2080595991) (lf 900819986804178998) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 5903624711100845686792) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 972886378143219782) (lf 15101321425) (lf 15101321425)) (lf 1026906486007955484))) (node (node (node (lf 1122439) (lf 954875280248963148) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 1144037464076976200) (lf 12416491657) (lf 12416491657)) (node (lf 119311039013063) (lf 101164465848332) (lf 119311039013063) (lf 119311039013063)) (lf 2023651)) (node (node (lf 2214731785) (lf 16644104312) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 1080987063388209238) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 7674737329858134196246) (lf 62128917192781) (lf 62128917192781)) (lf 3293463)) (node (node (lf 10805747849) (lf 8486529189186280128556) (lf 10805747849) (lf 10805747849)) (node (lf 104466155454634) (lf 122054918258696) (lf 104466155454634) (lf 104466155454634)) (node (lf 136904298930377) (lf 999900284157935664) (lf 136904298930377) (lf 136904298930377)) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 1080973874214862920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853827) (lf 7969669054559328321544) (lf 117111478853827) (lf 117111478853827)) (lf 195720049893444) (lf 139649519812619))) (node (node (node (lf 1138699) (lf 14228217940) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 116561923440716) (lf 1417261) (lf 1417261)) (node (lf 120410416439491) (lf 828750302298767380) (lf 120410416439491) (lf 120410416439491)) (lf 25233924200)) (node (node (lf 1812111379) (lf 900805693153017884) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 15302606948) (lf 169328347742228) (lf 169328347742228)) (node (lf 132506252353737) (lf 7674728324857902694426) (lf 132506252353737) (lf 132506252353737)) (lf 3260711)) (node (node (lf 10404098780955983101962) (lf 109963242962996) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911309487) (lf 12349341728) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843413) (lf 999907981276201030) (lf 1843413) (lf 1843413)) (lf 3408249)) (node (node (lf 15101075617) (lf 1080989267377651812) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172895966150788) (lf 972878683709308936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1612345848116068390) (lf 1116991672695062580)))) (node (node (node (node (lf 1335435) (lf 1523847) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 8486529200181396406336) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177349128326) (lf 972852293282758664) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856897071)) (node (node (lf 7526974222789667537028) (lf 123159933149280) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 14631469140) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 891794097059708948) (lf 114912724033677) (lf 114912724033677)) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 123155772080156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1144050659827318880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531272257522401300) (lf 972865487422292000) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3547567)) (node (node (lf 18143888187405) (lf 8855464075059188760628) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 14496366680) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144037465621381278) (lf 8191246189211708604484) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 819740903148535836))) (node (node (node (lf 13221568645) (lf 109960223178824) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 9150539933640156676168) (lf 12282290339) (lf 12282290339)) (node (lf 48933166948361) (lf 8191075021639542636556) (lf 48933166948361) (lf 48933166948361)) (lf 1974385)) (node (node (lf 1302663) (lf 1117015860944044043) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 1144040763417215060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972619) (lf 855785094336987158) (lf 14966972619) (lf 14966972619)) (lf 3211535)) (node (node (lf 10256632915856606773254) (lf 1026922981165400108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526453) (lf 17047617648) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882133) (lf 7674737338654227218470) (lf 66526426882133) (lf 66526426882133)) (lf 3424597)) (node (node (lf 6375858207) (lf 1144030865799151670) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 7305577260705321746440) (lf 14161633475) (lf 14161633475)) (node (lf 15101272273) (lf 972891875701358672) (lf 15101272273) (lf 15101272273)) (lf 1080949681536499740))) (node (node (node (lf 1122313) (lf 1026932874287022156) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 9150611991234194735176) (lf 96768164659336) (lf 96768164659336)) (node (lf 119311039013001) (lf 7674737324360576057356) (lf 119311039013001) (lf 119311039013001)) (lf 1859763)) (node (node (lf 5436088337) (lf 139654620831864) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 15301640278) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 8781541974282720559126) (lf 62128917192721) (lf 62128917192721)) (lf 3277083)) (node (node (lf 14564139157) (lf 136350985551916) (lf 14564139157) (lf 14564139157)) (node (lf 855786745484361882) (lf 118756651761676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454554312) (lf 7969885249331675054128) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3457381)) (node (node (lf 53330676293661) (lf 13691732044) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 828750301493461000) (lf 117111747322053) (lf 117111747322053)) (lf 125909316706469) (lf 900818890580885556))) (node (node (node (lf 614411) (lf 1117009265149542484) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1117012568046501964) (lf 26941055082509) (lf 26941055082509)) (node (lf 981896882577490058) (lf 747678908983590932) (lf 981896882577490058) (lf 981896882577490058)) (lf 16712122552)) (node (node (lf 12013707411) (lf 1144024266984456220) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 139653413552230) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855446076609906966728) (lf 738678306798600224) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3440941)) (node (node (lf 102815008792731) (lf 112162266251316) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551866527) (lf 12349390886) (lf 140200551866527) (lf 140200551866527)) (node (lf 1745053) (lf 111063023288394) (lf 1745053) (lf 1745053)) (lf 3506553)) (node (node (lf 2886000675) (lf 139653413290086) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 8191210127429340741640) (lf 56629748359235) (lf 56629748359235)) (lf 1108016365720846534) (lf 139650056749067))))) (node (node (node (node (node (lf 286739) (lf 119858982346806) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8486403099391829803072) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 882780300735184904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129454243941)) (node (node (lf 1155085) (lf 123154362794070) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 131955086458956) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 972878684514615316) (lf 42336231399437) (lf 42336231399437)) (lf 140204310388927)) (node (node (lf 12013756563) (lf 8486457122796149047324) (lf 12013756563) (lf 12013756563)) (node (lf 170428463505446) (lf 8486529217773582450784) (lf 170428463505446) (lf 170428463505446)) (node (lf 8855446076609772716176) (lf 7305703374689027883040) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3473717)) (node (node (lf 120407194820755) (lf 12080300084) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371810785588751548574) (lf 13960151120) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 53332690001951) (lf 118759604682840) (lf 53332690001951) (lf 53332690001951)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 954868683179196480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 1144040762075037760) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 7453151215494289850380) (lf 40136939708425) (lf 40136939708425)) (lf 132507192058031)) (node (node (lf 385055) (lf 1785995) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 972858890352525332) (lf 5436465223) (lf 5436465223)) (lf 3547567)) (node (node (lf 10537312389) (lf 1144039660147474460) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 131956697071716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 972894631594852500) (lf 936838889426518052) (lf 972894631594852500) (lf 972894631594852500)) (lf 3457353)) (node (node (lf 88521223397517) (lf 131953475846196) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115221553312) (lf 6493884492663606050824) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332287299617) (lf 8191327254005001420868) (lf 53332287299617) (lf 53332287299617)) (lf 918820090991050763))) (node (node (node (lf 13221666949) (lf 1026930675263766600) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 139651399204936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 7674593209172499939340) (lf 57730333745161) (lf 57730333745161)) (lf 1657386792259289136)) (node (node (lf 1695919) (lf 139653278367751) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 1144046260975435860) (lf 132504104607919) (lf 132504104607919)) (node (lf 8781650092566125297862) (lf 101165136936982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3195157)) (node (node (lf 100615985488019) (lf 109962706092076) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581241) (lf 84671522357256) (lf 1581241) (lf 1581241)) (node (lf 66526963769429) (lf 8191327237512327004198) (lf 66526963769429) (lf 66526963769429)) (lf 3424599)) (node (node (lf 14966595743) (lf 1144039661892304950) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 666607518621007880) (lf 55531042021443) (lf 55531042021443)) (lf 15504023779) (lf 139648445939723))) (node (node (node (lf 1188989885118226438) (lf 119860995612756) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1342096881098178570) (lf 1144040762611908680) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 972891882211803272) (lf 936825695286984716) (lf 972891882211803272) (lf 972891882211803272)) (lf 16712130743)) (node (node (lf 14026940557) (lf 7379517370382741323804) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 16107044950) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595533) (lf 7305631313796454940698) (lf 132505178595533) (lf 132505178595533)) (lf 3211553)) (node (node (lf 828750302433935496) (lf 100067638165556) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691405487) (lf 12349259798) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066907) (lf 972881985465417790) (lf 122610245066907) (lf 122610245066907)) (lf 3309935)) (node (node (lf 10805829789) (lf 125358956822628) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 7305658325498614562824) (lf 125908377247941) (lf 125908377247941)) (lf 15369535652) (lf 119858847449099)))) (node (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 112163071557696) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 891787499989942280) (lf 127007083520195) (lf 127007083520195)) (lf 62129454243913)) (node (node (lf 81000834017446539126980612) (lf 126452897726550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 1008922871206690900) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495239061920104460) (lf 7453367392674450538516) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 140204243271870)) (node (node (lf 46731190509587) (lf 1008892084881113116) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091751) (lf 126458870415456) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 999900283084193824) (lf 14698569875) (lf 14698569875)) (lf 3522871)) (node (node (lf 8043492070650799079562) (lf 139652607934516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 118760007204926) (lf 1581121) (lf 1581121)) (node (lf 140202833862815) (lf 7969876249829001691198) (lf 140202833862815) (lf 140202833862815)) (lf 9060401163))) (node (node (node (lf 4630585349) (lf 1035933476472012864) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 9150666030031676768320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 7305586270103599759372) (lf 57730333745223) (lf 57730333745223)) (lf 140203773452463)) (node (node (lf 1187975) (lf 17047437447) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8486529211176512684116) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 828750302432985110) (lf 7449731147) (lf 7449731147)) (lf 3260681)) (node (node (lf 14295408773) (lf 131951865233436) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297269) (lf 1144046262049177700) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232641372183) (lf 972878685722574886) (lf 52232641372183) (lf 52232641372183)) (lf 3293515)) (node (node (lf 2214846491) (lf 1144046258827952180) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 630578721601978376) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738332016672) (lf 7969930297422576746566) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 85767678558219))) (node (node (node (lf 188423) (lf 1080973870792310856) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 123158724870216) (lf 11879637129) (lf 11879637129)) (node (lf 99135754527527676485861384) (lf 891813890684928012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132507124760752)) (node (node (lf 2214731789) (lf 139653412872294) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 1026943867054456918) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 7305793441184017317910) (lf 62128917192783) (lf 62128917192783)) (lf 3211543)) (node (node (lf 14563942551) (lf 14631141420) (lf 14563942551) (lf 14563942551)) (node (lf 105015911276715) (lf 108860778528776) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762026697) (lf 972878685991010346) (lf 136903762026697) (lf 136903762026697)) (lf 3408225)) (node (node (lf 12819095703) (lf 1026930678686318664) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 7305586267904576503816) (lf 55531042086981) (lf 55531042086981)) (lf 15504007331) (lf 94567060389932))) (node (node (node (lf 1187977) (lf 1026937272333533268) (lf 1187977) (lf 1187977)) (node (lf 783720904639398026) (lf 9150666034429723279432) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1486230763019452426) (lf 828744804740546580) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1144050661371723958)) (node (node (lf 14027071633) (lf 1080966175620202524) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 139654083772502) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 972878684917268506) (lf 132505178579145) (lf 132505178579145)) (lf 3309861)) (node (node (lf 972878685320429704) (lf 8855301945472603127860) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 140200686117047) (lf 12349292570) (lf 140200686117047) (lf 140200686117047)) (node (lf 1794261) (lf 107764488405060) (lf 1794261) (lf 1794261)) (lf 3482023)) (node (node (lf 15100813469) (lf 15033909344) (lf 15100813469) (lf 15100813469)) (node (lf 7822338331541218279556) (lf 882806691161735176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61029808136231) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 12483354710) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 14631305280) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 8191291192222633558024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500738633)) (node (node (lf 112711552835717) (lf 136348502523990) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1080980466318360660) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 7674737328758622568468) (lf 112713566560397) (lf 112713566560397)) (lf 3162371)) (node (node (lf 46732801187861) (lf 14631010332) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 136354475212896) (lf 100617327796375) (lf 100617327796375)) (node (lf 186922882998292) (lf 882793494874718240) (lf 186922882998292) (lf 186922882998292)) (lf 3440961)) (node (node (lf 18143888236565) (lf 8855446060660679245876) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 122059347443786) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 972881980096708670) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 131950455947275))) (node (node (node (lf 4630683653) (lf 139650862153739) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 8265096218100487585864) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 6493974566855176880140) (lf 57729796874309) (lf 57729796874309)) (lf 1144046262788145326)) (node (node (lf 1302667) (lf 1035951068658057312) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 1144039663905570900) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 7305658333195195957270) (lf 14966989007) (lf 14966989007)) (lf 3244301)) (node (node (lf 7822230220957683957892) (lf 1144046257217339420) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515703) (lf 9150666050922397696102) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 8191210143922015158310) (lf 1777753) (lf 1777753)) (lf 3342673)) (node (node (lf 4228112411) (lf 1144026467752575030) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 6124985639985762959368) (lf 13624729795) (lf 13624729795)) (node (lf 15101321377) (lf 999907975907491910) (lf 15101321377) (lf 15101321377)) (lf 1035913685262712860))) (node (node (node (lf 1237127) (lf 112155958018059) (lf 1237127) (lf 1237127)) (node (lf 12416589961) (lf 8486529204579442917448) (lf 12416589961) (lf 12416589961)) (node (lf 119311039013061) (lf 7674701295563557027852) (lf 119311039013061) (lf 119311039013061)) (lf 2023635)) (node (node (lf 3288473609) (lf 16643981323) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 1117015860944044118) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395921) (lf 7969885235038023893014) (lf 53331750395921) (lf 53331750395921)) (lf 3326231)) (node (node (lf 12416458901) (lf 125355869110316) (lf 12416458901) (lf 12416458901)) (node (lf 104466155454618) (lf 81373255860236) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272265) (lf 101166881767472) (lf 15101272265) (lf 15101272265)) (lf 3539297)) (node (node (lf 1318945) (lf 139651400024136) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 8191029983444245594120) (lf 125907571876035) (lf 125907571876035)) (lf 195720049893412) (lf 819754097288069172))) (node (node (node (lf 106507) (lf 1080980467862077524) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 9150539935839179931724) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 7305631310497920057364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 25233924184)) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 1080989269525135460) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085524113) (lf 7674737332057157451802) (lf 123709085524113) (lf 123709085524113)) (lf 3309863)) (node (node (lf 1270030489893355530) (lf 8855337974269622157364) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 105015911309471) (lf 108862389141536) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843405) (lf 108864000032838) (lf 1843405) (lf 1843405)) (lf 3424633)) (node (node (lf 123708011454609) (lf 1117018064396681316) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 999900281473581064) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 127008828350631) (lf 1116991671687872523)))) (node (node (node (node (lf 1597579) (lf 1523851) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 125357211287616) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 999873891047030792) (lf 1646665) (lf 1646665)) (lf 13503521126143398363182)) (node (node (lf 7527046280383705464964) (lf 123159932829707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 1117012568583372884) (lf 11879702699) (lf 11879702699)) (node (lf 14027432077) (lf 7674755343157132083220) (lf 14027432077) (lf 14027432077)) (lf 3326211)) (node (node (lf 10537312403) (lf 1144037461124186140) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 126459138850916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 7969759141945038684196) (lf 117112149942421) (lf 117112149942421)) (lf 3162439)) (node (node (lf 1279039888305635348) (lf 1144039661758087220) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115624272048) (lf 5534653800828964536328) (lf 106115624272048) (lf 106115624272048)) (node (lf 1144036915530023070) (lf 891820485338775620) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 864776899422322716))) (node (node (node (lf 10000375941) (lf 119860190306376) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 1144030867007111240) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 720652913172807692) (lf 57729259970569) (lf 57729259970569)) (lf 62129856716849)) (node (node (lf 1433735) (lf 139653009899531) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 131955623329876) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 891813891356016662) (lf 16040714443) (lf 16040714443)) (lf 3244303)) (node (node (lf 10256777031044682629126) (lf 12483657772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526453) (lf 17047683192) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 7969885243834116915238) (lf 53332287348809) (lf 53332287348809)) (lf 3473749)) (node (node (lf 86441664369572614550798358) (lf 139650191245366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15235375299) (lf 7453151213295266594824) (lf 15235375299) (lf 15235375299)) (node (lf 15101272225) (lf 999913473465630800) (lf 15101272225) (lf 15101272225)) (lf 1116978478555529244))) (node (node (node (lf 1188959098322862084) (lf 1117004866834595916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166211170440) (lf 1144039663100264520) (lf 101166211170440) (lf 101166211170440)) (node (lf 7969930299079227113608) (lf 7969885229540465754124) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1728691)) (node (node (lf 5436219409) (lf 139654620708875) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 1080989262411497558) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 936831192845123606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3391773)) (node (node (lf 12416458889) (lf 17047060524) (lf 12416458889) (lf 12416458889)) (node (lf 1564735) (lf 9396092940) (lf 1564735) (lf 1564735)) (node (lf 14967070923) (lf 891809490222497840) (lf 14967070923) (lf 14967070923)) (lf 3506533)) (node (node (lf 53330676293649) (lf 1035944475010842708) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840344261) (lf 7305631303900850290696) (lf 125907840344261) (lf 125907840344261)) (lf 15369781444) (lf 918833289090400308))) (node (node (node (lf 1155211) (lf 139652204912724) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 9150593979034708475980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981897982089117834) (lf 792714905257377812) (lf 981897982089117834) (lf 981897982089117834)) (lf 136905708208312)) (node (node (lf 14161191059) (lf 112160655638556) (lf 14161191059) (lf 14161191059)) (node (lf 99517749035156) (lf 16107913328) (lf 99517749035156) (lf 99517749035156)) (node (lf 8265082710607389065360) (lf 828753601639006240) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3457325)) (node (node (lf 102814874558611) (lf 8486457135990288580660) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551833775) (lf 118758396592166) (lf 140200551833775) (lf 140200551833775)) (node (lf 1679517) (lf 972891881070067792) (lf 1679517) (lf 1679517)) (lf 3539321)) (node (node (lf 11208532131) (lf 16107651184) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 855758702970912776) (lf 47834058006599) (lf 47834058006599)) (lf 1108016365720846502) (lf 900819985864507399))))))
set_option maxRecDepth 524288 in
private def p22964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195433e4e7785ba0be273ac057039e0322739c029087212240308e33011939c6240808c9c5f03347174e6f8b7607e2736c38b05ca0d6a730c2a303a639826ecc1d31bb139ae07c81489ccb073c02b8e649cd3078c04686b50dcd398e260841c9bb30ac46ec4e578982106a729ce3b03c5389e25a8e269c5f00a402f4e2d85e21c0c38a83909c4f0ebc20a4e23875e0fba270c28909c13796158863882eb04fc72981748f0b0ebc20e47839c460992101c203045d1e0626183af082d0eae1d580528ef312d420e477189ea194a39ac4ef0ca5137e39a84de8edf1a2c2ce47698042040c17d822e8da7395c3698e26864b03dc0d783250d651d9e356805e8ecb15dc0fc43b3876a0ecc330476381de13fa192c0d102e90c7618e86590649022e03b808a8ebb12b4717475b8362398a37bc1b10ded1b560d886d48eab01dc716440788863792032c04d00c9018602680608473014411c408f80ee023a048c0770121099e03d826682eb01e40ba417980f205e2029c053080d102e029840a8813014c204413f809e04fa0a0c04f028104f6027813c88d701f4235446d80fa11b2046c077011911be03e846e82ef01e40bb47478ef21d1a394c7790eb51b7e3c286de8d371dc434d46c98ee21b22144c78105111a5e3c086968e3b1e04394471b8e3a1c6a385c71d0e1506fe3aa81be8ea71d543a947498eaa1d223a0c7550e811b8e3aa86e28e9b1dbc3b147338ede1cca393c76f0e4d1d2e3b7875c8e231c443b447378e221d32377c7110e6d1bae3a587668dcb1d2c377469f8eca1baa34cc7830d3106fe37281be80131a7c004469b8d36002234cc69900111a5e34b80089caf014472b4e2781ee013c7134dfb810637ea6fcc0831bf109b6041826c814701fc051409f80fe027a23cc08508f111f6042847c848f01641234273810609ca137c08304dd09c60418270882f016c20b414980ae052204ec07f0139026e03f809a814301fc050418f8102063a0c6c0810319106602d84188837016c20d4e678cca19ea6eec3b71bb929fe02c8a7e9ccb0ac471f46ff8ede1bfa71ac0d71c69017e026805e9c43170c282441d80b6107236cc48511fd03463c086d881170a540688e2104f2022a731c0f302791b0601183f48477014411d40ab8d8202aa730c0f11cbf12dc0644e5d858a032272dc71f0d51396619b831e9caf0a6471047218e421cae3c1872a88f7021423d42d185a20322380c0ab0e0204fa23fc08508fd395625b859e80070c140014e2d8052023a711c6ad0df51b0e18c826089c31cd427046bb8d8602aa031c0ab0d761e0435480628def013409f42898d7602aa045c08b05121bda016c04d0059019e0268066805b00b402f46d581aa0a54001c04d0daa1d2c37b8239000e000c71146d5809a1ac436a8e2c9ca71b4436d4e25801202ac71286989ca30a9431d4e4f818e141235ec6bd01553936152864a9c9739241cb4e338d5a1ada132c07b04c91ae629b816885131d2c35c40e580fe03941448e329c931ddc38b46a58d4a1d02723c5070b551dde3bc87768e771e1439d4e4581ce194a721c60913e539063048dc883530e9c07181a89c7f12e40644e3d85660982718c0e11c611be63c086f88de71dc43794e3b8dd21ab63b886ac9c6b014471a4e39818a0e3271bc2f11c2f385c33a4e358056017a35ac7830d6938ce020809a9c6301fc01c809a8d7f1afc0554e2f875a14bc2054e2d80be000409e4e2b810a12cc0644e298e0202aa351c6a301551b463b886d08e031b443b886be8d471b046f1813c8d3b1a7438041a980fe06a435146cd8f021b323b6c05f01561db435446dd8eca1b72713c1b502791bc63c086f08e3f1e0438f4e258f061af237ac39b0711064604081908da71b4c3b286f49c4704f402f86cd0f021aa2363c7830d8d38860fe82388edb1e0435d46a3807e026a1c3c6a30ed9064e0408192870b0e1c06183848e1f188c34746a78d4e1c3a66eccdd196e17ac66d4e1f8cc638761a4867c8d4b1a943be4e1b80de05ba70cc10b02d1385e3ba87038f0a1c0a350c7770d421c5c1c84e1581de07e2709c2dd05f53846063859c9c1f1c6435287530b551e1e10180268e270e4c18487130e1b1e1c3864e0d8e761e143a74e0b83ba0e4a382c70507261a8438b4e0986823812703c07308c9381616f813105f5380e370873d8ef21cf2700c6630d1d37fe07783a68e8b1e1c3a24dfd8dc20b663bc8704858f0b6416380c89bf7082c155826e84db0aa41364df9854e09ba6fbc6731beb16a4283c7770ef21d4227ec4fd016a141a6f9c53b0a2937c6007802307dd37be1ab835b01060804154826e9bdb0da41ab4477876e11da6f5c08509760edc23f4de9867a0be26f3cde7182a10ac6054de79bca30642178c089bcb11042148c0e882b016c20a47238e46378e3b286d29bc30b7c17c4ddf817603040134203840608143304ddd80b612ec20a4ddb8c96194c1528dd9898a03226ebc0ff0a211a0633286809bab02bc05e81f89ba7198c33f4dd1896e14126e7c0c303f1373607682da88ef021425d84769b9708942f34599810a0ec46e545958b3203142ca4dcb892612cc23b4dc98cea371e2eb8dc58eea1d663c28758952f13a427b80c88a17142c554853d15a9142e2a08547152d1426284850b004d29fe10382a7048d134e26984d914fd) (q (ReplayFast.packedGroup 6 0x5746704b639ec6133420f80c1015e01645b18427086610c46528c7d192a141427f8493093a18f42408ca1185601f425583ad005203347c48cab053a17bc30f4f89994e015c638805918fa31e63248c7f052a3e240b18c789f13012c0d8876c9f0f030405e860496c7016c5b146058d761672300c6050caa18027b1c05b1ec6320c2198c8a9ec73d8c0ac805b1ee53dee7b586a29ee73dcc22384311aed3d8e02b80551ec605ba7b9cd730866361a7b1c41f1ed6016c714c55d0a4636766ce843f084e35da6cecd6b086635ba673c5230ab9308608e85130ab918860148e710119133620f8f6b099a1884610855d0872016c67385211b39339e310841f1ed61334610855d018202f461dc56f0b2d30d661a8ce7033630ea61ac19d032e30d2610c4450886016c6da4b4f80b605746da47979e9e19e2388c305053638a2351c54b0a7e225a310c4cd09b7015402d8b4e899b1364351842b085210b426684db00aa3dcc5fc8c1d1eea05745e380f300aa10ac02c842d17da3dd42148c1d0f2e030405e805b02c622542ce8be3080206c446586210cd2181414d871097ff107c3cacf6b0ab91a8e216842b099a136c02a8f730d462fe2388c68b17fd1a8e02a842b00b210b45f68f750852307426480c1017a16740ae8163178e2f8c07981b10d761a8c5ff868b0c951a8e025830505361a8c7bd84010f291aee3348f628c43015402c8bed00961a8c35d83050e222ffc310868b18413e1672386788e431c842354f83883e15727c0c3ad08d53dfe05e80150afe063a7bec7d30fea08444624bdb8eea1c0c1784ba197422e8c0cd8bda974306740cb8ba09ef71e3c1324f7980b601545f8842b17f13dde02d8055178e10ac5de433986723b627bac05b00ae01545ec842b179d2f8e02d805517c610ac5ef43358cce0cd433e4f7380b601547b98db7088a30327b9c42d0856307a7b8c02d0d5208dc1444f6f869a1a0a421c8430a72151441e4843908614ec4434f6b869a3daa5ebc05b00ae015460d8bd70a5a30327b5cf6b1ede015c02d80591b0a35d46628d310a5a19fc332888f0bda36227b7c0c1017a19fc331859c9edb0304057857109fd3dae1a68f5f1e5202f4060859d0ab63da442988cf0802226a7b4c05b1ae93d9e38182f29ecb0acc12e4f5b895e3d6c1444f6380b6016431186049ec3016402b837905ca0c9a7afc6631ebb0d3433e4f5b86c20c1a7acc05b00b23d5e2e386028e27198c33e41b5836a06dc3894f5583f60a7411d472f8986105a375c66b0d1d187e235861f0dd61cba0bac105029103de0da80f7032e05d27a8cf510cc13d4e39e87169ea312fc1df84789e9f3b1c3ba4f4d8cc619ea7a5c6230cd21a323bcc4630ef2119a7a4c5191e8f1d0c7a2c70b05e93d0e1968e129e8319ac1b786909def071477b4f3f8c2a3cf61e68ec69e77171c2ef4ed38bc2177c0248ed29e730b8c09282fe9e6f0f5c1f280269d9b0d04039816c834b0694701851a8d83003c36040438086028a3b0cecd0ec13cd638182f49e6701fc041822b05213cc610e83009e5f154c33f4f2d87c2118a795c07304c51c3e334870e9e53199433e4f2784220bd2792c1f5074d3c8e1e785d498eb1d0428a4c73879e1452611cc7518e606646114f21822e3c7e1798f1d8e163c6e3bf86769e3308446e44f1785e63c5638587429e271d2c2ea4f118992119272dc0290956396a787c3090cee1a9c3bf4f0d84a60e9a785c6a50a2d371e6e386728413082410586609e131c842374f0781e2140a257c05103f61a5a205c4af075a17bc20544ad80fa12b41444c17853606f435f45a78b46169c60b4f05825a0c02781c1cb06a60632780c0ed1dff07140644efd81da071c0644efb8986106a612cc550062322a531ce9b0e2d296e30b861314c5217630686110c12296a41ccc2510720f3442e4c25879e0f244234485890a120c6124ef98c860e1c3bd4e718ece1ada737c0cd005239bc2dd84ff032a39c277bc083055203222dbc5b7035607e2380c6990d550996027870083fb07f41324ef58092009a779c5cd0cda1982778c1c902020522714c1b11c520502136c35304d93bbe75885a89ddb0b6438b4eeb8ab21a0a774c5390a2d3b9e3ac85d69dcb0b241d34ee386860bea770c3490d053b7e09482fa9dbb087417c4edb82620cfc17d4ed98cce19f276bc0fb03193b561e185148c730aa41c543f7898a18e21f6c3ed00260fda769c3b107dd3b4633d86550bc13b3e3a18ecd8e160bc2765c65d0bc93b2616f835a9d8f1d642ea4ec584560bfa761c33f06013b0616a864c9d7f14f475eceb70a2d141e28386769d77172c0134eb980e6119a75bc7411d6b1df433b4eb385aa0e9a758c74f0e76145a757c5cb0b92009a756c5410ced0b4616082d09d5718ac0644ea98cee3a9e72483929d4b14dc33b413382660bfa751c11703453a86100826e9d3f01e403b8e9d83ba068274dc7770ced3a6625b84fb0191001635f800504753a5e021809c9cdf03bc7374e5b875a10cc72d4e5f838e03bc72f4e5b80a6396c0304e9580720272749c2a50c9212e431a4e91839204040c64e8f8aae1712746c10705be0632745c33702913a260dc8305027900ce06980330912023a743c4b70b393a1620e84609d0719ac3464e8187760ee43304e7f87660fba73ec4b5082d39ee314868c9cf3) (ReplayFast.packedGroup 6 0x35b22d3c41f0032005400585a70aee15e42ba83ef108634745e146a58d4a1452421c0150016210c09b83451ec6218c2a488969087016c02a8843177a10f464648438862108c5dd45a78886107c06080af00ae015427f849b0af615fc2d38bc3108605a41a58dd49787016c02a8bc31932109c64945a7883e110c06080af09fe3db47bf849f0afe15ec24d8481099200a402b8055002a002c0ab8137068a0cfc42185a7178a14bc5ea842719a12f1644388630f5a20ac7588bb583ba16c2421c41f10863d8c43145a780b601546058d1918be33e406a8bc4888700a42c1841f00b6006400a800b18562ed46bf815717fe169c2218daf0872366c2928df707dd110e20f805b00ae210c21e84431b323354292852b10c535fe0ab85c49abb335c2238cda9a4b35742238d5e995312c402581bb0a5e1e3c000c0d7052a0a2413286a90002017a651c42f087630025dac05b176a328c64c8443192d328e218842d19452ed602d8055176a2ef2615c05b195230ac218842d1afd30ae6b984431ae12ffe02d80551f0e36fa5efcbdf1b36111c6cf4bdf887a30aa5e7c427086610c46d4476f8a5e221a2d3c58300b6015c02a8bdf1816169c5e7852b110d1a8e02d80550d46101c3b78e1718111dbe217843118311a8e3518f7b1c2d1a8e02d80551bce3072014c41f00521a8c3b78bff1c5210b421384311a4a369c2da8da09f0f10c47bdc433085a36f2714c76f17fe016c30286a30ede2ffc2da8e289ec7150c29d88789ec3236c15d88329c53016c6d984471b6d385e02d86049b8706e40014bff8ede016c02a8bff1bce303c02d80551b7f379c60e805b00aa379c2148c189a4b0064005852519cf15dc1f74ca980b601545f88bf508522fca5ffc6a30ede16d45ff4ca780b2370a64dcc0f0846301a602cc0b180a109460e4c7980b201547b24c0d9c2e0bca3e7c89510560aec3e74bff80b6015460d8c0d085e307a5b1c0190016126c29283ee8edf1a8c01480550ede2d8c2dc815d17ed2d8e014876f17fe2d8c02a815d17f130560c182e506ad20e641c8855079621ba5b1c05508562d8a5ffc76f182a00a245bc66b1ec11dbe351802900b61dbc2dc815d116e35c42198d80916f016c21684451aed20be2228d9e8edf016c3b7815d1ae91dbe21684330b7a36fa351c029105e1a8c3b78f6b00aa22dc0ae8bd797f210945f748b7883e339a3b7cf6b083e016c0ae8e288d4720bc351876f116710b421988b31a4a22da3b7c6a31ed622ec02a8bd7116e18443b78c1c97af3dac45d841f018202f4057805b00aa221c5eb85430b3a307435d85051bcd22ce2008886905f1a8c7b588bb00b6015441788b310d615245ff8c0b1b3630ae21f8db4916730ac01488b3105e016c0ae8d9c985700a44598c1580b601540ae8bf09167016c02a88b30ede302a459c82f083e0304057805b0ede366c21c8daf0af613fa417c6a31ed622ec014805b182a20bc45984c91ed622ec02d805510d615247c18c2a905f1a8c7b588bb083e31e443585490aba107c7b588bb00b636d44178611116d31e635180291ed622ec60a805b1167148c1f388b30c2e36d43b7c6a31ed61dbc45d4c15883e0304057805b00aa006400584ff07de148c63c8c150c0a302263cc41f018202bc27f801900160fbc291805b00aa30ae3028c0a982b016c02a84068c0b181422184451b6918166d784471b6100a602d805500522ef43028c970f27111464e460580521a8c302476f8a86221a302c05500b62ef464d841f018202f40578c9d088e32642dc8f6b117614143088605116d00a6351841f018202bc02c80570ede10b421384330862329c6528c95191631f46388ca90b721e4c28284ff092612746508c2b09563e1c01480cd116e17bc63c8caa978b06643104bb5978610a45e0476f80aa2f1402b8bb317721a8c3b78bb502c62f0c214852d178216ec443476f80aa2f1402b81d702d230542dc876e9ddf1a943394c1580aa2f1420f80c1017a3dac2cb856f0ab91dbe7bb8bc08d47107c06080af00aa1684266876f1ed630543518bc1178613fc2bd855c8d4730542d0876f00b601543518bf102ba302a60ac5a11ef51a8e7b586a31829300e2128c02982b1dbc02a8c151f122fe260ac76f099a107c7b580c1015e016402a815d182a306c5f58f8b0a0a13fc21285ed180a3e1c4668eef1ec60f9c4384f8b8ede015460e4f89883e01543b78bf51ed610946738bee9efb171c2f04f638c22185c4604df78afe34726e1c05504b9365e3df81dd10652d8e0ae8bf2969f0a6c001476f96c63d8c266841f1ed61dbc5a7815d1a4a1a8c4174d25883e030405784311b7a37047c38504969f107c223843302ba20be06080bd015e016c6d98daf0c0a14123b7cb631ec6133402d876f169e111c417815d02ae3462417c15d01aa10fc223841f1ed60304057805b1b3636bc27f8481093a317c014805f0d561ad40468755032a077400a800b105e34761a08136905f09d402d800b002e0f9c098822f1a4a3df43088347105d2d3e7b586a3169d1dbe5b18f63084e10cc218876f02ba36a23b7c43108662d8c7b1815d0ede055c68e476f88623dac20f8f6316c6057421980c1015e13346de84ff093a31ac06684931b7612ac03e80591a92370402b8f89017a012c6fb84010bde1c446e1876f1b2d37de6fb88cc9f13))) (q (ReplayFast.packedGroup 6 0x1540b48bff1ed6107c2188427018202bc27f8059099a126c1cc83331a76363c182880e8b33000c2cc876f116616222ccc41f018202bc35184ff0902000c2c48431000210cc2168059009619e43be8753179e35242cc84db1b7631ac25583ad0d9616c22c4c589000614b41f8834d112e15245b14737869a225a2c4c0010216015c02a816900062ffc02a805917d60fc40018001083e0304057858909fe1cdc1cc8bfb060a0ccc19f81ed0af6200c3ce81170fad1cde00180af0002162420f80c1099a13fa372c3970b621d4c38c458981e601542d085bb1836111e0dd84b10a5e162414c43f180aa0fc42238f7917e5111e02a83f100062f5c24d84468d9700c403b80f303622ecc06786b70d661b4434d8289046604f2223c0010216107c06080af00ae015427f84470b8605b226dc0c1015e127439584fe87e3000c20f80c1015e016c216843309b6033406a8d9d1ee6360462a8d11093a170c27f4213815e006400583f1013e0a142e882750d961b9410944a18032002c2508bc489b70004015805f000610cc216841f018202bc02d86a90e3a36747b98d81088e170c27f8481092635f42558f80888f0004085839d80ae01540b34299837614bc09f400380b6136c14c8d9d073a136c02d82990006107c06080af1aee11146b885c30eb90e7626d805b1ee60a6600184db00b60e743c18d250f061d9c001800109b60a642234285815e0064005809d07de0654142429980b6107c06080af05321cda223c79501e6035c20f80c1017a02bc02d8059009618145bb85990eca111c6a08dad052a38d435486ab0d9a1ad47448d95073239bc5a78db68ecb035c06080bd015e016c02c804b1a7e1d946d582951c6a0e6435486ab0d6a39bc5a78db28b33006400584930b3215bc1f74b7798c2111c62f4b4f837612b23cac05b00ae35723c1c16300051d9e00184db00b6058c5ef476581ae016c02c805719ae34fc6c982951b851c863908439087e36c21cec05b083e0304057839d02c61cde30285c109fd1be612885e0873b0e74266c0bd015e15fc3b242998c0a12745ef41b983722d3a001c00300b62dda142c5130239000e142832509b61114001800101aa00ac3b38298864b1684266429980b6015c66d428580060c9426d800100b635c402b805b19aa06c407980d50056107c351805f08861aac2d086c7023a144c39b41fd836203cc06a802b00961aa435586af0d9a0a24363869f0dee04740f185130b4216143ca4003864a136c00080d5015e016c02c8057001606540ce8197177634f466a8c5d19ee06c404d8275000603941428d231aa600b40fd82990f05000e00a805700b6335402c8d3d1ab62f0471a80030d52364437c8f0303fa354a5ddc001032a136c2228bbb033a016c5e18c60980700640058571178b14841f74bc3815e002c04e80bd002a15c40c74bc180b6005414a829b053235647818d4a9777065c02d8cfa8ecf06c422147498a621d2475a4325864a06c402b805b0366336426d800100aa042c3b385b902d11d9e02b805b01aa00ac20f80c1015e13fc2408cdb087e333c02f849d0d5630bc35a8bb2864b136c000802b083e030405e80af00b600545dd84ff09022efc2bf85710936063c61a8325087e1d9c35b8bb318c11d9e06a802b0ecd0c9602d805718b2333c679832517652efe06080af083e127c27f4bbd9ce22eca5ddc4db000203540158bbb0ece1ba25ddc5a109b603540f180bd032a005402d8001177630d42b6818e97770654057800b0aee0272266c5a509992ece0ce8bb2976f00c45d9c0cf01192d8e442856f10c51cae00c800b0aea339a21ec19d1cd1102e02d8055087a102c600443d9072301c2108c188817302421b8c0e8003102c000805b00aa10f45eb8bf0887b102c21e805b00aa1cac0ae8bbc8e5710f4000840b0e5520e62158c02905f107c41c4793884a2f62395c72b00aa10940ae8bba8e5701540ae8bc68a470054005854d026d110e729805e8817148c21f840b08862f0c02d8c9c888700042214721905e3662291c05b0002102c6b5843d02ba3232221c05b1b39102e000805b1b3a10f400084270866057464a402980ae334a000c43d083e0304057801900161e4c00083ef0a46102c216843300523292205c055083e006400583ef0a4603040578f77178200a62a684fe8003110c21e815d0aee01543c9802900ae00042978bb3086631c2000cb6300521e4c20f872b08661cac24084b1018202bc02c80570096329463e8c71092614140dd8ca100fa0eb4390840b195619240008c7e8e57015424084b100b2015c0258bc117662edc2498bbf075a1cac5e34b638f260154216842b178d1e4e02d805516c62f1464b879317792f162218bc382ba10f25b1c43d108716f4421489d8a9a0fba421c41f018202bc3aec49b09fd1cde1a6855c8e5717b4390875c8b4f1cac23545898dae1cdc2c44443883e10f4014805b0032002c29083ef0aee126c2b885a70886320c6b88159113a169468545a780aa0064005852107de15c424d857717e62ee40ac889d0b4a2f72221c41f0032002c21e852107de15c424d802900ae10b4660852f110910f620f80c1015e006400584430b4e210c21e849b07de15d427f443d80b601545b18bf1087a35aa5b1c43108462fba421c5a70886107c02d8055190e2fd46b98b63084e) (q (ReplayFast.packedGroup 6 0x1ee03d8077042209fc37e82d905e110f6172831e88630f0c23044078cca38721ffc36f0dd50ff632e860287f7197c19143f185be0d5a1ccce6b02e10c9607380a0857b13140e9868b0b350a660228136852b184c30689f0850b184c3068b1e84db14f429a423b81e203b42e242338c2a183c30c8b22842710b439041fd8b8e17f20f2c1e51bcd07ee0f28c19080e30720f2cf870c09078e30386150c26299208aca5d10ba295a089c0e11d2903de2e7802681530d6c1c640a7840e37e2052c3891d060e0a047c3450cf900b60ff8246805718c40638632805307b41d04005800a21ac2a08862800b151c29e8886800718247a786748003015c0018005000200a4218843319c100a602b805517aa10bc5ec4001800a000c02b80550002109c3c9400187e2023c0b1805700aa00140018001083e0304057802917922f340158bd309fe136c2408493173e2f44018802c805700147ba402980ae10b42198cdf0866015c0b18029196a107c02b84db018202bc27f8481086600ac06a8bbd1861023e00280030002023c05284330b72170c02b80a7015206cc67140a980ae32d2053c4330b86015c65a8433084e107c02b80a719a6015c26d8c30814f035401585a1033a110a052c055000a015c5a2408f80ae0154002808f1eea2f4a047c003000a015c216843319bd02360d3809c80131d3c2d84005800600041f88399000a07f4054808d0856016402a8bed0002000c1f88399000a07f4054808d02c62f8c20f81fd0032002c1cc808f0a9a0fbc240800100060fc400280a9011a156421584a70a6e03cc05383fb0012000400183f1073200140fe80a9011a03740d8842b094e03cc02580a500fa084a052c05518250026001800101e60e6429b83f1000a07f4054808d094e10ac0478559083e0064005854d07de029c1fd80dd036216841e1804b014a0a5414e80f70dae1bb43ad81e30466002408a811306821f8207bc00301ba12042d0842b094e1bbc27180f710f2190c3b5873b1be503de77c8672814f03740d885a100961e3c44b813f0da21c4413286e9052a07943508678811f000c00083f1073200140fe80a9011a058c5f1800100060fc41cc800503fa02a4046841f064a221c2978f6b0aba0e6429081fc811b058c079841f00b2015402580190016023403b8031108630445f48be109560eb40d8819d019e023c24083ef0a2615342a9811d03f61b14366869704661d6a047c03100ee03cc0d880cf014e2eca046c16301e6107c02c8055009608ec26d808f17522e8c5d2848100fa12ac1d681b1011a2e9c06d8295042502361d684ab083e023c240805500b2136c5d2808d175e18f432485ed01ee2ec211dc41f00aa12845d540a98182006423c841f073207f411d800507e2058c00080f30006016402a804b0902125c142826d05322fa45f081b1033a033c5db80a78d6e1ad436880a7027e02a41fd86ca85330004018800507320fc40b180d317c606c4192843c84db0014001805504d90a1602a807704db2eac2158bae8477124c04741fd80060fc41cc800503fa058c000841f018202bc02a823b0b7a13fc2bf85710af63dfc5d0826d1ed614bc3d6426d9f060e6211dc5bd177d084e2d380a78d9e029c35e41fd800a102a0fdc0f305121b1461040a787fe04fa046c41f018202bc2de850480bf02fc057834705b500161cc83f102c6000c20f84270866001402f808d09b6345a046c05f000610cc1cc83f102c60164681805f00060004015839907e203cc046843302c6012c61f80cd014e094467e408d80be00141cc83f102c6000c00081fb011a033406b8c36811b107c047848102c603cc06080af042638d435486cd053202340fe8c3d0c7a16e4282408f818202bc00c800b113a13fa046ce350d561ad4015808d011d084e2198d0883fb10cc71a82950d621a7415e8c3f011b09d40798e350d521b3474486ab0d6a10cc0158017011a09e40cd8ceb1a2609b468241fb80be000c219842707320fc40b18d1680bf00140018433084e00041cc841f018202bc2de84ff0902126c24f805e81ef0a7430f405f81aa316c0ce8620805b2ecc25583ad0d661c74235400580060004015839907e2058c07b823b01aa00b4002805f085a109c02c8d39005603cc20f86a90d561b3438e86c70dee0a141fd83ff0902125c2358d42800b001406a8433085a109c01580f3083e012c6d28d2700be07ec35486ab04261b3424b86f71b720fec03e8698800b012c002842d086609446b04005836203540798e35052a1aa435686cd0de21bdc20083ff000900b62168433005a319c219842d00b2351410680d50056107c0fe402d81aa10cc216802b01e60164025802d1a8a029c693402d81aa10b406080bd00b2311c621802d0d521b3437882990dee3a24632840118ae16747aa868b18d107f602f819d00ee06c406a802b01e61aac35781fd0d8e1a7c14a829b023638b40f040a780ee029a11dc42d0866346a053c1fb014e00b41fd8700814f07ec03b80cd005a1aa436686f1095e04fc1fe80a7047503de216842702c6107c05e80150ada1cac2bc85b3031e34546d18cf50a5e03da223c7e308021faa1ccc00317fe000402a810b00ae05a400083990b761684001858901e6111c0018433086237021ccc00307e216641cc852f0e6d0e6600185990b1200041f8810b00ae) (ReplayFast.packedGroup 6 0x306e27a8e8e97b7156c341475f986a1d7a5dfc55b1dc12d5e20086110a862d5a116c57104592d862008b578cee1dec3a685f095470b5c32949938a8e264a4afc5e70bc20fa475d4957977e2a8a4a5c2d5073d1d9e0ee83968ec3393432947319ca2194a395c66d06451ca610685e08dff0b5439a45d98422123e5ed867688d30b5c06443bf86722cfa140c2d71cb908b62b98c1b077e24241168c1b077e11a42ec894d14ea2ac4108808905e21c1c37f87330502257c24745d9983626041dfc22d0ae60efc24888ff11c6248c1e782110ec21762248c57311c90efe3b3822d0922045c39483bf0e5206544a58211185e11e40128023002608bc09b8b608e5306544ab8a81011230bc23c80230026028c09b8b568aab155433d44919e9611a44be893b133626841e7808909221cc4394873d0baa18244d4872b1e991d9e3b38ac28083010405147678ae61d9c4994c3184220bc23b3c76718371e0c6184767845a1d9a609cf7d17d318041248650945713d4325495f856612ea3b3c9ab022e2cac54583cf14c63c9c4af43bf879e2fb21a7c66d08790aae155826e8583010404e422d810a15c42b9822d05820d3c2b2835906b60b941df876703f611e400c82d10192391414747678582306c1c543bf8162031423c8013013a2fa21a7c34f0ae608b41df827f18260d7c2b687669203150448043bf95860d3e2b9822d069e09fc609835f0ada0efc5158117126223c45d586770eea1dfc381871b05e20e4410682b3051528ae61e8a2b162d30f65d58ebc877f0efc4d44c378a8e3af260ec6090ce50d3e2b9834f126615b458b8995022e2ea475e434f8ae215cc1168c1b069d0b0605980c7058211e414780130139306e1678c1a869f08b42b98b3f126628b42a3834f1355306e145828f0ca6087c073809c869f306c159834f183930d63a0851c869f0834145422d8ae208b41a7475b822e0e447b38714877f2654472875b12d908b6166826b0c9e11e400c8023077e08b47694c3188f230be2598c2b897e192a610c35f0721307608b82f4845b021479b85df0bce0efc11680268227044c1494c1b8a8e305e0ee8bc08c9f12cc32746a58d4a19da488c53d1221304e1b486910aca302e32c8dec90d712cc23c45d78c1219d225dc4c90ca50d3e2b885730bae3d2c5ff8a7f069e3d2c60584bb10d62b0453a8ab90c12000c6e483cb041a28e41668bfb80e60972435cbfb079e21ac4988c11822e2fb61798a6394c61c22435cbed10d52fee5448bed17f512ee7a58c0b09762ac2605c9810ac726a44cd897d13420f3c001434f8cc61a5c346834f0ac63d425ffc3790cd61a425fdc86b1511175e56189ab0ae215cc234856d0bae2bac29c8b188baf2cac499811715160f3c28e873f0e66122c26485d697db15b45d5486b8cee21ac3ba44bb96522b743aa8922876f0edc25d847890d71cec28b8515022e248c1e788fe893321ac24c8be897d7063c736427f84fe1a42487c53d121d2fa6166828e97af02c45eb41a3822e068c5f1ce031dd12e86309861712ed0bd678e82f4945724c451581dd17412f86309861711f12f7e062838a97af063c05a802308fd2f56309861514d52f4e000885297a300044284825800220925e7c10b0d4529c65388b390c162cba5e6c1cb07112f1629e8547159d2f0e08582f289e313c40644bb780322eda5e0ce4b0ced2efe2a08a9090d715fc4354bbd859a0a4a5ddc2430c012ede060847e8d2b0de4335869490d715c443589e8969f1d043af4783877e2d3a155c29f0555082e1058782976714f42a48a409763151c5d7c549149d2eae2a38ba98a7a2b4a5d3c60d0ce52e961ef8f3a83930c84080c1c90202063a5d1cf150a2d2e861af8b9f8e0a0bca5a7c3b10bbd21ae4358571169d2dde309864296c714f44894b4f8aee262c54e891715e2045c58085471e3d2d1657887658eca151c33b877f0e36382c48b4b2387be1bc2532c1171251298e3a0851a90d715c44358b0294b73d1c28b46d785921b5a52bc377064121ae331868d097e11fc1de83bf10d528be2a0854b146927c679a877483f7198c73d41e583ca07ea459c117113b0bcc7768396910f045c491486b8cc619841a7869090bb037c270484b872e392433a4843892a194a327c4bf0c9d20e62a3851c87330e640b74795840217923c9c3cd1be51e0e10085e08edf151429c8a408ed33c5c7744767954e24245088ac1152a382c2a08a628ecb28ac4988ae903ba045c1c9875d9ea63ba23adc1dd0a8e3aa23aac53d1e411cde2a38f208e3b13bc38e472b8a6e145238ec3df08c11c460e080c88dfb184458346f780021f72378c2210bcd1bbe2a38539112d1bb63ba86728daf0884149445b82d6116c0b346cf822e3d22365c0010f411af6000884a8d63000441d46a383ba067a34fc53f15290aae155864c8b870b3c2e142a780e605a2103c207054e09ca34ec2c90b851a5e33186908c6703ec09b463183ba28ba310c5450a8e14e4522461f822e3c5c28e4605838207e22ebc2cd0ca5170e1a3839e8b7301cc23045b781f21da2045c0510115169e0288c1684271324109459b886620e22cccbcf17bd16263048a5a89c7071c2db44db85463c02069c0d31ce513360188bb2895f0d2c79744a18c0e175a24fc0cd0ea9125e0948f4288d7010411744439bfa0bca13fc65906a9)))) (q (q (ReplayFast.packedGroup 6 0x11c1f74e4b81de38fa724c1f71c2d391e75386749c8b18a47554e358ada2702714c39f1c470a9477e4e1786e60dc406447318e62192a638c2e905ce19b47ac85c719f23cdc6388d3097632ec451c854b154d30162cc8c049bfb0c8412583269bf3050c1914df7858a189c3284df58cda090c63240e181c2027a6bdc5c907b6177a629c5e70bc217241f740cd98a635ec6b980cd1cb537ce1f58aaa9bcf0c7412485e11b93197432a83209b8b058c0b0825e9b8702dc2ce4dbf82ba056c1304dbb9efa171c1218d4d044e388a6a6c66d0c05348603782609a3f189c1394c4d838a06b2625c02702fe3232622c2dd1de509ee4d2861112f509e613c8d4d189a09ec690427984f209dc13e8c4a84f3311413c8d1e9a0b02c46824db99abe19326d9c0490bbd36b616f82fa8327072c0c949f18cee27c44c74dab81e604fa6a0c0b11a81369e32c8f5905d535563298d550c99368e3368d310cc136761d78d929b330c8c08286609b2b10ac2228bf09b270b8417180269a630b9c6984d91828605a26afc0b3016a18ea6aac4b909fd34c617480269a1f12dc27f4bd997b214bc6074cbb997614bc6af4bf79a622fdc6aa8cc50daa343a6c7c4d10b6128be79c82ff05c2009a105c20b04e5079e43f8539113505ee0bd811f03ce06b22a2c5451b1e28ba58ec12906012b2632f831e8a8b29cc56485451639363e2a4854714a935fe3378660857b0af407fc1d1063903f607e80ff0cc135f60e283889ac313441e485451b413576005801900aa016c1fa846297672ecc51c85431529356e2bc895c9ab302cc058838a9aa7083412c4d4b875e10624d6c9ad0c2a25e259bc60b166d352627a8464935f0cf4759496385460e2a234cf4b0e1e11a41bd8e9888d33d2c311870f0b1a19441bd84688bb326bc2ec89629a8b345417c4d3d879e34f2197c667065e19f26a1c0730aae119a2aac6650aa9350605a859e9a7b0f345194d3b8a822b7269cc3c308c525762be895c9a4f15bc57840f78b9a03da692c3311295348e2b78b009a370de4335843c9a2b085c111802699f319b412185cd081e180a54dc54115352a661a38eb292bb2a644ae857315e9339e3118f4b0c9a39843254c319e1619e24aec95d154e30c4673895115a6084429e848e99cf33e44ae89949863339c58b495d9a2a25742a38573186233e463ac5731315257668a8cf919ce26a44ae8ae9042214e42bf82f115121c241e78c749a2f0b5c27c86509a2b33e46738ac113022f5c116848e97af08444a6443d85ca2f5c21e47ff8a7231ca278ce01098a1a5a272c4e509e10c36028830d0ffd344e1a187129a130f0c2ef4a998ae62a62682c0c509fd2a6654c898b1a07089467ec3411bc133ee000884e99f30b7c67bc3411dbd12f625e847a99eb08942f14cf3896611ea675c3491d652a661778a9919cf3d7c66fc5731605336e32c867c8c730d6c31c835699b30f942f14cd785720ad40554cd5816a167254cc5731531334e1e48df295332a644c54cd18c5213ac3254a9996022bc454c8547199f3c6c33b870b0eea0bc439d8cb5841a32ae28a83c30bcd0806100829e994b160c3484ca18cb21a3a245c5450792134428a848b0e671ccc39f4c999bea19da5d7c011004a0fba56bc6290b2d2aae11385e6953315f454e449985761262529c3d90bc928be556854b147d18865298621145e2a62547c2eb06a9294e5478baf14a52a3e5478aab0a8628da529ca530a762b5a54cca990a7e28f264ac05500b602bc0608c94992f103c3004c958a0611824b9c61912e5324e4d3861912e932361ab835901060baa643c08101060d6263fc1d710850bae17582ed004d302e6058c6a98fb0da41d0429f853e09ba638c2270bc531ae1b4869087630ec423c4c69849619f22a7c54f1dc1319e33682430b8e17fa632c6030bfe130c20a47058e0a0bc262ec2e506f20d5a62bc2e506f20d52545cb2b079e2a2a621c11705e530fe08b88f69097042c75f447d8b8e178a21dc43b0c26186452c443b964e185c53443e787ce177a0fdcc3f18ba11ec62b8c3f03f6310c58141fb98ba30fc23e802508f6031c1378023018a07ec2be818f109610ea62ec57b03f530c633b87750e0630c44a74c5b83ba16aa61fc56f03f530be2a98ee097d715042a58a4097af029c1aa4bb78b96177a5a2c35b06ae0aa4137484b9cf619641ad444183ba212a21dc47d004a11ec063826f004603145f5442f888210ec2178d989087391c33b47958a862b3a3b2cdc50ce51d6e2e582190bc1086e2e5821b0bc1193e19b834e845b150454a41fb845a07ec54e45638f2a09ba24cc6a10ce907ee1168c2f187e08b45db808509321a5c0fd837b06fa11ec42180c88933158c2bb8c3f18b608b450b822d187e316c2b18499131615fc327847f17ae0094315826f04fe0d7c5a2464f897e193c34982b306be1d943ad891c8ac730fc7a5822d18ba158c57a8b0118be31863048afa98bf3c644a74c5d98ae11ea62dc22d06d2310c3498499097e11ea421c2d710852f5e23f8025176e0214349868d06f60df432c826f019215fc5eb835a98870da4349827f097e18ac621847e8f2b172c3ca4c598a8a0f3428a4c57859a193a623c3cf1d8d0d3e121834e988700941374c3f845a2c0a617c783185e11fa61ec53708c930d632c865d0bf92fae0c78beb06b1) (q (ReplayFast.packedGroup 6 0x5a42a888670a2a0f0c29a81df08160d8414486a900ce2f642f18609114114d602c80551eca0e5a265c8b9017a02bc02d805503ae07e40b183930afa1594223c51511b616c212cc05900ae01540b381d704b1101633588ae80c322e422381dd099622e40d78585036a00a422381b303be077429a8f1f0cee1dd438182f1006a083436f84050efe1c6c39d80010caa016c02b8055009615cc3e287a10cd2153c3db87a90a2a0f0c205836105121aa40308bd90bc618243da440b841a016402a840a8a6b099433585730f89111e0d784470369132e2b987ac888f22e433b877f0e360e4c1cb8297037a1dd436f84050efa1d4c0008055009616c425480df05121aa42478f1f006a01845a48b4d02c62d4a202ce9f0d0906d645c86770eea1df43bf86df0e761d4c38d87e5036a0d7c3ec85730f3607742d881bf02e63a742b785710fc21f7c188c4890a2906fe32c8356836b15cc705879a835f00a406080bd035e19ac2ce8835060619dc3bf871b00b2015c02a81b507260e440eb82b317ee0c4469b8bfd0daa33320dac05900ae0d7c19b831c835f06bc33487fb035e19a445c86770efa1d4c3ba873b000200a402d805510a6153c223887e835f22e433b877d0ea614d462d81b50ee61d1438687750e060004338805700aa132c37b880110921e2c1788f1f0216165c0d781bf080a144c2d5855d03ae05a20dfc77f0e361df43a981df0b5e037c1cb41af83b604ec1b181af037d165e0798532880b00d4025811d0d8a14c420284031eb5132e45c86770efa1d4c29a8c5b0eea1cec2cb879b099615f43f04597917219dc3be87530eea1cec02d8055088e22e429a80290cee1df43a98c5b0a9e1dd438182f1041a1dfc38d865900b201543d4840b0acb0d7c40a83570306219a12cc397056609622a7c05700aa153a29ac8b90052015c02a87db104a14d4413854f8aa215f46ea8e191e3d14d641286770efa1d4c3ba873b0997016c02a8447905e14520dac8b9005219dc3bf871b0efa1d4c3ba87030cb2016402a87e31056316c17887ad041a06d4205cf65072106d61af881706ae060c44240298a9e030405e80290b2e158432c8ded103900a6014881c827f19a445c85410d12223a014c13f005222e405e8015181606d40c7840b0afa219a205c5470cee1df43a985ab03b3075c1a38c7c836b302c335813f081622e401485730ade15c42b280050cee1dd43be87030e761d4c39c85a9036a111c62187ac836b16ac3d481d90369111e00580af013a3ba428a81170f4a12242418c62836b16a42d580dd001602bc04e805900aa1abc3d4880310aa0bcc0ce84cb091e31240da8bac827f102c01485350a9e111c09f47398cd215cc2b787b7188621c2357c7910ade1e32342c5730f1109962b9879c827f19ac33488b90cae016402a878f111e201400086890cee1dd43be87030e761d4c3428863068e3b4c44a8739027e16c40eb8c7d102d04fe0dd813f1bc61abc25484dd04ca08dc0338be48e7303cc28b4685800220f42a886851786149a344c001107a016c02a8537000a118c342c001107a0f0c1f080031119153e44d802911721504457840b0ae61f1478f81170ade21fa29ac3471d05102e3f188b908161fec01485410cee1dcc38684470a6a19ac18587d68a6b1d142a0854f0a69111e02d852f068e2e12205c02911721f8c2a08749005222e43f185410ff619a422387dd0cee1df43a987750e76015c02a840b0fc23ba42d5810b03ae34b2205c7e3005222e42a087fb0816030405e80590aa230ec6a3440b88161a141a38b8a8d0b19a43f585ef0cd61f5c34286890a9e0c145c8454f8cd21fac2f68e94881719ac3eb86690fd6016c02c805708161a143448cdd00b60c141a38d6288170d1c7b4402980521fd433187fa805300a42a7840b180619ac40788970cce21e41c788b900b6016402b87391a7e32dc2ae813b083e2db4695473980b60d1c5f38ee90e721d1429a83051ac60da44104be780ae0154085811702ce07b43df4b6d80b6015402c8be702ba058c63d8d01022e046406a81e11c760182014c54f0816225c6b28c030a5e00a402c805716c900a633488cd00ae17bc1a380290d0e2db2014c87900ae005400580290f7e04dc08b8c6e9973233402c8057197217b46704d658a9e102c44b8667117221e46b2874f0b5639443a1870b05e6075c02b80551b0539460eb805700aa3ba46c1c10b1a59359602b80550e763ba408581170f7e07b4696c34702cd300e2a7840b11b9236e1e184c908bd20be72885a88817198c770855b115e102c4294427884e3692205c65500b6015460185711eda177c205882f0e42084c2cd8da48a9f000446d86630a9e214a46dc3471da623742bd866b101e19a446688db11720304057805b00b2015c42f850309aa35c46968cc1060a17bc6b286871b053b4e02c805505aa0982763c05b00aa3c4275dc3e10bbd3ad62a388429d630d1c0b74eab822e1472753cdd502d13a5602b8b6a9d07015c5b34e73859e1932738c09d052539461e184c908c122ee1f08f3a8ccf001443c85391175138e07184e28677199c19d8e50836b01447b841af835e06d26d5c1b11b5539be21c802f00c139b601d87869cd70b3410e82629cd308847be4e5d8cd218bc3474e5b99ce1c3a729c5df0eb63cda320c61b0c8139462ac867e9c9b) (ReplayFast.packedGroup 6 0x2aee10e874694df07cc7474a2f8cae197c190490f934218344d341ff80b207fa481c3db07d6149451748db868239aa467c53d18e5176e30b85da8c9308a409a82fe8513197432a831e837b12a40de82888b130ac477f4501839631320f1c2a50c920b6a08ac1150b12078c53744a785be0bfa0ffc1ff04710eae2538421075512b628085770a0906ce0d984ac8e4703c439145fb88fe15c423c45f78bee17ec3304723854a38fa139c6490a090826104827282831c8c0a044098a5e102245bc4c3083914460e78148820b016418b8661076604142848510914f015407480c884730ecc77a4007800e08e2249c14506410ec624983b091170b5c32980eb04c520ce16688329107065c6114489805a098a242c4851921121e2448c9f090e30a2244c4890906309a3ddc8b70f7521d62c68e7a808f011c09b41eb86b6072c1aa418d83d61712083c107031921b62168421180d219621b8dae9047004401283f28bfb171c3118669104617f23e4c2d504c502b60b88e8b02d1020e121826080ff02e400d800d00fe020c09b8573114d020e2b788a680ff01fc45380830ade15b42b98865016e02b40fc87f30f923c842b7881f10ea220a3e4c81f10ea1f22432c8650a7a151c445486590ca1504436489389aa16c203fc8a700fe1fca43ac369190d01fe03f8081035a1eec2b788750106045c75e853d112522de3f9811710e9215629e8516904702ec00f86230c9613d420a40b990a2207a041c8d910aa3d7c1a68823017202dc04180811db20e2c66d835c90473d7c411472188661c8242ac0b9016e020c04083351c3a215432c86630151228e6a481f89143171c332860318d23df21fec65907f9226e1ae8a02910b02ec6e14855990e207a429c2430c06197418f485181060204764483f843a2c7241ac83504d62a3a41ac02703163232419c21d051520be08682f2893f38cc24f482d859a1cd2415c49d1d2d209e06c8e6e904b07d454c47fb822e23ea3f5c62b0c991f76559860915751f6e162823f04c11f663c5864a8f4313e4329479f9a66331c1828d688f330cf44a544f186d213c434b8e011c5231f2049c09305251e461b4839e8f1f08ac7be478d844217823c5c4c51c451ce630989208337153c1b786eb074a07c472240e18ada15e40c74039807203820cbc7390336065a3a3c32b1ced1ce60ce81968e4b358c2f68d288e03195c564402b805618d42628690896b12d420d46f58662090c12d41979872065c619419b83363392259c2b10c6d11462288e2680a70eb42558052876312cc1d846898bba1a2236acd2b060a358a2fac60d0be90146027805106151b161a3894a8d5f0cc418f832304c20dac1698e748d4b08342474689809208ba342c6250bfd17be1a1822519b60be21dac341076917ae29e86a48b5b37dc1c145a39b26009c09082fa8b3b0f0c35244cb844a0be20a5c32d0cd60b74265836f0642052c1d045978c26371a2b2c1310aa2149a1dac2250eb6372c2f082fd076a011c09080268a9f07a41b683a48a6b0b547be86530c9a12e431d82af068e096a299c90f120507061ac83a30382392a265c3291c25102e2f785eb1aed018e0e286f4809b013403144058566354a201c5531ba509660eb839b194a16aa11ac73b0e49079e7a68060836b0d7c652413f80b6015c659852f1a31046645b882080c31fec030813f113614dc00088530aa221fc45c86770eea1cec774811702321f120d7c20d04bd04fe46e80610ab62f4a030c05700aa01840b6806100ae01540b481d7027e0d3446e413f8002214c44d88b900b601542a086770eea1df439d8753115e15bc223887e80c31fec030889b027e042c1a68f1f11b904fe45c805b00ae150446e8f6b02ae14ac29485a31961018609f889b005222e402b805500c2150446e84af025637540b740619136030405e859d04b2018209fc015001604dc08cc573115d018602d8057198a36142968d74805300a42be81190cc622e40f38060805300a46ea811900c214dc02b8055069a05ba08cc8b900c204642a0813f113504660308029117206bc08c8d96835f1fd401488b900c214dc02d805700aa06bc6ea88970a7e21440b4810b05e63b1c38487530b5a14ac2948cb0835f018408cc8970afa199a030c029017a02bc03081191ed606d411a81af080a07e20d7cf6b117206bc335880f00b2100c6cb84058ae622a2201c5ab0ea21d5c3a3871b0a660e4c1828b72846b018408c8f6b11b906d603081191ed6225a08cc0610232225c331889a823306d403088dd0cd61fd40148669119a22a4202840b0a5e100c65c8bd11172016402b855102c6057443c8b6517a2107c407879900ae0154025823509962f24636811102321c0403244cb8ae6365a205c02900c22f4420588b900b615442be8d971baa3462205c02900c21fd445c8015001621e42b98dd5026e016c6cb87bf022e31da202c8b91152016c20285731b2e3754685440580ae14bc5b3425980b6015c6b9852f198506d602d80590cc61994467800110a6156c1a68d871ae617b469741af9066198c41a4061805201843ed882d1e3e06bc2b78826835f045c2b9879e80c301840d788b9036a00044578669080a19dc3bf871b0efa1d4c3ba873b0e0600a432a865900b6015c02a804b110a201c451883f0f22161c2c282f11e3e083408582590996))) (q (ReplayFast.packedGroup 6 0x143401343bd877a31123cbc1c503f11e2e57387878a7a2afa3b6c0ed07360b6a26fc50b16362bb429c8ac4894b282c47c81dd14a1034603386a901a205e21a8cbd9183d06ce25280dd0366137a083c1cb06a2041a3afc0b1018a14123a6c36906a91c7e4c4853d130906b6347878b0d21064e0d6857303251bce078850486533d041b7832917850f3e1e7875f1e451b9632c865d0bfd1b361bf8e5c8d7f247c2a3890c8d13088416685e70ca6039c14946638046004c09b46438016005402a813702d9190608a8d868c63085410f8026808f37c4023461d974226b22fac93316321cdc56145f382be23b408b89e08be32c6c31889348b8716c47068eaa8b6f196432f82088acf2f844924103820614422a7c123025e009a283c0ef192112c61a38b60881312c420444e1885621b220ec41d0e1d13762a88cb084e703c413944cf89ee29ba0f1c0f103c512461a0883e840b081434440638546018a244c3330a9d039e073882a88bf0154736430d85d23662027c04f0619107635d8ce687f7003c2db439589120982046c0e3011901160228786862307a41d240078da21bcc0038e88853b195c1fd41bf89d618942088c128343195432e890283130f3c2a3879682bf13844d481890b0631244ca89870a82057c42141899892265427089a9130e150401789a7135606243f787f31e9626843048611133625d45b28cd100e6008c20e871d08f2141c01789a709c226a40c489ab1e962684304899b0c2225d43f787f316ca31244ca854102be16c44c584c90a1e15ac3258aa3030e39120c4c9ab12d631244ca818912da13844d4815f130e15047c285830ce61df43a985b113161dd439d86df0ae6391c472835f0d2206fc0b9856f0ae23a744c0831112f9057e0c4896d189226540ee8c7511c900be0d0898b09222dec0c4896d189226540d084e11352159c4c085470ce61dec1c3802f13420a743be8753131612443ba873b0a2a16c426c897509ba133c2d587ed0fe2057c0b18161130e161c35f86ad1cde2d3214ec2b70c3a190a0afc4c9078619cc3bf871b0ef61d340af845f16a60fe473785f50be21aa414e863f037a0e52017c4e11352068462489950ace26042a386730efa1d4c4c584910eea1cec28a85b10bd200bc5bd85c316a6057e0af8b888b87058c0b08b4c892306244b68c49132a077424841a189c226a462489950ace26042a3863d031225b463d81a1127625f415d84d512d6257447281dd0dc9159e2b7898a8a7f2d3c79144e19ebe26aa0c4c9ab0fde1fcc0c489a912d60eae1a584f0831306244c541c18cbe195c63585671bd906266248995130e15040c483ab0382243c2708583193113863348c6b12d507061d58987189226542a08189134e19cc3bd877d070e1d4c2d485830c8207021d5cc49132a06244d384d50ae225f211bc3311805070664f86928343324c487418993563b043f987ef0312266c63a81a10c5218ac16a875b0ca62d9437f87a1001e385c04e86d704de07044b541a18fe61fbc72d89a1130e186c4ba8e1f16ae26a20c4c1890a7e261a0c4c9ab075626a44c38c49132a31d447287ed0fe21fbc3f986631e823d2c4b389a1183a1dd43bd877d0e9a1d4c38f85850b0e262c36685b1031224ec4b583690b85062636f86090c7a25ac1b48c0b0d2605cc0c4861b1c8a068459b85f30196022411b84e08e3f31244ca83ab1352198c7a589a1183a1df43a985ab0d9b075c54c4663875626a462489950fde1fcc2c1898b12d6164c2c88369058e31fc1d142cf9ce630e416743ab8cc6387209ec6651efa092c7ab402f887225d406c89a11cde1aa438f83ab196e15444c083c3099210e44ba805d130e31244ca876d1352150406c8e6f0d521b3433b87750ee61cec3a2885504da14c40798587005e04f265bc43912ea132402e83c308cd1db62ad8466805f036421c8975005e017426483c3189226543f687f10a8219dc3b9877f0e8a1c6c2338551130209b409d85310b0616942c289ab0eda19a44b58c6b12da0d841c94ca588ce1e142324c93934e184c6528c928a7f31244ca85410a7e26a45df89749967156c7b74cb1825e0f8c29346638cc626aa3c9cc4d0f2507263358c5d05ca0de40e44c7b934e243c3098c7a98d319942e38f7d18d23192652cba5133510c62188514993f0da44b54c918972162263dce69133531de2ac8f6e98db36ec79d4c63879e31cc626cb4f0ba931262b6898a987730a453f835484e712e4139432d865a168c0968e12987312e44a58eb301de1622619c3df0bbd1f663ec865298530ab41234c2783960e2a33fc2f90cb219fa611c2490c99300e5e1869097fb0da45e18c6a94e707c45fb4a55851217fa523ca7314aa15045234bf785a60e9a173c65d05d20b9c79b85de97cf19a42c6862d0d192f961ef85e69793182471b4bc387420e7c3c5868e977b016c6ce4bad804200945d7895f07e5028607180a088ff15c423f84a2972319a43484b6183e2386a59bc54316c12cb6757822b0bc92c8607d818e807f00fc04e49039d0210622e8c56f160508ce11589031d960bfa08ac1150466174430b8611164117461198b2d0ba208cc59b4b738bb6185c3b24b1d86822c725b6c21f17791fae16287ea96cb394c3ad8eaf1e6e2aaa52bc14505ca295a167c2cf0ca52d262e38cd895930b74196812d05f9) (q (ReplayFast.packedGroup 6 0x464069885f09de0d0409f805b00aa1fd408b854d08c9069e09f87bf00b6015408c87a509de119402d805502321e9438e87b50bae1dd439d84ef0a6e10c20a0c7b70d761f12095c8cd0d76237208cc5130236375445c80d300ae015400a800b06820d3409b811902d21efc3fa81170a99046e2ab81a6823316dc41886770eea1cec2d0802900c204640ee879b091e1454639820d0786179c3da41199d6a06d475440f58a8e3adc41c400381a60464000811b0b06201407a855700b6015c02a81a7101a118c1e185eb10060f844048613000605042958b6a823703d42ab80d300b6015408d879d100a04fc40781a7101a118c095861310120d041f087d70eaa200a095c12b0b11069e02d80551a9104fe1a680d282372014069811b023104ae408858b100d046e07a855700aa015c0f781690256212c40140f581ea156c2a8880f100622e4403826501a61cdc1a087d681eb201407a88b901a620c402b805502d2042c08d880302561e740ee834d101e150409f88428237201445c80d30a723ba43a0877d0cee04661a6880e81eb2014069816303ae22e407a880f068a079a07ac05b00aa3ab42a087750efa1cec3a988070ade111c40140d98aa204c422f40d7844a097a069c0d31062035c07a88b90232218c0028ead0efa1d4c06c81a70f52077408d8c5a834f22e44318ead0eea1c0c02b8055034e059c085812905e61f820d3c1d702b2069c3f08dad1029069e45c88631d5a1dfc38d800500b201541cb82b31aa6123a06cc0d701ea22e4069811910c63ab43bf871b0efa1d4c002883100b6016402b805502de35cc6618bf51a5e075c29785af01b206e41c94119873a02f4057805700aa154422f816f025607e206bc0d3073a1d9402b805510f2154422f816f0262075c3fa889701ae046440781a706be14b20d3c10b173e20c206bc76511b9034e1ce87651062015c02a80d701a61fd40d381af0aae117c0b7810b03ae0e4c02d80550e2a1cec177cd390a3506be418876501a6035c3fa81a7017e02f402d805700aa22e40d784970252059c0b68dad03ae14dc1c18897197a358c1c9852f1c1d06be3b288b91062034c06b87f5034e015c02a8dd51b2e059c1c9889702161d720d3c35f104236b41f8810b025205cc3df8897034e22e45f186a2834f02f400a80e081a7034c45c80f5873a155c02a805702de0e7402d80550b821192069c5470b42035c06980f50fc63ad408d81291b5a205a08dc83100b6016402b80551baa32bc6858cff17ba32a45e040f581a620c406b81d703ba015c02a87e30f5a04a40b340d38a8e015c02a86770eea1cec28b810b0daa151c33b87750e76145c28a803702161df43a985a101ae02f4057805700aa3ad42d886b1104e1aac363816703f20654069811b01e603d461681a71959035e418839d0c86035c02a8057021622e40b3816d0a6e075c365858305de018401480590d220d7c0d787048d97016402a85ab0e9e1d5c381871b072e0acc6a982f081af042c2ab845e81ab035406b8bc08d63016c02b8055179614bc5f8464385de144c1ce87650d62190c61b88b900ae015436546438eca0e7435882ef0a26015c02a889702de190c0f7866717111b2e436816e8d6314dc75e854d912e155c3b488b8880b31bc641852f19110e76202839d02161d945e8805700aa1534358816f0a6e3af22a6c831080a1d945e8854d11720e74000805b00ae01540b7812b0a6e1b2c41e81dd108632bc2978d0a8a9b015c02a854d02dd101641586b103ae1d945e88831107e000433b84050eea1bdc39d88131b5a20f408588549057075c415845f0a9a02f4057886490db07bc321482b821620c402c805502621bdc71e889c880b19dc3ba870300b20154178840517811b560eb81668a5b2d9c415805b00b21b54182852d1a5d20ae02b882b197a14b46b348658afa07e241fc83f0a92150c431483f907a14f441d482b80b6016402b882a8ecb2f6c3b2482b8daa332a3b2c71317a5176e06080af1c4116de02d80550a6e151c23284f51171162602d80571b8236dc2968ce28acb181c2ea45218aae381a270c369190e2ff2257ce171805109e1a38a7283e307c41d34213842630642138db088bf015402b816c85530aa42db43db8aea3b6c32c84af067e38142b789eb02623b0c112833f1db6197c1ed856f0a4e14dc2bd85651c0a08344e689e70bb62762109c21309c2303a1edc33f02623cc40988ec300921d9419f8e05103e3b6c32c82e30cbe20ac2c483db004e000422f43db9db61964257833f1c0a0f542bd83db13b615f449e89cf13ee23ac021854b011214845ae45898eca0cfc7028edb0cb212bc50081311d86012419f8e05103e3b6c17186590cbe20ac41f845f07aa16242a089ca88bf009c22f8057102615440b64589867e38140988ec31db6207c41f8049177a083400c83d50b2e371c4ea86091532252c4e881f1186a18942c4483f878608342a58b728ecb0cfc702856f13c9176e30b83cb0eca176a415c2e11db51fce32a85e28fe30a4c05347ef840e0a2a388c43b16522f5459d408181021c422d2c55d0c42361a204c68d071905066708db5028237021dec42510c906ee6d48db5084236f2082c3170fda04120a0c1bb0a5e050420440dd81be037468341b38b4a06ca196c54f0a4d021604283bd06591fb6330850d8a1e) (ReplayFast.packedGroup 6 0x16c426488af08c215c41fa41b9844a083400182d50ea206e43bb816311822e9c05741638c12184c46541418006018419f8537000204fe069800300b2015416a825f109e08341128597108d030619f81f5074102be00182d5044a230a030c06103b614dc02c80550dee1a9412f4061815e14dc069800300b6015423085570aa201841e181630eea1df439d8753068e22e4001805700aa03040f6816718fa042c41c88148183000c01488b904b204fa057c53701a6000c02b8055099203040ef80af0aae018445c802903b632640a08166815f034c00180af05aa176a060c1e30b7a000c06980c105aa1bca0f1c00301a603042ab82d50afe3c1a0efc0150016056409b8551015d034e001805900aa0d1c13040af83b60304057805700aa059c29180d30a09076e1a3800283731d3c3a887590eee19cc2a381af90de21dc2508870834f152c2a3883a8257000c19f812a82c7016c02a8c3d0ced05062c1839b0d2104fe02b8055002a002c09b81668267135c712412b8aae02fa08dc3cd0f25034e7698002817f000c02b805503ea05ba05ec2df0e990136350867680970ad40264009843a04ca002c87716ee21ba001c0d3066e1af4004820d0006034c1a0834d000a012c05e886f10f21f8443b86131c6d02f6025805b00aa154423183dd015e030423285750a05012e06983410012000c0028251069a083402d80550ee2018435d804b0aa215f42318525035d012e43788790fc22f24438400581a60d041a6820d00be21e43f0804b091e046c002405f80b601540a0404b80b6016443b88790fc238dc306887f10e219a47ab40098006034c02c805700aa00540058009017e02f4095834104ba0acc02f86f107c21ea409f81370d72012a0a0c5511e5904ae05e80bf0012000c069883100ae015400a800b06820d340a088770f5221bc43c81370c2605a4095855703ba22e20a0c0d306820d3402b80550aa205a4085814102c615bc45441638cea1dd438182f30ade1f920a0c10b00b6016402a825d08ca0acc26488d100b601640a082f30e0e0e1c322861b0c02058c462819f8c1a23020b1c6130c0e23320a0c7f50c261fa209fc05700aa005400588790ab60d1409b8168817b002405e80af03f215d40eb80bf0006034c02c805510ee0d3443c812b0c26183412e886f10e239a402f412b90f220c402c86750efe1c6c1cb82b317f502fe0048003027e02fc43c88310f52046c45c81dd1062034c00a800b0682329c09b82b3035e14dc5e040bf817e034c1a08551027e0024418805b00aa329c23281af0566132427a81e3021622e401480610d1e1a341af858307221c5438c87030ea60bcc2d487f50a821f8a05fc2cd194d0026001857d0ae6219a001c00318f20022001c12b000608342bc88b90372151c08c409981320a4a004c00301a620c402d8055027e00240eb816303de119445c84c9072e1c643a986ef0b6100260698341001204fc0018579117202fc29b812b0cee1dd4381873b0282257440e414180b215fc1668bfb041a088417887e90fc61ffc3ef412b827e235205fc05b00ae01540b4846302160f0c07a8bed0fe90026069834101a60d3446a80d31122000c00488b9069a144c333805b00aa3ab43ba873b0a2a0f0c23080c1015e15fc28140378e7e181c789400981a60d3402b80550aae07bc0b4810b006e00243fa403780b6015429e86770eea1cec69c851880130bcc384874100b601541774003801202fc00187ad1062144c069804b006e0d0445987e2806f14dc28980d300ae015400a800b03ae00da025c83101a6015c02a801500162f040eb81dd1172155c01bcd1d02d1000e05f88310012012c001853d0cee1dfc38d812b11721d9c29e86770eea1cec45c8ee90a2a00dc1e1877d0ea605043de88b900b6015c02a8461192a13242d48cbb0c2618343da8ba50f6d05063de8789117220c433b877f0e361df43a980d30002016c02b805500be118464a84c9164616c42d487b50722077c0ed85830b0a184c1b0804d06a104ae004853d0cee1dd439d805b00aa155c76a8462817f034c1a082b30012012c02c8055017e14dc12e820d0233123c0af40bf8a26002c00a8137056602f4057805700aa05a40fc80bf00aa016c23183c30bd61f3a05fc05b00b20154232825d09da08846ae40098096034c004834d0f7e17a428980d300ae015400a800b068204dc3fa811705e61c2438186e30e2a237405f854d02d102fe41887bf018202fc0eb819f072605cc1af882106ae18d465040098096144c069805b00ae015400a800b001214dc09f88cd02323d843e98e690682357409b846509da3a9a08cc831001214dc09f87bf0a26034c02b8055002a002c1a081370fea05a408b81d7113900260698009069a2332004c51300b60154095846508c613241e1800909da155408c8d5c8013144c069805700aa005400588b91baa05a408581370a3a0d1439d8d97001104ae2ad88d482333d6433488dc809704fc0d3812b0372000c0d381190c7a144c00a800b026e06bc0258140835f02f4057805b00ae01540f341a7823218f42898003017a02bc02d805700aa005400581a7035e012c0dc813703cf228c0b441b98682034a025c8310002012c29b85570cee22e43ba877d0efe077475a86df0ea61c6c1c983971d3e16c41b18361095221720d7c1a7027e))))) (q (q (q (ReplayFast.packedGroup 6 0xfec338846f0229019e0ee8bc10cee2fd43be877f01aa019c3a9871b0d5216c462d8e0b052e06f2237c4830aa22e242a08ade87f70cdc1a78379165d0aee49189f30c1a01fc237832b15760fec15d805316490aee4aa8a1d03ba0aec5ba8b8304023732237c60d0ce2126408a846f066e154456d85411711126619b89f30c3200141a7837906ea19b417282430646050c121807f09aa196c07b84dd09322ada1fdcde104462aec172807f0cda090c19183fb002e03dc7408d4c80db138467c82430cda01b403881df063e0c8c1bf8e7489c310443168bba89ab19b42ff84d51a99136e03f805e89af35347408df489ab104431b44af822e296a255c23d042e097a252c2231591126639b899e88df11bc5574483924a2acc39b899c88df266439b892088d30d1c792400383ea000a232c11718190fd617281cd06ad0e6e0448b58805700ac3474283868e19a41fa42018166373a052c693038a02920d6c39b0359079e2c78690817b0b7c05e833f1bd21e441418200820b3d2c2c781e68003000408240818002020222fc001095d111e00087ec8863000428643f580021382042c00101090cb6000832c808b000402241ad800206b21f9c0010c610ed6000854e875b000427843ab8002141a1cec00118050e1e00087d8859f0004167428180020a02119c00104650b9e00082e687070004596435180022eb207bc00101ed0d160008e2a8473000411c432980021c8a177c00110690bae0008da285a30004757419b8002066a163c001151d0ade0008e16856b0004724427f80020ed2132c0010b4509660008e44846f00045b241fd8002312a0f3c00108d1078e0008d9283bf000469841db800213920ecc0011a2906e600082ea836f000464641b38002257a0d7c0011e6d069e0008ef6833f000426d416580020b420b1c0011d3105060008e5e827f00046ec412b80020b1a06dc0011bb5032600080c881b3000454b40278002009a06bc0010a11034e335837917fe305456b868e81a324e43aa89448197083467e405585be015205fc53d1d35017e335805e815f057c47b8f2114d5017e000836f046d016e1068b1c80af000433586eb1cc21a32029c0010cd60ca2027cc470dd900160028a6c805314fc467400b841a042c25340059ebe016c5358bb300022134002800b1cb62982005ca6b00b628e452489d30cee1dd439d85170216002c52c857311ee045c0af8225094d002e08589d31c8208342538573187e057a002ca6b00b628e4524800b009e19a452080050b0600a43a483f903f900a602d8a49000a162c2ae85930b22160c5208a39009e17a4535884d13a61a2c3178b8f0e92014c5ca856916e20fc40db815f00ae04440144053875a014c2558f08800b013c0028b90809f29ac02d8a6914c2183402f856d1491002e5358a590e2219cc3ba8c470ae228c2002c00b009e0012047c11714c5001602d8005148a23d451a8f2112e1018651e8d3d14b9017e2ae8b9c80b30de4327405782be3c7c535404f8ae62922014c0010192032c03780d116a50016014800b06be00141c987150e361c0c0308bb31e35001652480050ada1882002c00b000a25e402b8a3d17460182002c0290016274c1bc835f0cee1ddc0278f1b0e2e3c3c0028390809f239c4d9875512c900165248005009e14bc02f8b9a800b036c33b87730e8a01640028b9b172e14c40b283ad09562d5423780670d5a1cb2030c97900ae0bca027cddd00be2e4a002c35f13a60de4353804f00522924002856d0ae2157425284fd172a2e6415b81b309aa120c2f58a3680b3292402c805b00bf15b42ae405b8ade292202ccb89149201642c5856f0c4101665c489d306fa0de45248b8b148214ac2948b67170a3bc40ba8ddd0ad5015e3fd8a3c8053001450440198242005a005ca690032002c6898a6a8017274c0028a0905be0d7c014866914c2002c4a3805586823b72014c35f000a282452480290b161a32014ca4f13a60b7c67b834111ee38140ee8bb11d5100664e982df0d0e023c1a082f9044a1c445c640178002351200ac1f90731002e3068498800b0014005858b1491002e524800b000a160c4e98a4f002a29ac5f581d91f09005600089d306d2321c1d5400b8002274c0058669068e1382005ce1f14d6000400285930b22160c4e98369190e002c16383a303ae293c5f58842801729843068a68800b29242b689d306d22ffc34b869317223bec6058ef104fe29fc2b786210aba2e6c5c78b7f17262da429783051369000e1a383a48003000c00083490eca000646a800300b6015400c800b000a000400a833f07b602fc45c8017034e0fcc602813e802f016c02a846508c6126c6ae40158002034c001805900aa002c00b82c9068e08bc12f4001800a034c030800300b6016402b8055002a002c16a83471d62117c05f839b03da04dc014831d00be3d5c0008cfb10022124306879e80c3000c02c8055067e035a002c0d300c2050409588b900060cfc06c85370566016c02c805505aa097c11281b9021602bc300861b1d4a1dd43bd873b070e058c774800482c722545bb888c815f0894106800305aa02bc37687590e7606bc7748895111a128444740af844a000c16a8163015e058c0cf41b980060cfc02c805504be089406c812b117214dc02d80570032002c0b382fb03ae19641fe81b904b2) (q (ReplayFast.packedGroup 6 0x316c0da8e0a80cf035458680d5118e23240978a23032e184452f80bf066e15440398ae10a82019c2be8926817f035458680d503362adc05f857315f102fe06a81970c22297c0398ae1025e288c1728337124e1d544cf8dad157612ac05f810b0dc21a8c0b98b44833f0fc46d68173179d066e06a89f8832f03540268b2481ab065c304804d066e066c5728b130a82035455e8551171103562a08609025e013451382e5066e03544d28de11b5a2aec24b8e9b021624b437086a302e637ba0cdc609009a27f20cbc04d033d059603f81650ca504be022812f06ca3492097c1f1008a013403f833303360f6c101836f06d60db416782d5025e065c0e484c30aa2381a097c07f09720eac06480eb1116098418c823d02ce04bc117419b866607c4022807f0336080c1b5836d0326065c26182d50dfe01cc130846104c60c4c18d86c103fd080e692804483370ccc022804d00fe0b540cd81c883ef0dac244833300fe12e406484b101d61b0a0f8c3ff140507260cf8a5f0c222c920cfc6090c2e299a0cbc07f025607c40644195816233520a2c2450289064e1b6836b026901ae2a8806b07c6118a0a8c3d50781051606b82ea826b13ac27c80c8824f11cc0134125863e0544193411586ea0ddc06440ad8b6a192a041c1350249017e11d805389f6194a026c04500a6013402ccb2b0c2e29b2026c04500a6016402f804c80c70b343b8405f89ea37dc03f83370aae02b40398e070106104416b819f1cea05ba02cc33105aa020c37a803b048619b403f8183015a122403780f706d61a140644053848619b403f86231e961c3c1c0837f0bfe18042e684c1082a345c064404d80a60134031811480a7013467c866d048601fc19b818300e6097c0ec89aa809b28b40228671009a014c523854b0c2e1e52029c04d015a19c402f85d10ab90136056835f066e090c67c80730fb6020c12f804d05660b3416b820d0a6e0e4402987150e060bdc0858058822b25ec30b899e815b0cdc121866d00fe3964429831d0dca130c0a2862701920a04037808280c70cdc121866d030601fc0c9405f866e090c697866d03060c0c03f835f009a01bc03480f71bea35342ff84131d02189c73a82e505522f346618d4f0da633ba026c04d010501663cb817080a719b403f895d00c60e240a2832302ce049c0ef4045808a014c30986091661011608a8059032a011402986170ce2017c19b82430cda060c03f80ad0c3a064e16e84a501ee135a08ac115008a014c30b805f80be001208ac059032a011402986130c2e04540568a42822b014c3098617008a01640ca80ad0eaa15d451d405980b204540298613008a15e4477405f80fe017c15d40d58cee1dd439d819280b3016402280530c26159c056c2950d9a0b2202cc579008b014c3048613008a2cc2025c1dd0a823ad42f58bc1169a161c2c283d10572012a022c0530c2e001406a866d00fe090c67c833700e6060c041825f040607641f981971b9a0b6c05880f100b215440568eb90a3e011202cc0530c26016456a89970eaa2aa20cbccf900fe19b419b8243030601cc12f83f303b2020c26d81c90cba0a2410286af06da10445dd832908c101660ca866d066e090c0c1825f0532020c0728203056637340b380530c2619c426f8059182e25ba02cc67100a6184c26f85d900a6184c33884df066e065402c8e91032e3c7a0c9c5150ba6123a036c24300fe01b412f40d580a6184c49781930afa03520c9c66d04860cdc0c1807f19f201cc12f81d9022a064a06ac0530cda090c19b818300fe33e4039825f07e6020c10182b305b637340788613145219c430984df0cee0cdc0c1807f00e6097c0ec820d0eea1dfc381871b03ee077c06a82f1130507de6108e5881ab1dcc3a281270092059c230813907f209b4573405381aa014c2b68af6824b049401340d580a6183406a856d15e5000e198807f03ea155c039816f028a000c06c8eb91c0e3a3c731840d0f09000e1b582c300050356029807f052e2f9c36680d506de3d042c780c903ee0cc416983a481ab186414b800500a61b3406a82c98aae19b403f824319f20cdc03981830106097c1f982db1b9a076427b81711d72149414c4297852e04544fc42bb8cda090c198818303ea01fc67c81c90aae01cc32d825f008a05c214ac29505750a5e30c800500a60a5c15dccf9048619b403f833700e6060c041825f07e6080c16d8d41099d080e3368202852f0354029829599f2090c336807f066e155c039808304be15bc0c181d907e60a640b88dcd04070a8c1528a5483070ba46fc40d58af2014e58480d500a627d40c18c5d165d060e0c18af681ab014c24b80d48327090c336807f00be07b419980730106097c16481c90cb619742e782890646080c2358143024e064a0e4c33300e6020c161824309a9035606a829501aa0724029404d856601320e4c1c90a8e15042be8a9083930cdc1218619000a01cc12f820d091e25aa06ac33700a6035430681c906f22c920e4cc1515e5035630c8005048619b417283230286014c03f8cf900e6097c1f9895c80a727cc02980d5161504561b28331069d03563068b07066e0d3c1bc8b0c80a70aec4f9807f01aa0cac55d8de10446085c08a8053165d04564928a2103ba0b947028ab31d6a160c59786950cd6315c0e48dfb088d035619b89f30576) (ReplayFast.packedGroup 6 0x1fc0fe887500a7014c0644069808a012415c800100da19ac2f08069047e00ac1bc80578ada27a2000c337009219ac022807f0002089c10c808d05d2050c190837900ae1774068c44713d1015e046802300da015c000820d00e604643bc408d808a07c402b403f8cd600ac347823f054a0982000c04500ae2f94024866b0572000432d806d00e608ec19b825f047e08f42e481f10302050c6e4836f06f208240d982bb01a200fc007845b02120234148403f823e00fc14842bb80e60aec3b6853708b6042c78f896a83671bc40d941f180fe08da0d9c2db016a03c4742400180e60cdc12f823d030208fc11d807f0f1a178c33083e500020ecc51784311bae1db422d405780da012402286710aba188402b81b3041a123c0e441b380da011402486710aba015c33585e1036607c403442bb84c61db40b74069866e01fc0c1825f00d20b420f8c23f0bc2172419b866b0bce314c726803d02da0c6401541b3808a01242f083370366050c6e483790ae227a2068c2cb00de098a02bc3370cd601fc02b82b9044e0344168814303063724124824d0ca60eac0b740d18572089c02b86290eb60cdc335807f0bbe07c406881f704720aec1648381057a1a42068c2e901a107c615c822700ae18a43ad83370cd601fc22382e903ee0aec0f882c98c5201fc12c82811a410aee124824d062e194c3b1816e8573015c31481fd066e19ac03f85e11116197406483810925046629b811880db01fc022806d0b8e01243358243066e0c340138f57075e177a036c049008a19ac121847d05520cdc03642a98b8e3d5c1d78c6480af01fc32580570c990a56064827b85ae1e82029c28100a5081e3068619140d07f61bf862b0dd507260e4860d12e507264bb8611134506fe2e485de809306fc3068b350c3201240228a6d18ce19b41218f57098612cc03f8c711cb106fe0248b3c830301fc32e82e9035e178a013c2270432009a0a3c48f1355020e05980c70a05019e7838dff0a050126022804900ce13d43b0877100fe0b9c09782d7046e19b47be81bf0486094404180c880cf01242ba8066822b19540c182d08107051c1914067808a012408a857701062ecc03341158cda3cec2e3824318da0f6463240498092011403f82370286012402281811d7619541f085e700fe08dc45d802305ce04540fe832304aa09440e441fd849209340e4c651116e118208ac1810092011403f82e707c23aec32a85e71bfa13ac27c811514050606024804500fe08dc011800f0eb607240c086f1059a088414581fd08b2194a0fec07f04ba098c18781fd040d08ee039833704c5064e4ae8a02830307240228049032601fc11b82e700e60cdc0a1811f0fb6059c4ae8d7d145e04240c089ec839301240228073066e0724166822104c508be0a28c371d7e2b620e4c23b0092011403f823702860cdc0398193052a0b9c13d81c90552059a0e4c22f03910aa607d8def140509ee024804500fe0b9c11b823b066e01cc3ed8ea1028604d413d816d02de03ec0e2889a84f70124022807f066e01cc3ed813508ae177c32a8a57140508ee022804903260cdc039807f046e050c2f385e10786372411d853704f5064e03f82d50ca6064c69242958092011403f8237001e1d6c173866d0b8e111c581424587c21544122427b8cee1dd439d8515158507260e48650828b2a6c55640d182860c8c12680fd02d9020e3ad807f06560b741128dcb0bc20bf42e480831c990126022875b01a2012466f807f066e0a5413d8d7b1be6035c1da81df004e050c08482a90a6e051433b877d0ea60014308892d16262a140ee8d8e855305ac0b6806f0c0909ee02282970ce20cdc13d862117110a5e03f82dd04fd09ee29b804900cf337c13d82970c22019a14bcabd1e4224b214ac2d51d82357c6aa41c98402357c0e4863a84f3341470a426d85820a3a122cd7b00fe177c32d85cb0659081603f85e70bc20fac16841f780fe009c16883d90bbd06ce03f85e707b206ca068c671008a337c03f857b0aba08141ec83e903be1d6c19b8027028603440fb824502da05ac037824d0c0a0a74084422f845e379a122c04501a219c42bd820507d20f6403f81df04fe042c10686210ae227c20fbc2d51d82194c0fb8d2481a3011410283e907b201fc3ad802702860cdc0ef827f0ce215ec2ae804919be178429a86551b92060c11d824f0af6337c32986710c42157424e87f1051a09e44ac861111c203444a1423b84c605bc117c2d70f2d081633880450af6157403f85e70bbe197432a8aab066e0b440c18143047e0924126816f06420714101c65309e6139c0644145944e1844506404d85aa194a024c04500fe19b479d8f7d0b8e01240a28045009a31b20a2cd7b028a3192026c04d008907fe05a81c9818a07e2033c8fd1e4228fa026cf3b0b8e0f646fa4045808a0134033812f0391079e335838103cd066e25a8325189d04be27a85571c0e3ae43c284c30c95034e30b86fc80cf04bc02280670336034c4f941f18702164c34840d386f22ffc1fa80d28393013400281b58c2e184458f412f83362c240cd8923033634ec033812f0cd619dc3be877f0ea61c6c05f412f825e287c0cdc0670c2e0014335804500fe0cdc03987db03360de452b86eb026a18a40b2843c8337013430489fa832f0ecc740846081ab15042a38a92817f))) (q (ReplayFast.packedGroup 6 0x23c02c806300e6236c0a286770eea1c0c56189ab188624ca0a2c6bf028a1c7c08b822e83df0b34149828f042a347a0c9c011042a39c20c2c023001e0b1c0db8269030a032204fc229025a129a047c09f0326016403f808f07c208dc13d8cd10fd6158c06481f9030d023e04f808f03bf15bc0bd41878ade27a20bdcc6115e9027e0c9805903be334403f8187046e1fac007857f04f6032404f817a830f064c02c8cd100fe1fac14a819300b2077c66881ef00fe08dc01184790fd61d6c13781f9030e27a20fcc2ed06fa06141ae41878a1e164c0c3856a83df13bc5f283df18661cd407285c908fd077e0ef8579011e077c4ae81ee83bf023c02c812f03be023c0c98059000207e416f807f068201cc6d68de1024237bc10b80171876098416282d7024a0df41408259164204d42c881fd88ea103426341f9811e07be72189fa83bf023c0ef81ef03e32f144ab41ef8c12079e06a8b0e83bf023c049c15f091e024c0e5cab116121cdc49140938c12174c04941b58cee1dd439d85151539064e0c981b48387197417082e3035e177a0dac059011e06d427a8a2b0e62130c27a8520836b01640e18245011e06d20b6c34102d9070e0e181c99586151c58c41c3811e19dc3ba873b036a2b0c28a851712660f0c08b8dcb135506d659a86091655044e4c9897e820f0b541318261005a0abc3264105820e072c07dced705f5023e02c800100fe03ec04781130209023e04781939ab6280a08fc07f0c021944120813481f701fc20e8193011f01fc20e811f011e01640008a03068201fc16f8de11b5a06cc6f780fb0c4e090464b81d882db01cc098855102e205b40e181f883670b7c6f08125184e37ba092c2df1bc23a841aa411f811e01644d7833d0f32071416a807f00e6109c1308241026a0494064408f82be016408f807f1efa083420e88bb011e123c561853d1229023e02c811f1efa083479d83c300fe107445d82f1011e2b0a08fc07f083a047a0c8cd3b1611047e2e8815f023e242408f8059000201fc0d986230e1e3d2c1af81d3032204140da82f117ae2ac20dac7030e2a28447058aa683672b0c08fc11f02bd060e1a38f2a823f0164000807f030606cc311870f1e960d7c0e98191020a06d408f848e836b151c48e411f823e084447141b39266060e03f841d1886045c0c18a8b14c504163878f4b03a613d408285ac832301fc16a8371026a19420c1c57b00fe1074561807f083a24cc0af8c43022e1c2438587410efe060c1e1851a8307016427781831c623a94233418389de128c2b88deb0b71016602c8004830320cc10e82cd14fe0d0412d405980b201fc0c08163844a178432e827e812719dc3ba873b0a2a2ae202cc0050126016430881478ade2bea049c0930009034e136828a8127016430c86111662051c02c80930af2184430b816301a61a2455741638c22185c344899881a71a242a486110c2e3c844904093828e024c069409981320a4c04a8c52812706042bf82cd0442024c6aa40d3828e016434480d2828f001402c8611028e152455c414782be058c2bc81830c22051a0c1c61100b2299478f41638c22058c02c895d01a6333c55c4163800a016430881630a92277a0c0c6110c2e016458f416380b206d44b58611091e19dc10687750bce1cec1e18515028f016455c40d38c22185c4908aaf01a61cdc4cc41258c4a194202cc005024a15d402c4125828e39a409286190302049430c8b15024a060c0a380590b8e0f9c30c816312ba19dc4978a29150e1df40ee87531b1d060e0b181250c320a0c59e41818a86152c56a4163824a18644ff4147824a185c30c8b2682871c842cd8c01086e3022095cd9517e610cc6b8405380fe014a092c07f083a174402c411f9e361c6c50f8b091c16248a089c07f0cd221d4311870f1e960dcc1b8812b02c61942068c56f15e901b6000807f083a271a02cc059147201b402c8619157d0166002811300b2089402c854901a1044e002806d0c32044c30c806d023315cc57f40fd841a03f2089c15f0a92023207ec3c308f903462ce847c814b057c046cf1f022e24ba036cbb300b23df4112805900fe10747be820d028d016602c843a80d30e7422f82b517ed016602c804980fe1072022c385135e07a41c686271d81009e0ac815d074100060228001009201fc0368d7b044e086406b866b004e077c034406d808a01242f08337000208140a18dc906f227a42b7800080d30ed40a18dfd02120e041bc856f0afa0642000c045052e000201fc0b505b5000e089825c800301b4024866b008a01fc19b800103ce01a410c808d01a201cc2ab8003007e0dfc1bc80d91d72381c2ee81af07ae22dc73180fd014a3642068c045009200040348577044e19ac0688e7f05ca015a068c06d00020114024808d00d215dc113820d066e19ac03f811906be0dbc09280d105a2050c0c1824d023d0346092804500d20124000808d00da089c2bb811906de0de41bf835f043219ac03f8181062a03420c0c0450092023410c8227041a079c19b866b00fe047c037824d01920a742c6868d1df612fc1e081831bbd047e0e4816702da075c0f785371d52047c10388f3022e284a092c06900920004046806d041a042c5d9811f85ea072208cc3370cd601fc348802b007e162c72b84bd047e049414487010782077a046c1e70cd6) (q (ReplayFast.packedGroup 6 0x2459580bd13e50026001800900560d043098b09143e07745ba89f301262e22025c003125e000c55f80030056012c051cb3d017a27fa025c05900e60d04001841f13fe2c9c4698b1514522b9c02a804b12b501ae111812d1d8500ae015815e809301243068738805700ac2ba802e805701ac052860d15721834017802b00b2350c0518928814b00bc02c80030056350c05280a3125d02960018abe81470f0c60840958ada2bfa035c06b005e00ac04a8b6301cd025602c8d4307863044073406b80d639a402c8ba5011e028c017802b0aae381c1db809517322d7436c8b94812b04d4017408f844e2d22035c0d30c2603dc0358911120901ae069861300b200ac0178d4307863044558402f82be0254035860d028e00bc02c88bb012900be02c80950056023c1ee802e811f023c03586130321023e035861300fe03640478b2b13e60d1c33481ad18f9023e02c808f091d02560af806b0c1a025455c89290e6e2c3a04ac0a5016a02545d48aa6816b171c02c807f091e3c7c33b8f1b041a17d43ba877d0e3611f45a485f30cd21cec3a983c307ae369c28a81b50cc22a9c48481c1017e2842052c06b0c26000c00480cc80d70294001806a811b2c2c3048b10805f154475c402b805e15d4015404992561824492402f805e00ac024860d028d0126001806b005500be017857b005500be0af8059005600bc024861311760642035c56f15fd01260178003016900be015805900d600bc3098003009219a403f80d9023e27ca017c0490cd200ba035c3e10d4a11f2017c0030092132403f812300d500ae0af8059005613b409c802f02a20294306891b0a8e241a017c139005e02343068928811b000c046890a8273016401584ed02720544052860d03cd054602c84ed00062e94004413980b200ac276802f014a183409c402f80b200ac2768ba5005d00ae0af802b028a00ac2b68a9d0eaa2b2a0a2c56d122d04e67908ab8826b3c7c07ec11701cf15b454e402b82be03f4015822d154d00ae07e80d300560c9407389090c1a0164247820d157229d44a6847d0112115c5ae40fd9756034c79080e70c1a19dc3ba873b1252123c07e851481cf03dc069409d8f160272052c0030a160272024c5d1135624cc561875515d500ae02480e70055012602c80a509d200ac27b807f00920adc34e40a580560294073c6f101ce1b5a052c1350af6029209ac13500560124309800300fe27cc1428669023d04d6052857b00062c9c3048049166200ac001807f0cd2048e4ff811f81060da46358141096e3c1c1d140f78c260332052c00300120294309860d0056132402480cd1322266433480f6822712dc25c840881ef32642c18c6b12d1033678f88871561029600180090149023e1068182805700ac2ba8059011e2c8c01580cd0c260342047c02b00b2023c06686130322036630986770efa2c2450f892315021d4c0ee8892819b000c264806b016b2c542a08ae680d7000c33b877d14522c544978753176900ae02c802b09da2c8c066402b80d6000c02c800100fe03dc73486f10f1a08840738655016a0afc749811301b200ac0e9868c82273a4c32a80031e0e12dc34640f7819a034c06bc61301ab15b457a40d3814a000c3c540cd80060024017c0a50c26072c01740a5800602760528abe80d701ac02c8b23009101ae03580590092023e1f086f080d701ac02c80010092088437880e7011e02d415f809c816b0a3453f8bfa811f016404784e909ee01243c6865b0de20ec4073821b00fe06bc1108185052216d41a9856b1605023e02480590de201ac07383d707ca088410d8003000201fc041824717f63c1c062838b011e02761058290811f0bbc2c0406d82e203e40b7406b9cd201260018b3d0c262caa004c50b0c2607c2001c0030afa000c04780090d12077a004c0030af6023c1668653000615f4004808f00b213e402482c1059a07bc3264049859a07e2004c08f00b213e416680030092087416f86490526002404e4049800615f403f80590006023c27c82cd0326012410f84eb01a601ac0d382691cea04d40e981fb01ae15441538123076a03dc207815080d7087c06b818507e603dc20783d5078215bc6794049859a0a4c5fd809d00d617e43264003811e0164416808f000612440478059000201b405a804880db0b34734822100d9012604782cd0ca6000c2b9804902f501b65fd8a7f05150126047804900da016403181c8812b151c116406d80da0124501406d80b213ac047800300da0b3403f80c90c4e0904134811f0dca2fec207835b02fe0fca036c08f00b2000c04a80cd039e074c0e281fb00da083406a81eb050e140408582f502bd035603f865f0cba06e420783c107fa116422b824b02dd01b6066835f011e0b3402c800117f608c402486770eea1dcc39d870d060e01b44de89bf119e26da066c00302fa01640478063009217a42758095059a00041ab81b70cbe197420783fd046215cc23d859507820f0c22c845701aa0a4c12580cd17e903560d581d5027219dc3ba87730e761c3418585151371025604a8b6c816b02c405a84f902c9024e0ac8dac80070004047807f00b21a240a2841d105a000c031809303e2182408980d515a214cc3aa8aa480070b3400188328127023c02c8689028a01fc20e8063012507e63f78bfa800729fc10e8002828b) (ReplayFast.packedGroup 6 0x15c00086750efe1c6c3ba8ee7127e23b44f781dd072e0d0413b8b75170208041384057800219d43ba804f8002032c773404b805225744f98033000219d43ba805b1dcd00d604a89dc8067000433a87750e0600a40af80350066000433a87750e063c644718c43129a15bc4a740358ae62bd40008c5e8067248c62180d11561002e50f8033139204645088001142a14f4618800b1b8d00ce014894100023c640af4029805215dc01a80cd04ea013c02580d311da27bc00086750efe1c6c3be87530eea1cec36f81dd1d3e0e5c723836306c2278440d85470b623ad406f81bd09521acc05586dd13c6151c0ee85b10bd62154019810f01e9013e4e4804b80aa00d601485770002012c33a877f0e361dd436f815f1c6e08346068029006a15ec0278117154e382c220835f056627841498087012e3a740b9835701f606da027c0cd0052057c01a857b121224742a380010cea1dd439d8e37041a19c428a83c30bca171c2e4892912262c8c057855d083210045c9404b8052057c066804a806b0334014857b0aee057c000804f0cea1dcc38680510efe1c6c3ba86df1c6e303401a820d00ae043408b887315622a9c1078e0b08820d7c1b182b313c20a4c04380971d3a05cc0db83a90d361b6c0bc405791da000433a815f1246242448e8c0d022238dc10787bb0ee61c3402880350a8e1ee400086750eea1cec24082750a2a3cf448b83c711ee1a6434d80730d561adc36d86fb0e5a0194048817704ce11b45a58b41168e2d4413580970316049a027c15f00970004478857b08ca2842014c0cd0052000433a87750e76012c06980bf009e000433a87750e76016402b822b013e129c085812101260f0c28d80e680b301644f080d913dd016611580010cea1dd439d809f094e3784085812102ba055c04983c30a360162027c22b11da129c085804e817f000433a87750096034c39d80bf150229d44ee8ee7041a129c085885514f102fe00086750eea012c069875900aa02564f08f2313e501665538a9503ba15045bc404b8096016405f80010cea1dd4381809502bd02fe06681450095025662180e680b315d4025c04b019a057c01480010cea1dd4381809500b2027647f8c4314e9016600086750eea1c0c0af877d0ea601646218aa7152a07742208541112616c415984bb0139016600086750eea1cec02c80bf1211025609880290002057c71b820d0cea1dd438182f30216012c07680cd0efa1d4c04a8d2703ba035a076c55107c2179432d852681af2fac6c780048097033401480010cea1dd4381815f05e638dc01a87730e1a01443bf871b0efa1d4c3ac812d009620bc6218873154e2ac454a81dd1c161754107854101da16ac2d883610b0a035c53a404b80b2012a096c12d026315bc53d412d82be02542b780010cea1dd4381882f05e638dc01a87730e1a01443bf871b0efa1d4c3ac8acb15e22bd4452854101da07747058c5b0baa083c2d883610b0a035e1e28132812b15bc48b4029805204c404a8a11142a000429e8eef01ad048e50d88f10e6e048a014c12d141e287c0008a150aea00a2098c0cd11e2057c0008c0d022e048a096ca0f143e000450d81890247284408cc56f142d03362bf80cc82070f2400240cd8af2040c06680010cea1dd439d811915a614f405f4119800219d43ba873b0a8e036408c815e81b3151c00086750eea1cec06c80d713c5047e33a87750e76046665a8e36819b040c2b980cc820715f42b98a9c805300a450840fb8cba294a07bce8d01f50256098809481af08ac06b851481eb05e474e40ed86c604ec18440d790aa0f0c08580d70bc90366115809f094e042c09088390786024a06bc65d1d89034e09883411e61012e0258922819b00045788af5031229ea05fced50de1028e150824680330b7c00c401d803a028a05ac5fd083902c618a8102814700441a840959e6608ca049cf33070502366b78d770842360202cc5330a8e2402027c90910aa244a025c00111fe013c48440498782195c30140458c5a117a017c0b905aa26bc1a0894b008a188c7a5837102821942015c56f138100261a081e301ad000e1a08b8d00030004309800301a2000c000861315ea0a1406a85730011000e02c802b117600ac0018049005e057c0258e6912ba278c2a089ee8097171c394848e809300ac2e380030f1e024c02c807f12ba27844f78225038633d417f83c3021603d2015c0010c1a000c066802f0ae62bea001c0cd01a5000600080030231000604a8059000200ac05f80490096154409883db00e60d040b68ecd02e202c407680ef02ea05241308e0705c617da024c02b012a01640008073068201242a8813107b605b40b880b301da0e52024c02b017e000c1a0805900e6012404a808d00021f742a380a3016a07745e082b3072a08045ba40d784ca008400b40a38006028c01540bf80fe016405f802a812b0254069c579005502562bc80cd00b2155c00185750682024c04a87871711033602c807f017f08940e1834105f101b60fa80c1067e01cc03640b594421824512409595be182457140698cd22f9c034409380560164049809480db05bc0368510812b002406b8003012a002200cc341003236b2052c34103ea03041cc81cf1d61002601580590012024e2e3807f0682023c67a84cb07ae078a004c04b0c26248c015804b0c26)))) (q (q (ReplayFast.packedGroup 6 0x10e1f680050c42157427e8042812f17c41cd40958a862b32049cb4516420246061826f03d50236063824681070d040134043808601146d040718aa61a0a036c00b1401009e50182df1dbe009a024c0c717bd00fe03882d7072900ce2e68048804f00cc501885100320154004803f00460b7c2b88026807f030c0d9403380660024775803e809f024c21780831b4a10a46cf40339406214400c80251b5a015416f80090066013c33e8f6f0cca056c036404f9406214400c82df011a013c1dc8094809f00cc04680731406214400c802500aa0b7c004804f00db30ec13082c50365013e501803300120154027806d0c010236501803310a2006416f808d012e280c6818e0507da36b404d815b0122001431080928123280c03780550012024427f4093812606ea04dca031a0638141f6855d010f021c00240978cde3a02046cde110a20064702805500121574027808d082606cc05984ff1bed02363008be9049a09e46828398809f189c0d94033940601546d68d031c0a0024019804f17b6023420d8091818e06ca046cbdb09fa02440ad84fd07da0014046842f01270ef46d0842b1b35020e21a84231b61013e50188510032009416f803318760154004804f010613f4039826101e20b6a027ca0310a2006416f80331c0a340c02780730cde065a027c55d0a8a1902019ca031a0638146d6885100320b7c0278bdb0cca1a041f684fd1d02056c019406d848206ca035c4370009013e004803e808b01140278ab480cf088c782405983fe03bc652405784c6028c12f404f87920f34541404587960f3453b40358ad600d461585fa807f002c59f402f80162812015c0c7007d009e0c786388013025c0a5802b00da00ac0398057012e02f4017806b01720024015842707b60cf4049821d0136009c1e980450cb219a417d804f018e0162027c2b7073e0b0c0274045873a117c1b88373022611c4251402780560f6c04b80bd084e01ac0048025067a160421880a70cb219a417d8027018a03dc0224027884e01cc03382b7004e3292053c39d08be04140224093812e00ac19e8de90cbe196432e839d08be0414206804501261602022c59100890166062847100b1013e15b80c9009e0e840e3869280db155c03640a5853e029c1304097800600ac5df8b3e80b30f4c02c402f805601cc19e802f020d00a60148a8880b3076c02c84a2812b103c1dd8d7e81270f4c23883c080532b045998029165102461f68032810f30142cc8ca3010d016e2438485191d015e0f6812900ad00ae1ed802a80b303940d4404389a62a345628d61163500ce0488004805700ac19f805900860cfc1298033074e0e7c0378e131b5a07a405c805b0ca20ac412c838c80b70eac7604059867e00ac3e4802b067e1b1416a821700b2024c0a5836514050166362833f05aa098415689af03d2109c05c80c90c4a193202bc33f012a0e82022c4750ad5010e18081551d6500d624a886a805700ac19f8043006a3c94129830102b6016c02b8b3e806b00ac021833f006a1574035806f00b237a418080b902aa00241d083a70546093c02b80451b0e2cec535860f1665016601580350086157411287111739010e19f86830cfa056c32c8ee2805700ac02c8003008500ae19e802b012e378404fc0031401025e01a802b0aba0894388809680570cf47af867d1e520cd42f7865905f23b8c10b810b01260acc536802b1679025e19e8d8680af0cfc04f83011cee37840aa809702b6000433882c31b0e1884060805b00ae0e3204fc33f000219c41298f250b49027642882df088d015e02b81d3095a0632022c6590dca0ff402284130c6d025e07483a6812b0bec058816681270984614839e8123050c10940878b32326a032c12b00c901a62978d7880cb2fe46c0842d1aed016e19f8f2501820a8c0fa814b06e6029412982f90cb202e403488a70b1a1714749868c80b30cfc792833b0ab219fc12980a480af031c71c4051833233b2027c2a50c69012e6bc8d350bda3632021ca01017a2cfa01ac035148228e429c8a4e806b00d43b7853b15a500d634f8aa6805700ac30a860f163d00ce0aa8f0c805700ac5698aa702362c22015c4d90c8e1dac39d802b1dd22b0c05e89e080572a5479f8adc8053181c1e7400b8066002c01580291016058a015c00b13862714014802b1376151c00086790eea013c4d84029801600a447489c302be1cdc01589ba8067002c71a4029801615cc4e0400b8006057c0008c0d0052002c01980fd028900ce2ba800a805315e4005c029001600cc40f8162806700a4681800a8053000433a87750e0600a40af800b0e760bc410689ef006601644f04033830e00a6014800b02be000433a87750e060bc4106895d02461dcc38680510efe1c6c3be87530dbe00cc025804300ae20bc6218873154e382c220803517ca0d8c0bc8bb10dba316c54a858519ad015e02b800a80b3151c6554043800219d43ba870302be0274021805782be000448e89090a8e047a025c0010cea1dd4381815f0052002c178820d12ba00cc2bd856f122e29ec021c0890bce010c5af4035888209f474e403392a2238c4a787370ade2532005c00b01aa00cc0058057000219d43ba875913d215bc2bb8034801700cc00580010cea1dfc38d87750dbe00a4025805912462c240ee839306be27cc1a0819e80b3) (q (ReplayFast.packedGroup 6 0x2d6c5b780e30c09017e63b88d680a700fc3dc404d91ae010402986e105b2000c026803f0f621f9c621886880a7000c026803f00f201dc3d887e71d4621a2026c027007a01e403b804d00a615bc4148ea3022e110a029c04d00be235c029803d00f201f474f81dd0dc21b8c16c871905e20e5c1c9820d05660d7c34b82930ac2157c2718ce880bf15b4026807900ee018438486e31d46017a030c56d1886017e2b78aa680a7013401e883700a615b445f40539d3e1b8416c8c430ade2202026c56f007e1f1c2b687b311ae01f403b87ab0ae21e9c3d780530ab61e8c66983c909a20132029cf4d11ad00fe46b8579069a15cc01f8dd3116100fe2be857300fa156c2bf889f10d221042458858807b00f401f80518ab23b8201fc03d0ada22aa01ec03d115601d41a588b1075a206201ec07900ee00f401f8ee1000601440af855b0aa622244228aa70ae615c43d9885b1d46380c6694051800601442b987c680a315bc2b887fd11023b8429b807900ee045c75186e10e7a1474774855b0206215a026c733091900fe46f803d807a387c0018899007e15cc3e0403f8fee01e403b856f034621ea01ece1f117900ee0598e4e804b106420d8025011900e64968117157900ce3058004805f3b3c28a40138d1208842be8012805b105c6a581be80530d345c6401f8cca19f47338f3b027a114c1d78c6880271a24166809d0131003e3078004800315b4000400d867200b2000c0010ab2002e00c8b008003002c00d86550cf6002c00d8029005e004c32a865d001a003c00885750af200042bb801f0032179c726816902e20cdc0a480330d120242019c5110d22281200fc2270015006e6d985e08017002c2ef8577005200342ba802f07de007c5d78c5300be15e42e28001000608847b78825008e0aac0b4817102021be419b864d1cca0d64036400b8aee15d40178c53000217242e385dd0112021a000c02f0aee00042f085e70cba195401e85751cfd0006129875b04420aac2bb803904aa3bac126800d0af211a4019801b02d604045be8883126200040058d511aae315461283030115006e017803b04a6194c00182551dd600342ba8579044211a42bb8039049a0a6433180470c66006c79d85df011204540058b3312622df401f85ed03360144685403f99e2026c688403384a616f4329402f8052003460d40298eb600cc515877109ea00a4031827b098a0a94155803f0c763df479d8555011e092412883d7009a02dc0e681d3010a024c017403f806602d40974033806616342c787eb00a500ce66f804d006600fa026c07f0176167a01fc061015900ce2bb803f0b66000c0068f7d1e76399c041800b11b201fc0e880330aea011c0b54033800609542ba8032807f013416a8e5503a600fa051c021053d01fe6a08e5501b500362df800d0b7601fc1c3400d8b820034325402d805a0abc611404b96fa102c02540a18e4a35a204fc42b000901a6219800480b710e4002404f888a0012021cd8b00d23322006c003003200340218653008b094434140438ada26342ba805b0ada15dc0218a9f14fa0f245254043801a15b42bc8575153e246408b80430e86146a021c20d1e89003602d856d0aea15dc0068ed10bce314c7be8781008900367b785790aee171432982cd0142016c2ba83ed0ada010c2618477001a06341404045807a07945254043809e179c4bc8a5d146623ec4a480450085016e2b685c503e6063400c87711ede0b1470384c3115a0322006c00d00361f0c43087f910fa04dc08b805a813b194c2f384571da1026e0cc8c54812f3b846758161020d024e0dc835c81131cbc73e864a810b04fc07f80da810719b479d8243055101ce0d08d4b0bbd01c6493899f022e2ada033c931022e2b02032c00518b2185462640618186031431d4059842212ba02ac6630831010e10880891881001e182800680830d3403840078536001a01fc347062100ce0238168803300640008337171900a616a8770804f000c0af4019801600041a38b8c802f127c717400981e213fa001c00300c2214416f8009065619b4121872b1c261d1c07c82170472005c0428e810065002604180030cd2018416f88510682015400c8cf700ce36b401285cd013a024a001c009065e000a004c00306861c4c04140038006027c0048b3f06562aec68d4009804e0604004809f0106009c2b8857f05be21440148093004a0062014c2df10a236b4253821704a202443f58202804f009c04f82df000600a401f834105f60be4085820d16522b045998b3b15d22c5c2508b4f1dd100fe2bb80088053382404f40279a06027a004c06105be33dc004401580ca0012004c3410012009c00183be80130d04389809b01460d0403082df1dba37840208225042e36b442880030012346c6f780911876062c0ec80290ada010c02c837b012e01cc01f8014812f0fb402286211ad901660308851068236b4051809b1bc2085c16f8edd0122346c61d8def031607640048003044a0104014856d0086049405380b3002a01cc1f680051cae343c02740438aba36fc14085910c5213ac0fe402981c2010c0398059021614dc0ac8029012d01661cc80590029025e49a8a8d012e2582053c1250c561a4a051c34100c2378416f8edd042e024c6d6409b9c1201861a0809b004e0ce404f4045808a018204dcd13013d) (ReplayFast.packedGroup 6 0x6c1ca400580fa00f402880890002010401389bf15b22bbc015805101120004020800f008e2e1c3ad803b000a091c3cf40518112014c0288b2b006700cc5c640538056009a028c08900fa2cd200dc0f1003501266b78d6b00d22fba020c029004d007658980471671005e00b8047003900c603d83f68013086402f4005800a01da000c001001100b600280488057156c00440298ab20022013c683001100760028a188037001416d4017800a2892008c55300110036015800580120d240048bbf00fe00340048ee100ea022429b8011000a006c00e802d002d007603a808915b2019457040178a2a005c39f401b80ea02140448b1300ca2c9200bc7270e96159403680471619001600480111dc200140ac816103ae010404280890052009c29b8091126e2cbc538801318c61b3c0d28211002e2d0a008c0090082022401480271dc214dc70e865501060f0c0088059126d004600480850106352c1e18ee1000a056403a80890022006c5898ad9001e011464e4011801200140eb80271dc214dc02385c300210016002801d005b004c1e1808901062caa002c005003b01fc006c089158500160028041011200a40068937002302240148047122a0024042808900523b8429b8079125900360048053041a00c40168061010a00a40b3801100ad00160048ee500c201fc03a8085011200a40138ee10a6e006c553891f001a001401880510d9e083402b801d010d01460428029000601fc1e1806b00b6013c02a8bc6800b3b940068061010a00a400280510022015c106805d0786020a02ec009011200a403a891f00fe2a9c029c0271dc214dc367400d8012022403a807f154e01040428ee10a6e0032028c167005b00240308ee50cfa19647788089011e0d5c1b3802d074d0016002804180120184020400d801a0142002c00900ba3b9403a80851dc214dc033873f00c61c9c0288ad51622014c02283c30009019e004807500fe2a9c00d8ee10a6e145a031c009011201d403f8aa7010a3b8429b873f0e4e2c4c007806300ce0f0c009804501062b3a02cc7290d9d014e00480810cf901460048075011200a40138ee10a6e01fc553891f161601644a9400d96262c34009800c806300c402880090036011c675809080a300240188ee102b602146458053013e32046a58c82806300240378ee102a6056c03a8085006212d467583a71ba2093c139804b007a101403f8085011200a401c8026806300240148ee51c623b840a9815b010a022429b838f190a34346608c5101e606c40ce8031019e078437486e70d921b4435a811d1b5613342408103125a014403c8091811200a4013807f158e045c49b401b80360224014802700fe2a9c08b891e811f0224501408d9772320c0348c8a811719f40044011800601fc00840898e260022008c011004204da043c0090fe619f202fc01d176d0146004805105aa017c0378d54810b101c004408380123874040c6550bbd01d6028800880cb004c032405f80120ce402f4061866a002202fc009080e01d2027c05f009e01ac04f8c0080bf017c6038061181d017e02d805f1b3d01fe617800880fb3ca4004407b8186384203cc515046a01b6022800f00d9014e0358053190a12d464140779ab2012428240758692041a002c44b000901b6224800480cf11340024063889e0012030c4210009017e216800480a71094002404789b20012022c4010009002e2b5800a80830d1c2038096806f0ce400440359ebe002200cc34d0013006401a80190006057c014803700122b0201bc0191a4500d600d8b16805b3bc40588511039e028c05440298ae6002a00fc5710015006e2b6800a80270f34002400d806e1452004cae900ce1da2000cf5f001a00040048885032a3a1c06d400999660034062801f000200242b8859480131cc400084ff001236e2006ccb3002615c4006802904a219f432a85df0cae006c009833905ae0b5400180010ade00d42b98ef10c0a011c0b34029801a006c3ad82c50672007c123834d04bd006e12982571cf21782009cf5d0cb2003416a83391ebe006c4b1838500261d6c048401b9ebe1d6c006800300260114020834d1eba196432a801b0bc2177c129805302ce00a4016857f0c6602941ae40539eba19647af83391de20d5c0144045801a0b5416b80450eb60b1419c801f048e371412882271ebe004c000814f02b2014c0ff8d5b005300a44eb40538eb619f432c865700020204398810903ee13fa022c0451da100b60098d5b008d00360068f6f0ca611740758f5d0002355432a849b0bbd00367b7800d0ca6115432684b908a23cec016400d91420d34130800d04c500d601a87830ad500f601e8f5f15c900f600c8b32805f00f42d3400b805e3d7c005402f80322c147b78019160a00a42ad8a4c80530064582802900322c141a6802f15f2182c02f402f80322c14029802e80bf3ca457e402f869a000c4c780410cfa2a8432a85df0bc20f0c106802e80a714dc04a8f6f1609013621f8004807f36242f68d74807b006401e803f11ae3d7c41b403f809a00fc02980030f95014e029804d007e017c3e88e9f0dc20b6446b834d18861f3420187d4807f000c46b803f1ebe1ff201fc8d7069a017c029803f00823dbc33e807b154e14dc32a861f1a1222d201fc05303ba235c1a6805f007e00f403c807716ea))) (q (ReplayFast.packedGroup 3 0x44015800d01861d7c1238b870012208c027400d800a054c01340078832106c01180c502910016029807d00a201cc006802700a2006c0b0824d04a600140208b7d001e2e1c00f84a9002e007402280a1197e0374003802e803b010402880010112007200bc01f0b06006c006824d041a0014020805100020224001835f005a37940258043002e057c59c863f1c59007e028801b001a093404480010082007c018804b0039007e00d800d049a2df402880890002010401f801c801f000400f84fc801b003400a80510036088400080410076003a006c05100360884000802508360034130401b80a2178432a808a801f) (q (ReplayFast.packedGroup 2 0x2340088001006a000c5708b2500e201140058d7717e20134024400b804e002400880010afe0fb2004c005004e00ac014800f0ebe05d40448e8700760024778800d04c203c41a2800a801f0014013802b00fa001c0068014801301f40138005005200ac006802500120524010824700760052004c0270052) (ReplayFast.packedGroup 1 0xc8037004e00ac0008033000200140138153029a01f4003808d002200d400189a5157a00e4009800b009100060048005004e054c0a6807d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22964 : (runProg 6 (evenMask 217) (s22964,get4 s22964 0) p22964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6663 := (m.poolC false [36, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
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
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s22964 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5582 u29 29) u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z6856,Z1773,Z1773⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4587 u63 63),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5739 u53 53) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,(R Z7129 u28 28),Z1924,Z1924⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u65 Z424 65),(R Z5012 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z5833 u45 45) u53 53) u117 117),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2079,Z7416,Z2079,Z2079⟩,Z3550⟩,⟨⟨Z632,(R (R Z5378 u53 53) u117 117),Z632,Z632⟩,⟨Z1598,(R u61 (R Z6455 u28 28) 61),Z1598,Z1598⟩,⟨(R u110 Z2396 110),(R (R Z7761 u28 28) u116 116),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4414 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5640,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,(R Z6883 u116 116),Z1819,Z1819⟩,(R Z2850 u63 63)⟩,⟨⟨Z297,(R Z4626 u45 45),Z297,Z297⟩,⟨(R u71 Z1161 71),(R (R Z5767 u45 45) u63 63),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u110 Z1968 110),(R Z7161 u116 116),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3333⟩,⟨⟨(R u76 Z469 76),Z5042,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1390,Z5854,Z1390,Z1390⟩,⟨(R u110 Z2173 110),Z7518,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3644⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5408 u53 53) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6715,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2454,Z7808,Z2454,Z2454⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4483 u45 45),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1835,Z6951,Z1835,Z1835⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z329 71),Z4674,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R (R Z5784 u53 53) u117 117),Z1212,Z1212⟩,⟨(R u71 Z2021 71),(R Z7252 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386⟩,⟨⟨(R Z518 u12 12),(R (R Z5243 u53 53) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R u61 Z5955 61),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2248,(R Z7616 u116 116),Z2248,Z2248⟩,Z3713⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5484 u45 45) u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z6743,Z1706,Z1706⟩,⟨(R u110 Z2495 110),(R Z7849 u116 116),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z4115⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4548,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5698 u53 53) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1867 u116 116),(R Z7020 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z361 71),Z4925,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R (R Z5806 u63 63) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2053,(R Z7288 u116 116),Z2053,Z2053⟩,Z3454⟩,⟨⟨(R u76 Z590 76),Z5310,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1558,(R u61 Z6115 61),Z1558,Z1558⟩,⟨(R u110 Z2325 110),(R Z7725 u116 116),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3783⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5547 u29 29) u53 53) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1752,Z6788,Z1752,Z1752⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4346,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5594 u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z6864,Z1790,Z1790⟩,Z2668⟩,⟨⟨Z267,(R Z4595 u107 107),Z267,Z267⟩,⟨Z1114,(R (R Z5748 u53 53) u117 117),Z1114,Z1114⟩,⟨Z1937,(R Z7134 u28 28),Z1937,Z1937⟩,Z3256⟩,⟨⟨Z436,(R (R Z5017 u53 53) u117 117),Z436,Z436⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5839 u53 53) u117 117),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2117 121),(R Z7442 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3569⟩,⟨⟨Z641,(R (R Z5389 u63 63) u107 107),Z641,Z641⟩,⟨Z1603,(R u61 (R Z6555 u28 28) 61),Z1603,Z1603⟩,⟨(R Z2426 u63 63),(R (R Z7766 u28 28) u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3899⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4431,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R (R Z5647 u53 53) u117 117),Z907,Z907⟩,⟨Z1823,Z6896,Z1823,Z1823⟩,Z2859⟩,⟨⟨(R u7 Z316 7),(R Z4642 u45 45),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5771,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R Z7170 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3351⟩,⟨⟨(R u76 Z478 76),(R (R Z5047 u53 53) u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1421,(R (R Z5858 u53 53) u117 117),Z1421,Z1421⟩,⟨Z2194,(R Z7588 u28 28),Z2194,Z2194⟩,Z3661⟩,⟨⟨Z689,(R (R Z5413 u53 53) u117 117),Z689,Z689⟩,⟨Z1659,Z6725,Z1659,Z1659⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7813 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4494,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5683 u45 45) u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1839,Z6968,Z1839,Z1839⟩,Z2914⟩,⟨⟨(R u71 Z333 71),(R Z4691 u63 63),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),(R Z5788 u63 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2030,(R Z7256 u28 28),Z2030,Z2030⟩,Z3415⟩,⟨⟨(R Z545 u107 107),Z5256,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1438 84),(R u61 Z5971 61),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2256,(R Z7628 u116 116),Z2256,Z2256⟩,Z3722⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5517 u29 29) u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z6749,Z1723,Z1723⟩,(R u121 Z2541 121),(R Z4120 u63 63)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4559 u45 45),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1051,(R (R Z5702 u53 53) u117 117),Z1051,Z1051⟩,⟨Z1871,Z7030,Z1871,Z1871⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4962 u53 53) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,Z7301,Z2061,Z2061⟩,Z3471⟩,⟨⟨(R u76 Z594 76),(R Z5334 u29 29),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1583,(R u61 Z6219 61),Z1583,Z1583⟩,⟨Z2336,(R (R Z7739 u28 28) u116 116),Z2336,Z2336⟩,Z3825⟩,⟨⟨(R u76 Z790 76),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1757,Z6813,Z1757,Z1757⟩,Z2613,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4366 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z5613 u53 53) u117 117),Z882,Z882⟩,⟨Z1797,Z6869,Z1797,Z1797⟩,Z2674⟩,⟨⟨Z272,(R (R (R Z4606 u53 53) u107 107) u117 117),Z272,Z272⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5755 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7147,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z450,(R Z5023 u107 107),Z450,Z450⟩,⟨Z1374,Z5844,Z1374,Z1374⟩,⟨(R Z2131 u107 107),(R (R Z7451 u28 28) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3613⟩,⟨⟨Z649,Z5397,Z649,Z649⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u61 Z6599 61),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z7777,Z2441,Z2441⟩,(R Z3943 u45 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4454 u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R Z5659 u53 53) u117 117),Z917,Z917⟩,⟨Z1827,(R Z6915 u116 116),Z1827,Z1827⟩,(R Z2872 u117 117)⟩,⟨⟨(R u71 Z320 71),(R (R Z4647 u45 45) u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z5775 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z7195,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3357⟩,⟨⟨(R u76 Z482 76),(R (R Z5052 u53 53) u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1425 84),(R (R Z5863 u53 53) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z7594 u28 28),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3674⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5427 u29 29) u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z6730,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7825 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z4091 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4506,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z5690,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1845,(R Z6996 u28 28),Z1845,Z1845⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R Z4710 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,(R Z5797 u107 107),Z1224,Z1224⟩,⟨Z2041,Z7268,Z2041,Z2041⟩,Z3425⟩,⟨⟨(R u76 Z580 76),(R (R Z5294 u53 53) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1485,(R u61 Z6007 61),Z1485,Z1485⟩,⟨(R u76 Z2283 76),(R (R Z7650 u28 28) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3760⟩,⟨⟨(R u71 Z749 71),(R Z5527 u29 29),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,Z6758,Z1732,Z1732⟩,Z2560,Z4227⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4570,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1073 u117 117),(R Z5706 u63 63),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1898,(R Z7051 u116 116),Z1898,Z1898⟩,Z3071⟩,⟨⟨(R u71 Z370 71),(R (R Z4987 u53 53) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R Z5819 u45 45) u53 53) u117 117),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2069,(R (R Z7360 u28 28) u116 116),Z2069,Z2069⟩,Z3498⟩,⟨⟨(R u76 Z598 76),(R Z5354 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1588,(R u61 Z6279 61),Z1588,Z1588⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7749 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3854⟩,⟨⟨(R u76 Z801 76),(R Z5572 u29 29),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1761,(R Z6841 u28 28),Z1761,Z1761⟩,(R (R Z2634 u49 49) u59 59),(R (R Z4299 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4391 u29 29) u45 45),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),Z5633,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1815 u107 107),(R Z6876 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2683⟩,⟨⟨Z293,(R Z4615 u107 107),Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z5759 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u110 Z1959 110),Z7154,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3319⟩,⟨⟨Z460,(R Z5034 u45 45),Z460,Z460⟩,⟨Z1384,(R (R (R Z5849 u53 53) u63 63) u117 117),Z1384,Z1384⟩,⟨(R (R Z2160 u41 41) u58 58),Z7470,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3618⟩,⟨⟨Z654,Z5403,Z654,Z654⟩,⟨Z1638,(R u61 Z6675 61),Z1638,Z1638⟩,⟨(R Z2450 u107 107),Z7798,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4470,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R Z5668 u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,(R Z6936 u28 28),Z1831,Z1831⟩,Z2876⟩,⟨⟨(R u71 Z325 71),(R (R Z4658 u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R (R Z5779 u53 53) u117 117),Z1196,Z1196⟩,⟨(R u71 Z2013 71),Z7223,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3378⟩,⟨⟨Z493,Z5196,Z493,Z493⟩,⟨(R u84 Z1429 84),(R Z5867 u63 63),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2243,Z7607,Z2243,Z2243⟩,Z3707⟩,⟨⟨(R u7 Z722 7),(R Z5465 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z6738 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,(R Z7835 u116 116),Z2485,Z2485⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4523 u45 45),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5694 u53 53) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1857,Z7009,Z1857,Z1857⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4716 u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,(R (R Z5801 u63 63) u107 107),Z1228,Z1228⟩,⟨Z2047,Z7275,Z2047,Z2047⟩,Z3441⟩,⟨⟨(R u76 Z585 76),(R Z5306 u63 63),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u61 Z6043 61),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u76 Z2287 76),Z7698,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3776⟩,⟨⟨Z762,(R (R Z5534 u29 29) u45 45),Z762,Z762⟩,⟨Z1744,(R Z6762 u116 116),Z1744,Z1744⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z4258 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4582,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R (R Z5721 u53 53) u107 107) u117 117),Z1079,Z1079⟩,⟨(R Z1920 u117 117),(R Z7080 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4999,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5827 u45 45) u63 63),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2075,Z7379,Z2075,Z2075⟩,Z3517⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z5361,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1592,(R u61 Z6335 61),Z1592,Z1592⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7753 u28 28),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3861⟩,⟨⟨Z808,(R (R Z5576 u29 29) u63 63),Z808,Z808⟩,⟨Z1765,(R (R Z6846 u28 28) u116 116),Z1765,Z1765⟩,Z2658,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4330,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z6858,Z1779,Z1779⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4588 u63 63),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5741,Z1103,Z1103⟩,⟨Z1925,(R Z7130 u28 28),Z1925,Z1925⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z427 65),Z5014,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),Z1341,Z1341⟩,⟨Z2080,(R Z7421 u116 116),Z2080,Z2080⟩,Z3564⟩,⟨⟨Z635,Z5379,Z635,Z635⟩,⟨Z1600,(R u61 (R Z6495 u28 28) 61),Z1600,Z1600⟩,⟨Z2401,(R Z7762 u28 28),Z2401,Z2401⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4420 u29 29) u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z5642 u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1820,(R Z6891 u28 28),Z1820,Z1820⟩,Z2856⟩,⟨⟨Z298,(R Z4630 u45 45),Z298,Z298⟩,⟨(R u71 Z1163 71),Z5768,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u118 118),Z7163,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3335⟩,⟨⟨(R u76 Z470 76),(R (R Z5043 u53 53) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1391,Z5855,Z1391,Z1391⟩,⟨Z2177,Z7547,Z2177,Z2177⟩,Z3647⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5409,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6716,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2461,Z7809,Z2461,Z2461⟩,Z4075⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4486,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z5677 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1836,Z6954,Z1836,Z1836⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4682,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5785 u53 53) u63 63) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2022 71),(R Z7253 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3390⟩,⟨⟨(R u76 Z522 76),Z5248,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1435 84),(R u61 Z5959 61),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2250,Z7618,Z2250,Z2250⟩,Z3715⟩,⟨⟨(R u71 Z736 71),(R (R Z5490 u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z6744,Z1712,Z1712⟩,⟨Z2498,(R Z7851 u116 116),Z2498,Z2498⟩,Z4116⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4554 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5699,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1868 u116 116),Z7024,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4933 u53 53) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z5808 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2054,(R Z7290 u116 116),Z2054,Z2054⟩,Z3456⟩,⟨⟨(R u76 Z591 76),(R Z5311 u63 63),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1559,(R u61 Z6143 61),Z1559,Z1559⟩,⟨(R u110 Z2326 110),(R Z7734 u28 28),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3789⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1753,(R Z6791 u116 116),Z1753,Z1753⟩,(R (R Z2610 u116 116) u122 122),(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4356 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5595,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z6865,Z1791,Z1791⟩,Z2669⟩,⟨⟨Z268,(R Z4596 u107 107),Z268,Z268⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5749 u53 53) u63 63) u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7135 u28 28) u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3257⟩,⟨⟨Z440,Z5018,Z440,Z440⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5840,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2119 121),(R Z7446 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3570⟩,⟨⟨Z644,(R (R (R Z5393 u45 45) u53 53) u117 117),Z644,Z644⟩,⟨Z1604,(R u61 (R Z6559 u28 28) 61),Z1604,Z1604⟩,⟨Z2430,(R Z7767 u28 28),Z2430,Z2430⟩,Z3927⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4434 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R (R Z5648 u53 53) u117 117),Z908,Z908⟩,⟨Z1824,(R Z6899 u116 116),Z1824,Z1824⟩,Z2860⟩,⟨⟨(R u7 Z317 7),(R Z4643 u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5772,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z7172 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352⟩,⟨⟨(R u76 Z479 76),Z5048,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1422 84),(R (R (R Z5859 u53 53) u63 63) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2196,(R Z7590 u28 28),Z2196,Z2196⟩,Z3663⟩,⟨⟨(R u110 Z693 110),(R (R (R Z5414 u53 53) u63 63) u117 117),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u1 Z1663 1),Z6726,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7819,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4083⟩⟩,⟨⟨⟨Z88,(R (R Z4498 u53 53) u117 117),Z88,Z88⟩,⟨(R u84 Z998 84),(R Z5685 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1840,Z6978,Z1840,Z1840⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z334,Z4698,Z334,Z334⟩,⟨(R u84 Z1220 84),(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2032,Z7258,Z2032,Z2032⟩,Z3418⟩,⟨⟨(R u76 Z573 76),(R (R Z5264 u53 53) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),(R u61 Z5983 61),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2259,Z7636,Z2259,Z2259⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R (R Z5523 u29 29) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R Z6754 u28 28),Z1724,Z1724⟩,(R u121 Z2542 121),Z4191⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4562,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1054,(R (R Z5703 u53 53) u117 117),Z1054,Z1054⟩,⟨(R Z1893 u45 45),(R Z7032 u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z367 71),(R Z4973 u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2062,(R Z7305 u116 116),Z2062,Z2062⟩,Z3472⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5336 u29 29) u53 53) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1584,(R (R u61 Z6227 61) u116 116),Z1584,Z1584⟩,⟨(R Z2347 u125 125),(R Z7741 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3827⟩,⟨⟨(R u76 Z791 76),(R (R Z5564 u29 29) u45 45),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1758,Z6814,Z1758,Z1758⟩,Z2620,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4374 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z5614,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1803,(R Z6872 u116 116),Z1803,Z1803⟩,Z2677⟩,⟨⟨Z287,(R (R (R Z4608 u53 53) u107 107) u117 117),Z287,Z287⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5756 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1951,Z7148,Z1951,Z1951⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z457,(R (R (R Z5025 u53 53) u107 107) u117 117),Z457,Z457⟩,⟨Z1378,(R Z5846 u63 63),Z1378,Z1378⟩,⟨Z2136,(R Z7459 u116 116),Z2136,Z2136⟩,Z3614⟩,⟨⟨Z651,Z5398,Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u61 Z6639 61),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2443,Z7778,Z2443,Z2443⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,Z5661,Z928,Z928⟩,⟨Z1828,(R Z6922 u28 28),Z1828,Z1828⟩,(R Z2873 u117 117)⟩,⟨⟨(R u71 Z321 71),Z4650,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5776,Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z7198,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3372⟩,⟨⟨Z485,(R (R (R Z5053 u53 53) u63 63) u117 117),Z485,Z485⟩,⟨(R u76 Z1426 76),(R (R Z5864 u53 53) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z7595 u28 28) u116 116),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3675⟩,⟨⟨(R u7 Z714 7),Z5444,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z6731,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2481 110),Z7827,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4510 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z5691,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1846,(R Z6997 u28 28),Z1846,Z1846⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z338 7),(R (R Z4711 u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2042,(R Z7270 u116 116),Z2042,Z2042⟩,Z3427⟩,⟨⟨(R u76 Z581 76),Z5295,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1487,(R u61 Z6015 61),Z1487,Z1487⟩,⟨(R u76 Z2284 76),Z7668,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3762⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5528 u29 29) u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,Z6759,Z1739,Z1739⟩,Z2576,Z4246⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4575 u53 53) u117 117),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1075 u117 117),(R Z5707 u63 63),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1902,(R Z7058 u28 28),Z1902,Z1902⟩,(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4988,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5823 u45 45),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2072,Z7370,Z2072,Z2072⟩,Z3501⟩,⟨⟨Z599,Z5358,Z599,Z599⟩,⟨Z1589,(R u61 Z6299 61),Z1589,Z1589⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7750 u28 28),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3858⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5573 u29 29) u53 53) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1762,(R Z6843 u28 28),Z1762,Z1762⟩,(R (R Z2635 u49 49) u59 59),(R (R Z4300 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4405 u29 29) u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R (R Z5634 u53 53) u117 117),Z897,Z897⟩,⟨(R Z1816 u107 107),Z6878,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2825⟩,⟨⟨Z294,(R (R Z4618 u63 63) u107 107),Z294,Z294⟩,⟨(R u7 Z1146 7),(R (R Z5760 u63 63) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 Z1961 110),Z7155,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z3321⟩,⟨⟨(R Z461 u12 12),Z5037,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1385,Z5850,Z1385,Z1385⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z7481 u116 116),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3619⟩,⟨⟨Z657,(R (R Z5404 u53 53) u117 117),Z657,Z657⟩,⟨Z1640,(R u61 Z6691 61),Z1640,Z1640⟩,⟨Z2451,Z7799,Z2451,Z2451⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4474,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z5669,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1832,Z6939,Z1832,Z1832⟩,(R Z2877 u117 117)⟩,⟨⟨(R u71 Z326 71),Z4666,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5780,Z1197,Z1197⟩,⟨(R u71 Z2016 71),(R Z7246 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382⟩,⟨⟨Z512,(R (R Z5204 u53 53) u117 117),Z512,Z512⟩,⟨(R u76 Z1430 76),(R (R Z5869 u53 53) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2244,Z7608,Z2244,Z2244⟩,Z3708⟩,⟨⟨(R u7 Z723 7),(R (R Z5469 u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6740,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R Z7838 u116 116),Z2489,Z2489⟩,(R (R Z4108 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4527,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5695,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1859,(R Z7014 u116 116),Z1859,Z1859⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z342 7),Z4722,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R Z5802 u107 107),Z1232,Z1232⟩,⟨Z2048,(R Z7276 u116 116),Z2048,Z2048⟩,Z3445⟩,⟨⟨(R u76 Z587 76),(R (R Z5307 u53 53) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u61 (R Z6063 u28 28) 61),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u76 Z2288 76),Z7713,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3778⟩,⟨⟨Z768,(R Z5536 u29 29),Z768,Z768⟩,⟨Z1746,Z6764,Z1746,Z1746⟩,(R (R Z2586 u54 54) u58 58),Z4262⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4583,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R (R Z5728 u45 45) u53 53) u117 117),Z1082,Z1082⟩,⟨(R Z1921 u117 117),Z7100,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z418 65),Z5000,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R (R Z5828 u45 45) u53 53) u117 117),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2076,(R Z7381 u116 116),Z2076,Z2076⟩,Z3521⟩,⟨⟨Z626,(R Z5362 u63 63),Z626,Z626⟩,⟨Z1594,(R (R u61 Z6343 61) u116 116),Z1594,Z1594⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7755 u28 28),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3862⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5577 u29 29) u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z6852,Z1767,Z1767⟩,Z2659,(R Z4310 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4334 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5586 u29 29) u63 63),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,Z6859,Z1782,Z1782⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4590 u45 45) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5746 u63 63),Z1105,Z1105⟩,⟨Z1928,(R Z7132 u28 28),Z1928,Z1928⟩,Z3254⟩,⟨⟨(R u65 Z428 65),Z5015,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R (R Z5837 u45 45) u63 63),Z1358,Z1358⟩,⟨Z2081,(R Z7432 u116 116),Z2081,Z2081⟩,Z3566⟩,⟨⟨Z637,(R Z5381 u63 63),Z637,Z637⟩,⟨Z1601,(R u61 (R Z6543 u28 28) 61),Z1601,Z1601⟩,⟨Z2406,(R Z7763 u28 28),Z2406,Z2406⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5644,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1821,Z6893,Z1821,Z1821⟩,Z2857⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4635 u45 45) u53 53) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z5769,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R Z7165 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3337⟩,⟨⟨Z476,Z5044,Z476,Z476⟩,⟨Z1392,(R Z5856 u63 63),Z1392,Z1392⟩,⟨(R u110 Z2180 110),Z7548,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3653⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5411 u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),Z6718,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2463,(R Z7810 u116 116),Z2463,Z2463⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4487,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5678 u107 107),Z958,Z958⟩,⟨Z1837,Z6955,Z1837,Z1837⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4686,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),Z5786,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2023 71),(R Z7254 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3412⟩,⟨⟨(R u76 Z525 76),(R Z5249 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1436 76),(R u61 Z5963 61),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2253,(R Z7625 u116 116),Z2253,Z2253⟩,Z3716⟩,⟨⟨(R u71 Z739 71),(R (R Z5495 u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1718,Z6745,Z1718,Z1718⟩,(R Z2505 u128 128),(R Z4118 u63 63)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4556 u107 107),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1044 u29 29),Z5700,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1869 u116 116),Z7028,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4948 u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R (R Z5810 u63 63) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,(R Z7297 u28 28),Z2057,Z2057⟩,Z3465⟩,⟨⟨(R u76 Z592 76),Z5315,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1580,(R u61 Z6183 61),Z1580,Z1580⟩,⟨(R u110 Z2330 110),(R Z7736 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3823⟩,⟨⟨(R Z783 u12 12),(R (R Z5559 u29 29) u45 45),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1754,(R Z6808 u28 28),Z1754,Z1754⟩,(R (R Z2611 u118 118) u122 122),(R Z4282 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4358,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5597 u63 63),Z864,Z864⟩,⟨Z1792,Z6866,Z1792,Z1792⟩,Z2671⟩,⟨⟨Z269,(R Z4598 u107 107),Z269,Z269⟩,⟨(R Z1125 u118 118),Z5750,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1946 u46 46),Z7145,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z446,(R Z5020 u63 63),Z446,Z446⟩,⟨(R (R Z1367 u25 25) u59 59),(R Z5842 u63 63),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R u121 Z2126 121),(R Z7448 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3572⟩,⟨⟨Z646,(R Z5395 u45 45),Z646,Z646⟩,⟨Z1605,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z1605,Z1605⟩,⟨Z2435,(R (R Z7768 u28 28) u116 116),Z2435,Z2435⟩,Z3935⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4438 u45 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R (R Z5649 u53 53) u63 63) u117 117),Z909,Z909⟩,⟨Z1825,(R Z6907 u28 28),Z1825,Z1825⟩,Z2868⟩,⟨⟨(R u71 Z318 71),(R Z4644 u45 45),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5773 u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z7178 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3353⟩,⟨⟨(R u76 Z480 76),(R Z5050 u63 63),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u76 Z1423 76),Z5860,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2198,(R Z7592 u28 28),Z2198,Z2198⟩,Z3665⟩,⟨⟨(R Z699 u94 94),Z5415,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1672 1),Z6728,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7821 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4500 u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5686 u45 45) u63 63),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1843,Z6988,Z1843,Z1843⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4702,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),(R (R (R Z5795 u45 45) u63 63) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2035,Z7262,Z2035,Z2035⟩,Z3422⟩,⟨⟨(R u76 Z576 76),(R (R Z5273 u53 53) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R u61 (R Z5991 u28 28) 61),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u76 Z2281 76),Z7639,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3757⟩,⟨⟨(R u71 Z746 71),(R (R Z5524 u29 29) u45 45),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z6756,Z1726,Z1726⟩,(R u121 Z2547 121),Z4215⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4564,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1070,(R (R (R Z5704 u53 53) u63 63) u117 117),Z1070,Z1070⟩,⟨(R (R Z1896 u45 45) u53 53),Z7038,(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4975 u29 29) u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R Z5814 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,(R Z7355 u28 28),Z2067,Z2067⟩,Z3475⟩,⟨⟨(R u76 Z596 76),(R (R Z5348 u53 53) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1585,(R u61 Z6231 61),Z1585,Z1585⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7744 u28 28),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3829⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5565 u29 29) u45 45) u63 63),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1759,(R Z6816 u116 116),Z1759,Z1759⟩,Z2623,(R (R Z4297 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4382 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1813 u107 107),Z6874,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2678⟩,⟨⟨Z290,(R Z4610 u107 107),Z290,Z290⟩,⟨(R u7 Z1135 7),(R (R (R Z5757 u53 53) u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 Z1952 110),(R Z7150 u116 116),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R Z3263 u125 125)⟩,⟨⟨Z458,(R (R Z5028 u63 63) u107 107),Z458,Z458⟩,⟨Z1379,(R (R Z5847 u53 53) u117 117),Z1379,Z1379⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z7463,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3615⟩,⟨⟨Z652,(R (R Z5399 u53 53) u117 117),Z652,Z652⟩,⟨(R (R Z1630 u30 30) u64 64),(R u61 Z6659 61),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2448 u107 107),(R Z7780 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4466 u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,(R Z5663 u107 107),Z932,Z932⟩,⟨Z1829,Z6925,Z1829,Z1829⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z322 71),Z4651,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,Z5777,Z1184,Z1184⟩,⟨(R u71 Z2010 71),(R Z7200 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3373⟩,⟨⟨Z486,Z5054,Z486,Z486⟩,⟨Z1427,(R (R (R Z5865 u53 53) u63 63) u117 117),Z1427,Z1427⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z7596 u28 28),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3689⟩,⟨⟨(R u7 Z716 7),(R Z5445 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z6733,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u110 Z2482 110),(R Z7828 u116 116),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z4098⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4514,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5692 u63 63),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1849,(R (R Z6999 u28 28) u116 116),Z1849,Z1849⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4714 u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),(R Z5799 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2044,Z7273,Z2044,Z2044⟩,Z3428⟩,⟨⟨(R u76 Z583 76),Z5298,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u61 Z6019 61),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2285,(R Z7694 u28 28),Z2285,Z2285⟩,Z3763⟩,⟨⟨Z754,(R Z5529 u29 29),Z754,Z754⟩,⟨Z1740,Z6760,Z1740,Z1740⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z4251 u63 63)⟩⟩,⟨⟨⟨Z194,(R (R Z4576 u53 53) u117 117),Z194,Z194⟩,⟨Z1076,(R (R Z5713 u53 53) u117 117),Z1076,Z1076⟩,⟨Z1908,(R Z7072 u28 28),Z1908,Z1908⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4993 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z5824 u45 45) u53 53) u117 117),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2073,Z7372,Z2073,Z2073⟩,Z3503⟩,⟨⟨(R Z621 u45 45),(R (R Z5359 u53 53) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1590,(R u61 (R Z6311 u28 28) 61),Z1590,Z1590⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7751 u28 28),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3859⟩,⟨⟨(R u76 Z803 76),(R Z5574 u29 29),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1763,(R Z6844 u28 28),Z1763,Z1763⟩,(R (R Z2637 u49 49) u59 59),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4406 u29 29) u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z5638,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1817 u107 107),(R Z6879 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2832⟩,⟨⟨Z295,(R Z4622 u45 45),Z295,Z295⟩,⟨(R u7 Z1148 7),(R (R (R Z5764 u45 45) u53 53) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,(R Z7156 u116 116),Z1963,Z1963⟩,Z3326⟩,⟨⟨(R Z462 u12 12),(R (R Z5038 u53 53) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1388,(R Z5852 u63 63),Z1388,Z1388⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7484 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3620⟩,⟨⟨Z663,Z5405,Z663,Z663⟩,⟨Z1649,(R (R u61 Z6695 61) u116 116),Z1649,Z1649⟩,⟨(R Z2452 u107 107),Z7800,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4478 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),Z5670,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1833,Z6943,Z1833,Z1833⟩,Z2878⟩,⟨⟨(R u71 Z327 71),Z4667,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R Z5782 u63 63),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2018 71),(R Z7248 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384⟩,⟨⟨(R Z514 u12 12),(R Z5229 u29 29),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1431 84),(R (R (R Z5870 u53 53) u63 63) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2245,Z7613,Z2245,Z2245⟩,Z3710⟩,⟨⟨(R u7 Z725 7),(R Z5472 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u110 Z2491 110),(R Z7844 u116 116),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z4110⟩⟩,⟨⟨⟨Z141,Z4530,Z141,Z141⟩,⟨(R (R u84 Z1019 84) u116 116),Z5696,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1862,Z7017,Z1862,Z1862⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z343 7),(R Z4730 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5803 u53 53) u107 107) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2050,Z7277,Z2050,Z2050⟩,Z3446⟩,⟨⟨(R u76 Z588 76),(R (R Z5308 u53 53) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1499 u125 125),(R u61 Z6087 61),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2289 u107 107),Z7714,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3780⟩,⟨⟨Z774,(R (R (R Z5538 u29 29) u53 53) u117 117),Z774,Z774⟩,⟨Z1749,(R Z6783 u28 28),Z1749,Z1749⟩,Z2596,Z4266⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4584,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5730 u45 45),Z1088,Z1088⟩,⟨(R Z1922 u117 117),(R Z7105 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z5001 u63 63),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1338 u122 122),(R (R Z5831 u45 45) u63 63),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2077,(R Z7409 u116 116),Z2077,Z2077⟩,Z3530⟩,⟨⟨Z628,(R (R Z5369 u53 53) u117 117),Z628,Z628⟩,⟨Z1595,(R u61 (R Z6411 u28 28) 61),Z1595,Z1595⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3863⟩,⟨⟨(R u1 Z823 1),(R (R Z5580 u29 29) u63 63),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z6853,Z1768,Z1768⟩,(R Z2660 u116 116),(R Z4311 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4338 u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5593,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z6861 u116 116),Z1788,Z1788⟩,Z2667⟩,⟨⟨Z247,(R Z4594 u107 107),Z247,Z247⟩,⟨Z1108,(R (R Z5747 u53 53) u117 117),Z1108,Z1108⟩,⟨Z1931,(R Z7133 u28 28),Z1931,Z1931⟩,Z3255⟩,⟨⟨(R u65 Z430 65),Z5016,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5838,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2082,Z7437,Z2082,Z2082⟩,Z3568⟩,⟨⟨Z638,(R (R (R Z5386 u53 53) u107 107) u117 117),Z638,Z638⟩,⟨Z1602,(R u61 (R Z6551 u28 28) 61),Z1602,Z1602⟩,⟨Z2408,(R (R Z7764 u28 28) u116 116),Z2408,Z2408⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R Z5646 u63 63),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1822,Z6895,Z1822,Z1822⟩,Z2858⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4636 u45 45) u53 53) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5770 u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),(R Z7168 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3339⟩,⟨⟨(R u76 Z477 76),(R Z5046 u63 63),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1393,(R (R Z5857 u53 53) u117 117),Z1393,Z1393⟩,⟨(R Z2186 u122 122),(R Z7559 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3656⟩,⟨⟨Z680,(R (R Z5412 u53 53) u117 117),Z680,Z680⟩,⟨(R (R Z1658 u94 94) u128 128),Z6720,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2472,Z7812,Z2472,Z2472⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4490,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R (R Z5679 u63 63) u107 107),Z969,Z969⟩,⟨Z1838,Z6966,Z1838,Z1838⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4689 u63 63),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,(R Z5787 u63 63),Z1217,Z1217⟩,⟨Z2024,(R (R Z7255 u28 28) u116 116),Z2024,Z2024⟩,Z3413⟩,⟨⟨Z531,(R (R Z5254 u53 53) u117 117),Z531,Z531⟩,⟨(R u84 (R u76 Z1437 76) 84),(R u61 Z5967 61),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2254,Z7627,Z2254,Z2254⟩,Z3719⟩,⟨⟨(R u71 Z740 71),(R Z5498 u63 63),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,(R Z6746 u116 116),Z1720,Z1720⟩,(R u121 Z2535 121),(R Z4119 u63 63)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4558 u45 45),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1048 u29 29) u53 53),(R Z5701 u63 63),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨(R Z1870 u116 116),(R Z7029 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z364 71),Z4954,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5811 u53 53) u107 107) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2059,Z7300,Z2059,Z2059⟩,Z3470⟩,⟨⟨(R u76 Z593 76),(R (R Z5323 u53 53) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1581,(R u61 (R Z6195 u28 28) 61),Z1581,Z1581⟩,⟨Z2334,(R Z7737 u28 28),Z2334,Z2334⟩,Z3824⟩,⟨⟨(R u76 Z785 76),(R (R Z5560 u29 29) u45 45),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1755,Z6811,Z1755,Z1755⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4283 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z5604 u53 53) u117 117),Z873,Z873⟩,⟨Z1794,(R Z6867 u116 116),Z1794,Z1794⟩,Z2672⟩,⟨⟨Z270,(R Z4602 u107 107),Z270,Z270⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5754 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7146,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z447,(R Z5022 u107 107),Z447,Z447⟩,⟨Z1372,(R (R Z5843 u53 53) u117 117),Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R Z7450 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3579⟩,⟨⟨Z647,(R (R Z5396 u45 45) u63 63),Z647,Z647⟩,⟨Z1606,(R u61 Z6587 61),Z1606,Z1606⟩,⟨Z2437,Z7772,Z2437,Z2437⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4450,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,Z5650,Z915,Z915⟩,⟨Z1826,Z6910,Z1826,Z1826⟩,Z2869⟩,⟨⟨(R u71 Z319 71),(R (R Z4646 u45 45) u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5774,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z7192 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3355⟩,⟨⟨(R u76 Z481 76),(R (R Z5051 u53 53) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1424,(R Z5861 u63 63),Z1424,Z1424⟩,⟨Z2207,(R Z7593 u28 28),Z2207,Z2207⟩,Z3668⟩,⟨⟨(R u7 Z707 7),(R Z5416 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z6729 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2479 u64 64),Z7823,(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4502,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5689 u53 53) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1844,(R Z6994 u28 28),Z1844,Z1844⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z336 7),(R Z4706 u63 63),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,(R Z5796 u107 107),Z1223,Z1223⟩,⟨Z2038,Z7265,Z2038,Z2038⟩,Z3424⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5288 u45 45) u53 53) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1484,(R u61 Z6003 61),Z1484,Z1484⟩,⟨Z2282,(R Z7648 u28 28),Z2282,Z2282⟩,Z3759⟩,⟨⟨(R u71 Z748 71),(R Z5526 u29 29),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z6757,Z1729,Z1729⟩,(R u121 Z2548 121),(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4566,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1072 u117 117),Z5705,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z7043 u28 28),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z369 71),(R Z4976 u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,(R (R Z5815 u63 63) u107 107),Z1288,Z1288⟩,⟨Z2068,(R Z7358 u28 28),Z2068,Z2068⟩,Z3495⟩,⟨⟨(R u76 Z597 76),Z5349,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1586,(R u61 (R Z6255 u28 28) 61),Z1586,Z1586⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z7746 u28 28) u116 116),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3830⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5568 u29 29) u53 53) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1760,(R Z6840 u28 28),Z1760,Z1760⟩,Z2632,(R (R Z4298 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4386 u29 29) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5628 u45 45) u53 53) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1814,Z6875,Z1814,Z1814⟩,Z2680⟩,⟨⟨Z292,(R Z4614 u107 107),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5758 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,Z7153,Z1957,Z1957⟩,Z3317⟩,⟨⟨Z459,(R (R (R Z5032 u45 45) u53 53) u117 117),Z459,Z459⟩,⟨Z1381,(R (R Z5848 u53 53) u117 117),Z1381,Z1381⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z7466 u116 116),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3616⟩,⟨⟨Z653,Z5400,Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u61 Z6663 61),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R Z7792 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3963⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4467 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z5665,Z935,Z935⟩,⟨Z1830,Z6935,Z1830,Z1830⟩,(R Z2875 u117 117)⟩,⟨⟨(R u71 Z324 71),Z4654,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,(R Z5778 u63 63),Z1191,Z1191⟩,⟨(R u71 Z2012 71),Z7220,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3375⟩,⟨⟨Z491,(R Z5055 u63 63),Z491,Z491⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5866,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2242,Z7602,Z2242,Z2242⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R Z5463 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z6735,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u110 Z2484 110),(R Z7830 u116 116),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4519 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),Z5693,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1855,Z7004,Z1855,Z1855⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4715 u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),(R Z5800 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2045,Z7274,Z2045,Z2045⟩,Z3430⟩,⟨⟨(R u76 Z584 76),(R (R Z5299 u53 53) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u61 Z6031 61),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u76 Z2286 76),(R (R Z7695 u28 28) u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3764⟩,⟨⟨Z758,(R (R Z5531 u29 29) u63 63),Z758,Z758⟩,⟨Z1741,Z6761,Z1741,Z1741⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4578,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5715,Z1077,Z1077⟩,⟨Z1919,Z7075,Z1919,Z1919⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4998 u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5825 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2074,Z7378,Z2074,Z2074⟩,Z3505⟩,⟨⟨(R (R Z624 u29 29) u45 45),Z5360,(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨Z1591,(R u61 Z6323 61),Z1591,Z1591⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3860⟩,⟨⟨Z804,(R Z5575 u29 29),Z804,Z804⟩,⟨Z1764,(R Z6845 u28 28),Z1764,Z1764⟩,Z2655,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4408 u29 29) u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R (R Z5639 u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,(R Z6881 u116 116),Z1818,Z1818⟩,(R Z2848 u53 53)⟩,⟨⟨Z296,(R Z4623 u45 45),Z296,Z296⟩,⟨(R u71 Z1158 71),(R Z5766 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z1965 110),Z7158,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z3327⟩,⟨⟨(R u76 Z467 76),(R Z5041 u63 63),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1389,(R (R Z5853 u53 53) u117 117),Z1389,Z1389⟩,⟨Z2171,Z7508,Z2171,Z2171⟩,Z3642⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5407 u63 63),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6714,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2453 u107 107),(R Z7801 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4482 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R Z5671 u63 63),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,(R Z6944 u116 116),Z1834,Z1834⟩,Z2888⟩,⟨⟨(R u71 Z328 71),(R Z4671 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),(R (R Z5783 u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2019 71),(R Z7250 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5231 u29 29) u53 53) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1432 76),(R (R (R Z5871 u53 53) u63 63) u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2247,Z7614,Z2247,Z2247⟩,Z3712⟩,⟨⟨Z728,(R (R Z5480 u63 63) u107 107),Z728,Z728⟩,⟨(R u65 Z1704 65),Z6742,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u110 Z2493 110),(R Z7846 u116 116),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z4114⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4546,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5697 u63 63),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1866,Z7018,Z1866,Z1866⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z344 7),(R Z4731 u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),(R Z5804 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,(R Z7285 u116 116),Z2052,Z2052⟩,Z3452⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5309 u53 53) u63 63) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1553,(R (R u61 Z6095 61) u116 116),Z1553,Z1553⟩,⟨(R u110 Z2323 110),(R Z7716 u116 116),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3782⟩,⟨⟨Z778,(R Z5546 u29 29),Z778,Z778⟩,⟨Z1750,Z6786,Z1750,Z1750⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4270⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4586 u63 63),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5736,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1923 u117 117),(R Z7126 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z5008 u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5832 u45 45) u53 53) u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2078,(R Z7413 u28 28),Z2078,Z2078⟩,Z3531⟩,⟨⟨Z631,Z5377,Z631,Z631⟩,⟨Z1597,(R u61 Z6435 61),Z1597,Z1597⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7759 u28 28),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3864⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5581 u29 29) u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R Z6854 u116 116),Z1770,Z1770⟩,(R Z2661 u116 116),Z4321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22964 ok22964)
