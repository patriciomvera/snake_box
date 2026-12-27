import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s41719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 8781325796003048243212) (lf 57349)) (node (lf 35736342732825) (lf 15033491552) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956087) (lf 9372062976718496792620) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 1080990361923141716) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 79791760533807327459983364) (lf 3375413) (lf 8191246162823429537812) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 810731500642664472) (lf 15503515811) (lf 15503515811)) (node (lf 15302435010) (lf 9371810780636921724982) (lf 15302435010) (lf 15302435010)) (node (lf 16175128805) (lf 1103478674856214536) (lf 16175128805) (lf 16175128805))) (node (node (lf 11879456909) (lf 3424615) (lf 909831583300042784) (lf 11879456909)) (node (lf 3154468903) (lf 98966515908636) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 131954281152576) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 1103490771497566246) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7896026205551422750854) (lf 774704907143184412) (lf 7453376422963449479230) (lf 7896026205551422750854)) (node (lf 169328347742228) (lf 9150666010240467468316) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101255833) (lf 15435874388) (lf 15101255833) (lf 15101255833)) (node (lf 7986667575) (lf 101164196823048) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335429) (lf 3260687) (lf 828755799320117260) (lf 1335429)) (node (lf 2886000675) (lf 126450682986503) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117023) (lf 12080185396) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772459235) (lf 9371981935014948159574) (lf 15772459235) (lf 15772459235))) (node (node (lf 9887580933094851559428) (lf 3473729) (lf 828753600967917590) (lf 9887580933094851559428)) (node (lf 12416491657) (lf 8043645190834743672856) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 139650191573046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164155175485482) (lf 1103503963892465676) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013707411) (lf 3482023) (lf 7674728330355460833316) (lf 12013707411)) (node (lf 1450033) (lf 864776895194464284) (lf 1450033) (lf 1450033)) (node (lf 131955422773392) (lf 8855419045659984740416) (lf 131955422773392) (lf 131955422773392)) (node (lf 202317723713616) (lf 134703463465030) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 828746454143238280) (lf 981879282806915079) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11437512780695877238806) (lf 864785692092792876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 131956025983066) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040055) (lf 7231889363602151653384) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 8191029990041315360788) (lf 2483101701)) (node (lf 29140078338053) (lf 1035951068658057312) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744817) (lf 963869282075836468) (lf 141300197744817) (lf 141300197744817)) (node (lf 125909316706469) (lf 9150639022727563657306) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385031) (lf 3244363) (lf 8781532967083465801750) (lf 385031)) (node (lf 15772000427) (lf 981868287690965016) (lf 15772000427) (lf 15772000427)) (node (lf 58829174300739) (lf 8486484158687564480566) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906726117) (lf 1103473178237517846) (lf 15906726117) (lf 15906726117))) (node (node (lf 86321931657363) (lf 3219847) (lf 7674728331454972461094) (lf 86321931657363)) (node (lf 16174686383) (lf 119857237147676) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 14630469704) (lf 14698569923) (lf 14698569923)) (node (lf 141303419117745) (lf 1103496271471706186) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143888236565) (lf 981884783385329718) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 126455380754476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 136354877866086) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887615) (lf 7674701293364533772296) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 828759098391920660) (lf 13221666949)) (node (lf 99517413499013) (lf 7895909108658213191704) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624713411) (lf 9150566944242804670516) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 9150639028225121796196) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433759) (lf 3490135) (lf 855775192826560544) (lf 1433759)) (node (lf 95119232770189) (lf 9371981900930087698456) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 9372026953419035902006) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 134704133701664) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 30238650343447) (lf 136348502523915) (lf 7453376415266868084784) (lf 30238650343447)) (node (lf 3557187603) (lf 1144000075715477532) (lf 3557187603) (lf 3557187603)) (node (lf 14430134471) (lf 1117012562409111624) (lf 14430134471) (lf 14430134471)) (node (lf 1859763) (lf 828743704423596040) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 119852807815179) (lf 2214846487) (lf 2214846487)) (node (lf 12953526425) (lf 8412697176895033917484) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 1035947767908483156) (lf 140202833862863) (lf 140202833862863)) (node (lf 17248952545) (lf 6124985642184786214924) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 548869) (lf 3260681) (lf 747674506507845644) (lf 548869)) (node (lf 35736342700049) (lf 15301927012) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823216672799) (lf 8043600170231632674868) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345490641) (lf 1144042956669141076) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10268844169) (lf 3522869) (lf 6125012669280108625942) (lf 10268844169)) (node (lf 12416508069) (lf 8412526029114077249560) (lf 12416508069) (lf 12416508069)) (node (lf 125357547602052) (lf 1053942375476953142) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974503) (lf 1103490769484300296) (lf 1974503) (lf 1974503))) (node (node (lf 14027202705) (lf 3391851) (lf 999906875724562464) (lf 14027202705)) (node (lf 7449468967) (lf 8486313007608072929308) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 1008911876090396736) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411994799) (lf 1103512761730449446) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619768329) (lf 10469212171) (lf 8781587035567761784900) (lf 18143619768329)) (node (lf 1098979476296319140) (lf 98967589650476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15034138776) (lf 17046683732) (lf 15034138776) (lf 15034138776)) (node (lf 17114783975) (lf 936823494652723208) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335431) (lf 3227925) (lf 855785093665898508) (lf 1335431)) (node (lf 12013838499) (lf 1008923973335646294) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 1080962874132201524) (lf 17114325167) (lf 17114325167)) (node (lf 15504007363) (lf 8412724223781565628506) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 3178821) (lf 7305703369191469744150) (lf 95118293082253)) (node (lf 1515697) (lf 83568521445400) (lf 1515697) (lf 1515697)) (node (lf 1035941177349128326) (lf 1026920777310175286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307900334251) (lf 1103472078591655956) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 14161207443) (lf 3424627) (lf 8191291207615796346916) (lf 14161207443)) (node (lf 35737416605713) (lf 8412580074508629049372) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 8486529200181396406336) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 134706147819630) (lf 16175194349) (lf 16175194349))) (node (node (lf 10404368998033136959498) (lf 12080021515) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015777091751) (lf 11543314476) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410617757850) (lf 126458870415456) (lf 120410617757850) (lf 120410617757850)) (node (lf 2105589) (lf 7231916385199915925512) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 882786895388737556) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 1053967664244621323) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441922736) (lf 1035926877187506228) (lf 140750441922736) (lf 140750441922736)) (node (lf 9003074083391570215076) (lf 8634112177562782056544) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044590002182) (lf 3244369) (lf 747682203089240090) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 1080947480969510936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 9371927874227233570870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 1103490770423824406) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339658901) (lf 3408255) (lf 828759099868315690) (lf 99516339658901)) (node (lf 16174686381) (lf 128653330300956) (lf 16174686381) (lf 16174686381)) (node (lf 5704933397) (lf 15704342600) (lf 5704933397) (lf 5704933397)) (node (lf 811091) (lf 1103512765488545886) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 105557948629003) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 981879282807242796) (lf 12416639157) (lf 12416639157)) (node (lf 69825364418591) (lf 139653681234026) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153061708850118878) (lf 8191237149027105013768) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 73735) (lf 3195179) (lf 882806691967041556) (lf 73735)) (node (lf 8412526040113556504708) (lf 8855139800492854706200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 8855446060660679245876) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 9150666050922397696102) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3277151) (lf 891806189405683744) (lf 1187857)) (node (lf 130304007577741) (lf 6641602571436743295004) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 981890277923422272) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324271) (lf 1103478676735262756) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84023517438318590189256710) (lf 10201653272) (lf 936853188446388286) (lf 84023517438318590189256710)) (node (lf 1482931) (lf 9150566931048665137180) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 1117018059967332424) (lf 14967038103) (lf 14967038103)) (node (lf 2007269) (lf 7674512142180183867400) (lf 2007269) (lf 2007269))) (node (node (lf 4228112411) (lf 131948912115723) (lf 4228112411) (lf 4228112411)) (node (lf 12819259563) (lf 9150566939844758159404) (lf 12819259563) (lf 12819259563)) (node (lf 122610245099679) (lf 1144034160575987796) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 909804095509102604) (lf 548875)) (node (lf 87046201075363972919820312) (lf 16107233392) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575607) (lf 864790089333997620) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 8486484176279750525014) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 3522871) (lf 747680004065984534) (lf 352267)) (node (lf 11879637129) (lf 9371756720948718764056) (lf 11879637129) (lf 11879637129)) (node (lf 47834058006599) (lf 117659958689846) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040049) (lf 1103512759717183496) (lf 2040049) (lf 2040049))) (node (node (lf 1812111379) (lf 3162479) (lf 999907975236206624) (lf 1812111379)) (node (lf 12819243183) (lf 7084369465202851627036) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502259728) (lf 1080969471202066496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9372026984762366017742) (lf 1103486374122078256) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84122774184073) (lf 1008892084880637963) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098979476296204436) (lf 819749695013699628) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16644833432) (lf 126458199326806) (lf 16644833432) (lf 16644833432)) (node (lf 16577781943) (lf 7305649318299359805448) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597579) (lf 3227927) (lf 1071957875780075532) (lf 1597579)) (node (lf 15235080355) (lf 1008926172358901850) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588483047582) (lf 119858847760436) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8634112179769926238370) (lf 8486529214475047567450) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 774698310208405636) (lf 3227975) (lf 891813891356016662) (lf 774698310208405636)) (node (lf 1400875) (lf 119856968712216) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 1116992771199762486) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 1103486372243030036) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 3375481) (lf 855785095410728998) (lf 1220629)) (node (lf 11215908654132681342992) (lf 10469572636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151171) (lf 8855473088855513284672) (lf 5839151171) (lf 5839151171)) (node (lf 16175194321) (lf 1103492972534120516) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537361555) (lf 1008905281637974068) (lf 10537361555) (lf 10537361555)) (node (lf 135802102669463) (lf 1035922479140896812) (lf 135802102669463) (lf 135802102669463)) (node (lf 794709) (lf 139653010145376) (lf 794709) (lf 794709)) (node (lf 2089087) (lf 882806691161735176) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3277089) (lf 7305649324896429572116) (lf 9463472261)) (node (lf 15369281699) (lf 1080990361923141639) (lf 15369281699) (lf 15369281699)) (node (lf 5033730115) (lf 1144013269855010868) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 9150639026026098540640) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 3277139) (lf 828753601236353050) (lf 1433745)) (node (lf 24741897609229) (lf 8855401009271242670104) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576127045770) (lf 8634103147273783115830) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826572574827) (lf 1103473178505953306) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 702645114753925252) (lf 3539327) (lf 7453376411968333201450) (lf 702645114753925252)) (node (lf 12953460881) (lf 963856087936303132) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470535) (lf 126450682986568) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023669) (lf 7305541231908302716936) (lf 2023669) (lf 2023669))) (node (node (lf 86322065875085) (lf 105558753935371) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184567) (lf 1053936877918912556) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658223678075989245982) (lf 981902372551442516) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1148553160883421374) (lf 8781541966586139164680) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1122439) (lf 3391789) (lf 1071957876316946452) (lf 1122439)) (node (lf 56628540203047) (lf 94568200896536) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 9371972909123995729972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 9372063010803357253738) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 3375461) (lf 104465953177632) (lf 5435957261)) (node (lf 1062946280693907596) (lf 774704903452196892) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 1080969471201968192) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567638062) (lf 1103490771363348516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 118207768879251) (lf 963853892201398296) (lf 1071964475802632260) (lf 118207768879251)) (node (lf 12282388643) (lf 8855464061865049227292) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1080992560946430024) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 828744803935240200) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858207) (lf 139646433034251) (lf 6375858207) (lf 6375858207)) (node (lf 12752142506) (lf 9371954890327439704108) (lf 12752142506) (lf 12752142506)) (node (lf 8265145767599913156766) (lf 1117015860944044116) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260675) (lf 7674512144379207122956) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 8781388846397831544844) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (node (lf 106115691372719) (lf 8412580087702768582708) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913024067) (lf 9150593984532266614870) (lf 6913024067) (lf 6913024067))) (node (node (lf 1400971) (lf 3350935) (lf 891795194289324054) (lf 1400971)) (node (lf 1368201) (lf 8412535036313332006936) (lf 1368201) (lf 1368201)) (node (lf 98530627489893313900199942) (lf 126456051843126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098570) (lf 1103473177566429196) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3422740499) (lf 3375473) (lf 882806693040783396) (lf 3422740499)) (node (lf 16040452267) (lf 8412535038512355262492) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 8265123235300205346880) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762097385646) (lf 1103496269726875696) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416393367) (lf 11543830572) (lf 12416393367) (lf 12416393367)) (node (lf 65424633159703) (lf 8264961094718503436332) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 123159932829786) (lf 52232909905995) (lf 52232909905995)) (node (lf 25233924214) (lf 7231871349203642138632) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 828744804740546580) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1035947770391609434) (lf 1351717) (lf 1351717)) (node (lf 175926223028256) (lf 128654940913716) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603336999258325028) (lf 9371972930014716657754) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 3457353) (lf 7305766419586253045782) (lf 253969)) (node (lf 10994736874783047434250) (lf 131951596797976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1477224663142154308) (lf 8412679167994082541622) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071986469458493610) (lf 1103503964429336596) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801155093) (lf 3473785) (lf 936849888703545382) (lf 46732801155093)) (node (lf 11879702701) (lf 1080949679992668188) (lf 11879702701) (lf 11879702701)) (node (lf 102157552558725185994768402) (lf 9150666030031676768320) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177905) (lf 1103492972668338246) (lf 16175177905) (lf 16175177905))) (node (node (lf 14698143899) (lf 100060390408203) (lf 14698143899) (lf 14698143899)) (node (lf 135802505322647) (lf 117659287601196) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 136354743648356) (lf 1826911) (lf 1826911)) (node (lf 1720444884563509310) (lf 999900281473581064) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 7305658332095684329492) (lf 10000375941)) (node (lf 15369347237) (lf 6715317487938654404632) (lf 15369347237) (lf 15369347237)) (node (lf 6644359235) (lf 8412697181293080428596) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 8634112179761805312100) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695883) (lf 3539285) (lf 7674737332057157451802) (lf 1695883)) (node (lf 1351104630041640972) (lf 8634103130781108699160) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 9371981917422762115126) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 134701985955872) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 810733705035423876) (lf 9060286475) (lf 7305766433879904206896) (lf 810733705035423876)) (node (lf 8855301943827497320592) (lf 1035913683047972892) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104422856248672278) (lf 139646433132616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023651) (lf 666607513789169672) (lf 2023651) (lf 2023651))) (node (node (lf 86321998758028) (lf 1105992) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115288703129) (lf 8043744281021662281772) (lf 106115288703129) (lf 106115288703129)) (node (lf 123710025195679) (lf 1080981565829988436) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249067201) (lf 5534689831825006821388) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1122313) (lf 3211569) (lf 7674728321559367811092) (lf 1122313)) (node (lf 10847144912193109417990) (lf 8633850929201975492632) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55531042021443) (lf 9372026952319524274228) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 1103464381204840456) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 3506533) (lf 114361557975072) (lf 3288604689)) (node (lf 3288719403) (lf 9371720694350722990108) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 119859653066816) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735787) (lf 1103478676869480486) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6715326495144419672198) (lf 1080947482513244184) (lf 1071965575314260038) (lf 6715326495144419672198)) (node (lf 1482805) (lf 9371981903129110954012) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 14362001492) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 828747002958528520) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819095703) (lf 1138772) (lf 12819095703) (lf 12819095703)) (node (lf 104465551409306) (lf 8855491092258906521644) (lf 104465551409306) (lf 104465551409306)) (node (lf 9371950412022486253726) (lf 1080989262411497556) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3449251) (lf 6124994649384040972300) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 693631310576697356) (lf 90117)) (node (lf 53328528777241) (lf 15033171979) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956079) (lf 819754093060210740) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510223393) (lf 1144040757645852756) (lf 6510223393) (lf 6510223393))) (node (node (lf 9740205138888510980100) (lf 3391797) (lf 8191291198819703324692) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 98966247473176) (lf 12282355879) (lf 12282355879)) (node (lf 13222035588) (lf 12214403126) (lf 13222035588) (lf 13222035588)) (node (lf 16711999717) (lf 134702523547656) (lf 16711999717) (lf 16711999717))) (node (node (lf 14026940557) (lf 3457383) (lf 1071961172301299744) (lf 14026940557)) (node (lf 4228243499) (lf 810733700471226396) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 136352327729216) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 1103492970520854566) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 864776899690758172) (lf 7674737351848366751806) (lf 1253401)) (node (lf 101716973740181) (lf 9372026939125384740892) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711868569) (lf 15704342612) (lf 16711868569) (lf 16711868569)) (node (lf 17114800375) (lf 855758700152094728) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597573) (lf 3293455) (lf 7305676342096147333132) (lf 1597573)) (node (lf 3422871587) (lf 131948912214027) (lf 3422871587) (lf 3422871587)) (node (lf 12819292335) (lf 98961684234292) (lf 12819292335) (lf 12819292335)) (node (lf 15369789635) (lf 9371999949413457674326) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887652990688889487364) (lf 3522881) (lf 7305658333195195957270) (lf 9887652990688889487364)) (node (lf 1515685) (lf 8412580072309605793816) (lf 1515685) (lf 1515685)) (node (lf 118211393151171) (lf 963870381587464246) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407546245347) (lf 1103512759985618956) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14161191059) (lf 3539313) (lf 7453376408669798318116) (lf 14161191059)) (node (lf 35737416622125) (lf 105563585773596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080987069898670224) (lf 9150566950839874437184) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 202317723713584) (lf 134703731900490) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1269787) (lf 981879285827190828) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503480342) (lf 8043645201829859950636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244874) (lf 136354072559706) (lf 122060489244874) (lf 122060489244874)) (node (lf 2105593) (lf 7305676339897124077576) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630585349) (lf 3277083) (lf 828747003763834900) (lf 4630585349)) (node (lf 55528894341157) (lf 1080987064931844192) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624272048) (lf 981883680853753908) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 9150666044325327929434) (lf 15906676933) (lf 15906676933))) (node (node (lf 385055) (lf 3342667) (lf 7674737329858134196246) (lf 385055)) (node (lf 11745452195) (lf 1026904284635758616) (lf 11745452195) (lf 11745452195)) (node (lf 12175256455500754599946) (lf 8634058111277509328950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726061) (lf 1103478675795738646) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 3416479) (lf 8191237165519779430438) (lf 99516071190675)) (node (lf 132504104607919) (lf 123155772080156) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569875) (lf 15033172040) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107209818288) (lf 1103503968053215306) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143888236557) (lf 1008906381149601846) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 136350985551916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 139653412798566) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204310388927) (lf 7305793433487435923464) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 7231916391796985692180) (lf 13221798021)) (node (lf 125906229502117) (lf 8412417942723020161048) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 9371927873127721943092) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 9371999957110039068772) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695903) (lf 3195229) (lf 882796790993436704) (lf 1695903)) (node (lf 130303739125901) (lf 9150638986443679940632) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 9372062982216054931510) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833871) (lf 134705073340448) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 47830836387863) (lf 864774700399067160) (lf 7674737344151785357360) (lf 47830836387863)) (node (lf 3691405347) (lf 8855401011470265925660) (lf 3691405347) (lf 3691405347)) (node (lf 14430134423) (lf 1035953265466703944) (lf 14430134423) (lf 14430134423)) (node (lf 1728691) (lf 7010429355525432049672) (lf 1728691) (lf 1728691))) (node (node (lf 4228128799) (lf 123154362794056) (lf 4228128799) (lf 4228128799)) (node (lf 16711688377) (lf 8486484153190006341676) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 1053962166686400596) (lf 140202833862815) (lf 140202833862815)) (node (lf 17248952513) (lf 6272559594774731063308) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548871) (lf 3293449) (lf 101164465258508) (lf 548871)) (node (lf 53330676293657) (lf 15301640203) (lf 53330676293657) (lf 53330676293657)) (node (lf 11732417495893667069982) (lf 8264961099116549947444) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17248821457) (lf 1117024657037197396) (lf 17248821457) (lf 17248821457))) (node (node (lf 684626317392527492) (lf 3359031) (lf 828747003898052630) (lf 684626317392527492)) (node (lf 11208532105) (lf 8486313005409049673752) (lf 11208532105) (lf 11208532105)) (node (lf 15302434948) (lf 1080963973643829302) (lf 15302434948) (lf 15302434948)) (node (lf 2040039) (lf 1103492968507588616) (lf 2040039) (lf 2040039))) (node (node (lf 936845489248239752) (lf 3441003) (lf 1071964470836232224) (lf 936845489248239752)) (node (lf 7449600047) (lf 8855247889082935050268) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 1026926274868314176) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 1103490771766001706) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 18143619751945) (lf 85767544340491) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098979476296319124) (lf 810742496564248620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354475983000) (lf 119861129461846) (lf 136354475983000) (lf 136354475983000)) (node (lf 17114783959) (lf 999873890375434248) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597575) (lf 3277077) (lf 882806691430170636) (lf 1597575)) (node (lf 15235063971) (lf 1035945571099918422) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 1144013269854912564) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 8486511200076538052698) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 3227973) (lf 7674638250666331865110) (lf 95118293049477)) (node (lf 1450121) (lf 981868287690866712) (lf 1450121) (lf 1450121)) (node (lf 1035945575395639430) (lf 1035927976699134006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307900137643) (lf 1103473178103300116) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013756563) (lf 3473779) (lf 828755801064947750) (lf 12013756563)) (node (lf 62126769446957) (lf 8486367050803601473564) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 8634103152771341254720) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 1103489673596534846) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87421711769747) (lf 98965106884660) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 94563637723180) (lf 105015777091735) (lf 105015777091735)) (node (lf 794715) (lf 128657893703776) (lf 794715) (lf 794715)) (node (lf 2105581) (lf 7305703361494888349704) (lf 2105581) (lf 2105581)))) (node (node (node (lf 2483200005) (lf 3178785) (lf 891794094777696276) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 1080989262411497483) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441873584) (lf 1053941275965423668) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892455) (lf 8855473106447699329120) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 3260753) (lf 101165404782618) (lf 1187979)) (node (lf 1417261) (lf 1116976278525345816) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 8412724203990356328502) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218402152620) (lf 1103496267982045206) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516071190661) (lf 3441023) (lf 7305703380186586021930) (lf 99516071190661)) (node (lf 106114751766673) (lf 131951865233436) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704818709) (lf 16107044936) (lf 5704818709) (lf 5704818709)) (node (lf 811059) (lf 5460866824533992112136) (lf 811059) (lf 811059))) (node (node (lf 2214830101) (lf 12886007872) (lf 2214830101) (lf 2214830101)) (node (lf 101717107974297) (lf 1008900880974118956) (lf 101717107974297) (lf 101717107974297)) (node (lf 105784551419033653416149022) (lf 136355548954736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153061708850118846) (lf 8781532959386884407304) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 188423) (lf 3244331) (lf 891813891221798932) (lf 188423)) (node (lf 1368103) (lf 9150287705672744402968) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 9150593965840568942644) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 9372063008604333998182) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957193) (lf 3318163) (lf 101166881308704) (lf 1140957193)) (node (lf 130303739076749) (lf 6715389547731715719196) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1026926274868215872) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 134702523777060) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84023517546408279848181766) (lf 10200743947) (lf 891820490707484740) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 9371927859933582409756) (lf 12148170915) (lf 12148170915)) (node (lf 16577650887) (lf 1053968763756265544) (lf 16577650887) (lf 16577650887)) (node (lf 2007221) (lf 8191020976244990836744) (lf 2007221) (lf 2007221))) (node (node (lf 6375596059) (lf 136348502523976) (lf 6375596059) (lf 6375596059)) (node (lf 12819259547) (lf 9371927868729675431980) (lf 12819259547) (lf 12819259547)) (node (lf 140202699612319) (lf 1035951066443415636) (lf 140202699612319) (lf 140202699612319)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 936825693675978764) (lf 286739)) (node (lf 87046201075363972919820304) (lf 16107044875) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 8855419057754612645974) (lf 7181475939) (lf 7181475939))) (node (node (lf 614411) (lf 3244351) (lf 101165136347158) (lf 614411)) (node (lf 1450151) (lf 100065759117336) (lf 1450151) (lf 1450151)) (node (lf 56630687899719) (lf 119858981978166) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549855972) (lf 1103463281961631756) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 3422724115) (lf 3285391) (lf 828753601907441700) (lf 3422724115)) (node (lf 16040468655) (lf 100066027552796) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540187664) (lf 1144019866924777536) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9372026984762366017710) (lf 1103489672657010736) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715094462613) (lf 1035913685531148316) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 128657222615126) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 7674584199774221926408) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3277079) (lf 7305766414088694906892) (lf 1335443)) (node (lf 12013887651) (lf 1026940568519524359) (lf 12013887651) (lf 12013887651)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8634103167064992415834) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523466) (lf 3260743) (lf 936849887629803542) (lf 774704907479523466)) (node (lf 58827026571307) (lf 125354526933016) (lf 58827026571307) (lf 58827026571307)) (node (lf 40136939708425) (lf 1144014369366638646) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 1103489670777962516) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29139004465171) (lf 3408249) (lf 882806693175001126) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 85767544700956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839151123) (lf 9150620994035402981440) (lf 5839151123) (lf 5839151123)) (node (lf 16175194289) (lf 1103496271069052996) (lf 16175194289) (lf 16175194289))) (node (node (lf 120407060603027) (lf 1026919677798285319) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 1116987273641525292) (lf 105015642841239) (lf 105015642841239)) (node (lf 794653) (lf 126459138850916) (lf 794653) (lf 794653)) (node (lf 69826438225983) (lf 891813890416492552) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 10000343173) (lf 3326241) (lf 7674584206371291693076) (lf 10000343173)) (node (lf 125906229436579) (lf 1080992560946429963) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570601027) (lf 8043744285419708792884) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 9371999954911015813216) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 3391829) (lf 891813891624452122) (lf 1695889)) (node (lf 26941055082509) (lf 9371909843336049639448) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212746) (lf 8855464076158700388406) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856929871) (lf 1103478676064174106) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 810733705035423890) (lf 83571943604235) (lf 7674737340853250474026) (lf 810733705035423890)) (node (lf 16174817457) (lf 981870486714220572) (lf 16174817457) (lf 16174817457)) (node (lf 47834326425623) (lf 128649974677576) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007267) (lf 7674476113383164837896) (lf 2007267) (lf 2007267))) (node (node (lf 86321998758028) (lf 1008911878707740736) (lf 86321998758028) (lf 86321998758028)) (node (lf 12416639129) (lf 1080958476085788716) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195735) (lf 1008923970718318676) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249067257) (lf 7674755336560062316552) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1237127) (lf 3440941) (lf 7305766418486741418004) (lf 1237127)) (node (lf 10846928735012479320070) (lf 774702704428941336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 8855473082258443518004) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 9372063014101892137072) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 3391845) (lf 107764488110112) (lf 2214731785)) (node (lf 1062944631225090188) (lf 7895981168451274506268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 1144019866924679232) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332299202606) (lf 1103496268921569316) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 100615985504407) (lf 1008889888475185176) (lf 909835988728627270) (lf 100615985504407)) (node (lf 12282388627) (lf 9371972895929856196636) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1144042956669141064) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 7231799291609604079624) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671579287) (lf 688135) (lf 10671579287) (lf 10671579287)) (node (lf 12752142490) (lf 8634103141776224976940) (lf 12752142490) (lf 12752142490)) (node (lf 9371954918371161194654) (lf 1144037459110920276) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293443) (lf 8191020978444014092300) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 828753600296828940) (lf 1106053)) (node (lf 2617548835) (lf 17046683659) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372703) (lf 8486367063997741006900) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181459523) (lf 8634103164865969160278) (lf 7181459523) (lf 7181459523))) (node (node (lf 1663115) (lf 3375425) (lf 936831191234117654) (lf 1663115)) (node (lf 12416589989) (lf 9150404799263056248856) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 128655075131446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098538) (lf 134702523580428) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5570224147) (lf 3408241) (lf 891813892295540772) (lf 5570224147)) (node (lf 12819226791) (lf 8855256896282189807644) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 8412697187890150195264) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372022478413690945710) (lf 1103503966308384816) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268876937) (lf 11543085067) (lf 10268876937) (lf 10268876937)) (node (lf 11437260579116744491030) (lf 9150404810258172526636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 125358956118106) (lf 52232909840411) (lf 52232909840411)) (node (lf 25233924214) (lf 7305658325498614562824) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1089541) (lf 3490073) (lf 7231799298206673846292) (lf 1089541)) (node (lf 29140078338083) (lf 1080983766665396314) (lf 29140078338083) (lf 29140078338083)) (node (lf 175926222913568) (lf 131953475846196) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719848296484) (lf 8855473103149164445786) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385041) (lf 3490121) (lf 7305793441184017317910) (lf 385041)) (node (lf 11745468587) (lf 136349643374616) (lf 11745468587) (lf 11745468587)) (node (lf 1477220814650114056) (lf 8855401025763917086774) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1062978719843958954) (lf 1103512760522489876) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 46732801187861) (lf 3506553) (lf 999900283486847014) (lf 46732801187861)) (node (lf 106114751783085) (lf 1144000075715379228) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 9372026958916594040896) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 1103496271203270726) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111123) (lf 100064618512438) (lf 14698111123) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 119858310889516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 139653278580836) (lf 53332690034775) (lf 53332690034775)) (node (lf 1720444884026638398) (lf 1071957875511640072) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 7674593213570546450452) (lf 11074117765)) (node (lf 12148056197) (lf 7084252369413516525592) (lf 12148056197) (lf 12148056197)) (node (lf 5570650179) (lf 8486484157588052852788) (lf 5570650179) (lf 5570650179)) (node (lf 13208400238163494748198) (lf 8855473108646722584676) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302663) (lf 3359063) (lf 101166075904032) (lf 1302663)) (node (lf 1351106279510409228) (lf 8855464059666025971736) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 9150639002936354357302) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897071) (lf 16443179040) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 1105931) (lf 7305793455477668479024) (lf 1237015)) (node (lf 1466419) (lf 1053928081825890332) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 1035945568885194824) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023635) (lf 6051198663690790535176) (lf 2023635) (lf 2023635))) (node (node (lf 10537304204) (lf 589835) (lf 10537304204) (lf 10537304204)) (node (lf 136902151184565) (lf 8265105209906579554348) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025162959) (lf 1117010363385823316) (lf 123710025162959) (lf 123710025162959)) (node (lf 17249018097) (lf 5682263784414951669772) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 40133852209157) (lf 3244337) (lf 8191237155624174780436) (lf 40133852209157)) (node (lf 88859811120685952352403462) (lf 9150359763266782461976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042054213) (lf 105565330604086) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 134699301470216) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 3539301) (lf 122058139484192) (lf 5436088337)) (node (lf 3288719399) (lf 6715425576528734748700) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 123158187999296) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090831) (lf 134702523793446) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7895918115861830975622) (lf 1116976279532273688) (lf 936859785516154954) (lf 7895918115861830975622)) (node (lf 169328347856932) (lf 8855491083462813499420) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804116066455) (lf 14630469716) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 7231817306008113594376) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966579351) (lf 14362402902) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 9371999926323713490988) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1117018059967332436) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 7010438364923710062604) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 828747003226963980) (lf 155653)) (node (lf 35736342732817) (lf 15033524320) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956063) (lf 100067638165556) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321425) (lf 1080992560946430036) (lf 15101321425) (lf 15101321425))) (node (node (lf 9740205143287027277830) (lf 3424565) (lf 8781587009179482718228) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 810731501447970840) (lf 15503646887) (lf 15503646887)) (node (lf 125357547602052) (lf 1026920777310076982) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892581) (lf 1103486371437723656) (lf 1892581) (lf 1892581))) (node (node (lf 11879456905) (lf 3539303) (lf 891820483057057824) (lf 11879456905)) (node (lf 7449468971) (lf 8043591149838238384156) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 139650862661696) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485287) (lf 1103496269055787046) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143619768341) (lf 85766739034123) (lf 7674737355146901635140) (lf 18143619768341)) (node (lf 99517816152213) (lf 9372062967922403770396) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950489) (lf 16107044948) (lf 16711950489) (lf 16711950489)) (node (lf 16712130775) (lf 882780298318970888) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1138823) (lf 3326223) (lf 828759097855049740) (lf 1138823)) (node (lf 6644097059) (lf 136348502523988) (lf 6644097059) (lf 6644097059)) (node (lf 12819292319) (lf 981883680853655604) (lf 12819292319) (lf 12819292319)) (node (lf 15369789603) (lf 9372026971011221946454) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887652997286160605194) (lf 3547567) (lf 7674593214670058078230) (lf 9887652997286160605194)) (node (lf 1351817) (lf 8633941001194523066392) (lf 1351817) (lf 1351817)) (node (lf 127008023044291) (lf 981884780365381686) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407546245323) (lf 1103464382010146836) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10403111059) (lf 3359091) (lf 7674737337554715590692) (lf 10403111059)) (node (lf 62125695688749) (lf 864776895999770652) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898670224) (lf 9371927879724791709760) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1657386792661942320) (lf 134704134553680) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10404098780955983101962) (lf 1053936877918584843) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015777091763) (lf 8633941012189639344172) (lf 105015777091763) (lf 105015777091763)) (node (lf 122060489244826) (lf 139652607492186) (lf 122060489244826) (lf 122060489244826)) (node (lf 17249018041) (lf 7674611221371986198536) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1409392645) (lf 3326235) (lf 7305604288900155785236) (lf 1409392645)) (node (lf 55528357404677) (lf 1117015861950873696) (lf 55528357404677) (lf 55528357404677)) (node (lf 1153027620231119024) (lf 1008905279020630068) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 9372026973210245202010) (lf 15906676901) (lf 15906676901))) (node (node (lf 647199) (lf 3178833) (lf 8191246163922941165590) (lf 647199)) (node (lf 15772016811) (lf 1035911484024717336) (lf 15772016811) (lf 15772016811)) (node (lf 12175328513094792527882) (lf 8855419040162426601526) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 134702523662358) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626131) (lf 3359103) (lf 7453376409769309945894) (lf 99516339626131)) (node (lf 12953460909) (lf 125354795368476) (lf 12953460909) (lf 12953460909)) (node (lf 981902380672499858) (lf 15301640264) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974947) (lf 1103512764146368586) (lf 974947) (lf 974947))) (node (node (lf 2214830107) (lf 1080963973643681803) (lf 2214830107) (lf 2214830107)) (node (lf 9076653868811560468630) (lf 139649520484396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 131957099724906) (lf 69825364451407) (lf 69825364451407)) (node (lf 140204310257855) (lf 7453367386077380771848) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 7674638249566820237332) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 8486204919017992585240) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235326147) (lf 8486511179185817124916) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 9372026978707803340900) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695919) (lf 3162463) (lf 891803990382395424) (lf 1695919)) (node (lf 97318390243469) (lf 9150666008041444212760) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 12885491776) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833839) (lf 134706147213344) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 47832447000599) (lf 83571943997464) (lf 882809992917844030) (lf 47832447000599)) (node (lf 3691405331) (lf 8265123215508996046876) (lf 3691405331) (lf 3691405331)) (node (lf 14967038151) (lf 1053967664244621384) (lf 14967038151) (lf 14967038151)) (node (lf 1108019663920054450) (lf 7231790284410349322248) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375612447) (lf 128649974579207) (lf 6375612447) (lf 6375612447)) (node (lf 16711622809) (lf 8634058105779951190060) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099727) (lf 1080983764853276756) (lf 122610245099727) (lf 122610245099727)) (node (lf 17248821441) (lf 6493920523659648335884) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155659) (lf 3326217) (lf 855760899175350284) (lf 155659)) (node (lf 87045020344130017658339344) (lf 15435874315) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96114251527134608588390430) (lf 8412535051706494795828) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140752589668560) (lf 1144046255204073556) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 106507) (lf 3408183) (lf 7010456384819777716246) (lf 106507)) (node (lf 1368229) (lf 8855247886883911794712) (lf 1368229) (lf 1368229)) (node (lf 1630279) (lf 1144014369366540342) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 1103496267042521096) (lf 1974501) (lf 1974501))) (node (node (lf 1204243) (lf 3457387) (lf 909835981346619424) (lf 1204243)) (node (lf 11879702699) (lf 9150395794262824747036) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 1035933474257272896) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485231) (lf 1103503965905731626) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261025489527685128) (lf 981870486713761803) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9002839869819446395028) (lf 8043591158634331406380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16644751512) (lf 123159664394326) (lf 16644751512) (lf 16644751512)) (node (lf 17114783927) (lf 828752500516749320) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204363) (lf 3162391) (lf 891813890684928012) (lf 1204363)) (node (lf 11476983971) (lf 1117010364392734806) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833775) (lf 12080283700) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442819) (lf 8855446081551400173658) (lf 15772442819) (lf 15772442819))) (node (node (lf 6346382602072256233604) (lf 3162439) (lf 855785094336987158) (lf 6346382602072256233604)) (node (lf 1515657) (lf 1143997876692123672) (lf 1515657) (lf 1515657)) (node (lf 1035945575865442438) (lf 1053942375477051446) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962059) (lf 1103478675661520916) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 3506547) (lf 828759099599880230) (lf 14161240211)) (node (lf 62125695672337) (lf 8633941003393546321948) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 8855464081656258527296) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107185) (lf 1103490773108179006) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671595675) (lf 98961684070411) (lf 10671595675) (lf 10671595675)) (node (lf 135802505339063) (lf 981879282807144492) (lf 135802505339063) (lf 135802505339063)) (node (lf 745557) (lf 131956428636256) (lf 745557) (lf 745557)) (node (lf 2007277) (lf 7674638242969750470664) (lf 2007277) (lf 2007277)))) (node (node (node (lf 4630683653) (lf 3211553) (lf 936830091722489876) (lf 4630683653)) (node (lf 11611185315) (lf 1117018060974129252) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 1080962874132299828) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 9371981940512506298464) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187975) (lf 3293521) (lf 855768595756744730) (lf 1187975)) (node (lf 26941055131685) (lf 1143997876692221976) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 8634085132875273601078) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 1103503964563554326) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 3473791) (lf 882806693443436586) (lf 99516339626117)) (node (lf 132504104607917) (lf 136349911810076) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531270608053633044) (lf 16643981384) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 679987) (lf 828739306377019400) (lf 679987) (lf 679987))) (node (node (lf 1946329101) (lf 12885426187) (lf 1946329101) (lf 1946329101)) (node (lf 12953526455) (lf 1026915279752036396) (lf 12953526455) (lf 12953526455)) (node (lf 105785658228184424664121374) (lf 139654083887216) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153061708849987774) (lf 7674737322161552801800) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 319495) (lf 3260715) (lf 936849887495585812) (lf 319495)) (node (lf 30239724199971) (lf 9371648634557661675544) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161633475) (lf 9371954894725486215220) (lf 14161633475) (lf 14161633475)) (node (lf 16577781927) (lf 9150666053121420951658) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214731789) (lf 3342687) (lf 882802288551657504) (lf 2214731789)) (node (lf 792728653582860428) (lf 774704902646890524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 1035933474257174592) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567834670) (lf 1103486373316771876) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84023517546408279781031942) (lf 83571944095768) (lf 936856486981271620) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 8486511165991677591580) (lf 12148170899) (lf 12148170899)) (node (lf 14430036119) (lf 1080990361923141704) (lf 14430036119) (lf 14430036119)) (node (lf 2023543) (lf 8781316786604770230280) (lf 2023543) (lf 2023543))) (node (node (lf 4228112407) (lf 139646433034247) (lf 4228112407) (lf 4228112407)) (node (lf 12819194011) (lf 8634085127377715462188) (lf 12819194011) (lf 12819194011)) (node (lf 140202699579599) (lf 1053965465221333076) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 1071933684510359564) (lf 548883)) (node (lf 87046201075363972919787536) (lf 16644104312) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575583) (lf 864790090139303988) (lf 12953575583) (lf 12953575583)) (node (lf 6778806339) (lf 9150566962934502342742) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155211) (lf 3277119) (lf 855766396733489174) (lf 1155211)) (node (lf 12416508041) (lf 819738700702728216) (lf 12416508041) (lf 12416508041)) (node (lf 56630687883331) (lf 123157516910646) (lf 56630687883331) (lf 56630687883331)) (node (lf 1925227) (lf 134699569905676) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 3309935) (lf 828755800930730020) (lf 5570207763)) (node (lf 11745452199) (lf 819740899725983772) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771728) (lf 8043744292016778559552) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8855513644349823500462) (lf 1103490772168654896) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893333) (lf 1080949681804935196) (lf 10268893333) (lf 10268893333)) (node (lf 30239992635415) (lf 819749695819005996) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087627) (lf 131955757547606) (lf 6376087627) (lf 6376087627)) (node (lf 9372063017957162926262) (lf 828753600028393480) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1597587) (lf 3293463) (lf 7453376395475658784780) (lf 1597587)) (node (lf 15235113123) (lf 1026940571136852058) (lf 15235113123) (lf 15235113123)) (node (lf 35738356162593) (lf 125356405981236) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542276) (lf 8855464095949909688410) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 774704907278172292) (lf 3293511) (lf 999900282413105174) (lf 774704907278172292)) (node (lf 10994466657705893576714) (lf 126454038577176) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120453641) (lf 8043744286519220420662) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690250) (lf 1103490770289606676) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 29139004497941) (lf 3424633) (lf 891813892429758502) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 1035913683047874588) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107586627) (lf 9371981922920320254016) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 1103503967650562116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698127515) (lf 1080962874132037643) (lf 14698127515) (lf 14698127515)) (node (lf 105015642742935) (lf 1144008871808401452) (lf 105015642742935) (lf 105015642742935)) (node (lf 696349) (lf 128658162139236) (lf 696349) (lf 696349)) (node (lf 1720444884563640414) (lf 909828288926007304) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 828753600833699860) (lf 11074084997)) (node (lf 12148121765) (lf 1144042956669141003) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 8412679166894570913844) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 9372026976508780085344) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302667) (lf 3473749) (lf 936849887898239002) (lf 1302667)) (node (lf 1351106279510458404) (lf 8634085116382599184408) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053962173196812426) (lf 9371972910223507357750) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856929839) (lf 134701180551200) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 810731505810817156) (lf 100064618266635) (lf 882806693846089776) (lf 810731505810817156)) (node (lf 16174686353) (lf 1008892084881096732) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 131948912214088) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 5534689829625983565832) (lf 2007251) (lf 2007251))) (node (node (lf 10537353364) (lf 1035933474257108999) (lf 10537353364) (lf 10537353364)) (node (lf 16711622839) (lf 1116987273641623596) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195727) (lf 1026938369496236116) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249067249) (lf 8191291192222633558024) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1368199) (lf 3522861) (lf 7674701299961603538964) (lf 1368199)) (node (lf 10847144907794593103878) (lf 8043555118842196099096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734143692867) (lf 9371981916323250487348) (lf 46734143692867) (lf 46734143692867)) (node (lf 127008828350631) (lf 1103458883646619656) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 3424613) (lf 108863999754272) (lf 3288473609)) (node (lf 1062946280693858444) (lf 8486276978811053899804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 12885590080) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 1103503965503078436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 118209782161559) (lf 1026904284635267079) (lf 936857586492899398) (lf 118209782161559)) (node (lf 1466531) (lf 8634112140179386712092) (lf 1466531) (lf 1466531)) (node (lf 135804653068487) (lf 1144046255204073544) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 7305586267904576503816) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819095707) (lf 1106004) (lf 12819095707) (lf 12819095707)) (node (lf 12752076954) (lf 9371972904725949218860) (lf 12752076954) (lf 12752076954)) (node (lf 9371954918371161129118) (lf 1035953265466703956) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 7305658327697637818380) (lf 1138821)) (node (lf 2885984291) (lf 123154362794068) (lf 2885984291) (lf 2885984291)) (node (lf 140200686117047) (lf 8633941016587685855284) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181459491) (lf 8855464093750886432854) (lf 7181459491) (lf 7181459491))) (node (node (lf 1155085) (lf 3408193) (lf 7305649325995941199894) (lf 1155085)) (node (lf 11879620745) (lf 105563317338136) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821732469624815622) (lf 131953610063926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545428901930) (lf 1103489670241091596) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10134659219) (lf 3441009) (lf 936849888569327652) (lf 10134659219)) (node (lf 16040452263) (lf 9150404801462079504412) (lf 16040452263) (lf 16040452263)) (node (lf 131956429430990) (lf 8486484164185122619456) (lf 131956429430990) (lf 131956429430990)) (node (lf 1974385) (lf 1103512762401538096) (lf 1974385) (lf 1974385))) (node (node (lf 12416393365) (lf 94563637493767) (lf 12416393365) (lf 12416393365)) (node (lf 11437512784544503578662) (lf 9371765739143089799212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 126458467762266) (lf 122610245066955) (lf 122610245066955)) (node (lf 25233924214) (lf 7674593206973476683784) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 872488965) (lf 3162395) (lf 7305586274501646270484) (lf 872488965)) (node (lf 55528357404707) (lf 1144034161180262490) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115691389105) (lf 136351522422836) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676963) (lf 9371981937213971415130) (lf 15906676963) (lf 15906676963))) (node (node (lf 647185) (lf 3162443) (lf 7674728322658879438870) (lf 647185)) (node (lf 11611234467) (lf 139648178307096) (lf 11611234467) (lf 11611234467)) (node (lf 1477224663142154248) (lf 9371909859828724056118) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1071985919098699946) (lf 134700240994326) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801122309) (lf 3539321) (lf 1071957877524906022) (lf 46732801122309)) (node (lf 132503030849709) (lf 10469670940) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 688200) (lf 14430134467) (lf 14430134467)) (node (lf 17248952529) (lf 1103503967784779846) (lf 17248952529) (lf 17248952529))) (node (node (lf 8043492070650799079562) (lf 100064886947894) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 128658296356966) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358953199) (lf 7231979435594699227144) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 8781397857995132813332) (lf 13221601413)) (node (lf 15369412773) (lf 702645109585575960) (lf 15369412773) (lf 15369412773)) (node (lf 97322144410151951708749891) (lf 8634058110177997701172) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13208400242012120989734) (lf 9371981942711529554020) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433735) (lf 3408215) (lf 891802890870751264) (lf 1433735)) (node (lf 97318390292645) (lf 9371972893730832941080) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 9371999931821271629878) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574799) (lf 134703328296992) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 30238247673875) (lf 117656804573195) (lf 7674728336952530599984) (lf 30238247673875)) (node (lf 3691421747) (lf 1080949679992766492) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248573974) (lf 1035947767908483144) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023603) (lf 6124985639985762959368) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 9060384840) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 8412679162496524402732) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 1144031961552699476) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249018081) (lf 666609712812425228) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 40133852274697) (lf 3260721) (lf 7453376399873705295892) (lf 40133852274697)) (node (lf 11745419427) (lf 9371720692151699734552) (lf 11745419427) (lf 11745419427)) (node (lf 55531042021381) (lf 864791189650931766) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805189808295) (lf 1103472077786349576) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 3359079) (lf 130854232637472) (lf 5436219409)) (node (lf 4228259887) (lf 7084360458003596869660) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 125357211287616) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090799) (lf 1103486373450989606) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026202252887867526) (lf 1143997877296545816) (lf 999913478834339920) (lf 7896026202252887867526)) (node (lf 169328347856916) (lf 9150638988642703196188) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798001593970114710) (lf 15033172052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 7305604282303086018568) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211759) (lf 9150666019036560490540) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338129) (lf 1144039658134208596) (lf 6510338129) (lf 6510338129)) (node (lf 3514795) (lf 7305586270103599759372) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 7305604284502109274124) (lf 286725)) (node (lf 53330676293661) (lf 15301640199) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216672815) (lf 819754093865517108) (lf 69823216672815) (lf 69823216672815)) (node (lf 17248821471) (lf 1117021358502264916) (lf 17248821471) (lf 17248821471))) (node (node (lf 10268778629) (lf 3473717) (lf 693636808134836246) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 7896017195049270280216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125357547602052) (lf 1035927976699035702) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712081639) (lf 1103489669972656136) (lf 16712081639) (lf 16712081639))) (node (node (lf 14026940553) (lf 3359083) (lf 936856480001851424) (lf 14026940553)) (node (lf 4228243495) (lf 8412526031313100505116) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434569) (lf 981890277923520576) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407411994831) (lf 1103503965637296166) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 13745439023113) (lf 10469212167) (lf 8191291225207982391364) (lf 13745439023113)) (node (lf 101716973625493) (lf 810742495758942252) (lf 101716973625493) (lf 101716973625493)) (node (lf 16644833494) (lf 16643981396) (lf 16644833494) (lf 16644833494)) (node (lf 16712130743) (lf 891787497707929608) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1204359) (lf 3195157) (lf 7305703363693911605260) (lf 1204359)) (node (lf 11476967587) (lf 139647037456468) (lf 11476967587) (lf 11476967587)) (node (lf 17114325175) (lf 1035926877187407924) (lf 17114325175) (lf 17114325175)) (node (lf 15772475619) (lf 9372062999808240975958) (lf 15772475619) (lf 15772475619))) (node (node (lf 95117487743109) (lf 3457347) (lf 828759098526138390) (lf 95117487743109)) (node (lf 12416589961) (lf 10201137176) (lf 12416589961) (lf 12416589961)) (node (lf 963883583311200390) (lf 1008906378532257846) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407546245291) (lf 134700106776596) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013723795) (lf 3391859) (lf 8191246171619522560036) (lf 12013723795)) (node (lf 62126769446959) (lf 8043645193033766928412) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430928) (lf 8634085138372831739968) (lf 131956429430928) (lf 131956429430928)) (node (lf 202317723467824) (lf 134705074077790) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 85232590831888008332066826) (lf 12080021511) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107957911) (lf 9371810775139363586092) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489179290) (lf 125359358771296) (lf 122060489179290) (lf 122060489179290)) (node (lf 2039993) (lf 828759097586614280) (lf 2039993) (lf 2039993)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 101165002129428) (lf 2483134469)) (node (lf 55528894275589) (lf 1144037459715145824) (lf 55528894275589) (lf 55528894275589)) (node (lf 140750441922744) (lf 1026919677798547508) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 9372063002007264231514) (lf 15369543845) (lf 15369543845))) (node (node (lf 647215) (lf 3211601) (lf 8191291199919214952470) (lf 647215)) (node (lf 15771984035) (lf 1053925882802634776) (lf 15771984035) (lf 15771984035)) (node (lf 12175328519692063694858) (lf 9150566945342316298294) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175177901) (lf 1103489670912180246) (lf 16175177901) (lf 16175177901))) (node (node (lf 86321931657349) (lf 3383707) (lf 7674737338654227218470) (lf 86321931657349)) (node (lf 11879686289) (lf 126454307012636) (lf 11879686289) (lf 11879686289)) (node (lf 5704933445) (lf 15435874376) (lf 5704933445) (lf 5704933445)) (node (lf 974899) (lf 1103503968455868496) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 105557948628999) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719541) (lf 963864884029325356) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364418639) (lf 136355146301546) (lf 69825364418639) (lf 69825364418639)) (node (lf 140203773386943) (lf 7674728314962298044424) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3162411) (lf 855785094202769428) (lf 1105927)) (node (lf 125906229436549) (lf 8633778871607937433624) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624729795) (lf 8634085131775761973300) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 9150639029324633423974) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574581133446) (lf 3244383) (lf 936839987327189024) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 9372026936926361485336) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 105558754000960) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 1103473179177041956) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84022336846697872777953286) (lf 83567715745803) (lf 891817192172601406) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 8412697168098940895260) (lf 12282405043) (lf 12282405043)) (node (lf 16577716439) (lf 1080989262411497544) (lf 16577716439) (lf 16577716439)) (node (lf 2040053) (lf 7305577260705321746440) (lf 2040053) (lf 2040053))) (node (node (lf 2080595991) (lf 131948912115719) (lf 2080595991) (lf 2080595991)) (node (lf 9150449853405433594008) (lf 8855419034664868462636) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 140202699612375) (lf 1117012562409111636) (lf 140202699612375) (lf 140202699612375)) (node (lf 9482770504547611443392) (lf 828743704692031500) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 286731) (lf 3178765) (lf 891789696731185164) (lf 286731)) (node (lf 87046200935750735069642768) (lf 15704342539) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11732696719070564040734) (lf 9371765743541136310324) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1859683) (lf 1144050653250650196) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 3424567) (lf 7305604289999667413014) (lf 221195)) (node (lf 12416589991) (lf 9150395792063801491480) (lf 12416589991) (lf 12416589991)) (node (lf 56629748359235) (lf 12214501430) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040037) (lf 1103503963624030216) (lf 2040037) (lf 2040037))) (node (node (lf 1543675923) (lf 3539307) (lf 936857579513495584) (lf 1543675923)) (node (lf 11879702695) (lf 9371756723147742019612) (lf 11879702695) (lf 11879702695)) (node (lf 62127843385361) (lf 1053947873035190336) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452495) (lf 134702523875376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261025489527668744) (lf 1008892087498440732) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1098977826827436180) (lf 9371756731943835041836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354475983000) (lf 125358687682646) (lf 136354475983000) (lf 136354475983000)) (node (lf 16577781975) (lf 7231862342004387381256) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3211543) (lf 936849886958714892) (lf 1335435)) (node (lf 12013854883) (lf 1008926169741606919) (lf 12013854883) (lf 12013854883)) (node (lf 140200551833759) (lf 117659824472116) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442787) (lf 9150593986731289870426) (lf 15772442787) (lf 15772442787))) (node (node (lf 702640716170477700) (lf 3211591) (lf 882806692101259286) (lf 702640716170477700)) (node (lf 828759099600830600) (lf 10201235480) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466157489704943750) (lf 1080963973643927606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962027) (lf 134702523645972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 8191147093527231856678) (lf 7748434236364146507923)) (node (lf 62126769446929) (lf 9371810766343270563868) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107619411) (lf 9371972915721065496640) (lf 6107619411) (lf 6107619411)) (node (lf 17248952559) (lf 1103490773510832196) (lf 17248952559) (lf 17248952559))) (node (node (lf 120407194837147) (lf 981883684142137396) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 1026915279751938092) (lf 101717107859607) (lf 101717107859607)) (node (lf 745501) (lf 136354475212896) (lf 745501) (lf 745501)) (node (lf 17181868268) (lf 855785093397463048) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 4630814725) (lf 3244321) (lf 828752501322055700) (lf 4630814725)) (node (lf 12148056227) (lf 1144039658134208523) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 1116991671688134708) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 8855491120846208843872) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302673) (lf 3342673) (lf 891797393312579610) (lf 1302673)) (node (lf 26941055131661) (lf 8412679151501408124952) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 9150593966940080570422) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929895) (lf 1103512760656707606) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 891813892698193962) (lf 6641530511650192507012)) (node (lf 132503030833297) (lf 139648446742556) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 17046683720) (lf 1761367) (lf 1761367)) (node (lf 1666396739890462770) (lf 7231754255613330292744) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10477894764999764770828) (lf 105558753935367) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115288719513) (lf 1035922479140995116) (lf 106115288719513) (lf 106115288719513)) (node (lf 105785658228184424395685918) (lf 139654620758136) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153061708313116862) (lf 8191246156226359771144) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 581639) (lf 3309867) (lf 999900282278887444) (lf 581639)) (node (lf 56628540137507) (lf 6641602569237720039448) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235375299) (lf 8855464075059188760628) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 9372026982006338224234) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473613) (lf 3514795) (lf 891809487940616224) (lf 3288473613)) (node (lf 1062946280693907620) (lf 94568469331996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 1053947873035092032) (lf 14027448523) (lf 14027448523)) (node (lf 110620845065368920025317422) (lf 1103489671851704356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615582834835) (lf 83568521052171) (lf 999906881764573252) (lf 100615582834835)) (node (lf 1499315) (lf 8634085118581622439964) (lf 1499315) (lf 1499315)) (node (lf 16577650839) (lf 1144040757645852744) (lf 16577650839) (lf 16577650839)) (node (lf 8523817079) (lf 675614713043927048) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375596055) (lf 139647037456456) (lf 6375596055) (lf 6375596055)) (node (lf 12013887643) (lf 9150593961442522431532) (lf 12013887643) (lf 12013887643)) (node (lf 9371954918371161194702) (lf 1080987063388209236) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227907) (lf 7453151215494289850380) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 828752500785184780) (lf 548899)) (node (lf 87046201075363972785569808) (lf 16643981323) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 17114341567) (lf 8043645206227906461748) (lf 17114341567) (lf 17114341567)) (node (lf 7181492323) (lf 8855446079352376918102) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 3309887) (lf 882787994900365334) (lf 1269899)) (node (lf 1515687) (lf 7896026202248525037592) (lf 1515687) (lf 1515687)) (node (lf 56630687948871) (lf 125356540198966) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 1103472078054785036) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 3342703) (lf 828759099465662500) (lf 1812127763)) (node (lf 12819226795) (lf 8043600157037493141532) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 9371909865326282195008) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762365821102) (lf 1103492971191943216) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893321) (lf 1144000075715018763) (lf 10268893321) (lf 10268893321)) (node (lf 34638307581975) (lf 8043600165833586163756) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586635) (lf 136353804124246) (lf 6107586635) (lf 6107586635)) (node (lf 2039929) (lf 7010510420318724866056) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 3326231) (lf 7674737324360576057356) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1035947770123173978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028272) (lf 126455917625396) (lf 175926223028272) (lf 175926223028272)) (node (lf 195719848542244) (lf 9150612001129799385178) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 139271) (lf 3342663) (lf 1071957876451164182) (lf 139271)) (node (lf 90068884478223274941366282) (lf 128653061865496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 8265105215404137693238) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690218) (lf 1103496267847827476) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 46731190542357) (lf 3449251) (lf 909828290939273254) (lf 46731190542357)) (node (lf 11216124835161333678096) (lf 1053928081825792028) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107586579) (lf 9371999937318829768768) (lf 6107586579) (lf 6107586579)) (node (lf 16175177937) (lf 1103512763743715396) (lf 16175177937) (lf 16175177937))) (node (node (lf 10671579283) (lf 100060390408199) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322663) (lf 11543412780) (lf 135802505322663) (lf 135802505322663)) (node (lf 1567305452923551772) (lf 131956697071716) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 1720444884563640382) (lf 936849886690279432) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 7231871355800711905300) (lf 13221568645)) (node (lf 11611185285) (lf 6346382606463792283672) (lf 11611185285) (lf 11611185285)) (node (lf 5570617411) (lf 8265123228703135580212) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219142) (lf 9372063005305799114848) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433739) (lf 3490133) (lf 7453376403172240179226) (lf 1433739)) (node (lf 1351106279510458380) (lf 8486529178191163850776) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 9150620988537844842550) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574823) (lf 134701314785312) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 810733704834072708) (lf 105562176487435) (lf 891813893100847152) (lf 810733704834072708)) (node (lf 132504104607889) (lf 1026906483659014172) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856248672326) (lf 136347495596104) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007219) (lf 5682263782215928414216) (lf 2007219) (lf 2007219))) (node (node (lf 10537353356) (lf 589831) (lf 10537353356) (lf 10537353356)) (node (lf 12953526453) (lf 1144008871808499756) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 1035945568885194836) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249067233) (lf 8781587002582412951560) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1630343) (lf 3178801) (lf 7305793440084505690132) (lf 1630343)) (node (lf 10847144912192639614982) (lf 8412490000317058220056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55530236715075) (lf 8855491096656953032756) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941383) (lf 1103463281693196296) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 3457381) (lf 111063023042592) (lf 5435957257)) (node (lf 1433647) (lf 8633850931400998748188) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 117660629778496) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090855) (lf 1103512761596231716) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 118209782145171) (lf 1035911486239457304) (lf 999907981276201030) (lf 118209782145171)) (node (lf 1466515) (lf 8855473069064303984668) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 1144050653250650184) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 7674521149379438624776) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966579355) (lf 688139) (lf 14966579355) (lf 14966579355)) (node (lf 11946770586) (lf 9150620983040286703660) (lf 11946770586) (lf 11946770586)) (node (lf 9371954918370892693662) (lf 1053967664244621396) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3350935) (lf 675616912067182604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 7453232280287582666764) (lf 1204357)) (node (lf 6644080675) (lf 125353654517844) (lf 6644080675) (lf 6644080675)) (node (lf 140200686117039) (lf 9371810779537410097204) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504023779) (lf 9371972927815693402198) (lf 15504023779) (lf 15504023779))) (node (node (lf 80999653353768227677749252) (lf 3440961) (lf 7674584207470803320854) (lf 80999653353768227677749252)) (node (lf 1450149) (lf 864774696976515096) (lf 1450149) (lf 1450149)) (node (lf 98531217821735768226848774) (lf 136351656640566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 1103490769752735756) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403094675) (lf 3457393) (lf 7305793448880598712356) (lf 10403094675)) (node (lf 16040583343) (lf 9371765730346996776988) (lf 16040583343) (lf 16040583343)) (node (lf 123159329751184) (lf 8634058116775067467840) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129856716849) (lf 134703329247300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393353) (lf 94563637493771) (lf 12416393353) (lf 12416393353)) (node (lf 11437512784544503578646) (lf 864785691287486508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 128657491050586) (lf 122610245066907) (lf 122610245066907)) (node (lf 3080313) (lf 828755799051681800) (lf 3080313) (lf 3080313)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 7674521155976508391444) (lf 1409359877)) (node (lf 55528894275619) (lf 1026943869403299936) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744825) (lf 139650057355316) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789637) (lf 8855491117547673960538) (lf 15369789637) (lf 15369789637))) (node (node (lf 385035) (lf 3195211) (lf 8191237156723686408214) (lf 385035)) (node (lf 129204227498147) (lf 963853888913047576) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 8412697182392592056374) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 1103472078725873686) (lf 16175177963) (lf 16175177963))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 7305793449980110340134) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 117658213859356) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 14362001480) (lf 14430134419) (lf 14430134419)) (node (lf 16174948529) (lf 1103512763877933126) (lf 16174948529) (lf 16174948529))) (node (node (lf 1286173) (lf 963870384875814966) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 125355869110316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034719) (lf 131956831289446) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304358887647) (lf 7305766411889671651336) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 7305676346494193844244) (lf 11074183301)) (node (lf 15369281669) (lf 85772107743256) (lf 15369281669) (lf 15369281669)) (node (lf 13356277955) (lf 8855419039062914973748) (lf 13356277955) (lf 13356277955)) (node (lf 16040911075) (lf 8855491123045232099428) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695879) (lf 3424599) (lf 101166210138144) (lf 1695879)) (node (lf 97318390292621) (lf 8855473066865280729112) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 9150666024534118629430) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574767) (lf 134703462531104) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830433718291) (lf 123154362793995) (lf 8191237171017337569328) (lf 47830433718291)) (node (lf 3557187619) (lf 1116978477548601372) (lf 3557187619) (lf 3557187619)) (node (lf 14967038163) (lf 1080983764853276744) (lf 14967038163) (lf 14967038163)) (node (lf 1859795) (lf 6493920521460625080328) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 117653516124167) (lf 2214846491) (lf 2214846491)) (node (lf 16711622837) (lf 8265123224305089069100) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 1008926169741606996) (lf 123710025162911) (lf 123710025162911)) (node (lf 17249018049) (lf 6051198665889813790732) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9739988966106397196292) (lf 3309873) (lf 7674737328758622568468) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 6715425574329711493144) (lf 12282290339) (lf 12282290339)) (node (lf 11953868501719538221060) (lf 8043645207327418089526) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870067985174806694) (lf 1103473177297993736) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 3408231) (lf 891817184522125344) (lf 9731940489)) (node (lf 7449485359) (lf 810733699665920028) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 128655746220096) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 1103489671985922086) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026205551489900678) (lf 774704900767711243) (lf 1071971072872398928) (lf 7896026205551489900678)) (node (lf 1387137825643986964) (lf 9371999917527620468764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950551) (lf 15301640276) (lf 16711950551) (lf 16711950551)) (node (lf 7986798647) (lf 7674539163777948139528) (lf 7986798647) (lf 7986798647))) (node (node (lf 53330676293663) (lf 14630469643) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356211743) (lf 9372026947921477763116) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338081) (lf 1053968763756265556) (lf 6510338081) (lf 6510338081)) (node (lf 3547567) (lf 7674521151578461880332) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p41719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c8d352fd86321c6a410c2d301de484a13ac06d04e9032641080c8a5f70b2c97cc05101fe48e297bc10909e2039a97ac10925e713cc07352f1a4ba028a977c33f01cd0d061a080e69057244c41552ed8e3e144a975c43504194ba608181daa5cf024493952e5915a200a3fbc06901261fdc96152e38d121482970c83f115d4b7e1e983bca58301d496052dd8e3a148296dc657124e23fa95dc455257548fe91f80c8a5b30c0490a5241915e22fe4a088be903701a4064881b127e200c041800725650d3e1a780e6916303249208168903f032440d881f127e24bc40188b10102002424c52d38192206c40f893f125e200c45892d30931135e04d84d6a5af01d418780e6a5ab12dc28852cd83d2023c96652d38012020a269c09b09f2134a968c43516414b3e1cb9226a59b045c965c39724e54b2601e80a2a58f201c43552c389b601a422a92c2a58b01a4961c4b509354b0633784ac904b209406452bf8192206c49f880301054af6034818902d14aee34b84c8a533180494c52b9900e232295bc81b01914ad61a98448a567485c13a49279286249c3a752b188be120a953c069254d4abe403887aa55b17ec28f52ab81e602160348084a55306740ea52a7808201fa952c18901e60bec91352a380d248d2950c435066d49363008516a44f01a492688eb10c609cc0098007244d4936034880b106a493291fd23f04f122564898894a45303249148214a53f20c4420522d8032032491687ec90df23ac437529d80e607ec2b4817a915724bc455529b823a49f245bc899116d497692e80c8903b2074064522f819248bc0d251af819246bc28852998192145c8d7d1af10354a5e93b820ca52b201c40942b581220ad2949c8cf11322062934c09502020b949345291926a227a3fac7f5119d4a3e947813502722d6a947cac70276299a946c8eb0fe51ff63fe88d6926b24dc49a4823904603224a7c8e111de253a469c94311a54a2e0c2837ca5131a2438d5287a40a0dea942c7790b821ee2941c611234525164a3894524114a0627a80e6a4ff14042fa523b81fe48ea93ec07303f20eac0bc4867927e219a93dc2210ca609ea93cc92f10bd49de4278807925e201a936c06d24d949d60c4820ca4e701ac064924102d949c61bd926fa40a1e6a936c03f00fd20464a08810a423484419940b1812a02c2400c801128a1ee2935d19911e1487e3a7921f11e149a602d80aca4a70244036822124a60adc42e9267928221a291fd23f10bd499604a805b0163040c058526380da494a930c09b09a5497e0ef81c30192028492ec81b127e203a92dc0ef05a60cca91dc09500a202b242dc09b09de134a3fbc8b70feb03243fb88248fd7216c43187eb0fea200c45a923aa4b3207c064523ba476020a92bc92f1161495643188eb1169494e1108274a4a30b2c058524f88aa1554250524d80fe00140b3524b813e0cc4924c811248f250443c5245813613bc0735243a482032291ed23d019120c64978830a48320c491fc92f103d48f641091c702cd21fe3fa887ea477002424d5239812a02c2416c93f105948de035804101e6062491ac07f17d303245f488029087244c42140af812a02ba911d22310b548ce0f38166a46324fc42d483f928220fa456c93f115948be41f922d92822072915c84b041d48a65f4884a906720cc4898860a44f059c03f9225905a488e49f8802a4432134413c941104d487e4a38924a43b1fd4431521b929224264a18908a43303ec106521790c603243fa8822a42b0884139521386624846064887717d324fc40d491f929a1c8c3fdc7fb123d2f565ea85ad17d1483e12e91d0a41b13f42fc519d8ede4672448cbe10b5a2f323ffc7d50dfe1f2a118c7ff112108be11782310ec91ff63fe893aa407480c4a2520b8ee21e62904c76f0f71481e3ce837d240b24cc441c943110547f63b591fc8ff324d43fc889f086d480e40089310f3948061908436a3ff1df42498556a3fb0d9c1c551fb8ede1e728fcc229007147de3bd87b89117251c4454885910a10e43fc889ea3eb25144a38880a3e70d741be51f182ca0e7a494c9290e9d47be3c187caa3db17841ab483b8ffa20ea8f5c7f9111e0e7a46dc94711b547a61f983f506ea0b228f3c93711090d5e1ab834301cd479601980350c61478e11a83190591478619782090875477e18a82c8915311fc00c88a9127e1fa28eec7b50e42149e4a289471231147628e80d30a4d476e3bd84010739476600f80350905475e1f983f70132089c18b82c8a3ab105c1f951d38aee15c409751ab88ce46aa8e8c76b07ae0e228e7c85b127e21da8e6c7d90f5d472e03b84a90f1e129a8e4c8b3238f244c41951c58952470e330866b0ec947061b483888457036406f8038845308a41158764a37f01dc27b84a6a37b140407351bb824615128dcc4db0a29239649f88e4a36f04740a851b589e614928d9c511236322b48d7c93f118946b61898718a357026c27b84ce8c1318243d751a5813611848d251a989e217ce03b845f095117be2f980e30bdd469e03881070115469627784ce84a7099c1298038a3471e6c31b91a1926623ce4a188f2a33f1d8c3ad81f303ea0efa8cec79b0f6e466e4989199928e25128cbc12d037946563ba879ca3271e743a3837aa3230cac393518f845a0c54143518d86560b528c5c50b1b5d) (ReplayFast.packedGroup 6 0x4f7a9f4c93512154f9e1a28444a7cb1f141f953e389e64f8628d80e6a7bf184c34f53dd80da22d492b921d27b749640078274a7b3024c27388eea7af117c25353d582064f4e02e80aea7a3204445753cf89364f369728082a797072404f53c985fa10d420553c78c4e1ad29e2c2fd086a4f0e411889708154f0602184b309364efe9728080a77b14ec2d153bb8b3e465a9dcc0d301a24cbc3138716a6b3027c9ac820ea76f07b41cb8166a76b0c0411092471006219c15c53b38a76174c2d153b18ad206029d7c0f10092028a9a9c6c126a54eb602e9238a74f15b40be93a7268d4c3e317930ea75719c433b8764a7530c441ac53a7874e0ec4234c46b08d21d929d2c8b7093148be0488303245d488e9118274a747119424153a189e212a29cfc2e924714e761558fb4a7371c043e453998b76083a9cbc19925394e562b6817ca727086c953922304e54e461b38388a71f070c106538d89be23ba9c5c56d268d4e2603981f901cd4e1e02c9238a70b1e2c3eb85dd0f994e0e01e84b701024a54050538180c64c2a9bfc71d0ddd4df600d80aea45720b4915537ba6e610c23a0d21d25b11cee3a0873b0f5d4de6075803d00fd4dde1829258a6eb1e9c2c8537386de0fda9b8c6c705e54dbe20a80e6a6db0c440fe92f4a6d707f48de536982a205640908388a6cf1c6438b93658c4e1aea9b1c44f09314d8637d80e6a6bf04740c048a78ff6229a989c1f900e64c4a9aec17b006a129a9adc20f01424d66408884ca6af119424353498a024d229aac3b907661d9222ec45d114d46f618f91bca6a7188435d53519052204a9a7d277041d4d3632392bca69713f425353498f8e4cba958c06125614d1e27884a6a68b0dec441889d086d4d0e0b491c70fe14d06278851ea67f1cf439b87aea67b16a42fc533b85d61eba99cc43f0f5d4cde2b284a6a66b00dc24253338f4e1632998c8ef24554cbe18f8718a65b05141278038a65711d409f532982d24a7c0d353278ad205fa415c13f10561fc2992c45f095d4c8e1148268a643201c041531f89fe17ca98ec76b0ece0f9a98dc7f311014c66227849aa62f1b0c177530183f24bde08e8178a5e3231428852d58f8e0c7c218474f91c21d3a966c0072593201c03f52c583be070401f9296a57b117c24352bb8206148295bc6c305e14ace912807ea54b228c21c446588ca118c3b252a183d623ba3e0c31f0f8210c293dc7d70f1617743e4524b81de011c169924aa4a7494c0bd525f8ada12b2919c1892465494e3c983bc878715b425343bb87761d741e1524f84f2495424d524b811a492a410c08d1041493604692f0a47f01b4959523780da48fa8e2c0ed24bd251e03b91c48fef138c3fb47eb80de1faa4a1c1e1246d250607b92d4927f137c926493785fa4a82497c093257524b618392cc925701bc93d492989ca493a492c1e12601248603b92f6922f078495e491583c24a92489c4dd2589244604692c8921b0c04929408380d2020a03fc06900fd02060348080834b023c0d2427380da09ca051c08d01450ade04882b6834f023c0d341a9811e06a224ec06f0939126e037849a813f023404f44c58126131224cc06f0931128603784a0893f01bc24f427780da09da13dc06d04f509e6036827882db01ac0b6416980d605a20b5c06b02d5059e03581668987024c26144c78126131a050c08d0141029604680a48573024415c44c981261322483c9371251240649b890091bf24dc46f488f926e223a41cc937107123d649b88f490e3250c43848479286211a3f7c92f0fdd215e4978856905324bc41448ef927e4ada3f4c93f0fd122f649f8910914b24fc45e48a3914a228a444c8a5111121d645288749093229442448e191de238246bc8ef11ad22ee47788ba88bb248422e49039242243247ec921120522e649088b891ef248447b47f3928e1fca476c947120d23ae4a388fc9133226448b48e9913223b2467c899119d238e475891490b323ac42c4539922614e2468c91311d1214648988508b6f25042db47ed92821fb242ac94110a91d3e496874e914f24ac3a747f3924a1d3a2dbc8e30b6d14e6468853888bb229c22e40198fe600623f8c7f100311fbe3f780188fdb1fb400c47e98fd2006294bc0f300d24a5a988c06903be03d40c5803f03824a5a96cc06d25b148ce08b806b24654b060ef9310a53713c496051e38132478a8efc09923bd133e04d84ce816b025405a438d8ed60e321c7c76b071d134604d84d089ab026c26a428780ea0a1a164c099059112a603b84a882f301cc0bc417f80e605fa0c0c073030102b604a80ac81670254059417d80e605f20bdc07302f519263b4864887171dac1c543918ed60e421c4c76b0711465e04b9196837b025c0de44ab80ee12aa256c0770959129e03b84a68327064c94d51c18ed647028dfc467237d463e03a918ea62b1f5c3d75313863e4a0294bd29700fd4c46047811103820692987c62d007149b602c80aea48f03d49364869a48e21a2986c05101fe02ba985c6470909494604a9250895f01dc25753098bea17dc983c53b0b514c1637c87d50f9d225e4758896a42b0c1c03681e90816217c90a5303881e217e42f892f1125230e44c88c2907b24fc41e528d811a03bc1698047013d218e00c928d10c54c06087818502cd4bfe04b81f725e9022e038808aa34f)) (q (ReplayFast.packedGroup 6 0x41daabfc07700e23d9c2588f64aad701cc038956a82bb05840ae922caafb12d425b916aaaf7200c4568498aaf34f4405055778056006c3218486aaeb1b243d75573a54e200c13888eea68b0d749a253c1889e4f02ab8d423288555be3bb86d723b955aeab3956b1ec201cc038956d830a3dc2ab5c0732ace55a60388f80aacf559c0c4818b2071559e82381872125559613d883302d9558e0c490faaac3037caafc0cd0a3d557699f8524aab710dc4518950aab306d40ea554d8f4e5532aabc88306f955560c4818b207d554e20b844892ef01d4039842706de0f124b2c97712ca124c4b85421a8420e224f1c07500e60d9c1e049dd93ba16c44f155518b6225b2aa6c0df019a00ac00d86910a4a5534aa7c68f090d55360388fb700ee45d48b684b313ba1a3c50454e581be0334a72554b901222cc25a8499001202029e4c1e32791552617d93dcaa8f0bec91f47eb8fd609d2aa2c75f0ec608daaa1c36f07e555060f9953f8ada065c0bd553d843654ee1848274aa731444990d321119154de02880ff011554d611584a8aa6713fc254539b8faa4e6aa98c0d301a21f1c38d552f88c2133aa96c78d0f9554ae17f80ef24b154a62cd81a8aa4f02440478fa52a4b0fb47bf552383ce045c0b6552180d607bc411551f8a7a54762378764aa3716848d55519860209ea244c0610911545e0f6816ca653079c08b81c1030a4ca2a8ac65301261a5c110923f04ea2434432832d11321bbaa65d4cb0ddd4fde9fb879eaa1f543c9c28775084e1774a8a8b1b29065442a8ad50f0eea4e1421385b5195d544e27d86ad08de1342a88cda10b5a3612a87c7731b2954361e68446951305ec1e24a6395125434531813916ad543609a813b15852a265448b07026e311aa85c93311e618d2a14c6ff11b31e243e448d58f261d923a4c7e50f5d18e623d88d50a9a1d243a6863929aa0df246ac8d511b223dc4449428aa131d2c1bf550788f654163098634aa0705d43c99402aa030f2c8fe54c78f1a1074a6354038a76168c820857ca40b500c47b86370e8a1d2c3cd920506fd500e443893928060dfaa7fc69924361ed29c3c1d7270e0752a17c613285e1a62a7ec6cf0c2e1a62a7dc401087153e602e80b4a6cb026c04c9364a9ef11141908722a9eb45c47dd84b322f153ce7ca9133096644d2a78c8f5123953be30986372847508c47d54ed812a0264364826305e553ae12a8390a447488c04147ff8f121ffaa74c3fb0f9540861699020a9cf026c04b85a6a9cb1cc429254e3a1623dc425a90b2a9c346643db54df8d8a1ebaa6ec6bb0d7a1afc38c54db8d9a1edaa6cc139240d535e31b94d591ee221aa69c35d026a0df2a68c095012e0762a67c4e7299b1bcca65c8e31045532604d80970bae169a8f8c78123e1531e3ec87cca98b197c3b254c38d8e0bc2a60c6130c6d52fe12a82f2a3d71dd4a6050cba3d6252a821d4bf073d401604a8097219640140e49042a9830e7c3ce94bf846224f2983c09b012e4c1aa5ec76b0f5d52ee04a94b9812e075a483c907129552de11982350ec952d63b2823507ed52ce04882f9104552c628087c70e3152be27184550942490426454ad80da086c3f454ab89ce115432984a0a953194c24f54a7822e22c2a52c15909ad528e04984e511dd528618381f124b1527e0a58390a93b0164a4dc10105be48e2a4cc6950591525e3bb87b6a92b13fc25654938e7e13c42905491926a464a02ac0550115523e72285ad1c195236a448e0e9c8716b47214945928a24c2a45c613234552262d68e469c6f16b471b4d618b5a3582a43c63b290b46843cd54838a765032a40c6130c7151fea3480e7012e0fda504c9d908f62822a3ec5ad1c8151ee39194798ff624e2a3bd3f723294efe9df84988747133c35e439b87361d1c1d1505d85f60bfc82e5475859a0ad2a39c03d014151c62cd84c2a8df017c0aa546d9086205405041a583ce045c0d2546ba592204aa34c099062e039aa33c10f022e3f6aa32c03f00fd22c603588b0a8c7079c0d2929f02d14b1e96382b4a8c30b3ca2fc221056951760318038a8b71f5c3e454598c52515e3c88764a8ab034c06887c70e2d21a617c833110d20ad215bc2f9043a0b3415b54538e3e0cdaa28c1f3024a0602a27c565286313f4256504189ee50c281ed0410aca40f2921c1e1248605aaa26c69b28970fec15883f0a8930fac9bd42e985d2040491c544788220dbc1f845c58b8a1b9c3da54458a0246b2a21c6110c6d510647588f0914f229c391543f868a112aa1ec149071550ee12a8388a8731f7c3d741598a7616920a9c159003e054aa1bc6d10f6d50d618b8430a8671afc3d7543188ce12a2a17c635285b23d4485542b8fb61ebaa14c37f09171d2c31c44818902008c245542780ba50962308482a84722241bd54218ec21922a0fc36907ed5076046809105ad506e131838ea8331f843d7541786ba10041cf54158f2605d41df541385820fda34ec6d10d39504631086b4a81f0fec1f9540d836a1692a05c7e306a6112aa04c9330f39501e3f187aea80b18943118038a8071d1c3ce54018eb6168a1a7c09301221a7219ec33d069d4ffe381870101ce4ff628d860ca7f71c0c07353f98f3a4fde948843885af0cac16b53f5863e1c529f9c25d07114fc616086b6a7df0b041f853ed844e0b229f5c0930122) (q (ReplayFast.packedGroup 6 0x1c47ca8fb90ca628742d687b51462179c52346558a1a19444ee8a4512be063c06f80cd00ee01d4039807100ce00ac00d865510f65624aa88fb91ee2161c2c884870a9e1e3c7c081830d0218fc2928a430cfe3edc28786cd09ba490c7d7919d0f8e291a43dc18f0a1a195406f80cd00e221ec7d884b1211e3eda43dc9dd2b12063a32ac02b0036195425a80df019a01dc3448525210a428a286c18f08ae277403b80710b2206747d9957d0a19063e0c7807710f641fc22b957e90f701dc0c790810c0a19440c7850301be0334292868d0d1228fc52089dd148a1dc43cc8939117212e423d8a1c88b3181428f418f831e12d432884592ac2420c25a8073207e41b443d89730312413243dd05307c20aa482d906488b3063c259930b096a116430290790c0e21ea4e1d33f0a411956342848688b341ec22bc02b0036120a120d225122d063eacd818f0afe27720c7c65100e23dacacd818f0b02257c0c1854f00ea3d740398f551cee3d84033802b003611641208f692afe1374243855f0ace3d6431f876503c203ec92194a71ec60fac7ab42418306153c038905d1eb1063e2a780711cee157c2b3957700e201d47ae80731eaa3d8406d806712be25cc52295611ed2137422c95a12b46567c4118f6d10fe487422b8655091e1e6449d883b031e0aa47af82a31eb6090410d89d304e610d41c992d51ec509064af806708660f341eb8331138626c411d824102b9115e4af84571481568e03880fb1eb1568603980711eaa07847ac445780e23d8422c80751eba01cc7aa8e7700ce567c22b8f6d06b6531222cc07100ea3d7417d82a91ebd115e92c92570942005422c845724e60e64ace559f8ca60c2492c92570942005422c845724e60e641ca959d8f321fcc498559b80e23dac73b90072aef18143038f692afe21eeabb87ae8ca3037c06680710bf6141443d86510a3e3da282ec07300e23d540f080df019a149403a8f5d00ee3d9c033873f29ca3d7c7b6905d01f213ac32995930942004400a88b0ab2722cc92b91c724b200340b446518bf61942aaac2a31f25554603a80712b123e52328c0df019a21ec28f8650aa93009c00d94bd02a9519645d893a8ca301c428290851f6d046617d8067103a208caa387ed243a19543288119023609cc3f9815d12621e644bd51c5811e47129bec8bf10b94d4618392cea11f1a24292508593ba562243dc9dd211e562443d507591060e0243dc50501be033403b887b0a3e41fa43dd08f0a0a00ac00d84b32ac241e443d8484a0a70a8c829505b80ea416c17d80f5043601cc81f80db209a55540f08915254e4b3c1c9880320ea48c496a82750ca6421243dc07520b618cc32390530082086c9a882cb0496215c42a887b100a0aa483280f505f60cc403f820b20994d46066801b24723fc44cc82d305524192985c02b00361da42438eb2a2233f740f08fd8a193078486450cf807a48d2847c9dd211e060c2c850b9a15e42a60c490f2a11f423c80350a3a2ea4276259916ca11f141403a80730056006c2a7850d09665584792917d227242cc87c916d0ace157c07981e1090e41cc31f911d0eca4a9c401882d122e05ac08b839721aa0fac8b450738056006c985492daa920044250450d81be033403b851f22e914164ee807700ea01cc038802b0036143449685051e423ecc89a90b122ee55f42c88587090e060c2a785670abe43d431f864703c21d9488d92a7100620b448b816b022e0e5c86983eb22cd417e2a78586a0b3453c1679156a0a303349be504b83924d42282c505200f27742c341c7a00e433c0e3900ea00f07240e090068b1f27742c7504583124412282c505030627742c8503d80ee01cc84c8187209514162a79593096e24b4282850d0a1601dc039802b0036554481e8487208940f681e854f096e01dc0399045aafe42ec01f810f208a441281ec54f00ee01d4039903d2146439482c803f021e41169598916a07b191c31f876900ee01cc822903d2132431484e85670abe4a9c3b28803101620f443f905121720fac960908ea0a301dc0398937055242a2822c7690a9e444403b904510064a9ca329050a08b01dc033882d02d205ac006810f022e0e5c477904520e60c041f6905ea22301dc0f681e703c243fc86791110ace157caccc3eb0ec9565e3b787b4aaa30674aa85243872e0c1c921559580ea01dc0388f9b06120c1c7e887c71f7d564e03b892d00e2180c7c355918d260aa4151864b1f523e3cac7c21b2a8d24b6285892d14215636015801b0d8a1212ac4c19d0b2124b625884b50a0a143428589dd00e256247d8892d1f914ca606f802b2a9d24b603884b100e612d47b985910b0e060c0ce854f0ace3e14abf81e1021e05a44178835106222fc471884f125a164c9948f7b0b423f144aac455098524b603880731ee6078403a8f9901be036c01385f50f6224b47bd81bd037e25dc106895508663ef496a8fcb0612194c379492d811e24b4a538fbd06121f1c7e5558b83ce529aac4c02b00361a34243495580ce0e5c18389552485561e441837aab0b184431a5581848618ea9a8c0a126a204faaa7c6bf09a1553618482fb1f761ccc7d349ddaa9a1e9c4ee807700e200ac00d95811f66553cabe558180e200ac00d84b509625602ac1d57d1f654f3e00b8007279d5606aa78fb0aaff01dcabf84b5096e) (ReplayFast.packedGroup 6 0x3ad43d74f6b833a5522523c0df2abe28fe4b184b7023205742dc807700e645d483f90c3033a07bc3d382a922c628fc2c84a41872e245251fc2fb01ea01cc03b90c301ba036c887860d031224543f287d7259e0e4c2189182945b06244c7d34f00fd25ee4b184b70232263c4bd8077147e41fa4c7c963096e115c06f80cd00ee26c4851497d900601fa4bdc7a7033a057406f80cd13621eac2dc89798c1a16424b9c2d30145258e08c845702ba01dc8b59077131e25cc882807722d61e9c8c29077033a01cc85d85b9031225ec30687e50fae1f84154896312fa25e48ad871f086a46724b9c077230a067403990bb13a618040c48972931f115c08c807700e642ec88281890a0645ac83b819d09721e9c45c897b12cb24e43cf495d8552457239ec5cb11d220da08cc4b50966115c0ae80df019a01cc5208f6b023225c44b2855525c642f208cc15d08ae12cc25a873d1ed6263c06f80cd00e604644e190bc823301f45208a470f4e12d4259815d09d2115c03a81ef0aaa06244ae8a2d05460aa47b691412242457410d81189edb037c066807500ce148439890e32b3e442a523c4b308ae01cc85790a9148d3dae0ae8457096612d439e8183033a291a39ec0732076155439e4a47948212d4259845702ba037c066807700ea01cc85190af22661484523873f22a9290625a84b308ae057406f80cd00ee153c39e8a41033a160428f90a28e7b13a406f80cd00ea01cc033930b20f240ec82b85210e7a07bc39f89bf2092418c7f58189011a2912520c4b50966115c7b1916d0f4e164425a84b308ae01cc85e916d004e006c2fd815102aa06fc1c391070312290208cc119091e551a7b1c98f031d046617d80f500ce291492c818300f6495c08c84a1002609bc93947f58fea14527afc21b04e53d7636b86568ffb1ff43cf4f5b80ee01cc7acc75f0eb215f27abc6d70802525a7aac75d0af9293606e80db0fca1f5c2184a4789d2019c0f7855512ba291607a82fb11de22c4401800500fd290e79d84b71e5d28f6110923e8c77090c1c094d50c7528ae1809262944f037c066958d0a4128960f692ce94130bec0f08067072e10d41398957242d25164a291fa937f006c05887398d8e1eba328c7750c7b49bc8f9450d8056006c3b4848682bb1434328815d0c0a01c4747818f81be03344e1415d8ca201c40ae818f1faa12c422b8fc8831f063c286865102ba181c31e84b10e72067425880711377115c7d8473980e200ac00d89bb0e72120c7d849bb80ea01c4015801b09063e6239cc9bf2a92000c26e80cd00e601c400d84571ee63e143d381e101f626ec7d087392b221b2432292391f1e011c7a74739860201c439c49bf80e601c4aa484571ee63e140f080fb0f4e1374038806713763e84048830111de203c4df95910e731ca499487391f963f14a8a8fa8937f0334038801b0d92191491c8f8f1e9e0b4405149bb81ba01c401489bb05921afc36086ab2b22024c7e249bb8d921b1c1719591011a3d3a4c7c02700361dac0aa463d8a1a063c32880710c7a3eda4bbc1b52a8518f603887a7033a3a343038027003605542c687af0706159c2af84570eca3f1c31e887b941227d20aec65100ee01c47e680710ca201dc7e7802b004e21ec4bb815d0abe15124bbc65100e201dc7d987a7031e067425dc54f0b190576328807100ee3ecc3d3850d1f9e181c0c7819d1d12009c00d815d145a159c0aa8a250f5e0e0c22b87651f8618f423d8a4c82bb21ec328807100ee3ecc3d3850d1f9e3e1c07d818f033a01d47cd80731eea037c06d806712ee0e4c1cc8395072e1e647df8933127224c445c9199097648244c785f912ba25c4aca87c70f8a3f4427089bb124e114c4df83871f22013c10d815c937f105c1f349bb80ee01d4307864f0cfe28aa4c7c5dd144e16b451e497780e201dc7d9819d01ba036c013801b131e3efc4bb815507920f5c21849778bba1f144bb89be931f01c403b8fb307f6263c2ee89bf0f1a25da4c7c19d01be036c03a8073004e006c2fc856702aa0e0c1e289bb0b5a270243dc0710ca201dc0c78fb3033a14347e787a70ba61632328c50d031e19444c7887a947f037c06689b18e6e14824c7c4b3096e11cc06f80cd00ee263c3028f3d1385263e03b8073004e006c85190c3033a05540a8910f070e06fc079818903c2263c892487b8a1a063c32880771362181443d819d08ae28fa43dc50d0ca2063c4d8860500ee00ac00d887b090628feabe916c90f7063c286865113621814518887b01e601dc0398027003605540a88387037e115c52084b5217628fc88f4a4181e601cc85e9121147f07844c74a3180ee00ac00d848313a528a687c84b521e9274e88284b5220d26c6015801b1362120c88449b190f601dc0398027003603cc4d89177218a06740f0815502a20e1c0df898f224d26c643d84b513a626c250ec2a922bd274e06f80cd08ae3cd44e149b181e601cc013801b230e45f4863819d03c241cc0a89129037e263e9a792a690f700ac00d848300ee01cc43d84b5208a42ea43dc87b217a0624883487b8c0a42fc0c491088cab45b4302916e8a1b063c32889dd148a143432a8a410ee21e64499888311a621ec2598591143a15342da874d131e0df40a489b090f727740c795890ca22774522865514821dc43cc8931233214342498a2900ea)))) (q (q (ReplayFast.packedGroup 6 0x1956a0c85208a0b141407980f521d6037c06686550e7e148232ac07702ba12d422b90a28a0b046401f807f08ae141230dc1ef0aaa05a2282c803105a057425a84b3023201cc857810f0a0a19548798555122d14160ae84b300ea44cc25a916d101621fc40188bd2462037c06e80cd00ee01c4014852529ca1c7439f94f522aa13ac32982ff0666498c37782cb2932453223ad2910f3d1176169809e87cb0bec07a8a2487330cac21d415d80ee0e6487a815d055243ba0e3c1ed26a1057608c807700e60e6484c810f00ea439487a813102ba40f492382fb1006219c41693b721fe0f9422e900f038e0fb4a3090e888bb04640ae839900ee43d44af83e580ee01cc84c810f026240f403a90e5248e200c4028827007e04fc22b910508ea0a8c86e895b29590e660ae807700e626fc1cc845d07ca078486184b708ae42ea1f2c15d0232062c079803f00ee01d4039850522ea451c8619163021e0f94923450582ba04640c580f3007e13044c7445d873205740798119007e01dc039845d09820aa47a890b0898317ec282445d873226fc0ae811900ee45d4039807721860784087818b01e600fc03f83e5945a200c2fd882d122e153c2c483e50b0d0e664df815d0232062c07980cd00ee01d4039801b037e07240e08399228e430c81b90d903c202b4165845d24d20b7c8929153254e086c18092c688bb01cc03b90c300ea451c8b18f63248e4b3c401918310ce0fb4a2f9152873304640e481bf00ee0334039801b073202bc7fe4399837e04640e48077019a01d400d8399015e40721ccc1e10232043c0df815d096e3d4c0e4818b01e600fc03b806720a240b415490271ec6491c48a92cf100620141cc8395206620b41f68917204602449da855711de14c4260861b08b93d8e03b82fb060e0c048ac83ed22953d4e0df8077019a006c05781c69ea307845164f4f9022027a526c1e101e628b24dfc9bf03c201cc03b81e5218a1814ab049bf81be033428f815d0232062c079803f137e28fe964884e937f17ec0ae8119031603cc107811912be07244df8605147d26fe03b8e9f12c3182c3d7495f837e41420aec07700e204640398e891eea043c0ae8f87030a07840b48831109e257c4b08fcd149a03b44df4a4d8bf601c403b80731eea07840c28e89041e07244dfc9bf1ea125862fd807100ee01cc7ba81e1021e06140b48831109e033400d80fb1ea5257e038807700e63dd408c815d1f0e0784087818502d220c442795611f9a03ec282820f037e07244af8f508a0b1804282495f81f601c403b80731eea0784087818502d220d443f91c700ea3e6c0668067003602b41658a4d1f46258416f850b0a0e3eac4af82fb01912936038807700e63dd40f0810f030a05a4417926700ea3e6c180945e92c3033400d80ad059601d403b80711f360b7c7d582fb01f20cca112c1c904492386066801b05c202b22abc09104421fb2112c0ed014105760388077023201cc7ba815d030a3e1a0aec15d00e201dc2a793331f6505760ae8585044a0464038807702ba3d8c7e68f8701f601cc7ba81e10bf6043c03a8f9b00ce2384107884f106224949db83930aad23860e581188aaf29347df4225823201c403b815d1f0e3d8c066801b0c1a16e422b8fc31e9e0464026807100ee3d8c7e680fb00e63dd40f0815d0bf6043c03a8f9b00ce083c4278829106204fc492852b08ea0e541cc855711ba2384493893b044a1e7c4b087ee9ecf07249ad4f6381be03347b185209ecb0114076904a9ec701c403b8e89267d3d4e1078f4f837e07240578f5082bb153c803411981be03340ae851f0232115c03b80711e9e3ecc7d884b11f6d3d3e22b81191ed205740ce9374948f01dc0388a119f0a3e242588f86939712c47ce49639ea612c47a747a59f5212c47d6415d8232115c0ae807700e21e944b18f8700e23e144e5860b1ed628263d785b9147d272e25880711f11258e3d281192ad11e964b185fb0232115c0ae807700e207943d28e831f663ec427484b1089e3edc4cc89cb137e3d324e5c0df019a01c4033808d01da2094aa68520933301c403b8fb300e63dc42aa84e901be037445b88e90942173c32586530f62291c7dd47a592c604640ae807700e23dac3d28f67141216e40c7807100ee18343d587e50fc20a8c1548a1113960bd47d5832b13312826038807700e63dd42dc89bf0c1a3f343f284df01f60a8c1548f911f56086c17d8a091f7e29341c983c904e63db442e81bf107e07440d28f7c937f182c06f80cd137e14823d2c15d0b72115c08c87a50f5618340388f631eb63d927b1c19d02ba16e43d287ab1ec618327adc0df019a1484362887a8f4b057422b81191ed61ebc30589fb0aaa1e924fdc07300e23dcc496c4b11eed1e960ae85b913f63d6c22b81191ed6258c3d7860b1ed2009c0ce801b02aa0e1c32487e10f4a13a40f2887b00e23f1c154869301f63f3c7d4864b12593f3e25880fb2b213da6038957f1ed13dae038802700361dac73b819d02a9291e3988718947f037c06687ab0f5a270c306497b81be033403980711cf23dcc25889c31eed258e08c845700ee01d40388f9b1f3212c47ce807100ea39fc0c7411981be033403b80750232258c25b897b228e3c044e1497b823201dc4bd8a3f148e182c7b58f210f5d3db6013801b02ad3dae30580771ed6) (q (ReplayFast.packedGroup 6 0x1d741f84f7b864211227bbc24305b13db61b783bc9ed71074a96481f903e000c00893be9ed323bc00884989ecf4fa43ce4277a79e09da7b1c18926a13d6e3938f53a8f21e7a7a8c76307812d069128080948f0da41f94a31820602ca513c4fb06321ac438a47eba79e1faa512c50103fa1f1c2fa4a1d84425462504c5e702b128063eb87cc93f7017c0ab49bb8b5a26ea4dfc52b0ab526ee2da8b4093631df43b987791cd525ee4b88d6f0d9e35ca4b8c6d70da235aa4b6c3f705ba475a4b4c5712419258e03880ff2379257e0cb953692bb086c183827292b718ac01c49578ede155a4a9c45f268d22f63f1874290af114426148558cce54ca389c6b1294908b611691de8e2313e42d085f48a1b049493e45058fc21ce2260c1f90861115e38880e50e25092e16082ee82bb1f642234119a53e06a206fc0570115036e3b886112a161e6a066c6532a75019e039807100ce057422b80db1ede01cc06f80cd096a147c84d40db88ae019c282815d023213040c580f3096a00fc03980df019a01d4015801b0a3e036c85284850c66191c154909f2156086c95388051022215422e824b24a23ffa260c07100ce01cc22b850d1eee1304500450d80e201cc73c80df019a557222ec1c908b9115e033815d08ae215c259850d0c16037c06689b10f5d1436039850d1d8d215e22b807300e2019c0ae8e7912c2289c4bd47a59026215c125445782ba019c22b80db80e627ec25984b52179019e0ae807708ae22f425980db13a614140ae88bd096612d422b80db00ea450408c818700ce25c44ae40db81b614149ba80db023222f40c3895302ba12cc01f8457021e141403a80670c0a255c0f087a5228625c44df47a58bf6046445e818702ba036c08784e90aaa186c41b896d11d21e924abc07500ce442487181ef09d215541548a4521d922f606d81190a0a01c445e818526ea255c30586051f1639ec50449578232115c45e8185148d23863aa87510af922f606d896890f7169426b47a58b5a172a2abd2030f6912460228f6688b3072c10743a58c0a164c2f840db88ae036a0c7c5a10379036e22c811902ba037c066895f01b6063c28f426d8afa161a0c7c18312b6063c087860504da21ec3b48f5b12c109b60f0807500e23e647d48fc905f603e42aa84e91161063e0388e7b031d03760f080f91161036e0ae8459117a01c44af87a505f6141452380f903c2060c08c810f00ce036c06e8fc7089e01341d28491137609b410685570fda06fc0e48fa50436258c4708f92892301c4048808f12ae3e947bf87e307da11221d2c8bd05f603e403884351f82549c0388fc7009a113c0f088bd021e019c13687ed04365552136c82f0922207206ec15d08b222f4038895f0f4a0bec52380f903c2060c08c810f019a006c25884c101ba10d47de8a1d041e06fc0e480af12c5037617d80f903c201c40338215109e26ec4188091011e4edc7d08f7b07da3ef206dc15d08b222f4038895f0f4a0bec2828a4701f207840c18119021e019c06e80db098208544dd83e112ad036e45e82fb148e03e40c1810f01b64edc1cb8835112e4f2206dc0711f8e01342278a47117a060c7e083e103c2043c038806712ae26ec10a820d0bf6289406d8fa50aae207206ec07108b2257c0ae87a50a0a291c06f80dd086610d413684eb09ba13a42718fd71d1a3f047ea8fd30f8e036c30387170d4a1eba136c07108b2257c0ae87a50a0a291c21a826d12c622f417d80f903c2060c08c80cd00ce006c1d284b109823ef450e820f037e07040568f7b05960fb47d08221145b0ad443794b2943b0784087807100ce26ec048808f1f420fb47bd43a5948e10d445e82fb01f21e9c0f08183021e01c40338fc71f82113c0268a1d137620742ab8fa5144a083c2fd83a4944b01c40e09524943b01c4a9343a5821e417c458426d82ba116445e807112be1e9417d8505148e03e40f081830232043c033808d039226ec107820d0bf6130421984351f8e3f04227826d01b701c474680df01ba036c27584e91fae3f54a5892d50f8e199432f83a50bee272e2af87649377213c425883111de1246248816892bf0aa428248bd80ea01c44e58f9888b314140c1815d023212cc4af89bb117a116415490ec88b301d445e90e3021e037c0669247100620b430d8459221126ee4af815d096604640c1850501be033403389bb12e2147c01f8183021e18144dfc0f3117a4acc30d8a1c917b143445e49bb92be05742598119007e060c08780752ac218144dd861b1e0e22f48a149bb81e64aca4ccc08d0126407a4c7c2ff11dd257e0ae81190a0a060c4af898f096a12cc03a84572281263e25984b500ce25c422b895c92e30784079810f248e0bec4018807105a48c448b849309224f6a4afc4b31461163e2a287648a0b0464098956b00e214142c78fb702ba12c44dd458f80e201cc2828f7100ea3e540ae81190262115c7d8844f0b1e20dc8e381a11f02254c0f0895f0bf618144cc8fb892bf01c40398f7103c2057403a8f9501be033403b80670a4a5394aa6873f29ea3e9c27580f90191163e0388505023201cc7b8810f026206847c081e102d2153c4af858e84db0114046810f03c208940768813101e20c43f788ef04da059a4afc07100e614147b8815d023204c40d089710aaa18147dc48bd944e037c06688278a3e) (ReplayFast.packedGroup 6 0x1b1c87585b50d8a2d14121848b0c722cc2245c13914be122c5a685851685122e5a28243169e1dbc245550b80561b1c87586c70b6a2bbaa80c02b0d8e43aca7ec5b5160143ae8758f92a9eb1e1c1e883bca963124ca5854e5837210ac2d2875b0f9952c6a58879ca9ab23ac49854b1927223f432b54ad8c221dc48d154a992124f7aa53c6170dc2431a900c3fb240152861a98444a9331e441e0549382722972245c79d126623cc441838106f6152c245548184864a1e9439194a4e3090c1ae9270a85b1e7449988f3110652042a58380a6eb16c43288ccaa21306d49ba434186aa0d02632cc6d0dc2319247ac28525bd221e3c187c8805700ac47a868d221250b46c187d5274e12fca318d7f0c262edc64788871b0d518e7e88d7f0c262edc6c08c8f0486517e3bf91a2a85b1a346169109805623d488485b528be2d2425f87d5274e44247e8942d0faa2d143098aef16262d34443c24306ba1e0c443837aa85b2d14a168771168d517e5809109a2123f0a443c88712061f243668698a873482c61b48f58d1a00ac47a94391b1230b45db8d8328be51863488d86a8bf35fca29c2430c261dbc8d154399f2616d4580868d1f2616d45a78b4928721a445a654398b6a2d143b7942d8b6a2bbc121948a816b016c05a542b848650a61ae837aa82311b4a8e51938c2e1b8434c48f5805612fc158868d232623d2875cfc121d523d66c18bb7185a35fc30993df0486242c47a8636a3271a442d885b52852464c5a494111b5550a65a68daf282306d43f093758b4a1d543d75193897e0ac40158fc10d1a16d4a0893df12163f042da937521d624d48f385b515de090c8c95411a1d62d129bad0eb1601461e1b7841107e5441e3c88f6ca1d706d40eb402ba6ea461c8759107085200ac944cb43167a16cc6be4b438b6216d45a15187a6ea441425f9187251250a46c18d8719ea2cf42d98d7d1b1250643ab876907e235fc1fd8613282247eaa14d1050b6216d45a18b49169e2d3459194190ede1d5c3b483f1168a0fec309879d28231f84499893d1212228c34c84370d9a0c843a182ef05e2146c9edc05b015d461e9ba84bf056244149ed8d831b0e2cf42d98d7d1b1250643b48d7f230e4f7a9edd1050b6216d45a18b49169e2d34a0c876f0ed22d147b3cf6727bd4f3e19082ee8057026c88484d10056039c9e5c51b21d94a263f1834d27760bbc178805b015e03440819288910b10044424d178ee6345a9e4c3fb086d4eee27784fb0e854ed62a181bb0b4947563ae91d4a76313bc26853a7884e1e343e6539f86de51629c1c46709ee13429bac1b50b4a3e442a1846d057a134411580ab03ad4a969528950a137118484d4f7d9efa1f329acc36f084a0fc2943c35d250d4a2694488bca6671cc43e4532d8f161d92985c78f0cfd41d683a879ca5c71d2c34f52d583620762533c0e30861081e1038a66a59f1f4c84152c780ce27ba4f5c06713d54b162009476a56700d40118154a53f1b84718437f86ba0dfa937c7670fba1eba934c53d0071498e1a482f4a4a31dec20087b6a48f1f5c46c522f867a1d0a90bc5030e41483630b87712b39480e3c4867ea3df1dc47b394fca147454c851894aa3c71b5c8ce51df877e46f60f981250379466e943879e910b22148f951878ede3d9a8c2c9350f3d460e499879ea2bf547c26b51599212246c39051538eee1b5c3da514b9c0a1b5c6ff5143a3ce0e026b6c6d10dc235b2725c6d10dc2392a894c6d10dc23802893c13b027229b2639c6d10dc231ca23ac475087541d683a8932a24b00e41bb91218a7e1d9288fc7832735437630990dd2a0d44269cd87d521d1296e09d813914b5441e21590eaa20b1d9ca1550ed8fc21832875c7d50f9a43a63a887aea1cb0d2c17a50e38ece50e286ed42d0d3d43663678e02a18f124c32b50c58da2255a6b8c2270c9125c64b88d70a17f1b448ce50aba4064a12854c903129a1eda852d19b2329428e49a91faa13f1b5ca4b48bd869a22f284dc2590c91423e23d9486a10b4fa434e50838f061f32840c11f02ad41fe63986e118f141ee3a6837ca0f30c6438b4c0fa3f64654607507781ee54e2839c0ed26b141960fd93b0a0c7096c996505f83324e9a82ec1e9245d1c4e27d871288bb03e422e449181da12427aec7771eb9416e07b954aa0af0234a95505381fa514a828c06d29411fde07b87f6937f1dcc4df4963812a258a125c6c3049525ce0238972a09b07aca94504b89d652a2824c0f1014141160849492a07f045ca31503d808a4f2a81dc0f1270540de0c592c4a0670c0c15a493f81f624fa49bc0f9126d24be271892e92570c14495492980de24a242bc4db10ad1c460fb8710a04707dc0c74225808a089280fc1252a81407620091f6a00f07f496a4fff82064e7a492c06b1249244607589109ed71f647b54fd786d20fc27eac6c128213f4e0a495009fa31f54a144fcf83ee4eea7e6c6af23c513563e991ee81671b1c35f8fc11f9a034c05992391f26008c26a4fcd8d8e1afc7e0926109a23e4c01180b49f833e2c7e092389f93016c1344fc78d1212a27e1d26109a211b4a064fc18042008c16480e509a13efe3d587c90f9e1d6c7dec3ed0b493e9632987ea9f4706d42d34f93836a3e462d2876307ed3e2e06880d3059200dc2684f898a023e1618c80e69eff13f42b293d69efb))) (q (ReplayFast.packedGroup 6 0x1a4436556238aae58863e987670d22587e36587aeabff008401995fea7e707540eb91d580b205522abc5571686587c9f991d518894fce2ab93f323d1587e2d893f30aae30ca9f9cb4323ab06d41b491d523ae0e3c0a48a0927e6162a8eac369036a0fdc5238f8b23aa586ab0ec0d30bed586e2d396199f82075a7c5c1b5082a4e1c0698f8b26123e8a450c7fb1141585e29e8252ac2b04a40be56138f121f2ab08c6cd07f61352b07c3fb05623f5ab06c53d2659582e1ee943cac130da4907560787b250f29f9c3df27e5581629e8764ac071b44ad2455786f2155ab00c4d1004657fe0aa81d4abfb37941958bc8abf701740ec55e78da24942ae3d435019e4e1aa1ac3f7286a0fca6adc7771ab5566e1958722a89b23ac48c4e4d8d9e39322abc68f0aad1eee48d8919121246643da87bb0e8a5132875c91b123224248cc869d2896566a2abd0eb0aae47a62d88c2ca3ab55240eb9387012a034406991e926f63f0498450eb9866155e2ab8d09abf636ba2abcb431a1243ac2dc868d0aae06d450291870b62360c6c48d85191e4294ad94a05882e571a2abcb43036a34248c3868d1b5628146d68c9523aa1dd48758db10b72155a684cd092bce57ee2d88d86abf310c48f455e79a1236baad6c4f909a134265a181b51a125654ad685b12b2306d4647835d0eea5642ad6cb431a1206d4aca8a09196e32541ae9591ab32481a2abc6d10aad37be26885a89a132d0c68485b11bdd43ae0da90eb0b4d37ce2dc94829bdf1a346d58bbd1b6236b436895ac9a1334243468d3d176e33d4ac88d849a1306d46f98bcb1bda3424af38def2b571b44ad555e79be61a048fd93e91bda37ccaf38deb07f61b8430b83f52bef0ac434d55bbab4651e490551d5a3aa56eaa0ac21d0fde21ac15a43cf879e5052afac35d073d57ce3688720aa03008401b848296872d0ca8054578ed2187ca2b55f18b72441aaf7c5e7290557b619587f8abd71dd43b88caaabd3185c370869a8ffb1ff42a6439d86ba1dd41ce55e7abce37cc6f586e11bd9579e8ce8df2abcb194caa3554981aa5522af1c4f90bed009604b80252ba55786ae483f0858700a411b82c301cd577e04b802f2aa157763b787750ee23362aedc62504a21922aecc4f92b69575e30b86cf0d3557562d58c30aba70fcc1fa80992b9157460d89550ab9f56540d895952b7206b40bd55cd81a617c2ae5c0d3275957261ba83770071571e1fa83f301321d74add55c5882e111aae1c50b232157062d58c92ab7f0cac21b55bd861a0b22addc7d9082e47a41fa83190f9532de3b98775196d56e61b784270f1a55541e25221827e488410755b78fb2105c3e655b588c21342ad9c6d12b2d56c630b86e1289a525a47ac79111e956beaad87b6ab5b33ecad5c32b2b4956a63688933126224248cc869d0b2a565aad3c5c32b2d5696a3d91faab471b5c39055a189fe129aaa4c0e103fa47a230ec2b12a911716368877b23f6467449989391262101c20489090ff6466434e86990e461c842e2861d01fa28b2acfc5c30f69450e8a18872ab371b4434c87450f6d2d6e5ad8decab3304c40ea559586de109c1f9542386de109c1f852058486508c2a59204ab230cac2858f5a96b716cc5ad558d8b56378aac4d58129e246428eec50b0eee1b5c2e091dcab0f090c3b7957e910f1f4c4434cdd8ede1dd466e557fa3f6468c499874b2b0d508e12194872b021d1ca11557790e224caab5cdab2ad316ac6cf55619b5616cc5a4555f88024a12442c13504022212691ccc71a461004723555d8b8616f470c5555845a0fc2245c36f0916047c1fb555187ee0fcc18b82c8aa9b16ac6d2554b99f616ac67c554987f60fd2aa0c76107e154ee09891f2aa731e3c3b254d7a9ae0e02a95c36f08460fc2a94cb4d0b6636baa93c0f92b1d51862009195258a24c42ff919923ed486e6d385b31689377e67d85b3164535c637091932436525a653cd7105912d5665285ab194d22f65e485ab1795216e36388bc8057216c015946096a72d4c2d585af16a92d4e6ef85b316a5518693094612a01549619087f98ff21e6aa8ec43107e154663448d80aa2b10049a2550ba90a5412a80cd7b0b5635f2a54c52b1c292d962da8b64a8c716b46cd546189de43b2a2fc47b1a9150e609c9074a6eb16b46cf4d718c4a35c25b2c5ad0b622d926ccc5ad1775216e0158d9910b643b29acc5ad18614a0e0318486a23f16b46d251078dc21ddc3da4fd186ba56726ffc285220d36660158b4298af16b42d88c56968716b42d88d98960316b46314a9185920fc2245c36f07ee4d640de40b3826e2a42015c02b0f561eb436386c50166122c7e893a716862c045e88c4b1bee37fc6568e0704861dfc9414b01985a518c6c3448b8166360c24580b328c1122e24580b300561b145808d7f28a63622580c6c7176d122e61680b38056122c7df80b30b6a2d22059c02b09163efc3d587ad168616d4580911f169a1eac9d38fd101664ca404d93750c26090ca1c4fbf9f263f0c27d8fbea8732d1ca2f8b12a6eb1eac9d386c526ea2d1288fd32901361b1c577911f0b622ef29bac1b503b2447c098937496031eac3d68b431fa21b1425f8b00a23f1eaca728f9327fe3efa580cc3d186a2c04a1c8f9312660ac4a544b438f06420c88f87c909a2544c23695990b49122ea8595010056) (q (ReplayFast.packedGroup 6 0x48e2630c5ad18c153fe1b787630aae4f860da940d0b52176404d95f901a24e1a983d359185949c62eb940ca18f1b3c86350eb882e4e127e8c5d329053f0e949851498cf1dec2008c669c33155c3f2955107ee075caff802129364aa42254bed97da36bc70c8fc3036a2f7a7e1c5570fca475caa883f703aa075c010949b089606748e895fe9c332f7c0da8e51286a38647dfc557036a55440ea83f7045a00dcaff961b0baa13440ca819d0b521d6c1e04e518aae038c2ec8e4d9f863e8a6edc3c92b8d37466cf85ad1b0536be2ab962524dd368e88f8d8898db0a341e04c69a23e37a2633c6d118cb0cacad747bb8da21eec2ca90ea98af1004605d2a524a12fc606985f897db162cb108bdf9b4616b46c34bcb8a324f825ccc42b035a0fca5aac47b1a992b063eb93ff0f9114b6296852f1bb528167e995ce8b17155c3eb85d71f463efc88445578b16155c6d396270b173934560836906de2d542c58c6717da394230ec417140a1f2c0d68fd08b8b184c5f790c50b3217122c5cdaf16aa2b041b78c0b0b16184cb2f8bcb173237445ef458b981636bc2c58b5515820dbc3b181b5281a16a42dc84bf2cbe2e6430e8bf098172d545608369188a315c6d78b5515820da41b78c0b0eea162c63686130ec606d4a0685a90b7212fc86294ff18d21a246324cdd998652045f24b5595820dbc6d78b550b163374ace85b1195a49c45e84b5595820dbc6d78b552b324c1aaeacb970b5a2e52983d30716ab2b045aa94830b7257bc6d795d52b3959863f18357089557560da87630b5212fc1b795d4ac7316c464755d5abaa16c45eb8b950c3b18748ca55d5848616c49438cb30ede18743ce559d95820da48f4461d926624c4484919927be18749044b559b5e2b041b7876316aa58e4ace95998b5656625cecb9d17ad567656083690ec62d54b1c95d4aa9b14b4ace530795820da4aea4b55a60e36bc560836f0b162d54aa65307a60e2b02b1cc1b5140a58e2b2fd481192959763c7876512b718a44ad4a89aba20fc41f9822d035a2a22855c24328592b0656090ab1b55596e0da83f2a157596c6d78b430ede06d41f983f707f60ac4855565b9582162c6d8494f929e1562560c5ab15815966b288bd2acaf184c34c93df05620c141f883fb073a088415a886b24f21fbc515824728855956b288c4caca70ac4484963eac83056c1dd496592ca18daae0c2fd01fa484aa50c3cd29415666ae09640aad32f245cb8bd90a562fbaa50c7e3294142ae3ce8def926624c4484919927be482425f85b90b4d2b068558daf1582594c6f795d52c82090c3b7948b2ad142aeb299655168636bc0da83f307f656642d8876f21562f1aaccc1b520eb1dbc121959920e9595656091e8ab835204ae04b558b622d527c5c1b51f16520aaa4d4811991518619591910c0610ea6f7c1b51bde5542852c4270f1a55527c5c5e928692b062d88ac098d71dcc3ba8cb4958f093c12d803895832b1cab48ac11b5e594c3b7965495832b1cab48ac71b5e594c3b78b551fa616ac6838ac104161e744998931127a24248cc88a32b6210e46f083fb0f2231aa7b3d0a520392d562d58b5528c2341a563cdaf2ca6162c7c581b523ae0e3c0a491c11ece343c563820b258a0f246564f67836a475c8e083f705621dbc7b39549079250d27b3c1b50b4e12fc7b34b9d97d614b45c78bef17395956a45823923a1594e2c591a38b62362270cc1b5234536be70c8e4d1b5d37be0da8037290614ec2f28deeaca30f84a055307836a162c3b1836f2c7250342d493070bca17a4afc80d109a2008cb1d4f8b86d206d45238f8b07ed5646438889c9c3316c470c531b8a7a51628d1d1d723430f248e04e199c9a361a2c5c58b1c32155c6d34fd18e02594270cc58b2c4d37c62d88d7e9ba74a4c2884dd18a5a2fba667c8a5101d259647b89648b17162caf78b42999b46843cf4a2d85f228b265bc2ff242131ae1e4955497df1dd47e84bdb85621b3434d48bd89ce130a2c5c58b117a39346e98bef18d637445ed8bed97da52046664bdb996e184ca16824317b62e642958fd098d7162c45e8c3297df39347288bef1c3231ac121931b1ba2333a6e9cded1be22f2c62291a31ba53746213878d2b9e0f4caaa48bd8b6239342c58d872b2216acaea9569117a37448d1c2430c261dcc8d155919c9a162c6c381b52b2a56448f451a1a34253022c5cb4306d239340da91d7071e05242c5565186ae1122b1ec47b1a954c6e1ae86130a564c6aa70d4e11231588e06488d10b9518e609c8638aaab0dbcaaa8f6cac0323ec47988a3123610dcb088722aab70cacaad55d180665742726ce4d16854c6e3c0931b2851393672694830ece14ec0da8785296a0ddc1b485e52bde17a498485832c013936b11963c9c97392c7268e54ac9f0d7409c837cac9b16c4704564b917623e2b24d26b2981591e23d8d88ac8b22741cc4e138b7a170470956438b5639125aac5b116a959062d88bc8a15342a4b1fc6130d35450e121914305b121d612182d910ea5302b1ec1b52c721d8caa883f70042586caa485f701a658ee91c81d6a96b52d4aa8561b836a586ab1cc1b5281a16a4aa495e290eb21d447d56379c6a16b46fc563587c6111ab19c35d2c63090ca77562f86321352b16c02100660552b15c4f90be158a601b8544ac4f16c42ab8d7eac4b) (ReplayFast.packedGroup 6 0x2e9e1978a2c974b090ca6b4b9d8da22e66200919c960342f47b984b5217527063b7877519c126aea2881d490eb090cabf461d836a16a22e2c1032759166638f87f48b2b1b2c937458b81a2033c218453788be12aa1a1c5190a3651fa161c6130d3100a62c582c30686162c1618c530a6e00a42ca8bec8a6f155c3f28c5d0ec61d5c1bb93290f5d0b0e2c58c770052155c2c587e517da30741618ba718ba270229ad5dd0f3100a630985570b161f945f680290ec60d6c3ab875d06ee0da41b787af0a6a571c99485990b8a2e743b7954d0a6d17162d693592902324a2ccc37706d21f943ab87af0eba571c38e836f0b8a59641a993f307d6112229ac5570b161f9401482c38eae587a014c6130aae162c3f28bed18a631741618029068618745ce876f0a6a16b429bc79d175a24cc47995068a6b1dbc3098bc9133a267c5c58b9517de14d429b879d06a624cc498844911e624248cc888b07f6595c2cc87b88c3b00a462e95d10aae17142d6861d0ede21d48558c0890eb52049ac461daa92318a1a1c5570fca0d0a2e2c5c5191e1dbc38e94bb0fca52044d5965527e60d4c0d684490f3a0fec209893123321ee42dc8bcb0c191716628948119650d0e20892b48053155ca5d87e5082e312c1f884490ea20d0c30e802905910b0e2c58c5318ba155c3f28bed058631dc2e28ba518ba31dc2e285570fca16b4580948118be281463145c58c2621d45e48bd3133a2e2c5ca85c5173921d643a8b9898ef155c635c7e5181f1044a86487590ea301ca298cb290eb1dd4a408c4d18a221d46074b999886514c6f442c38aae162ca5d87e517da2e6420b83f108920ac4116830d05921e7c11a822712662424b1f86cd0f9e17841a882c298bb06d470c4c538b16307c60e4c4b8aae52ec3f28b99082e0fc422483430e760b24306802923d9307e1eb940a983b162c2ab8bfb8fca1b2ca5e4ba58b5a2f9c5028bea960333146648a05a17e580c4d1c3fb1ef521d6b0195a9291516564d185950b5a2e922cac5ad1895162e2ca858b06de0da45f6887526b22814544c2431b31281694389f58b5a324a43ac5570ec649c4a7f47bb8b5a33122cac58b06de0da45f68a05176d162e2c585951b061eec54493748f771eec9ba45958b162fb42ca8875151236645f6858b0b2a21d4544911f0ede42ac9ac48758f7616b46d2876f13ea1e722cac58b0b2a21d45f64a89836a3efc728943490eb36243b7879d126624c448491992b6254623ddc1b523ae376c1c4458b8b2a2fb42c5887515122c043dd89c18b5a268e66e8c5c8f772a2443a8b990b16577c2d686130aae27045c689a30f7655a24e0cbfb1812270412187bb18d650b25fdd1951266220ca158c30974f312c5d2cbd1290232b2580ca8916022eda544c5572b721e3421393852aaa06645444b0197da165443a8a05985a090c9438c8e90eb162c502887526ea16b4649919513eb24cc47995071a8121d62ab8a050b16577c5cc8d7b13ea323c3ba91951262236cb058aaf1a7a1a246c087bb1af214bc0b284930ab51eee2ee878b158116565f693e110ea2e942ca8d85183e314c5d382430b5a50b43b78e448b2b21d45d28bed27c21eec2ca8c1d16021e7c2d6893317d6242436890bf17f3512cb1f4b018c262fec1959603160116562ca8c4b17a2561c704459597f216545eb4bf98c2616545fd8c508f77341c2d68d0f0f762e825d2c87527c22fb42ab8ba52a1e361460f8bf918a716b471f4c1f8b5a2f9a5fcd0ab174f16b462f4ba590ea4f845f68ba517f22e9c60ec5ad18ba48145f24ba78b5a2eec309832b17f616b42ab87d7174e17749d38c25181211ec3ba950a974f155c3eb8c530ee61e6449c893d0ff6228c39186cd0d9e2e9c62d4bf997f2312c5e88bff848625968cd874b12c92fe65db861306562fe45fdc24312c92fe62ab8bf924f61b34ace4bf98aae1f5c62087730f3224e449e87fb11461c8c36686cf18922e9e3c493c90f952e965f6887527c22e9c2d68c171a3e2e945d14ba7982a343c5d08ba58486333243ad3e117da155c0da858b1fa20fcc1fb81d707f60ac404e907510ea2e948fd89331bde21c463b8f7717f12e9663c8bff1cde38941218773285921d62ab8bed27c206d42c58fd107e60fec1fb82b103ae02745d28875174e47ec4989199241216e4b0d4ba797f636bc71187730ff121d60da83f307f6162c85f8bc5036a0fdc158858b10ea30fa5d2cba7183a34dc5d28f772aee47ea5d3d0bf183e21d45d35075abfe57f47068bd320ea3132affcc4b17a241d470455fda17e314443a8bd6a7c32fb42ab876b27c21b2c3d787d72bfa16b488f8d071b422eecad58d9eabfb362467a8d831b0a16568fd89390ff624cc4848613218a1b4439186990b2a57f2afccac70711573e200843686cb0d949164d079a4a347c69086d1233a47ec1fd89332ca60fc23ddcd071a22344c3dd876f0da247eca4587232b530b34ad4559d9ea61c8a502c557084e4e1450253e1abbe06d42c591d707e60fdc1c483171ca20f24afc4daf9cde0cac69b4bed8aae2fb43b1875706ee0da46d793e10fc21ebcace8bdf265306d42d49329297606d4a0685d90baa4fcc9549660ab8f105c224872d0f9556763b1959d29fe2f7aacec55724e22f7a9f0cbed1b5e1d5c36587af17be155c3f287d706de1d8c9f0559981a2))))) (q (q (q (ReplayFast.packedGroup 6 0x46fa236c46d0b3a135ab73c4271bfd52dea5b82c8a9d310dc36694e8adcb0af41fb4f6b8d9a3daa99ac02126695b8e07a92a6adc31e5c2c8550daa1a00e29e4c1f727915b7e29d9162adbb180410956db80d203d417c80c8adb30fdc1c1837702a9492e21a82fd24954abe95792a6ab2f221c9b684d4929f16f4acb47b98ef2253c3dc5221821e07849105485a90a541ab6bc6d10d355b5628096c2ada71ccc51356d1823e048c2d256cf860e09e27d2c4eb1f495b360758082ad97078c07d8824ad93115c38a85010f995b1e27884aca8f31f6420f87cc91bf223c46f839f0e9a156a393d4790e4d1e9602382d30f4a25cab62c04101015b0e18f8716ad83084c43ec85110f95afe08b8168947f28fc10b56bd807a2932957d2af066148a617e9228a11b078c84656bb82121482b5cc45509c6126ab5bc03d01015ad606780e30a4156d627795b4ad6712fc2d156ab803e5aaab58c1fb02fd5abe41f884cad5b08741668868ad5700d424256a9830a3f9a909c09105f20b3490956a78c96086c13a56a58d8649ba95ac12525695a8e0298154ad4305fc0be80cf2d3f007c045569d89ee119c257569ba7ba126cb4cc0112d2f005c91f565f8d82597a1d0c06b00da0e82b4ad537055d5a4e41887ef0a62466ab48c5d70b495a3e08e817cad1b07e40bf55578272555ab45c5a50b5213e42308c4b2ba5144e26d8512ad13018c134568798ee0552b42c139176d5a0e2d88bb6ad031dc437087b4a9ef1d7c2d285a908de56b2483c9070f7150b63b5942ca9e31b5ca21926b11e60fec48d94f6a7871c84a788634a77707c426f93c28df74eec37d86b4ab83137c0f895c0acff23f44a6567d899a168ab3dc1f1080e240a935d09f24d6510a1e3c3c723f958161e39390920703f426f921291ef184c47b89032c0a18da8acd1590d3159e603191ecacef179c9de56758d8e501ab39c59b21a1432e3bd90cb23ed59c616282bb0aad4bb607e92eca57f01a495f566f807e04440e080f3034e535c04052f3820e01c40fe92f2acdb138c22a8498acd704440ef81a6acd3041cb33c6051a6d59963589078acc7040c27780af0046133ab2fc6210d6d596637c86b6acaf03d404156558c4e4fc2b29c1b50ec60fca9f2c75d0eb606d49f2940cac4f06d49544559821e14cc2ac556384e2196285ad0b52ac63ee2b12c6b109a1588609d91f2a4ef03cc10692770101278e3c989e2a8f351e43cd49e38792278ab0fd1350aaa44eab0dc7610eb20f02b0bcf950ca63ecab03c7d52a595816b1f823905620bbaaffd3f1058255029f8c6c327e1218e10d886312b91176022845ca0b7137482d505385fe414aafec1852bf957163ec95c496cb1f943064b5396ca2d4a4b1c1fd12c525ce0778972a07b03b481e50838fa6420aab9c06d2ae54ffe3ea93fea48701b492154cf8126533a91ec06b24794f160f193c4ab2701acac952558ca652ac92a8278abfb07848cd55df896e010c04055d190c2202403f800704e94efe0c4905b096a471c48b8015000a4efaac5c08f2b15571e0ca9208869750642ab433b86960cec07355698fae55a2adcc06123b20542841c7830f920c7c84155a980a6022aacec1070a4156063668720aaff018424155778bc61832ab6c2bb07e94fee19596012b011c0638093fa883f108420f80e6aad3175c30655678b7a47da872c0a921c9557606880d30e2d553607080e30e2d552604b809b0b5154661df8289078954366cc8e22875b0eb43b25309812e026c06a930929cd53fe3ad875d025d009604b809901aa035c9bd8024a347468c67c54d7907e201233cc6790ec952a669e85b11a8551660ed81d7023e51ba717c06102a91706aae85c11c5d514e01c81b12ba53dee29e847098a71e4cb0249b19362314a133c2671ef550b61b39458a82f1bf435b53e18ba605628d1c5ad19e94526ab38f812ada3d82890c78f2241445604b809907ed40868a49021222936c68d18db0a3db026c8f653c983fa0fca9b7c5b119e931760d98c5c91ab14ec46a5329861a0c4c35b52c787f6467295ac1f302f541260249048a4a70da41c5520983e604940bc520586d2581a8f6c4610071466e0878168a2c711b4267515d87820ef40fc817aa23f45347cf84b3229d426e3b4909b0ed2388cb0b4bf1819e2fc285ec31f0e3506ae0d581d4a1771deca0b50ab8aaa562a84dc36711a941d692983ba9f5b3eb48ae84b322c528a65148f80a087150c0d990432b5a16a2821c5a30b4a13440d9822a8a5b14b4a548de6835f06bc2d24fbf8ede410c8fd4f7b84a638640a2838a9ee700fc0404e6fa0ca0682728c1290ec9388e3c991209c43051401c4e1986d60db401c4d9986e236626f7c3a70ec9376e2b785630ec936be06880d30e3536661b980389a6f13cc28f4a4580da29122e0c5c11c29341e3c9853f06e61d92670c52f0b8647fa66ec1490721333668985ad1a49207e037881e995b223c4a54c778242048c3b24c638152075a62ec5430b49314e3b88e20942b188436182c10d6e285462981b51f220fd418f87c703fa4dea50ac6210d860b0435b86bb01362fe462981b51f220fd4871936b142a2fe43668769036a3e441fa91cd0b724dac4ab92c698a70b0431086c30d761adc27d909b099d312e209936e983b1b0c3a44bf981520d2c1784bed8a8213425e5cbf9286d) (q (ReplayFast.packedGroup 6 0x5f6c7f684e9019221441548fe5086a5c02bf7d7ef2fe706247ee57efaeda3f841cb83071fba03cc52093932fdd5fc614f8fdeafdf3f7cbf6c29f1fc95fae39a8524a44b489404257e983f25f9e7ee81891fb15f96bb68fe103ba07ec0fe8fd91fd23d8e7b18fdcafc71394bf0d0411fdd5f7e07a97ddaeba3d2a919c1f903ea3f749198fd88ddb1bb47f45701838a084a92fcfdd1fce497c14b8fe0a4bf038c0c197d903123f647f387a72fb63fb407981dd00d207e47f4830b03e63f6c047925924f2495c92f84bb2e021282bedc56d0b19497e325865324be3fb2becc4eb09da139c7f68ff32dd23fbabebc555093d5f560c497d3af7e3d2abe0c0f52f815f4617f97c0a46748cc7ed57cfa54e3f7abe6c28f1fcd5f2e07b92beaf9307e40c057c780825eaabe2c2fd06163f947fa810909ea4b5abe1c4db08a21312be0c2931fc95efe14a8fe6a9973f94379c2a91fcd0f0e7fa871f09c203f432582f701ca153c1e18fd900d607b413d8fe1062a3f8ca5988e30dde1bcc34b87b31fde3fcca6591aa84f707b403583972aca49649399279002609eaab2c00d001e55928e7c71f01fa0bdc18d83171fc23f8cbc08fdf1456473c19943c3894a0f0aad6c0910442551aa65c4a52f763fd42a7864b01220bdc06885770ba616847ec8fdb00d6079cbde8fe51a6e56b47f886950e3e03f4a6557bd85ee0c3c1888fe11fd208841cb952384f620cca9157bb9fea13ac2768fed2f7315947f957b7af660852728c1271ca15ed621e9006af67060c0c497b182f23f62a3ac2f928e95e462a785552f21388e18d8e93006604acbd887651c461e3c14357b180660c6c33986ed050d5ebe2bb8ff2a533137c94c57ad83fa1f1c358933caf573f9c1448fde85430a847ef57a9802609d213bc4b504ee5e9e32587330e3101c6038810501cd5e9625a86051fe15e8e0f182fd11dd5e8651396d30e62042abcfc09106064962bcec4f50f8e18142fb579b89ba136c2708fed1fde3fd4333969ca8bb1194a2e57999fce0ebc7ec579783f605eabcac2fb09ba01bc07e80d30a0213ec7f98fef01263f740f2860111de2314bca84b11fd65df406f579589ba1442bc9c2cd1fc55e460c08fd8a5e713a49798ff2af1f03dc041578d9fca1ce61538fe68e370c6427d86b10e36289c26887d5006e1ce4164578b8faa1ce2199c2cd06655e261d78fe6a34f065c8d35787858200ac236c4f908d91bb61d48fe685bb0fa43d880d3062e0b744b683590d2a1c2c38e86ed1fe928f60488a3caf0b3f8cbb0c3ed1fb5167e0318e9303ba07940f181e103be3fcc7f48fd91fb613cc302856900e6025c09285f70be251443e2859f076608a4bb0578384f248dc918800312f95e06bbd9774aeff005c066577d833e3f9abbdc0fd061212d47d25779859a2432979c4e309ba3fbc7f8809b25e55dde17d806d247e208c90882190442238c1658fe30dde0fb434a83e92aa15dd67a582a185423f9a911c003001e488abb9d7651fcd5dbe7f282ff01fa12d47d28fe12ede5dc61448fe6aedf3f9425a84dd01fa3f7c0208083101a233c976576d852e3f9abb5c1f9264f4c9cbb4c1991fcd5d9e3e3973d21795d967ee81df1fb65d8e0cc9208aec3119401c575f819a3fb2baec2ad1fcd5d6e329844f09d61282b60c43503c65b02bacc2e50b89531633294c4aeaf02a40ed539b8faa039c380939b09e61d0abaac78d0faa109c3e586f92aa95d4e1c491fd00be0542ba8c6c706925c6aba7c56b0ac21d92ba6d19519a949d6079927494df02cc5664a5794ae29bc578813915d129be09a81371715295e5398a57027629ba85cd0b91f614c8607b93210a255d2e0c4816aae932accba3c13918695d162f0939aae8713b4477574180b2055ab9fc06102ad5b36b6682f2a733079c8e3884310a205a49cc81a6961b017458651279162564c587c01509312c261fb81f507e129965328b5902722c22059d12701662c3ab9ec7610d5e0fda945d28b08715cee2fa930901cd5ce608395a8ae6f2eac2da8aec9ab71de46ad4aab955216b455549d980ce2762b9ac5b51b015cce04d8099012e0fe4b98c7630b5152fe04a8099297d4dc604a809926e15b3600e802f2d995cbe07e96acae5b025404c92b6ad9b0d24134530981b24c22972c03d25ca5b32a61c0950132530ab95d3670d714dce04c809726e5416682c902cae53066c0a854dd81b2035c04d809929b95c9e0e1820eae4b026404b83f4a83f026404b941e925324a4970d2e120995c8e12a8cdca20b1b1c882572185be0c441fb81f501cd5c7e04c809b26a55c76160824b05e60404057571b84aa0bba94ac36102660df254ac7690ea61d443b38693052619fa488d295122129fe25a8ef094b329fc54a813b14b15c663b48767050a1a4ab8bc67f0d255c5608781ef02d15c4e07b80f51e31088e10d822306f55c463a5837aae1f06d48c3570da5ca59b2b85c1032e1313bc290521fa43e18d2b83c30905f63c72b82c21b2e070bec13a5701802e09d2b7fc7692dfb120478f56fb85463a0aaefc0f72bbd505e3a987ad282d5be63ab9114adef1da424056f58e0249eab79c5ed27352c363b492bc957f12047434a8796be04e45864a61950e298409d8abeade31e441e25649ac9250dab77c6c30c4e1adab76c3e327cd4f3e15893ceadd702a417a56e98aca) (ReplayFast.packedGroup 6 0x5dbc2688feeaedf00b401381c502de039c07493b71fd219f47f081251fb602fc08684e32eca3fcc4b6976b811e48dc1c9976aaecb01b4047969783d65a5ab80c02d004e07140b780e701d24edc7f4867d1fc201b40928fdb011e04a409380bf021a00d474987c30f8e1d947f981eb2b263fbc27296978192210c82655938d5a21ea0b7c16f2eba3d2c0798fdc82df4edc7f4816f1fce0eacbb2416f89b219f47f0806d024a3f6c04780bf003e032441192591086487492b95931fea05bc27b84ef1fda3fc4329977f01a6244c7a58197011505be0928fdb011e02fc26c867d1fc201b406488432b263fd492c925701a64edc7f4810d003e3fbc8268ff309fa13cc7f68ff10ca64b0c7a5976b02de022aac9c10d0a0213ec33c8ff2aa47009c01681c501d248cc07384f51fe15156b4b84a0a76f04941fd812707e519f6bc4867c8ddb0a649708f4a8cfb04a409380331d260a1c3768fed0ceb19d433e87648ddb3a4c094812700660a1c2638ff5024a3f6c05f93b72f7e3d2cbe086ed03d63fcc2798ff125c30a4cbb746ed9d26131cbdf8f4b1fea13ac037808f0dda4b829dbd7d3005a009c0e280e701d23a4c094812700660a1c2638ff509d601bc0928fdb011e02fc376896d25c35f1c91a496d83be3f72376ce93038a060c0bf878f0cc61d9205fc2f712da3fd401980bf0dda19a4143416782ce5f547ee46ed817e5f347f282fd0dd925b6be880be8cf341347f74673896a5f72263c6730cf102fe05d82f7021a00d400f8027005a00cc0e28fe106120c1c17d83011fea3fa47f28fe3017e039c0388fdd1e9657241f68fdb098e0b244b6833d1fbe515438a8ff325c204a42a18fd909ae06247f792a729ae4132970ce932989131e7f083011fc60c1c7f483ed006a00b4013801f2b9202fc1848ff50066071474986af098e3fcc39c853f224a15e409747398f8e5eb42a185f8898f3f841808fe306123fd43588fef0d2a0c1c7f483ed1fb6031c086859b209a211446184c68993153c9eb8fec817f3f841848ff509f63fbc27f8fed08aa14047f9802706023f8c17d8fe5060e3fa406380c1017e043401a801f005a57241f68fdb0b36413442088451186132434a896d1fbe086c3f780410e711c4e3e186af0ec90a3e2dc81c51d2614341d5927d1fb605fc08681270a7e153c2b6856f1fda1d9425a828f1fde4b84b36428fa4fa00d40e283ab02fe14343898fe5276e3fd4184828f1fc14ede27d86ad29491c4e17f82f91fea1c4c7f1529983ca4a62449c3090aaa194ca9143a989c213ac2738ff11fda3fbc04d892085131ec47ee81e1072603a40658fe5038a01e40c4810b1fce0ea47f497c5086a1034449880705125f3a9ccc4e106164962940c667289d497e1899280a44b564c24c481ba43a28720e2d7dd038a5c047f892332fc63fb4bb68fe101c612dc7f585f327ae3dfc32586670a9e15b47f98ff51fb25fb492f830904f6562c7f481f51fb50716b808ff1038a136c7f784df1fe65f8cb748fec838b07147a5977d038a3d2cb808ff12466489440d976d1fc2077406780551fbe563cbc64b418046022a40dd7011fe248ccbf18fed2eda3f840718093011e02fc7f78fdb08ce07cc0fa8fd91fd209ec2a784a6838b3f74b808ff124665db47f081c5011e000c0068fdb03e607d47ec8fe903122d049db41c59fba5c047f89233244a5db47f081dd2fca206c7f983071fd207e40fa97e91fb23f6ca338085101207149cc57ef919e1442919c0f72fb94896bee864b2fc63fb40ee80e3244a12a4820845f1fde3fac04997eea44b5db47f0830704e23fa4bf4922524655fbe02192beafc75db47f097ef1fb207e47f483072e023fc47ee80fb2fc63d2c25a84dd0fd6194c7fa97011fe25fbc7ec8fdd01f613740f98fdb011e0774bb68fe100da07e47f4830703f63fcc30097e31e9612d494c871d0192234407180e10c961c643d885cd0b26166c7f792bf2a5e010c7f557e3aeda3f8403697011fe25fbc7ec8fdd01f613740f98fdb011e07740fc8fe9060e496493c9257019e065cbf1808b0726015cb508feb0a9e5fd62589362afdf5c047f884dd2eda3f8403681dd1fba03ecbf785551fe607f40fb8fe91fb6519c1838397011e496491e9279030606247a597e3aeda3f8406780552fc55fc615696a8afdf5c047f88fdd09ba03ec9df97dc8e731ce47a557ed89d25fbc7f657e392ba3f7ab80d7dd2eda3f8403681dd2e023fa40fc81f503fa5fa47ee8fd91fb6519c7f980f3011e5f8c7f697ef2fda471c48b8fe70a9e0aa44a98fe51fd60bec0219234afdb5c047f481fd1fe65fa40fa8fdd01e65f8c7f697ef1fb6023cbb68fe100da077440492a71fbe5fb406457ef89da13947fa97431fdd5fb6bb68fe105f65fb2bf1d7011fd207d47ed808f1fba03cc0fe8ff303f23f64a3397e92eda3f840ee84e90aaa186c52291c71fca202495397f0ae035c04a65574388ce2152b80d7012fde3f647ee80f303e63f6c04781fb1fe6077407180cf086a5f8c10a85fb0a4a5db47f0830700da077438e8731126e3fd4ba18876afc75c04bf78fd91fba03cc0f98fdb011e07ec7f9976d1fc20c1c03681dd1096214447795d109d2192cbf18fecae035fbc7ec8fdd01e607cc7ed808f03f63fccbb68fe1060e01b40ee80e3019e060c92f8ff51fce1cc429287a70bf6))) (q (ReplayFast.packedGroup 6 0x42a1d2c1eb2fbe5db47f0843d05ba3fb40b78fd9004e00b40e284d909ba039c7f881071e9629047ee41ebafbe03347fa976d1fc205bc7ec81e705ba3fb405f810d006a0714072831f06323fa47f1839703d610f40d484e909c613742c98ff31fde3fc426b870d0c0a49fa066d76d1fc205bc7ec81e705ba3fb405f865309d603341d28fe52fbe19dc1cb89471fd10e9606680e505ba3fb4bb68fe10ca605bc7ec81e7021a071418683111fc63fa411097bd072e224c2a7892b0cee3fcc42e9233107e3fc41d281a8819b0b747f6976d1fc2194c0b78fd9021a009c01681c5019a03a491980e71fe213cc2778ff312523fba066c2dd1fda13acbb68fe10ca605bc7ec81e7011e01ac05f8823104a487445b867710f23f9437a80cd1e96005c00384a102ca48d243cc16f1fb25db47f08fe705ba3fb427581e7017e023c0358823243a194c14d953d1fbd19de16e8fed09d605bc7ec81e7017e023cbb68fe10ca648da33ac7c717e112be2199006887b05bc7ec808f00d64f147ee42dd8cea0b743378fe085bb05bc7ec803505ba07bc7f984fd266d0b7601a802d004e007c0b78fd9095e0e5c7f480bf0cea192c43c8947072607147f386771fca10f4ae489211fe248cc218806b147a3f8c1f68fdb025e023c29f923f1046086c4718fdf05ba129a33bc67512da19c433b84ff006a007c013802d00663a4c89284a692db02fcbef88790cea192c51e8fe302de3f6425783971fd23fd44b69777011e5d824b6c6750cd619847fa8035003e009c01680331d261c7c7f89125268d251e18883171fca3f8cbef8a3c90f35f740b78fd92fe602f406284d90cea192c0b78fd9017e043401a84a70a9e05a48e395d11fc219ecbec8ff490873fa4a348fe2908305bc7ec8027005a07149b681091fd24b5c1cb8fe08ceb00d4254816f1fb202fc086801f01a6136427e84f709e23fcc7f78ff103de024c91986751162060c04597f31e9519d601a854f095512be0b78fd9017e043401a84af09b213f427b84f11fe63fbc7f881ef012648cc939854f095612bc27e8ff302de3f6426c81ef09e23fc491980bf09ee3fbc049806b10464874325866f04f23f82257d7dd095e3f9401a84a70a7e153c254816f1fb204342b28ff303de05b48e397f32fbe192c0b78fd9017e3a4cae88fe10cea19ec0958ff51fb613b4ac544af90823fc401a84a7004e00b40e284af0212497cbdd4841806a129cbdc9233006a12a432584a70a7e153c0b78fd9017e043474981ef09be49cc04795651fb63f8409586748af7020c0038272895f05bc7ec810d006a12bc1878311061a3f847f48fe3094e12a42a7864b2a2e20cc50e44af82de3f6405f810d006a009c01681c51d26039c03880e91e963f740c481e1247a023c7ed812b025a251a1fcd7cd1fc10a8627e84f71fe6166c7f741eb908249e41108171872e09ca0b7c16f02e23fd418c831f024a049c1fc417182de05c47f2830d061e3f8c7f081eb10ba0a843258a2a854307ac42e816f02e23f941878fe1061a3f8c110975f02de039401a84a883d704947ed816f02e23f941868fe3061e3f84110857b01ca02fc086803524ce20fc15c81a90d2a1a5c2c984d71fdd05c60b88fe102de0c6c7f483151fc607ac21a8fdc83d75f7cb5697aa82e35f7c2bd816f01ca04947ed808f006a07ac7f984ed02e23d2c37a8fed095e5f7c15046f5afbe194c150d58f054105c62bd806d024a3f6c04780bf24b2495c411921d038a05c47f68653019a48dc00b80070726128491a854f030605fa0b8c16f01ca07140b8867d8ada4d720b8c03502e2129a0f5c0350cfa13842758ff103d63fb233ed7df0af604947ed808f017e05bc0728035038a19f47f68653246e0e4c993467d8aee129a2bdc1250af325b47ed416f9fba1bd47f685791fea00d40b784ed09c23fcc7f881eb8aee4d1a0b7c1251fb6077c0b786f51fda00d40f584af8c9612a20f5c67d1fc201b40928fdb011e02fc0168027038a05bc07380e90192210c37a8fed03d63fbc0948127021a00d47498a3d1fc606a42c984d70d661d942bd866b095d1bd60f58fef0af23fd40168027038a05bc07380e9276e3fa433e8fe100da04947ed808f025202fc08680350ca613ac7ee81df0192208cbb593dd247e210c4718ff310f6005c34a84a10dea170c0d441eb8af23fd40168027038a05bc07380e9276e3fa433e8fe100da04947ed808f017e043427381eb1fda194c7ee81df01925dac421904d1fe507ae43c816f0252049c01a8e9303d612bc3c486610ec907ae43c87b10af23fd4273802d004e07140b780e701d219f47f0806d024a3f6c0478127017e153c8e98ff303d6166c06488d10ba121e62bc8ff509ce00b401381c502de039c074867d1fc201b40928fdb011e049c05f810d10f23fb499e91d32d2e3fca99ec5791fea139c25f802d004e07140b780e701d219f47f081251fb604a405f810d2eca4cf47f948798af23fd433e8fe10ca65dba2bcc1250252049c749977d0af25cf43b24579ae0205bcbc687190e3a07140928127276e3fa4bbe977f1fde00b401380e701d23f6c05f810d07720fdc218843306ae3f9419b8879107e41347f985790e715e367498125024e04a4bbe977f1fde192c9d5976f1fd95dfe35883f6aefb5c040b793b71fd204a409380351d2642f432593ab1fda) (q (ReplayFast.packedGroup 6 0xb747f6816f1fb202fc0868fdd03c24efc45897f11e9505b633c8fee825b0b747f6812d1fc2194c0f58ff302ce14fc14a816f1fb202fc43c812e82cf0a540968fe105ba3fb40b78fd9017e059c0b6830f1fea194c13d8fe906220c5c7f28fe3239e28ac7f88865116e52acbad8fef234a3faa0b6c0e5052a04b47f081eb1fe60b747f6816f1fb2043405c92332fbe3fc47f2884106260c340b68ff51fc620d4329881a861f0a540968fe102de3f6405f810d063e0c647f48fe303da0e5c9734167852a04b47f081eb1fe603347ed816f1fb202fc08685a11fde024c0b3830f1fea0c7c7f481ed25950c3e0b380cd1fb607ac7f985a11fde164c14a812d1fc20b747f6816f1fb202fc329827b295e3fa434b83171fc5059e072829503d63fcc0b78fd9021a02e491997df1fe23f944208313061a05b47fa8fe3105e22fc0b34295825a3f840f58ff305ba3fb40e2854f052a48ccbef853f1fe23f94072860510820c4c18685f11fea3f8c3298a1d26fa059a14ac16f1fb221e40968fe105ba3fb42638fe9052a0c4418b831f1fca3f8c7fa80910442579214ac54f052a0e941878ff4852b05bc7ec829502ca131c7f482dd1fda01ac05f9259100e0c540968fe1019a3f6c05f8a3d07da3f8a18ac493010a5f7214ac4c71fd205bc7ec854f03d63fcc05f810d004e00b40e28295062a3fd41d285012f3a1f1c9b5923d081a3f74bd396a9055a042a263c2dd1fda05bc7ec854f025a3f8403580bf072e0c547fa83a524b2201c93c840d092625742bd97751fbd103605f812d246e3f8218ac295025a3f8416e8fed017e194c91b830f85ba3fb40968fe10ca61b340f58ff3019a3f6c01a8027005a07140488093141a3f8c7f784f90b42135c0738bf10d66480a14ac12d1fc207ac7f980cd1fb60b747f68035038a039414a809101263f8c7f783190b42135c7fa85f90d66194c9018a0c852b04b47f0816f1fb201ac05f925924f20a547fa831925b23f8a14ac2dd1fda02fc3298278825b07ac7f9812d062a3f8c18e8ff5012202fc1878fe52fbe05bc7ec806b06363fa40f688251186059c477884b1046225c92c883101ca04340e28fdd086a103445889172d520a547a5440d83da153c2f885f90bf61ec410a81650819059e0668fdb05ba3fb42c985a1125e3fba096c1eb1fe603347ed812d025605bc7ec80bf021a009c0168033038a3a4c29f81670ba23fd426383a50a020a1c073839324e607b47f487c71c4606ec5f845d18ba20a647a582dd25c23fb20b3c5d105ba3fb40b386ed1fe9059e0b78fd90cee058c0b281eb1fe614fc03580bf021a0e9406491c702cd19debe982dd1fda05bc7ec85d103d63fcc29f80bf021a00cc39c867710f307847ee473983d63fcc0668fdb006a024c7f786f589f219e62d084ce8cef01ac91e882525460e4c45b8009050e192c48945d183d63fcc29f80cd1fb605bc7ec80bf006a009c01681c51fe213cc7ee80e703c2041c7a581890ba2153c30285f10b423fbc04992a3008601047f593811fbd17460f58ff3019a3f6c16e8fed02de3f6405f810d1162207c04984b31fde3fac2d091a48a7f009c01681c501d248cc07384f31fe107ae0f582a7aeda3f820f5cfdd03d63f9416e8fed0a7e3fd4329816f1fb202fc7f385d101e60a9a2e8c1ef0aaa04ba29fc3a50a7e3f721d2c0cd1fb600d41d2453f83d63f94189952302de3f640f782dd1fda155405f810d11620624b5482a7854e3d2a0f5c1eb2fb910f6329812e83d75f7c0b78fd903de0b747f68555019a3f6c05f8035025e194c7fa81eb074b02440498fe31fde13ec35881bb09ad07ae0b78fd9017e07bc16e8fed0aaa0434bf988b0825f4f74b4c84a0819b0b747f6816f1fb201ac05f808f03ce5db47f086791fca10f4bef864b019a3fcc2aa84e9104a22dca2a40cd874a3fa401686791fca009cbef85d1019a3fd40d182dd1fda00d400f87c7025e138c26e8fef1fe21cc4b328676825f03347fa83a51fd21f1c01686791fca07ac01381c52fbe1744073816f1fb2079c04781a300d602fc0868035003e207441f95c9035204bc2c9853f17e10e9633c8fe52eda3f840b78fd9072e0e9233cc0cd1fea5db47f0816f1fb2079c04782dd1fda02fc0868027005a071418995230ba2039c03881091e963f747f8818909ba3f9c855923d1fe60e4c1cb97b51fd117460668ff502de3f640f3808f05ba3fb403580bf09b213ec28084f5104a3fbc7f98ff1116e174221ec0cd1fea05bc7ec81e7011e0b747f6806b017e3f94bef86f5104a22dc21e84fb0a0213d47f78ff31fe2174622a85550ce6126221ec1a3006a007c013802d0cee0b747f6816f1fb23a4c0e281a329fe03347fa8fe503d610f4bb68fe1072e3fa439c8ff30aaa00b401380e72fbe079c05f808f00d61bd441288e9103a20fc08680350cf21ec42e885930b363fbc35884d68cf336bc35886788e7300b401380e7006a007c01995312ece5724892873907ed1bd60b78fd92eda3f8421e83971fd23f940f580cd1fea068c16e8fed006a007c013802d038a136427484e301ce3fcc7f795310d6219deae483f6887b3f940f5976d1fc20b747f6816f1fb20e947f4843d25e63d2c48a8fdc887b3f941d28fe92fbe03347fa816f1fb2079c04782dd1fda02fc0868027005a0714939854f0aaa3fcc9b5979d2eba) (ReplayFast.packedGroup 6 0x15e42bb911084f709ec7f78ff500123fb427881c500ee15d414a94691fc61a5cbb68fe1017e532c17d8a2b10ca226496e86ee8aeb09ec7f7809300123fb427880bf00ee532cbb68fe105f65f7c0e28575147a0c3c4214575a9965db47f082fb2fbe09ec7f780932eba3d2c03480bf00123fb432591a92d8e3fac021856d2fce48d2187c0bf29965db47f082fb2eba3d2cbef8069004e071491f9237000e0e4c1cb9235061e3f6214acfe903c63f7213dc0091fda4104325976d00123fb4a6582951fd202fc7f082fb2fbe46fc2a7827b0ada3f6214ac0091fda119c27880bf00ee532cbb68fe12fbe0714a348fe3268e410432595ad0ada5ba47ec81ef1fe502fe14a8fd900123fb403b94cb2eba3d2c0e297d91fea15d47f984df09ca3fc47f79245017e3f722bad7d91fea00249408fec887b199ca4a429580123fb401381c52ed215b40bd4009804e071400480c5052a10f42a7853faed205ea004c027038a15d400483930a7e3f640c085690af30a247f9453f90f215d20b0c393004e07140c181612f6100262ba80091fe25d747a594cb2fbe5db47f082fb0ae200347fa87eb09663fac13c8865113215e429f92551fde13bcada85210d2a4dfa29fc183004e07142a781630a7d15e6bb68fe100123fc42b8975d1e96532c17d85752fbe1fac2598feb27263f7c2cf8fdc8aeb5db47f080091fe215c4a6582fb2eba3d2cbef8027038a0a5421e854f030205ec1c981832f0515c63298570887b10f427485751fe510f60048ff129965db47f082fb2fbe10f42b8457580123fc4279975d1e9615d4bd2851e8aeb00247f894cb2eda3f8417d975d1e965f7c7d28570852b00247f882950ae300347fa4295852a192cbae8f4b29965db47f08fd900123fc417d97df038a3e94275843d00ce28f42a785551fc63fcc30284f3236a17dca3487fe852b3f64a65976d1fc20becbae8f4b2fbe01a414a8ff50ca613ac21e8a0d247e48dc477800702ca25f214ac009001a3fc2004c48d29965db47f082fb2eba3d2cbef81c52ef60a5425a84dd1fea1fac32580091fc6026418c80e700e63f642b8895900d223bc92c92bf25a6200c93c8007010a0594139457183da15d47f44009aeda3f84bae8f4b29960bec26e97df096a1fac325977b1fea123414a80091fd20c7c2b885751fb24e2404b85788aeb3a4c0f78ff326921cbc39487ae8ae35db47f0822101221374bae8f4b096a532c17d97df00d2009c0e288ef24b24b4c40192790a9e0214139818302ca14fa004d76d1fc2088404884dd2eba3d2c25a94cb05f65f7c0348027038a0024477925925a6200c93c854f010a09cc0c183970a7f05ec7ec400989ba5d747a584b529965db47f082fb2fbe009c0e281ed1fb214fc13988652462200cb2b80850012060c0bd854f274914fe0f68fd907265dca263c2f9066510fe02184b72641103625a978e874b12dc99084512f1e1b3c40188a509890c56bd98fdc861f060c0bc430d85fe496216ec4dd09624c6214acfed1fc20b747ef82951fea5decbee42dd85f601bc91984d9004e0714bc08ff509f614047f78ff3012611543398289104623bc92c921d1006495c24c9791072615ecbba429585f613ec7f785011fe619cc049923309b25e547a58041257e0a260f28fdc82df0624bcc416da0ca3fca041c0e90105059e3108648801b1bcc7f28fe702ce0a5c7f082a3020e3d2c7ef804105f603447ee97df0e6213d401381c51d261e9c0b682411fda05bc006864b01061c5434988030d2a188443381eb056e3f647f189432f42024c7f742418cce17cc42a87150d2611ac3608648801b1e9c17d97df004e0714749816f0c96124c38a86930c4207ac7ec818912864a9c006824083d706640bd81790ac615bc6f7416f84360becbef8027038a09d49188803254e060c0c497b31fb20eac0bd8fe90a9e078c097416d804e5fb47f9802f272e3f620b3c731025b13d4290411988be2152066c1e52945031e21a8214817b042492f402f9fba3d2c0c480bd018a031c0178075019a3f847f28fe702323fa4bda8393244d046605e80c500ea4d447f0402f805e071408c831325e900be013802f003a00c404d8fef09c63fb43339534819b062405e80c5004e071403a80771fc23fb448a8a4109c6019c1c98fe91fde021480388090866033442894671fb65edc2fd816682333f747a58fe5017e13640e280e7025a3f840b681eb051218141c98fdd1e96031426c81c50bee17d40b7854f0b26519c7ed81192e9507ae7f484351e96062405e80c72ee23f7c33492af231e5e4a0b7c4d9038a05bc2fb416d9fba3d2c26c81c50f8e18142fb816d02df1c447f784e30aca3fb20b6c1c528ce059c7ed412d817e062405e80c5018e009c0e2891514823f9c1c98fe9200e10cc21f812d28ce3f6c0b385fb27c65edc9a488510c9657420b3c7c7018a13642fb8a250a9e164c08c8916825b1f1c26c81c501ce009c74983eb019a3fbc2718fed025a17dc2b8857527561d943d786a32a6104b69f181db26923f3c9d540cd83b6408a05fc31d063e3f845208fe8804f00d416e8fed019a3f6c01384d909d2138c0b68ff2804f03347ed816f1fb202fc0868027005a07140f58ff3052a059c0968ff5074a1404073830d1fe24bfc0838fdd1fca3d2c0c480dc861b059c0f58ff3025a3fd41d2853f052a)))) (q (q (ReplayFast.packedGroup 6 0x4e458543f996ba04d462643c38b7638921d4ce2d1c2639121d2c1f72c550cde3f284468667189c3108692862b1f7ca7a829308890c3e04682f9059e4842186c6c70a410c0630893c2854f0db40a2941a85431b3c390429b8d92192214ac6cd2cbd0a3e07c9210851326ac0d04277a81a18749e495e284431b0c16086ba838b040c05641a98ec21d641de416f89be07c447741618306054c8a440c581f20c3205fc1c9249501de1cb892510665b3a017c3130e6a0d6200bc0b100464ec2007c0fb2719003602e91ec8013115c38c84fb0d75001e1538fe7000e0bec1548fe4800f0034bae80bf000e042c0178fef1fba01dc7f680091fb23d2c00b8fe1001e200c4169231237e41042a7864b2f52245a017c0091fb25d7427384e5005d003e7ee80171fc200247ec975d1e96062405f80070216058400680771fda03a403f800f000a3fac8d489530c96153cae891c7122d005ebd580091fb25d747a58189017e3f9400380e9254e200c43380c5002e3f8a062c161001a01dc7f6866f231d02fe0b0800d018a00247ec800701d20344bae8f4b038a04241d48ff11fba3fd426f80bf03123fcc7f08fe72f6a4d447f44161801a0e4c0b08fe102de137c7f980771fda1594bcd416f80123f64003975d1e963fc40848fdd122a3f920b0c39300ee3fb406280091fb2001c074975d1e965dc47ef80bf1fe23f740c492a7100620b40b5854f253502fe03b8fed09be13847f98ff50cf6513a03bc0091fb25d7426e84eb09d23fc4017cff5005e3fca013c369071d003600682a6802f0874a3a400daeba3d2c03b8fdf0436001c074800d017e200c918827302c2219c00b8fe528ea3f8c13a80091fb2009c1f6957303ce3f6a0b0c0771fbe086c05f8803246209cc006800701d25d747a5806902c2009c47740bf80ee3f7cbae8f4b008200247ec800701d25fcc03f407785463f9a00bc00d002e009e048808f2f09005e0048fd9000e3f740f081091fe203a4069975d1e9601a4477923510060014021808511623fac25a84c8801f5d747a58043000e03a4bae8f4b004e071418a807e801b0a9c0048fd91fd207b400380e92eba3d8c7a54009800e03a4bae8f4b00d2009c0e280090a9e00340848ff11fba005c45681a9001e5ecc0b78fe71fc20eac2b68fe91fda078c18384b51ed1003e0d480172462001c00681091fe2002407480d301a25d747a58e9300ee0e4c3c980bf1fc20d1c96c8fe306de003c18483071fea3fa47e684270eca09dc2b98fec801f02fc7f08017246201dc1c992d91fc6001c00680090f2606a47ee80e92eba3d2c034939304e63f7c007829b11de3db40ef97608353001c00681091fe2002426e84df2f5e3fb20b6c6010b9d02febc48077801a0fe40048221002e22b4003800d1fba04247f880090a9e03a4bae8f4b004e12d426e904b2cda127c7fa8fef0c965b4c7f18301103e07940b64017801a0fe44018007001a3f740848ff10012153c074975d1e9615b42b48fed1fe612d426e81e5010a01dc0c183071fce0a3c7f4400d801208847f280bf1fc20bec004854f0352200c4569231001a0a242b88275002e1272144d75d0216001a006c1a910063f9405f8fe105f600242a7975d1e9612d47f885710ad200347f941a99fca02fc7f080090a9e06a42b48ff283530bec274828900ef001c074975d1e9601a409785711fe212d403b40bf804e0714bb4978902f101de96980030819003627488ad000e03a4bae8f4b00d21284008828911dd002601381c50a7d001e0048fed0352001c27e8578800f00247f694cb2eda3f840d480071fb207b47f481c503ce3f6c04b807703de3fcc9b58ff5001a3fc438f94691fc60becbef82a1101621fc1998fe705463f7a003c295001a3fc405f80091fda01dca65976d1fc20becbae8f4b004e07140c083930542200c91892d904e609e47f180070c960264b4e932501ce3fbc7f58319074a3fd2150c295001a3fc40048fed2eba3d2c13d93d71fd50a560d480091fda0a547ec81ef2f710a5600482218ada3fb20d4c00d1fe202fc0048fed29965db47f082fb2eba3d2cbef81a91fd6010c25b92bf2446024c32597e0835308847f18099001a3fc405f80091fda01dca65976d1fc20becbae8f4b2fbe01a40e2845f035249640498fef09ee51a40738fe906320a541e191be852b00247f680931fde13dc2f941a984423f8c04c800d1fe200247f68077299607140d484a928d2039c2538fe906320f0a0d4d279001a3fc405f80091fda532cbb68fe12fbe13fc27b8ff51fde1c7c04981a90956192c18797771fd106a6bae8f4b00d2532cbef80bf2eda3f8417d80091fda13dc7f78093103a20fc27e8ff3294621dc0068ff109fe3fd438f8337086603941108fe3038a0a547f485610f6210c41c983ed04e63f6c00982a103511586a65976d1fc20becbef975d1e9601a405f80091fda13dc7f78093104a22640068ff109fe3fd438f9211059603941108fe31d261bc434a85610ad652da14ad4cb2eda3f8417d97df2eba3d2c03480091fda13dc7f784fd1fe6528c43b800d1fe213fc7fa871f126e3f72110c00d1fe202fc0048fed29965db47f082fb2eba3d2cbef80690122088451e94b324b2192c437880704f63fac22f90412a663fbc7fa8697057109ee02184b72f1d003600680091fda09ec32596c70aea) (q (ReplayFast.packedGroup 6 0x3842920c955248259b2927c7d92aa549261e491fca4674a9484f52278f1a175c5005223913219fa8fcc4a90af947d64b9924924b5477e38293c69fbb13ec2674b3b9ab216d459d4b6b812a0bb2582cfdd087129be5378b6b0b5a2d82537c5b5160902ce0598a6f16c204d46284b698b5a2da20abc0350046055a543ca870b5e33e26f4c0632699379e1268257007121f607c833110fa0852693d1d92e7d2c162d78de8959716bc6f34a8f960a16b45814a87964e16b45924a6b94d62a1c09b8135189d29ae5658a6b02762a3a5bfcb850b6a383a5b7cb7f0b6a3822181c307060644aa56ac21b10ba05c2103c2071a4e2dbc1008ad4a3a7463c143831d2cbd473ea8985a2a36b37f42da8b72a353049cbe44cbd8eea1dbc65e4e478b82391a45bc1df116d29963bb8a64925f077c497512583fa5e720b8c30702e1444627497d6a19f105cb9250bd83c249d2855c0912db5426e27092ec8df71afc37d4feb80663faa014c63300512556271895484171d4c1054cb5821232d283ac4dd2fe913262fd84c88af71f542bd5065833656a2017c109005d41361ee9722a0971f1cb6a504381d65ada7fac4fb2cc93fce0e0966a9fe31afcb2c4025806200924d8c79713611c3e3eb870e9fdf1e2cb794fed8ee652c27f5c01f20853e2eaf78f8a804b007401249b18ede26c22f5c5eb29c91cf639e919a9f0b1ad435d84ff1f090e962d083a49fd3017c8fc48b781da5c9a420c1e72d7d09c603688b7108209c491a48b7916e203403f4fe780ba11842424fe583ea51a27f1c4410f5d3f8618c86b127d92a2e1848a8a9ea31d6c7a84fdf83e21ecca664aa5ab0645d2105c7590ec21bca103c2070406082c5964207840e2a927eed29123f53f6e19386db0e453f661e6815c9f9f1da4a6f428385060a1438a4f698f1a56541b7842723bd3d8ea3d879a9ea7140438b4e2d896238b2293c7b70a4e1c927a5c6d70eee28da749c6d7146d058e0b1815f2459399e3b495749caf1b1c3a44e2d8c22195a033c0f900cd38ae4ee918f07e1389612195709c47388c73486e11cd9388e36886d71ccd38467358e730d9e39c26f7d0fd216e06247dd4da5811a01a407590ce996b13d4bf5416b81d600f403f8803105a22b4046806903de13a430d8555246a00540b582710941217642e881112e52c2e83a8178951713ac329924e94cb185c3708658948307940f18944947b18448a9967f1eb928e635d86b506321c6251bd4e10e410c0636b830094570b1c11b4a1d80c247640aa49ef836a55424f5d0df214206247ca49e3855e277618d8286939707d421849ab86ce426a4aec6d72b49059e360816692b3179ca8145ff928a17fc9fb4947848623cc44197110c6d1d16307874529b61ada396c06b00d206321aac5692569019eb6089368037140418f81fd03ae025c00d81db023e019c4a383550ed61cb41ab966112b24f8c085819d2d4525663e381fd03ae06d493f472d86aa1eb4033894703b60c7c3e381d70a022564396871107da4d9a4acc7c7036a2fc2396c7ad0ed61f1c18f85010ba60fb49b38959099d0d56033894703fa1f1c0eb801b03b6047c04b8501036a0fac2fc8a2512ba1d243c7872d139501d6b1e8d8480e70d4422540678f8e01cc1fd86cd00cd01ce3b389dd0d16257200dc1fd0f8e075c2809007036a06c40ed85f906aa006c03989e302a901ce3e381fd03ae06d428085f906aa401c3c9807306de01d41e983c080cf019c4f5919d13dd25763e3850126921bc485e435583fa1f1c0eb81b5144a14042fc81db07da0d549a490bd0fc250cc35f876b0ea6160435d92b3099d0d564a390070f8e14040fe81d7036a17e43c981db03620dbc04b83550f5a1cb44ae87648e5b256c9dc80530e561cb4085495d8f8e07f40eb81b50a02157c2fc435583fa1f1c0eb81b5144a401c28085f903b60fb41aa862712ba1aea4bec4dd277d25b60f0820e92bb458c267942d12b316049594355863e07f43e381d7036a28944a385010bf2076c0d880972d8650649f1876b0b025a8c1aa810a928f52e49b5492f831659ba495c5692d61248609a813916491c3e3c485e10e1e1f2248bc0612566121a471c09d059e408244cc469094d224e010803302a121e60a6814512b521965328865026e04ec5454865958a04d462448438da258fa420c4e90aaa128241ac7890f9920ce2729470903f103426e957a9037075c02c81d483b3017c02d81d88fff01a417d92348fd7048c9344739a5fa42f41f8472f8d86438a37fd40504c60a6a37ec11f03791bce23484aa8de31f84a1946ef8b82395a376c5d9035d19ee02480ed038651b40d3467983365ce233bc3dd19b919ce36182c105e517de47988832a1218da2face39253e38ca130c14d04c11746363825724c5167e0a680268af71be43e54579a85247d492843cb8dfa4d821c6c3670796052c1c6457789922d0a2b0c20127ed13262b084c924f61dcc3ba8cb50eda1f5c21387ca899313242b0c76f1b4914fe12a91a084c3098401344c98a7e1bfc2648b430d9a15842818f530e4115862b085dd0ee6362a2b0c7d70c1914fe29f87730ee238ac70887d70bba4e1418f85610aeb1c542b8c4f50c1915863b8877519821dcc70885dd0fae4e142178a3714724ff4b7a453f8e0a1dc46ce44c9aa1e38b224ec0350046053a1fcc3f9026e) (ReplayFast.packedGroup 6 0x40742dc940d1f263e8c3b182b1097e596ca1a93df2aa6206c09889d923e630e24f0c1bf19ca47ec498888b23321dd42009251203a13b49128d5f184a27847ab92870ff242ec1ce8b05065e0784ac75225a44a30848fd893123321004ab3888b1266220c3ba89650ff247cc85d8b05048e0cbc2d69221830a4882af0cc272caa30e2ae9cd4524e200941b494ab036a574a130c36904c2504c0d89422aba74df4ae8943503fa51b401455d1836a0da49be93fd03fa50d2ae4c6cd0dae1b446439655191139be1b68e6eab6f12fc9d955b5899a1ad2737c1db0a0a499497c8e6f21d920064008880ab5b49c46a755a98fca1122a5cd4b91a792cee9388b3aa78f1e6c8fd877519191c2619595ce8e0f1c1c38480e6a60b4c149e355a58ee2522aacbd6c90f95107e993841eab174f74aaa558384020e626a1cb310b66350aabdc339068e039a3e8c7890e0a1f4219dc1ad06752f6e3c68bdaaaeb4c3c35e557385025512ab8c2a50511488e3af87632445559630692e901cd554e0fa81d4aa830f8cae254939502524aa5ec893071d4d46b9292ef86a24bba875d0eb082e52f419b471b8bae1c6a4ecc9d926a13e264ec8f88a33f27648cf441f93b2107a96ec9d925b94b5e4ec92d6a5c327649704fe993b23fa26f3c9d91bcd496e4ec925a875b27641d6525f93b2497a7c2c9d91f093f964ec8fe4868327641a046ff93b21bfa3f5c9d90fd5256e4ec895aaa6b2764b2e487993b221e21e5c9d9079549164ec9244801b2764006545d93b25172a99c9d92cf102f64ec80bca73727649cd552393b25c82a02c9d92809545e4ec973aa5df2764977547993b251e2a86c9d92b2d54264ec95e08677276419d550393b25a2a380c9d90e01514e4ec9452a3db27648f6426793b2099a4d5c9d91355312e4ec8c4a958327645604e1993b238621a1c9d9068536664ec8d98958f276456354ff93b25722a7ac9d92ba551a64ec9468a8ff2764a3f433d93b20cf29ffc9d927fd418e4ec9062a6d727649b5536d93b24db21abc9d906ad094e4ec825281cf2764073403993b200e2a72c29f0e85538628286f10051537e2139384a4e349c469e4a81827604dc54054db8c5a5832a6bd41f0bae51b21dfd2b5077d53361b483dd2875508e98793f0a4e352a4a5c94cb1f23175c9f281b524e23e8ca118f90a99716b46a04bed8bae5a445f685a68843179c21054bd87c21632982d1bf0cfd3fc637c87d5260a1f243ad87590b4a0fb47f854b98b6a2cc2a00d40128051a9637c85d728065154982875b1fe20fb4b4844218b0614ec9678421298e221c3c18c5d2cee438c0bc86a5270615f29f1c9d916ca02f41085361ad6a18327ecc7d526c1107620e8fd8a45f27643ea974527c648baa5bc10103ad52ce093927ca48f1f5c92392178d9a485c30654af806658a2a55cd410b5a34f2a51c2c12a820882a3dd6530c3951d63b1861ca8e30f748e0546d93b206d4aac940d029a4d42a33c91b2b35355e26a86a707e92d566ab8b551ad1052e0a58590a8b7276496b967d007151562eb875f0eb2168c3569402a2133e8c88486ab1f2550b61bb8369029d4c3e4ec930ea84715049529402a7d3050c9f4541b8e0a5952a01c5d728b54ff613093c2a7d32764afc53dd93b2093c563862d25b922861cc88a12b353df605492b6852b0ac414a471bab6e1d443ad87d9082e20d43e7871b1ef905662c6878b02b24824a0148d98e0a23629e8c3e108854f1636187aea78727647c9940d057a4b5a710c9d9029a38829dfc11d02f53946728817aa7730f6c8e0514189664502863c617218d4ede14f91c0a4eb0c2493a447f889e11fa10bc26305e908463f2844a8173085c05c8210a21f12cc88753af8d9e566a9cbc117272d4e9626e8498a72f164c0d353938546009a9c6c7710d9e3d8a9c0c6c924dd4dfe3eb96128e371c6c2d1537d86d2596a84cc611092618d4a208f5c9edf3dbc2599098a6c31b1ca5e53518ec64b5c9a6c2c707ed4cf603095fa8f831b0c160941307ea1d5c3b0836f03fa1ebc3e093f0a66f0fbc3b2441f883e0572993c3e100e54c961469716a643584421b492b92565a3496745078da6141c3905319884e15ea97fc7a908954bd627b96df237d4bce0cb96a0a02f0b3480b52258b5a35526b0cd611aad449e89380112449467e04b919f25ba1bf2948c60125214bb6275849ea5cf1b446e74cbd8ee632f2949c4db0a224a4c05152e198a65432969d2d30be14b763b292d78a86150401c52d38bf21f5c3e54f4f9e9e22ba866c4e10e3e145a5edc7ab084e508c5ed87caa193088427d93f0a12b022408550918a361d0a846c5b51c1542267f994d700fd079e84481df03ce4242844d0c92111421e361862f057e1ada0f4c1e903ce07840f690cc83d3421c0ef81e92129421e8469086a597181428e52b785824ada727ce4b1c9d4afe0c38da4a55f2d2c2d98daca54b13ecb1252a1a0ea4f449d74f8981323e2294fc08f25414a6e0209076a523136c07d80cd25e148d607a806905fe13ac91a527f9a8e360423d8db2a4eb03ac7d25273819e038c2925269a4164fa4aeb4b4d969a361a931c3f914d204ec5464b4d8b6a2d3292fd5c928690eb66cc83aca4b7036426585a70b524dac3af86bca4ab17542d346418c82121203fc03f01e6062c03f4e2381220be492c4e119c46))) (q (ReplayFast.packedGroup 6 0x1d841b694d104b62b1c25281db247255749924ca59c725d2c6b34b17994a16d42d68b16994b32942d78b14a9d324f445189390ff60caca74959a9c7338e4ad5d41f2d5938e6ba596e0965342fc5ce83fb1652342a4c2cdfd1a5e16b419589851c712b3663e95ab196529b656685b514d9560e5b0958317ad5d6eae7871f17315d2e3b586cb26295cf6368959aae775b6cb908b23173a5b7ab9bc1b52ab24fcc01981212aa15c9614097249c9b2b6455195e715b90a261f0828898eb1c3c2eb8e4c983730e460d95e718e95cd6a6c8ab4930b261421b56bf8b5e5afa20fc7d9083d5c9e1b19546a7c3294c9f58a4a97f70f5c108834517f506ce0d993e0a0ff41fc61c53e987ba4fa49295725857a08dab91c9bb2d7e16bc6bd5721969216d46c156bf93762cf2b38d6bf1b0955ce1a289e8a7eb4e149fa927a99771dcc3ba8cbaaa131b4472e54f595ba2a642008aa2a1130af4ab9471789ea1c5a7ebca471fae06b4b3880e6925307ec0fc87cc8ba3166c84442bb822e24a2053c0a70ba106e60dc82bb0b4e1d8c9e442bb837216a20dbc035003e5424a7a82bb036e039ab88d3c928695a5ea318d7eabcb5a5c65455e3abca578aa03c3692b6147a63628769280d30ce8f48c32ac7358e464a56f3adea096c12796f2ae0353fcb2d56f587120e440a68e18871f38841c756f39c4238641c556df969e52f62da8d88964733d42da8b229fbf13b47ef49cb86d24704a5e89cb23ad52f61b491c127da0fc21b5c36b29795b6e64785b516255b5e3708b98a39f1d648e75481a90230825a5cb4b0b5e3682b69c5d72da55b565f8860cada70fac50056cf84ba19dab64c76f0f6d5b065d7858cad7f16d45a556b79102222c8ed56b388022e64b5989449cdf0f743b5960b029239bc33b56b38dd25ac68ca893d11462e6427692c52b9e079414754d98eea5362665d1f3217606149624b19995216d42d885ad1632332c7e88cbe965316d459485ad26fa346ab56c3dd0ed60da48e09253049e096c0a1895b175d5aa665496998b6a2c628f5c18523d55a5e2d68cbead17471c8cd54d986ba5362b3fc11d2f2d59f695a9518a39f1d7c2eb91cf280559e697c81daacdf034c1ac566b8162075ab32cc7702a1581e02d805f03b510b621687032c0d59862ee860cacbb4b5c2d1565987f60cdab2bc3450421594e1b795b0abc357846d4563d9b0a16c46d6562b84be094401c5629a32658962dc96b2ac4316b46d042178d92085ab0ec11f07e5559e1e9858c9a0f38849244b798ed21884683417382e610941dd4b6daace2db24d5cb791c05094e12986231355584e6d7936aac23479463b442f8f1a10bc2f187ccac1f36ccad88db4abf7357c6bf55f99a1616b468d55f18b6a2b0aaf2c5b5168d578eb9a8b5896f316d45bc55e18b623602ae9c6cd2c0d572668685b51655562e1a4824a9bd7155c31692e096db2db42da8deaaacf16cc5a354a188225282a9cc01f247153f63af85a2a8f7033cb0e53cb86ce0eac0bd811d07154f1e22f95a0a77742cc0c48fb6877f0dbc1df83f2a58f4f2c07352a9828e0682912c5f90c1947463cb858c9be353f46164da79a2616d45974d678f2e161a6b2cc5d27e52dc65b885b51bf1358e2088446960f16d45834d5f8b6a2d126a1cdf11b4d33c695a83c499df109c4bb4cebabe2168a65bc3fb12ed322e20883cd1bfd30a63c684272b163da2612c11d07810e3612d838c96730f5c929836923a2093c12d89e70ed61fac5d7953510f2189c0a18b38975f1faca9c4b9f8fca2812590c2b12dad2c1629e953493472c14ad689a31a8a08145908b9f0b6a5cdcac38c22973f2bfcac38aec964352a4a558b21036a206c0eb92a9247204041084b3b9262466449989091086583ca1b4b3986d247441eb825b23ae494c59bc11f02a12c16a5489a3040a2c14a5c4b2193c252aa582c3d704220d44a5581b5270d26de9d9858c9347352c58292712b5a4f1c498919912721fec499890911e60b2c6a28205086626dc4d18b371a91268e49c87fb0d86350c3f2874913462c8259bc76f0da24314a608843286e1c8c39084df043a102407e89d71459268eb2a86cd0e46268c8ce4b2185821d5c3a983f121924fc42098718960b352c10295ad29521f945028d4929761b0c160874917f21d5c3a983f12192312a4dcc3e10b2126de64589b713725724391919d12ae1c8417e80fd277527a61f0821093cf0da41eb943a93c33f442c6498587f64df243ac6cd258d081664189e1166e2cec3ba91fb126224f48cc888b11462ebc4c289e913ce33c46148b390802494480e8875217653ec21b84ed03de081465b4985a3f624cc441898516423044b108ce6930b47ec49e88a31262222c8cc893311061dd42009251203a3d5ca1b8b05086e1b342768b9f03ca4a1c8f9839d03962614a934baf9ace2ebc6754b3799ca320c4f08c251a9647ec49e88a30802467436686d70da22c14ae7832b2e6e2cdc2da8201299a2aa259bcb352caa2cda5d7c40123f6467449e86cd0dae1b444518d631aca573cb2a832b175d30964f08b3a973f57843848b8693c3574c6a295ad190649c44f081b50eea47ec4998909184a33c46089587173e357c1fd947b07ea12fc15882c127be33ba6afd1fb126246648ce909f286e1b34676965519dd309649891991266242444181b5004a) (q (ReplayFast.packedGroup 6 0x49c24e0c9c119f92886551964f183127062cb8775290a339249dc3e7255d1cb61ae8b5a8b2f47442cb872d10770da44e0472da3a2165c1048a21150a465449e88a3126624243ba8797291600a45788b5d0eea522c8ca893d114624ec41d893312121c7458196d7179e2d643968ac495e316449c2927b07f61b3421b84392c7e0b34578820114e52d765578b5d173a560a581d4bd16c12a166858029164528862cb82090eea2c0c67a9195127223f43fd8d7f2a162a145bb8a2116ba2e747168e0294434654499890927d624e4165871d06921b1c47b96df0dc22884b594b778eea542c3fd88fd16ee38b4af14b779fb201d2581c5970412474467a8a85160637d450f96d71bf92c0e8ca89390ff623f43b587752a1636047168d8506921b1c47b86e12f163622542cd512dae356250fd5ef2d2d21665c196d716ed165e3ba91d10f3224cc498893d1106222c4518597263621646238bcd158647cc0988a630aae287c6fe90bb030a53ea50fca1f0f1649ec3eb93850bba53a4aa993ff1bf121663ba87991262222c4998909110623cc2a7950529824f0c5428029160608042b085b3258a21629e1d42b00314c6e6858ba128563052622c4bf2ced165e8e88d7f0a9e165a42cc3fb18a24e1462245978eea1e6449988f32982541416589311116242444188590033013c9f586130eea0d748f9823f17de0e84229811500321fc443785390b2e0b0c9ef830505694abe1a486c7218d2b666fb964f15b1488e19082b12e3532160148c84a40b301c6548bff17290e562958775072946d61ae91f32e6a15249064affac7a4244af04a819502524c57f51a9978e124c5e74d59a4e2356259fc617275e1b3c5d594b1178d216630a8c228493092442c88b495bf16d459f4a8d8b6a297a4dfcadf151a0d7490643958c2e4834249865b072a26fa371c76b2831125e30b86e3092e195a866c6170dca558a863c2ef05ea463cb4a41ab82fa06ac0bf472d8402158421d92c50e5a0ffc1fe8329059a4f7ca67963e95e71fec47e86cf173e566c57950918c2e49a4367938d0562196419082ed04d65a52716c6cf1c5a0a820dbc36927d100b601681b6a11f5cccb8050898fae5982737cfd31cdd268e3cb89a284c3507c1304feba9ce4f0a7d2d4e728d9394ea7393fc9c731f848484d2d81fa43320b6c4df02d92fee3af8bfa975f03ec5d7497d81e625f258cc75d163134ae3ef96ec90c700d47f5442f8fae10ba1e8c3b3235109c6274827082c701ac0b1411b82365a4a18ac3d1062901b603688629a1f5524a81430f81de0c3a3ffc0f50ffd090627f824099770d9cba94a3f81e628fa652c0952a45237e3c088de903f12d440f48e38642238a637c0f92f45003e0f2800e82db07940b64bfb88de564a5fac6c32e392fce1848fa4975f0794b6e46ffa9da1bfa5cfc77d218d099e13396f48c2b5214616447788ee185431a4b7b8fae53a25b9cc71181a31bc5ce8c1896e316bc6184b2d853e08424f3c75b2445082610489e70d122cb41ee943b209a1d749448b192e452cb610489e7209a2cb4ab99288965b082429f89e7209a29b24f3c20904aa009c1b4941f0ed61e5c4f3859f1653051443c8b2d0b19279e10486850d1214fc4f38b2896df2d2464d8b63840253ea11bc281046d2cb65d790892a692ca61b48797134629b48e889c125122c8cb6d9721270a1dd4a4283fb28ee2cf41008aae96372c24a8e44a58f1e1d842528e1896331d8cb69969095ef11ec55742098d0a0822536d73b2ce129a6232957e84131a2410449c19afe357c7c594628bdb5b7c7c58da286db11ec6474209938208247e9836d2ce1107e2f6841e938308241ee836d0f2e270465d8799126623cc1b491c12c1608e45b88b1913452706ad5820994da0db43258ca5165a08245fd8af6841327043cc893312124f8449e88a31262222c53480291cca397c6698d2d15b638745cc92c50802573c0b286e7148208248f89727073529a64e087991262236c4458b711a022d742da8b6314d22dec58d8b83165205945cc92c5080226fc1cd86e70dd22904104969a96bb32bc58f8b5c96b7184ca8585470fe52cb65968b39a83e2ce2596cca506da2bdc5968fd1005258da596c9c10f2e2dc468089a3165216d458f8cae96532d74a428b7a963f16d458f84011c192c7e2da856115912c66a4394c108f6381257bc557255d2b36314960c86db32941b6879106ce0a141e483bd07f62b347e996df217e5c82566ca6d06d91296252867e94db0d9c3c883c9050a0ef41e081f9283e47049e5898586ce1e441e4828507821dac0bb931b158d0db6652879713460db465e898507ba29b45669205238208e43cc8af7173e5c8257bd21b1676423c5ad4acd86d2582cb9d4a6d997a0f741b491c12c1608e43cc893311e62dbca6091b4930b0db48e8455d8f661572384d64d1ca50db61b685810f2e268c652941f167226148fd893311e61c2458c8acd19351c268fd893d11461dbc536802916762c7c2da8af70e122cb258fd1fb127a228c49c87fb1a1e2f44bad919094db47ec49e88a316522fcc3848d2a930b26146598cd50b6a00a458f49858eea1e64499893d11e6228c4c2802914da2dbca8395831a2526163ba8799127a228c6fe8bf50b6a26145b94acdaa0e19de5668b9486db1e3c3cb8ca52dc24a24b0581490cee) (ReplayFast.packedGroup 6 0x296c4908a9e814f029c64d80a72db6029c8e8826704120d2c2cb86e7054e14d44998939126224243fd91990cee3f4436295d50b5a331437f959a8cef19dc65746e78b2e4744133834b0412029c15385351266242437382550d923f448e082a905de0ac44fa8caf2bae32aa373c2a70a6a57747e886e70b5a331465f8b3b19911b9e6578ca9167632ca362c9cf18f9165e8e882670696165c053868d0d89165e3b5850484cf029c8e882670b2e1b9c381879f12721fec7e8881f0f7619dc2d68b972e7a33223ddc7bb195d207e2ee82a7248e3272362c0290d891c0e63e85ad1fa231fa37fccc50d9e3302373c2670aad165e34691d1014e099c3cf893311e60d2c9028c852a0e1b12133c79707ce029c3cf893911fa099c1a585970ed209643648685262a431c1908c9d2bba4244b018cd88b2f0d2c8e880a704ce165c362cfd12bc9165e3cf893311e6268ca838c8e8697029cb1c42678f3e24cc47987970d1a165c11c94c1192d09263689603217e56ccae08720814f029c1249720814f0d2c10491d104ce092405387750f3224c48cc85ed054e37146de8f571b9117b66c185b11b550d2e3ba82490f3224cc4418c3923e604c48e8834b1fa237421a5d5592ad5081e227881e814f0924b90868d23a2029c10380291075081e053877504921e644998883187247cc947820728562b643b486c50695081e53c964f17a1029e12491d104ce1b9c2f682090d1a081c05387750f3224f44518ab716de3722053c2552ea21dac3c58fef24f64e14381842b07d251fc01380a70dd358440a84207840e4b147ec87088dcf0d24a6182490bda1dac7ec85050dce57449ba46e79bda5744ac645ed8eea09243cc893311061e5c61c94290472165e344893a84cf33fc124c77523a2099c2f682090b2e1e6449c87fb04921ba437f8859173a2a844d585b5275e2be2124c5970bda082413382490d92240c3738859173a26ac93492232719216658f885892070b2c3ba85970f3224c48cc89390ff623f42f6820904ce09248e88ddf0dce340448185b50b5a2cac59388f7ab6e47ba374c267164517b6133824923a217b437485970d0a1dd43cc8931233224e43fd893311061bfc4df8b9d154226ac2da8af1275e2ba237fd671054e2db45a98c4523dd1ba63cb826704920964342893b14da1b9e3648769262a4a221fcd26307f22b222f6c7750f3224cc44182670bda2a7c60a94d3164917b62da8afd14b647ca133c2490eea47442cb879912721fec13386ff041217b447b86e7173a2a842d685571fa22fac9d78e3c8dcf4744124859704ce1bfc10485ed11ee27442ab8fd10b5a3914b6b8e3a8bdb1dd43cc893d114624c48cc87970d9252fc51086e7173a0da42f646e78596274414785ad15fd0a3e80e8b992dae4b14ae786e70dd207945068a51051d2bfeae88e448dff099c2cb82490dfe23dc34287750f3224c48cc89390ff624cc44189bf173a2a845788c1b275e2e3a578c35d23e6593c2a4920d15c12a865eb93af1c0526fe55091f313a2593c2a489be93a33834b6b8e0091ef1dd42cb879912721fec8e896e124f61b34af790890a061c84a8846ff8f2e0f9c13387750b2e1e6449e88a31262466449c88fd1266220c12482590d921a1486383210dfe27448da877511ee2a8683f925118f127463ba95cf1c06424470648f7a122306a37fc7971441099e3ba85970f3224c48cc8933121209248e888f70412099c37f8557139e344ca038d0c939f0da47e885ad1a3a56c469246ff8aae0a9e93d93f509ea4222133c25d0eea1e64498919912721fec47e893312121e5c16586c9297e28842c88903054e0aa4a10826708c24ecc8d142a7854e1b2410b971b01560ac437f94270b5a4ecc69095d71a39240e3ba8d131a22273c4e88d0d2c0642fcad98409219a240c1504a218d921da498a8590940f142c15048f78b2e09248e888f714422a8434287750f3224c48cc89390ff624cc4418af11fa2281a578cd13174234444e78c151a1a580c85f95b308120cb41ae837b24d20a8426f9212954323dc2ab4a218eea1e64499888323a233d4af78a078b5a305cb278aa091ef1e5c1f387750b2e1e644989199127223f4124876923a209643648685218e0c8447b8a07144234c469d8a1f1be6441a510d0912c0634d250fc5ad1a41281e3ba931515fd23de68890911a19165e34682498b2e09246af82490b2e1dd4a4294b8849309242cb877523a2281c10488f7143e1e644998931121246645788d29280e34ba50fc2490051281e12485970eea47442a78799126624c449e88832332228c50f8029144216c42d68b03203a2e6437386e9258a573c52080f90b9623445038a0b01912c0e638964f15b9287e124859723a223de01495ef28c5092612488f7041227063cb8692849323dc10482491382287c578cdbb2dae36ca50fcfd911ef09248ca89331106165c47b8a6323e62c1a47bc249232a24c48cc8933110647442cb8af11b6e287c47b4af18f2e1a2449d8a8584724a1c61a48f796e6593c7264249938247442cb8af104121cb43ba950b29165214309919512720b2c2a78a8504920d2436388f71a9e1b8493f42498492370c5ce8dbe8493465449c87fb11fa1dd4b6b8dcd009e1b3c93482a10cae0874124907495e31cb43ba948518411cb68ca89310eea1cb2542c775290a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59e21abd41f2de6008c01a8c1f05ce0f64a9b808b01a20d4422584430f561f648e081d704aa155c59c83ed261e0022173c3d907ae2a841c58445066e106420d821129760f1c0a283672c0a1dac3a4825306ae0b9cb7989bf18a6039c31685db14a22d92222c38b154258147e98591053e287a1c5caa107b20e2c1eb833704221f94a5d876b06ae0f6c55083d70716084419b831107b21604a5d96f3137e111401a853d01ce483c0bc85db09463d52222caa107ae0e2c108833706220f642c094bb2de626fc01a853d01ce05e42ed84a316ca15f4922875909023dea1c5d41f07162a84826838b15420f5cb798255068a00dc222438bac120f5c56c838b0fc6112a1c5caa107ae0da41c5814d028a0e24a0f83d90ed62d1c3c290e320c614f43b2862d0d952d1e3b58693160a5bca222c4450b212cfe23d8bb6967711ec6be4b07a6ca2c1a596c66f055d12960ca857c8297052c2524b278f1e256c33f43578e760d5c5b245df92c214721abc5df0bb60d5a592c6612e9d1fae3c781510fd6599408e86610af92c7e31086c11f092c1e3139121160a00e2581d52f14712c0625b84b522b51cde39b896087b30f6458082ab143d2c061eb83d91542161c108829d19ba16321edc1fd26c10f6658083d907b62cb49dc43d995422c043ef83d90b112c0655085870fca0f642c64aff998e16b465843d982920f6255bd6b5156d2bce95a83ba954b19a41574a9fa37e2a924e7d1bf292a3f5249dca9f1f2924b658089cf125a3dd241dc93b10752bc60b3869295d32b641eb821095b30f5c9db4acb920652e2222c7df0d161112550caa107ae470255bc52109ea491406c9574954b525435e4aa187ae0a7c1089288953f44d425a91388013002435b436d86da325a547ca8d235a0024316822a951b1adc35c809b261d287e1ed87df08950f661ec8a1f088d29e607580f3201522f645e90f89443455c8aa84b31f4d27d64fa8a2094db00d40118150913319ac44c4a5b8ed6507c1b492dc94a31b2c4b04a3788d208ac44c4a219f3a3e642588f9a943f0e2c1e881a093eb27d425b84b5227d27d68a0914693db00fc01e800692f73ea42588faa927725ec49d49e381e608524e8cfa11f961a5c7e249cf896e12cc861444593c611124dfc7e500e526ae3688a3692072a94481909d1f6d0f0e10d885d2e050ea61e183a892e350c4a4a8886927735b46ba4921924216d45b4492195962d7a1d4ce171caa170c1d443c39c260f0c1d44903aafa12c47d848bd896e43ca435c3890716017c8db485988f614ac90f483b92e235ca40fd4d50f351fbe0da861d10364b5a396caef0b5e2eea299c427244d029e3c694028033029c00c8c9a814f14cc053858100325b6c3968533003231ec3e587ef0d1a32745c9832b2c064e346508c7519311fbe3b486c90a0a4c5465e879b127223f46488c9d0d0a320c5cf8c988e5b1cb400c8c968e5b029c29985810e591f2e4fa8c8e863b0c743e5472d8032323c6488773290a320a381c23912c914ceb1c80198e0600640539721029214ca381c01918720d743ba920702625c84299d5591ba10d2e04c809505e50bc63638099012a5b341784019869614cc00c4615943e3442299c581014d0d2e94485572512029c826834a872b0da47c5434b9866207c346928704721b24299433da6e20cf4b7580e680330064396834b0c2a1dd4381879b127229b4b3887d7072a52e42da8af3168e1fbc57740198d1a00623f7c78929d100661a580190eea029cafd948b047251c2396c019299a029a1a5c019014e05240ea945103b60d2c97c83dd03411b4e12e94708c2b185433bc557251118561a5928887fb4fac16193df060a50521a5c0a7209a0062147d4e9171500661478df1051e359c2fd80190eea1c0c053818307fa59c4536834b072a16d433b8aee872b1f5c3cd89390ff62cfcaf1878929d22eda1a5ca6d0fae399a147cd6700321dd4381879b12721fec147868d18762e746169359187e0d2c1ca428f9ace029c0df85fb00321dd4381879b1266220c0c1835d23e604c4346828f0c2a2e7433b8bb70a9216b49068bc5178231d45dd46778eea1e6c498888b06ba0e8449e88a312721fec4998871283a0e64acd832b232203ec36a86d30cee1fe230acd852ab25882147c7750f3624cc44191f302621da449e88a31262466416586c903aa4c54342828f173a06d46d1428f851e3732299c6852c7a578429993cf24d114ceaf0938d2c7914c65a88b5909262cca1cac7750f3624c446d893911fa30b46178c21072a30da1fec68d00310ad65b88a8e80331c0c05386151be2060cafd87750f3624cc44191f3250e012c498888b06ba0e8448486132a164fac2999633047e1cb45f792950b5e072c00c853127ee1fbc1fe886b11820ad4b1f88bd27bd185641d8c3510761dd430a8c209077029c3ba879b1266220c8f98131030606fc29995592d2d207e6a181bf014e060c61985338eea522ca85804f0f3624cc48493eb0c2624c4445888306ba47cc11f8bef0e5a0e849e185310a6620aa3ddc01d0062120a381cb23014e1eecb6787032ab2468a381c7750f3604c438147bb99ea1dd43cc893311e633f4a838ce48e0724cc44191f318251bfe9b78cfa8dcf2a3455746c5a75615f233bc3ff2661165e4f697ef2d9514d643181b527e50d2e2eb924684cf) (q (ReplayFast.packedGroup 6 0x2df23ecc2c705ce00640a483df0ac22e3c251825d004e05241ee8a6d058e0b9c1ef86150ac20da458b82a914f60a6c10b875f0eb2016459b87d90b1929ee00c8e110c3a248e84f894d0ff6566c5e1461d8032370230ac685094515861738149058e00641ef8d02858f0b9c0a483df12460b1c8468b8116be0e42163c9230946097401382e70c420da4163879502920f7430a861d0ac22d7ca47456195ce01845c18af50ac11876173814907ba128c3ca825d0c420da416389230c3a2d7ca88461d804e01841b4861d15ea467230ec02700c21b347ea91d923d91856030971f23b247b401c846314da187430a492389461e5412e802700c20b9c3108369058e2ca4b8f868502920f7c1ee8a7d124647648f6803908c6383c536861d2911248e173814907be0f7425186850f2a097459480270c420da41638a7d17362e745d0832b2b36246449191991146494421b8cd714f62c745af8cb10b5a348a5d0c2e702920f7c25186850f2a2ca412e80270c420da416383dd14fa2f0a5cec6d71b812e6e173814907be0f7425186850f2a097459480270c420da41638a7d1a052bd61fd8b3707e529f603095dd0f3624e449e87fb11462bd45cd8a7d23da3f54366959b178929f61b48145023e0fcc1fd8a7c97370184b8f8b9b007229b45b78ccc973705146d34af5abba1e6c498919912721fec5cd8af52b3649445c94af5abba2e6c3cd893d114601841b486cd0dae3f548f68145023e0fcc1fd843706562f3c2da8af4973701841b4971f173646741fd83f3023e00e45368b6f23452e6e03086cd0dae3f548f681452b912e3e2008c9e86730954013836905ce2c6c1fb80d106720bb45bbc1d124d92a6eb97872294f729ec54d8b77173529ee2008f572466253410087fb2b3629ea5bbc201114129f621b8439065629f41008af896e7578c36b967096bf0da40da97111f492ca61b482e704aa0b04125833916350b1e51582c704fa2c6a58bd209286a2c4e0fc83f2960b57743cd89312332578cb388b231eae5b6a54fc0191b712a4eae88bde8c5718acb924281a83e38843138280894705241ef84a30d252a46820931f0d69082e1058a9e946f13c4b5d4893a5ce371a251c89304aa009c0a484a3112609541ef814d07060f743b5941f1651224e251814905ce224c1ef8019005236e2449c89327260522449c4a302920e0c1c383df07ba0a5c0a686270ed6507c51596c08fd71dac4b0453d81ca299c5484281850228aa251c1490546009c0a48297146e0b9c1ef83dd0b1a224c1c1876b283e128c5928a930a7a007c08f97110fd514f63c78b050ebe15f49e485d30a792c163c78765261614ecaa6853c95270e0c2c6878f0ed6189c3b2930b0a761b345a68a87162e2e64b6f4a3782920f7c1ee859093971a3424041518c5e054243dc68f0901165601a887a86af2c4c64f8a930ac231ea115c4bf285d0546987822b01322a320a4c2e70ed605445b981490de214144e5876b0de203443f08fcf1cde0b9c00c848106ae1a4499f90ed0b1a1594a7089031ad1162e4f78bde82d73674a568d9a829305241b491c116e60974a1d816b0b2a1a4a0b5c36924a60544a1e84a305ce2dcca0f96f30bf62dbc0b58b8f173a1f745bb8b050b16299c1ed8521244905ae0a892532382507cb798b6f02920da41278e2b287a128c1738b7304ba1dac1fd83f303a22e3c5ce87dd16be2ddc14f8a3702d62aaea1896c70c1905ae2408aab153a288448194f3086a181487d8beb1f0243d40b5900a946f2dcc0a88369287a494c3ee8b770946470412e8481049e051412d876b0f4228dc5d08605216a37bc3d98da295433e0455090f297d73dbc84b4ba1920652aa5cec36902a250f42c64b8fa38205245b9825d0afe1a4a5bbc3572e725b52582c1bf07e607447d790f1215a5af48144149960a0544345858d029255c466e4b0582a21daca0f83692382494cb79825b028a2c125b9c151283e0da4b79943b0aae2dc65a18b6f836a150426685a896d30fb40eb4a6781ca299a085c369283e0fcc7eb81d102152d86b218e5496bf0fc435387ae8e13184432b94410c6d111623885b11c9e392c222870888e311c4894914a96bb17d42d68df51bfa1b5c6fc4acb8d0a12023cac25d02cd1cde06880d30e3108ae22b930f0d5e1a8c06b822a86b30c4c1ac44719c1a43647044151a51211c41b4876b283e05440db84690cd616042c2879488e3054494484710da647043b582a509021cdc565447182a24a242c291c1054a05443699289299a2d4ca0f81b706d20b9c3b586930c52120401a803716be11c45ae89612d6a1b2c266853c96bf4b5c29e96b516bb12045654b59899a11c25a3ce0b0da2383a59ccb39168e37ea5a9c25b293d2d4600c8e111cd634cc9288cd6968f11ec6dc4b3988f6361a574d18b1a99054617383692382096c57493c92382096c9298151276a5c8a574c36924a62cdca1a4ad980322d32550c4b321e9294600c9528943f0394b3748bda74215f23ecd43501c64f248fc46ef917a3e022e0c0e1019e0d6229ec1bd2869128e904930107e5111636b8e4888330fecafd96712bc649acb6f43d9a9ba4b82115c62d151a08ac38c43d78d9e54221e3c5ad198d0e467218e0a871717043778e470b76389a173cae905cd0d5e02a808b00a60e42173c3d725120b9c1ab8149209a) (ReplayFast.packedGroup 6 0x1eba1efc14b0afe4a221cad59b0e590e2659c8b54870f1e1c1b3886b18d90e0e28e890286831e3421797450682039c28d9094867314bc01c431da7521352153c28713ba0c72102c3f1068618320a1c3c9058e0f7c085820502860e546844205840a0f2416383df0216050c1538d08847b1f5499990ec840b0a8c1e482c70ed608f49c98383283e08142cf8145261e0ce211ec3df02162f7a10bc6b70d7218b4267420587be052e0858b4c82870f7c11e410b8216085ca75825507120b9c29f80190d860b1c0a186270f121c14a5f8797040a0a4c982927b02950816085825505ce14fc00c86c302861a14a5f82c70d12081410b838929d61c148ef86270f120bd4b858fe700b23864233867f0532240a10bc10b05ce14fc00c86c3058e050c38296ef23be189c3c48705052e4c1490191ab25ea179c7de87d08287042c29f82c71fb22704085825502864704173810b0a7e00643ca82c70ed60aa41c1821714d2509c7ea87bd1ccd050e0858255004d042e0a1825d2342042a1b5c0410819042e0a1825d05ce006434686210d821e54163876b06d24704369802705520a5c156806114564764adc93a323da4c547ea851d0e161f0c085423d87ba16320b5c4650b1d050e0a18689070e0dac11e816b028611ac3c9955508460d9c8e0824f0ac2494c8eb811f1fa6155c3f083430c1a4a74636446b82d60dac11e83870f26494c8e0836723ae047ca0f825b049e00e43b5951f0fb24ecc944438782d60dac1b3823d238208e40a1975513621e644998931121246641c38799126623cca4594431b790f6623584a4872b1b8c394927a871b2bcc1f9416b847a0dac1c6816b09160e5412d824f06ce1dac3c983d9078218b40bb941f158d0e561ca91d087970f2c35b452fa5ae2d621cac36b1fa60e540a1448b851a05aa20cc47b16890ef65468099261e56d401c438d82860dac11e975486d7050c173876b058e006437c87d50d7e05aca72896106d505ae11e91c0829b507c5b796f2828705ac1b3823d02863f4c1c4814d0f220a14a4c83bd03f24f2ca0f8984829b05ac1b3823d02860e241278239249205340a28fd305ce1daca0f8d070832122c01489ef071a24e43fd96372bf222445ae959a89174c3c5b792e113621e64499969711e6510c0dd44198f1a4294aca842729b659f21c6d1fb241639721c3d60f1b7506ee6c085ad1b39050e0b58367047a050c0dd828510d652620ddc1bb028605ac1b3823d2382494c65d8239023e10641f941bb847a05ac0a18f692b2a06ec65d436584d608263088658828705ac1b3823d0ed60e34a0f91c124a606dc127814306ca0e1c3c8939f050a37fc104895b08d2467c4ec83fb0cfe1b348ce8a6e870f0b9c11e816b071a494c0a183652382093c11c941f036e0d9c3b5838709161f64158862d25c226c43cc893310e22a1c396918d169511fe2808a38870f05ac1c6941f047a4704929814306ca08e41b3876b070e1e4c2c093dd16da486cad29560870f26c4afd8799126623cca2195e286cb4704a0f83670ed630a2122c6d72b3505ae16382e700321dac1b4941f047a0d94b7991c10946582c127824504b6248c0b5969686cb0b9c163823d2382093c00c8245283e096c4919722848b0b9c1b58018847b0f2417380190f2e1dac1b586f1058e0dac29e94d727265a5c29e82c706d60f74173838702d7468c3e595110eea465449c8931127a1fec45189b708fe16b45588bbb13fe05ac6c58d9d13fa4784122823d2bda566c295861101b63f6c1ff86d90fe611e41b2447fa32a24f4451893111b624e43fd87751b02036ca56804f1af62edc5578d7913ee27ccaf6959b232247840b2852f07fe4e642ad88ab092611fa4dbc7d70bba485c93d4387a83e05340a2930f070e0da43b587890e0a0a0423482972405248e2eb93b528b514f6163836b0fae0f74b9185d711b205621b5d41f25120dac5b896f2894718b43c4870508d20a34901436ba7264a24163876b283e0da40a68145261e2d0c19cd3e5036a27643b242c782920f7c19c8b2905ce0064a0f8a930672095401382c70d8e0d2417a80591652128c49180af1b5e38e219cc2c70d1a0b1c1b583390aae1dac0a483df05ce538454f433985ce1dac1b582c70d7e506419c43958ed61bc4944436b85ce05241ee82c707be0a8c1ca8923004e0da4536836b0a7a1f6426889b6924705241ef82e707ba0b1c1ca8a508fb355442b086fc8c3b0fdc58486fc8c2b28444e984b7221d158607082c91611128e34482c6872b1dac378859086732d7c5a142c78c2a128c12e802706d205241ef82e7058e00641ca8d391ce6337c1ee8ae51cda115c7088e6924a2185c4a489090ac257dc19c4561a4a225444518949121210047368bfd0d36315c158843704020fdc16682cf1702074480c43958c3a1584a0f82e7058e00640a483df0c2a38443ec8e6b1aee0e5460095d129190e5600c8e712b362474a468901072a2e7c71347d9858e0b9c00c814907be1874a0f8a9305ce05241ef82c70ac2187430a80191c221f6449183fb08024df457f492385ce00641ef89228fb3006466b8b5117ee1004aad461d8c3a0b1c173801902920f7c5bf461d8ac2128c12e802706d20b9c163814907ba0f7c30a87d900c2006459b83f307ee0fec158861d213e25244a889091146575c66d8ae316c6))) (q (ReplayFast.packedGroup 6 0x1a3401582cb004e051456f96df0a561e6c49c88fd0b6a2c8c6f897212ce2578c1f38469130e48349348497065e10141af8a2c85031a34252814582ce0d5c015d28900560e540a280872e42578cb91879f0a6624cc49c89312dbe242447e919906de1b8453291932d02467413584bf0b720fec14085a70eb633c2015c1450056129694497212ce2578c47b972280574a240a280272e46174c01593b2894711049444395a5120e542208086872b4a2411b868d094905169448237010e0514213868d094608dc0a2868d010e109c1b786210ed223543cf89390ff62c8cb3896df16e60e52252c5810945051604382370d1a059c8ec86210d821da41b784a50f1a537c0a244a589460dbc3c988d50eca2c0c071919707e505169138144894726c43cc89390ff62c8cb3896df16e6566c231caef0b6a2eda1c6c79307191106299972287cf5c84b3896032dbd08de1f38345046d101e2d495d90b4908de1f38237010e511cade95010c4a19241e687ab1ac50f9e04382a1879a1044221427d833659e213bd5111b46478c0dd4237810e053411b970f168508de944814d8d82101a043c0872c72021c3e5814d0d1a021c11b8c9b0bae55a4281879f12721fec64e92470542326211bc087029a00643f2868d193a32845028c9a829b021cb1c808709461f2a043c23716860534043827700321b2487281b529ee0a6c99e848308c6343a13bc087142a05360138237029a1a1400c91e90eea1e6c4998883186650a4b1e85ed2bc24e349348277059a5a0a13bd38d07ce49a20a6c27d04ee059cb8f86c1010e1da4a8091d90f5e06d499e814c84ef1b0411b87970d1a09dc174c7e70ed21eba13bc6c10ed2473413b827d846e2d0a13bc0870d1a08dc3b486c10f5e059cb8f81b516de4cf4a7f908f13b209dc13e8b07267211048e981d725f20aba11bc237010e1b243b48749142a006211bc0870eea1e644998883094a006428382e92a7608da297c5ad176d0ba601382e9260d08de0ea87e5082e493c0d693510bc208dc5b24507894a00643f2868d05d254446d18a051ba10ba601384a5010e00641748406894b1da43609315094909f63108a2b0d0a09f2252c6c10ed21d2434684a32a221dd43cc89312332468c6d18f570d0a06ea251c6c1010e1da4b8f81670e9206d45b79315267a2764376925e85d3155c43181b527e6075c40d82e92c4e0842245ca05185511ae1fd90be88d342fc8f18b7488131b24203c7690e91021e346808687bb009c6f84087a51259c404385fb07ba009c3cb84692e46164c6f896df2db65c84a5c876f23f6580c86290bf0da20d74499893912620c841fd8407081224243fd888b27a20d3c28387210742143c25d962288d3021c38d972287cf0b345de427d8d8218848c791d304fa00221eed2890d821da43a48086879324449bc438785fa10d443e40878032059c043835797ea017433940878d0a1a341ab9671010e1d741c38b1925110e1e3cf8b23251226ec5bd8bb6810f021c1abcb052dbd021e0439288826738046ec84931aa9021eb3880270032059c3608621152253e43cb81330f3e24e43fd8933110654048ec8d272e3e1da4043932d24f64e142c0853b0d9a0fec8d1959b06ae2edc5c4964f14e1021e3eb80190f2e1634b9189230bd6021c0c081a082671e5c1f382a90b0259c43cf893d114624e43fd893311061e5c1f38183026616d4591972315de4644281956882672cf46168c8f176e34f46bc8d8119ea47cc099839909260cac7b29026867b0b4c81642c79772124c5d4426d833209b2140d1fb12624664b91972119d6578a12ec1ef0e7905163608621028908bea57822e84b7501496e42558e0a597a127c0cf2b9908de27a84f30f9d06de36387c50f8e48ba0b5c70d0e16039a0a6d45b0f7e0ef20a1c6c70679042e3af86b4804f050ca0f8369004e0f243c88285293247f48d0811d130a0532013c1430d160b1c0b58369283e050c3b5858d159a06dc085823704aa18ac7108026846f1dac0a18369058e05ac2c68acd283e06dc085824f004e167c14088791c42155c11b93850bba1f5c1f6966b0c19093ea0f82a32de506de163816b0b1a2824163816b0b1a1dac1b4853b028648242c8878924f61774362416b82861e241b4941f0ed60f74a6681b72c162d4c8e09253006e18a42518a5b0fb105360ca915c82973eb4580897a829314ec996414582d61922085c10b1241050e3b581430296507c1b491c124a65bcca1d960b049e096c0a2814d04ba05241c3857f1bd509760a6814b0286470412e824f04720da4a0f96f30ed61a441528783282211a43e987ef090249c4a8881bb2d2e240ca218503259623cc3e4891b2b010536085814306d250ec8e0824f0296162c0a58143021605345ef440da1061c521efc0cb01150e0e1c181d687b31a4468443878f0e0a348ae4383a5f20ba4157414ba512052c0858143238205241c38b4c8297050c8e0825b283e093c1ef92d704ba494c1b4876b02964cb43c585e707061ba41ec86308707179c3c5825b06d2507c3b593b527b9052e1ef81432382096c12e824f02961a443c18971054a12049388a5b239e0e0a1efc3df081a050c8e0814b02924a241c3c585070d10360a192532382093c12d836928761f640a5861d04ba1dac3488971054a120493883830f061f4c2c296650d52) (q (ReplayFast.packedGroup 6 0x210c11f8249016e21a219dd1fb12660cec160823907ea17dc0da85ab02722ac2385c3432c791c166ca94831b411c0e8fd89311116466449988f30ede0b2c25d8433192a0d741d08dad0e0a1b0cb96833b05821c0c11c83fb0e8a18da382d1fb1262466449c87fb140609246d54703a3f624cc47986c306760b04aff823917f20fd4a2181ad0e0e36a237dc27718651ba613b86e88ddb06d4a06881b13b11ba66198bff0a6b5a0c5de4497836a35921d1c1b507e60ddc9f94277868612ec1d183452b520fecab9841304ee16e44a284970a6a368a24bd4bb0d86307416087570ea62fe4004427789760e8c1a295a92ae6104c1a186331346084436c83fb0f2e2d9428184970b1a14d438b82770f3e1ae449c848d11721fec25c807508f61c846c486d11b051b660c9850d03a91ae63c7857d0ebe0a5c98544978d86307416092b70ea65c2c35d43a3874600a425d43e7866e0aa4ad443a387460d4425d94bb067e4e1c0d680e703620d0c31989a309021ae419b83ed07ce160413e8289028e2adc5b284fd12050f9e1fd84bb0f2e0f9c2c6919d0bb61b3424b46b985520e8e4f495a90422104c20a83fb097652ec3f2879707ce46744a2858d0d9a16e4a418b65092e034c081956503ae064c95983ed07461d7c3ac86271179125e5b28413082a52ec6259387248a13c41f692091eb21af21a1c797068659442c8434386860d4c1a6c4172b510d0e36c84bb0d7218cc24b82f1069a56a4a70841508261d5c1a1885b16ca1a24b0946b98c6612ec24b82f10f2e1ae436cd6512dc11ae634496510d8e0d343f195a90a0a1d543a887530df61ae487280a928b11ae635c80e72712554c0fe92b3095215f42c644978976125c01443e787ce30fa24bc4bb2ca21e5c1a986892bba125c2c895a910ea1afca0c87532b521adc71c83ed270d114e11c84528d8b0b0458d44bb804e12ea33dc70301b512ee06d823912ca37c206dc0db0cf5128e37c927a888312fc1fe4419a4e233ca06dc0272512036c20c84412dbd106625180db09760a043b791fb126624c448491991be22c8cb908bff12ca08fc1b795b12bc610642da89f30d1259c436890c52c0650dc42182c303e213945d344198c2647ec49988f308322cc2251c0db1be22ffc231836f0ce62fd4a0993ef0496128c00f81f5037a43242ea84cb29f918f63c6931888a74fbc900824a856b0feca9240dba5120ad425d83dd17fe036c32580192ce2118cb6d8b230eea1e6c498893d2332222c451863d08a6506cb6f463d93ee16d44c44453a50e0d745cc90bb2b9e100480e91db0dba07bca93947681b712ec01386c500325b6c6f895e30eea0d7431e80db250e482c11f82470c22152c499892713ee2cf44f98453022a16bc454802708f636244fc8c2d1af61f5c5ff91cf0bd62edc864957b04951b4ea748b8c8d8b12ec3d88b048c5303e491042b589760064ac586290976006401382b507ce1a9436242b5803230fc35282b48c53009c3148df08d8b2ffc39646b98d7e038418b83ca897712ec94446a995ee2a9a33dc2812bf518c636b8fec8c53561c2314497892e502225dc2812bf612ec33d86290c6119ee1e687e508224f9a318c4bb2c0a37c2315c70524f512ee14084bb2ae60f74afd862997fe118a25dc2810c5257ec01387971be2259411f82472db65c843ba835d0c261e6c31e97232a1624cc49885930a962424493888b27d6045422983a10fe212ec29c4629850257ec1ee8bff004e5b6c3ba863d14ae0d14125462586a20cfc86780e68c3b311c8f98ca882b3175c0ac45e78fae55da2eed71f163d167e27d8bfa84e307bc1384599812e4b1a08dc06b0235107e1f0841e8b1f009c991458b86163f7a2bac0fb253115861bb961c87b71eac1ed453fa9764f8a29ed4e728b5141e069925a894b077c33d44a38202329224bcc3f128e2f1220cc63508322cf2234cb3f01b50cee361824b0ce6439404a80ab0676312c8648761261e06c4a09433b8582528c1fa95ff09f60cea004c6c305824fc458487070011101e36695fe87cf2ffc5e243959f1a12cc88d42e985fe1662140c685005505163688dbc810f47b4b2e402b828a00ac0438797168616443cb89590b0d00ae3cb8145046e00ac34682810fce399c2ab42818f2e1a343608237028a0ba20b3c7d70aea1f220a2c145010e059c34687d705010e0e1b78cf107e50d5e0789292828b00ac0b38357010e0dbc11b802507060e544d8879b1262236c8cc8933121206ec6d195b102890e0e0da94f707ee0a6c15e8407267a4b5a1abc23702ce00ac043802706de0d5c1b7886312ee06d44f7842508464dec0109501194e08b40ea815507a60e0a1cac02b1fa2021c1b7816706af368c3cf8931233224cc48481bb2b6237420b3c7690d824c54360802b142a1884346839502ce009c8ec83571c5e2c0cae581da872b1b043b493150b0226c401586210d1a059c3608237010e28543cf89390ff62a441e98357234606eca888da32b76478c36b85031ec6566c21a8ba904fa28a21abcb6f2afe5562140c78d06de088e213952d2b2e0c641f841459a9236f46cf8ce11b2500ae04384a306ae0a044d882370d1a1e6c4989199127223f4499888300560b2c01381451af22c8c6f897212ce2578cb6f83e7286e49a45328497065e27cc202822314590d5e14089b1046e) (ReplayFast.packedGroup 6 0xf841e783a9010a20244288433037e11fc05c81a5068a17ec03c8569071607a223fc18307c20f3c1d48085100a20440df947308fe127c28092ef012a402a24fc3e121f911fe0df818307c20f3c1d48085100a2044a39847f21ea402c27e809525dd11fe1f08bf30526437a0f4d35f0511069603c83e1068a0d440d08147034a03cc07580f72472404a0d2c3e100f206841e78183037e0d440428805102207a423f81a5012e0744977936b0df613f4a39900f17e60a4c80441a588fe060c04288051022200c0df849f0f7a06943ca47bda8e6400a0d2c83d0349127e1f080790342051c1a28351247111fe0c18085101221441f081bf0866083485e81df2116060c042880910a206fc21990bd03d2201440883e100f206841e78351012e0744977936b09fa51cc8008ffd17e60a4c7fc41e9830602144048851100a20441f0807903420f3c0df8351067e10cc19b815d2a2e13f4280847f03d2074424f90bd03c651cc7fd449f893e07b43cad4731fed127e03c82930f7911fe1f0815d067e0f3c1a883372a2e140427e84d9030602144048851100a204440188a5115a01e40d08069071a06fc219820d08fe074437d849f220243fc9ec84552d721b9637284c48df751cc80a449f80d20c2c6d293d9202111fe1f0835100f206840a383452c750f3e03c83e1068a0d441ddc1f703f64aa4b1d43a981e603dc87c438d868a0d4404d84f925de07dc9c340b799be02dc669438b82e6155a162d363093e45c43299132835302f4280860c82e710441e6833725125c3c20e94a102e60f346458411088e110c3d58321058a0e2c4d8879b12721fec14981a90d6a1b3439183a912ae2d821c5c36f079a10441dd8442858b0c541b78411288e0b14a508c8b083a0f340b992892e1e110c22387ab0df618847ea847f11aa1e548be829307160f3c1c646fb862a5284645869287770f3c37d417385420a4c15083bb079a0dbc88a9187082205ca1ddd70f181e1f945a14173871a0eec0b991bd09964bba37dc293071b10441b7838d0df52a7e0fe946895270fd41f986ab2e612a461fd8d2a951f29ec9434a8d84b20a02543c94728cd29f63c8876906de4e8a53dc239050129be601824317210f7e00e83de94db1e6c8fd87711add29a632984eb2a8d296e037809309c64962528c2fb1ebd0cc607c82d3251a08041984a39a72238ba515c1db03ae047cb514a1183f24efa504c3a30031281e7da8fb90b363de24fcc027186527ce34696070c1107660ec8609844e009c1344221a8261d8411042eba4ca0bac30442dda3660b72399c73124e519ae25a91668cc303bc71145bfa5ba54ba27fc4db128109d607e92fb242109ae87c80f70436009c76d811921fa0c24135864b0cc219ac13a923110064a9c0c189f30ada394407193d684d714dc2b590f901ee08e4013806900f2513c82090fb21ee137c049826b09fe14dc2b6909313e607bc5f444ff812643e426f804100f243cc377827b25365f2c40185bf114a215a135c26b055e0c2487e84ff0e664c7c8d686ef24e127ce07b80791db609ec95390f30306452448b80610c7e5a1a4ecc82d115a15542748b0f0c35274e02180812bbe03cc87349c1a95e08a24dbc7352a19135618884d4930f12b425580d3168126168168f4d096640aa4bdcf7921aa12d4869495b80d201bc7d9495989da13ac8bb494fa0d63d84259906890bb0bec42e4923955a2b842498ad292431cb4157414f893a053c6cc8c24922350c4a4a87c8872b0e5488c48f789ea221a46ac4f50e31217642e8f5e917b00cc00f8268917344d4274913a91570c542c6482185f62082454c3f901661b5c4324703a56a075a206c40d110d0cee3ef833a868310b41a0465d8ee61e6449888db127223f424991e30dae156c381865c90bf185c96d42b394ca575c159885f25b10aceaeb82b30815224636b8e6290fb4ca454747298f221ca2381c3fb0e0521e63bb87791bad18b62b1935487970dbc1a486c7256e4fbca0982c10152109431683ca80130dbc9f7873d2826108c3168009068e3df2316c62d03624c3c6f380ab0ce521ae72891e502f50c561b784110629106e20d844690d31844ab7962522b11f8629587e090b711ec61647f38efa541ca2094a68fc31f8447c47e786de4fba111c36f0e7a088a3ecc7d9140d1f8e02d81c48fc3235c2a647d9a89a2e7a3eac47b167636248ee8d788fa330cc12185348f8b1cdc1ac47bf8c6649fa3decf83201a438487f927522051e565748dca8e7b0dbc21393ee8e5b017c1344729a93204748ae470d8ede345a385cc7318711c1615f83428e0709acb2046fb88223db2374c09916d509fe019837104fe45722fbd2b90109121e02b84868b5703b49ad447f88fe1ad2203c22900710e8e01380b68687317429e433b868a09de1f0844a84930d141a640b7816e493c15495c4816f09dc6d886fb23f624c48cc893311e61ba41a282cb068609dc25d843304920f8422183fb128a46742dc86cd0e064a142de8705016e0cec12585ec867708e412b86371fd6183c9f88d9e849347ec498919905960d0c21984bb0e061c2c05b824907f625148ce909f250a16e42de86cd0676364ca418dd08677595424b8d9c849347ec4989199074609246bd8d83080e253a124c33b26e902de8fd8931233224e43fd893312121dbcb01948b27d6)))) (q (q (ReplayFast.packedGroup 6 0xf486f80e902ee0f6489d833129e6028c0408445830627ac0c585692cfe4152051c331226a13ac1ec913b021244b417f81071f2a01a4081901b011a437c0748803014623bc0ef90d086630f6489d8109225a0bfc0838f9500d2040c80d803d21be159419891bf226e139c8e290d101464de21ecc177021244b417f86cd020e3e540348103203600f404690df01d2033c27681e520ae495c40382c529e64a8c198c10701a6033c0c1867d13d50b167ca90df2086060c4f5818b20aa4efc2a7856d058a44d2051c8051022200c084912d020e3e540348103203600f404690df01d20cc4637913101460b3c1f6912a866313ac27391352a3644da0bbc3d9226a13ac084912d05fe041c7ca80690206406c01e808d21be03a406781770662415c40392a300fe060c4f58385a77e4152198d0df03ca078c0ef81e1227644c486890a10c0a5144213947a82ef437c0bb81e503c244ec2b490a082ef0f6489a84eb021244b417f81071f2a01a4081901b007a023486f80e9019e032c77d9057103a23bc403881110ee4a8c03f818313d60cec19890550ac615bc0bb9113045251741c28e2e8843089482a43d9821244b417f81071f2a040c80d803d011a437c07489531efe15b489d89eb09da079495143599f2a44e449d84b70be644ca19dd0df1f2a27ac0c592f720a906be1ac86ff168606bc944802718661084b1c83d92c7a0cac19d81b5088a34243b3847f2a2a4d146d883fb0fa6355c3d7447f888a342401381af05961f443dd4445804e111461943d987b2009c61981af17fe1a346a14421804e30cc1ac86ff168606bc94484451a121a44b1e832b0842350c4a3889d196e10da210c02718661084222cb43035e4a243cb8bff088a350c4998281110608e41c08475826255621acc1af05964a241c5802718660d641d19639151e350a1acc9f906b210863478d0886b3350c1ac90e31a110d6668481af04862d0c944833b0d7e58f40da8a9307f6105c6d8926b0d16578219dc1af059619da0d7c1af25122d0c29a835908ea108419d858888eb36c41ac91052c7a1cbc2f686d108ea58e43bd87df1cce350c2198d2b07f6107a23ac31506b334245a192892e1e0e8cb1c8d430502009c11c9287186506be94481af0a6a34245a18359088a24c48cc8cef12ee0c746d883fb0bda1dbc4a294370b7258f4a068fa31ca611fa222c79f1a110d665a181af1a1214d49448019063b06d4160849e84cb3d6c3018474835f06bc29a424d86b20c720d7cb430df606ba115c1b506de28541fb886329ee0af412d8265267a0a6a0d7d63d29521a2c0d7870508ae11143ca80270bda58e46198db12bc214743bd835d0c2e093429d868f1a86151c43485b90a164ef459d822a849b57843478d4309021f548c4850b04991c1634581af0f2a009c94487d32bde17b4b1e963918665784733835d0efe185c6a19271049a16c43ec8d78849b35f442c8d8c835f1e543b3868f278a1f4c345802725121ef40d7870504ae09341a147058d860bd498b80ab0e0906be984802725120c840d785291a8658f4b1c8c331b6257843bd835d0dae184445341af8b4606bc265957a8f7b16e42a3cd432c7a58e46198db12bc21dec1ae86112ade454c4a4895111e6249c45195850a8e35f467a860329f51e563b392890f2a4f143e9930900111eee3478d428f2b1d9c3c3928926e606d41b783f7057a53dc40d92dc8df7441429a46efac525a02335ca8115522ccc09a8c228a4751a47c492d2893f1f047c9447faf0e3e4a20fd437129a1fec8549649153626aa1e7c3cd287d098636293ef063e09821ddc7790da2567a1dac0f326610ea63238480871b1dfc3bb8ce284f305bc462426b88a220cc66780a0846f038c28f85052d6907a60cd8e2e82bb009c61040b981224dda042c3e106a20d4c04280b902ba0a7c14982ab0dde28a486d8f8104d6437a0aec34504fa0d440ae83bb04f20f841a98351010a02e414f8903071a0ea454a87bb09021a3c3218685046e3f543a48e11083e161a0aec35306a20f8404280b9030606fc219815d09b213f428081e900d203cc1da81e3041a4a5c425800311de0c2c1d443b583d2057427e83e106a60d4404280b90cd645a20f4c3e11f5e057427e843307c20e3428083b501f6060c0df81e32432212c4ad8fbb1f6a07a49ec43b587c20d4c1a880b91f6d07a6184830b05263e5a0aec353067e0d441f080850172111c0ae83372a2e07dc0fd87df0b0e153c06a81e9030606fc4bd903f29c50ea68bf8fbb096a45e2042c3e106a20d4c04280b989e602e419b8522817352ec9b64085817202141f082ab1f0102e604283e101720aac7d98279a97607a20d2c963003502e605c8085071a0f840c181bf06a20cfc1a98433075209e4b5c81a5116622d4428921d076a48640f182ab1f5d09e61558fbb0ca60a4c7ca41a583fa0d4c19f835107c20e3405c83a908aa02140c181bf08665ae445988b510a2487413c83b52432078415581a51ee10ed67db917f05220a7489c953d223909e60c1839304f248647db917f05222a2c89c42798726030c0f0827905563dc41da8f9487530ea41ddd36b012a006a1d4c3a90a0205742238f530f564d94383936703ee075c40d949a875351149a4815c83d30f841a2835109fa0eec97741a58ad207a205cc085071a0f849ce40858306) (q (ReplayFast.packedGroup 6 0x34b489e84df01d2544c28b871d21be079407f8f9501a6033c77d84991226153c2aa864b2142289c39b912b0f6242ac46885cd0b26458c2678765006a1e340c04003a1be03fc7ca806f010644e426f830f01d2232446292570186003c001929f0022060c4f590d10932153c95a40c3820244b407f8f95010644e40698efb05fa0bfc17c9131227a44ac35884d1089a504448987c30c961ce2031d13b0292018c89b84670186406c0808168818744ec0a48063226e119c0618f95020a05a689682ff05f205a489e40c381860c3c07490df084241540c581c9269e410a210c0832272137c18780e908421316bf7880c8953070c868442180f20c3c06784212085018e041913909be0c3c06783571192231c40388bf1022018c8968101020a406c86f8f95044a410c82a8421830627ac2b693be80c7020c89c8efb05fa0bfc17c9131227a44ac262901b12e6444c11385352266018c254842121bd14d642b859b093d12a606980cb08be00e425491cb0ce231da262c0ff1f2a44f40419139023209ec8994357861e020c89c80e90a21052604191392276137c187800b203603fc0808f95225a0d5c6968149227a44dc08c84ff22650d5e7ca806921be020c89c84df061e03a44628003253e060c4f590d10ada4ad2001c06911922314403800f000602020a4d1ab061e020c89c80e91df6145c696871d227a199ca89969d02921cda005c083227244ec26f830f01d2023400590a100d607bc8d7400ba1be023404191392276137c18780d10a6a153c2a388a5001e01a4000800b1f2a041489691bf226e0d5c26282cb05a60b3c34a911327da44aa2a3c30f010644e407492f08a6b44ec0f2808d010644e426f830f01d246bc187856d13bd12be03590a086b341540c79136861f12bc041913901a60c3c08c843d0cce44cc2a7856d0aca0d6482090a12276041407f9137133201ac896901b21be0f2440788a511ca003cbe1816d05f21a543d892fd22550c3e2578083227203a40698efb227a14d489d8547226617cc22f93d70c962c942a7856d214201ac0f785ed061e44b4080901b21be27ac300866120aa01842c54661839248acafe458b819653fa187c0cb061e406c02e94fe861f020c89c913d0e3e44ec0f7806b09c203a4046858b22620fa4187912a8bdb020c89c84e101d2041407f912d20360bfc046925d0791151e29a913b010644e427080e9096e3e5408280ff225a406c86f871f079218047e14535810644e427084af01d2034c0678f7f2dd215948999137094e12dc04980351f2a041407f953f21be44b480d90a107920bfc03581e124b912be041913901d224ec89a810501fe01bc26e84b1225a406c86f9133011a0f244078811014644f417f881d001e077c0f0913b046b4344850819706a9028e082912d00de020c89c84dd21be03fc80d808d0792203c63791311032233c45280e9014644ec11a913708aa255426285930d2a289482585fb056f1c748dc4235820a44b486f80ff2036023463791311df61184236912b056e08d2242c1972141028e082912d01fe406c041913921be0f2440c88cf09ba03a430081e50a2a1c74051446d8d620fa423694c52a610ade0238867011a020c89c80d305f20adc8e2800f0d2a434489d85a109ad117623092a509a2121489586950c8e0adc88943c992e608d615291128147015c07f901b011a437c082912d010644e426e806f01d2028c89b8461046a060c0cd819720aa42840e4810f0792204c4078815106231bc42889250c3644c41068393095e44ea1e4c48508ba191c889423581fe406c04690df020a44b4152911305a608d4407903d251a41540df95b8846b118407488ef05f205a6952912a8147015c07f901b011a437c082912d010644e426e806f01d2034c0688efb08aa0a94889804712e60b4c407924d114a31bc17c84c5226244ac34a90790e2a0fa43e1868526ad020e081810720363e540419379014644f408390df0206406c084912d01a603444018805100e22944088169046a0f2489d85350e62199c42a90410e2a113489b869509ca131229acf9500d20234a7988b918de1984898912b0752444c29a928c87931814398851c831f06fc0e190d1023e063a0b4c0a3227a437c081901b046a11fc82a81690a8e44dc1e492812275151e081901b21be028c89e823508fe4154ba181688793437c051913d046a03a4084912d0206406c0838f9501062024428880300d2033417e82f9226244ac1e4820d0a6b070c24fc3ed21a10f26084912d0106041c7ca810320360c8c1e4447f900a0f664088224846b07940f181e1227644c48508569224905a689a880910a2200c4168083014644f40838f9500d2437c081901b021244b407480cf046a138c45c91370c0a0f642a78569214221040b490d1021a1c4481187c7037e4bac89843d98c0a44941d2913121a210d49c74235900622b4403808d18de1984898912b046a153c892913b13b24284198c195277d08d624c966d089a4a9489b4083820e3e540348103203600f404690df021244b406780cb1df6060c4f5818b067641549df811d0a9e15b42b49135117244ec0f283310106200c40388ad18de19849b18499226244ac899844d0c5a08d403080388663041c7ca90df13d6033c0c1818b20aa4efc2b6811d02ef53cc0138e2e8147041c7ca81032036) (ReplayFast.packedGroup 6 0x4b421b8c003037e070c0e490d120aa0da4840435983c60784898818f87a24282086c1c90219060649790d0801b437c0c090a103c201e41b580690006020c89c80e91efe44d426e8359020244b40c788071c4644ac11983710126023c89b90d1025600321b8c00300f2437c7bf913506b204048968069030242840f0808322721374074836b031e201c711912b06e20fa4898437180f2437c7bf913506b204048968083227213741b5806918de200c1ab418180f20dac03490df00c6000c1878083227203a406783d1024e06048988371070a415401f8f7f010244d440184dd06b20404006912d226e024c63743858006018c09381952f2d0dae03180030ec21d740678efb030639444f540a38b26028a103c0030ec21d743b18efb059e0daa051c857226d018e10380630aca44d2031c0a3226603fc80d8049010644e42a79075115e22fc4088062840f153c0519133010644e47ca8565226a010c10340a3810644e405184dd1efe44d21b5d33722550d5e7ca818f861e4aaa051c54f0006020c89c818f0aca15a489a90a103d2028c7ca905b238e21041f590d0814707a489a830f01d2041489690df03c2449c17f80a283d3000c1ab81e921bd0d5e0c180031f2a061c82a812103ff01841b48154831f437c898854f00060c3c07481e3031e3e54082912d05fa15942b491352142449c0f4c18520aa079e013812103d1063e04191390aca0dac89a410d831e4152031c0ff2036437c112905501d2033c0508357037e070c2c980058dfa4342001c00300c644d40ff901b070a079c899808322720414896830f000a44f484d88c710220f22002c06f010644e426e810d22620c3c0748005144a19d42fd854f0a2246c483a410da1be0414896808d18de203c1e44005810644e426e806f061e164c08690d10b4244dc920854f0009043602490df020a44b48e284a505fa0434088913120aa0694029972883cf0e14082912d03fe406c041913900c644d418781e7222625cc40c88cf2136028e051913c83cf0e140ff901b00c644d4001830f1df61114002d27121be020c89c84dd061e03a4067947b17e217ec2c98511118e20fc45f881106ae25541128005226e41542d0818f033659fc86881e7034d111602b85670abe119432087648843153c83a438583fe018c89a90df06b3406c7ca80832272137418780e90186232428880830c0644e21abc0e9019e0894050895506b107fe001830f01fe3e5486f816d2556020c89c800300c644d407f816d058a44cc26e830f01d2200c405880d10fe233c1ab81ff0a2d0dae2a7856912fa42820ffc5fb115a219c02e90df020244b4041913909ba01bc18780e91a960b74898836b227a07fc89b868d1fcd07fe17f806f27b207fc829436b861e034c22e87c7226e51ec2a7966c86af22b4001806301fe05b4162913321be04048968f95010644e489a84dd00de0c3c38e871f227a0b7489893490c964b0ca13913685bb0fec21a8c6f08862722162d0df020244b407f8f95010644e489a84dd00de0c3c07480d301a2010c9e080810c96200c4068807114a233c162871d0e3e44f49a4871522621a540f1979f2f8644ac3589136858b020c89c88ad20ea153c86f8101225a1374037830f01d23bec2898517226e17ec1d290d1011e077c63780c51c4644c489e846d225505b686f84451f29018e00180d31df6159444c94308007000c04191392276004630090de800744ec03191350006406c86f808d00de020c89c84df061e03a4008800f25e1004600880832272137c0b48f95020a44b417e82f9226244ac1ab88c7117e20440b6913708aa20cc24f416d81d20344358897322264fb416583ed095202920b4c0832272137c18780e90186232428840c380f20c3c0419139019e032c77d9257100e410c0c189eb03160cec82a811d277e153c3c9856320ea4e94899844d1fd228e2008c06f010644e426f830f01d244f4008912d020a437c7ca80c3226e115428892911192231c0b488bf0dc9030e89e8011225a04147ca90df00de0c3c0419139019e030c162893f11922314403816911ca410c375816d030627ac0c5854f07090b16008912d21be07940828f95010644e426f830f01d2034c36d86df05ba44cc0b488e70b9a164ca974169861e033c92b880725da4444821854f2142060c0c5838481873e5486f81e5011a020c89c84df061e03a4067800f24b2200c92b904303164154162806128490046046806f010644e418782ff0e3e15d486f400380c644d4037913b061e020c89c8101225a437c00191370126004489e82ff0e3e15d2008c0ff1f2a020c89c913b061e030c00891328187137c0219076802344dc04990df03ca040489680ff1f2a01bc0419139061e004489582f90fee15d4325871d24e21cda008c05d226e437c080912d01fe3e5404191390022030c0a4c2e10c8e1822061cf9506d6444a008c4550126079403780832272137c18780e901a6033c0688efb1006202440688ad019a31bc42888cf2586126489885170c96153c2aa871d064e1cdc38a90a1042a1f0c35781831ca1000e86f81e5020244b403780832272137c18780e91df6000c28b8d2d0e3a44f40a4912b05f2388c0089257018505269528a270cca5042008c101225a01bc07480d30022113c40e913324ce017422e40c3861e020c89c8101225a))) (q (ReplayFast.packedGroup 6 0x7940c5905513d6047407980690306000404b81f3256a2c2c2a78b772036023400281bf040646f41f685932256588c2e5830511a244f44659313227224ec2884005a56a158c2a79209226a047403c803d001a44dc00780052af259b2007c54f0f26025c89a8efb238208a402f825328ba163c89994f305963d3c9b1400da56a158c9048793012e047477d94111fd2470404692b50a9e07cc08e8069000238bc002913326c622bc92b881124b2412417b92452271000e1b78002800b04747179133007a01e4a7984b70ada46fc89c9347256a44dc24e90d1037e09aa001c003203601e40b6818b20aa27ac08e81832d1e4e542a79135117205dc002400b804e0552002c00503fe44ca002c44f25ca1262001c07902da44ec0f2818b20aa27ac08e80f300d2060c0008059000a07e40f990d100065a3c9ca80af117244d42a7808f2262016404a81bf001608cc01c844d001a126492b925905fa5274896400d80023bec49d94f3046e1712005d135011e44ac181905d2f3e208c00a801324ae21bc8198499059624ec2e294f28007016408e8002800b01644f5811d03060cec001c36702a9000606580cf00061d7486f8001203603fc7ca8005037e002c0c1818b067641541b38059029d002e000901b01fe3e54080912d001a44ec86f808322720c3c074800f001644aa007c06903ca137c71188072555002e000901b01fe3e540348101225a003489d90df03ca020c89c860109be000c3b0875d0ec603a477d933707d24344898808f086a48a2002c0012036040489680ff1f2a003489d90df03ca020c89c84df061e03a4002884f10a2201c855912b0016274cb6280812266444c01d81488017000c000901b01fe033c0c1836f06750016000901b0036040489680ff001a44ec86f81e5010644e4300800301d2033c5d7820f086a060c89883b306750006006913b21be020c89c860109be0c3c074808d0a22231c46288cb102221440028baf01420004023803d001e444c7ca829d225a0c8c052400580c6415486f800b019e06fc0e1800480c7020c89c800d2276437c30084df061e03a402281c91ba60282005c00d00061d8c2c985a5010644e4006913b09be000c06783eb22620fbc1b781f12256002c80d80ff02023e5489690df2156180421a885113c6060c19d400b80060fac89883ef060644ac006913b03e2020c89c84df01d2018c896810521be3e54300806900165e7c061913480c7000c03181bf07de44ac04883eb22620c0c006913b03e2020c89c80e901123e5486f8601013e10d40e4821520aa060c029942c8113020c89c800d2276137c187803d2f95018e86f80892036020c89c800d2276137c001830f01d2033c30081e5014644c403190a1021a44cc08b85cb11ce23a441888532bfa083c82a81e713d5045e006913b01a6153c2aa93d7226904366e990488147003489d81e5010644e430080892036000c07480cf013e083c5d78183086a44b40828f9513d6049c0bd856d02d244d204fc00d2276020c89c860109be0c3c07497ef10a502260419139001a44ec26f8003061e03a406780ff02023e5489690df00d2180400d8063226210d45d782dd1095018e09381e507a20ecc2a781790b96060c4748853041d006e0419139001a44ec86f860101fe03a485089eb12da213c4038356801b000c1878083227203a403190df06b2003489980891f2a0dac4e9804310062014404883d1022214405190d10036412493b820f203617ec080824f225a164c21a81a72262045c0c7401b801a44cc187808301120dac7ca89d3101a233c40488510006018c86f8359227203a404f901b020244b400d824f0bf634b410a913d086a19d4898401b813e406c86f80a321a2070482a805900060484006913301120dac162830f01063e544e98803114a006c89c80cb0b26215c89b84671c325d02051c00d22660c3c041808906d63e544e98803114a006c0019139019e04ac0de90230145027e0069133061e020c044836b1f2a274c40188a50036437c0019139019e070c08690d1226e04ac0de859310ad022600d90df000603fc80d808903924154029819b285902260069133010644e407f901b020a44b4001806321be0d641879049101e206441e88cf213644f404483d107d619d4850939721a10226082801b061e0e1200dc00d2266437c1878083227206fc00d810501fe44b480d90491032233c84d913d034a44c4221843519c9006e00d90d1037e0034899800300c6437c1ac830f010644e40748f9506d6274c021903b1006202493b901b107a2144080820f225a17ec21a824f2262164c1e881a7022e428200dc1bf001a44cc001806321be0d643b0875d0ec60c3c041913901d23bec00d8f9506d601a44e9903b100e406c08082c5225a4cdca8d912b226e136c711401b837e0034899800300c6437c1ac87610eba0c3c041913901d2033c77d810501fe44b480d80492092081c40a88171032214443f88cf213644f40d29131086a0bf4109820d066a060c2848e51095e4932006c00300c6437c1ac830f010644e4074800d1f2a041407f8057225a406c0468f7f226a01bc26e83710112079c82a81d3008a081c04f880f05ba23bc89882ff003644f2044d0df001a3e5402b80ff20360dc4082806300060c3c1c283d1214207a40448a5c870b44b486f91310886) (q (ReplayFast.packedGroup 6 0xc86881110382077c05f8f95007e03cc075884f109a201c41f8081034e03a4a7940eb817e3e54079800b20aa43440ef81c109de000c00092ad041d02fe86884ef0016000428f80bf203601440ea80ae81d3164c8d240c38bf6437c04684e900de002c82a80030002079407681c92662083c17b884f248a20c40f990a10aaa466a05fc00b20aa17ec00190df116e213441f92c0814b153c2aa8049256a428204fc00101324dac89d800b20aa000c27a90df1fca03e40f290d10382166c10796af1fe5015e00590550006000405f838720360b2c9d6402ba2720aac00082a500ae022c00a91351a7e012489d80a5013e2b2c2fd84dd222644b4061871d000200ac18c8f890bc61c62015d12d222644ac166848100561a3c32182ef1765030e07e80010a2e2334465887f10a2131c0238f892255027e896809f2271029689691390a02027e89e871f1396352a024c5550909005600a845f0092018602b8482809344e48df91371f2a03dc0059055007e17ec001804923724b244644049802a37a422f91bf2b4244f429b84a70e1e038c00084810bba0a043418892808f002c82a800303f607dc85090df21a207044b640158bf644e40019133002a01240238f948093077407191330bf644e40059055000600048df84a7226e008c04984db0116437c0cb80fb0922428480d806b261a06fc4b693310bce213442988bf119e5f0c28a86950daa1c74aa6913c802b44cc00590550a9644e486f80fb00164154899804d0bf6000c00a913b03ca01247ca8491203654dc0cb90a1244201560df930c809317ec0018047803646fc89b4015a26617ec89c800309fa0054850803d1f2a006c023403d832e4d7200dd5df257213fa00ac4fd2272437c07d800b20aa44cc026800100d6078491081bf0392070480d900501ce0bdcb749137002a12dc9868f94802b024c26d91ae8017015400592b12265002e00d81af001600547ca809f203600f407585fb0006012489c860521be44ec0f28061226e139422880a521a203a44f1810501862302082c433226e002c77d84c30b261bf40fa9131086a44b439d85c081d3000c42780c3900e4de2052c1c304d501860d78055001646fc2c0800e8093015400580151f2a012426f84db2276011eb7491368037006c89b80a5227201540d7800b002a3e548df96e90b0244ec0a984df009244cc03092bd04c64da200dc0a52272002c00a8f9500aa136c024913300c2006c02392bc814b00040d780551df6182c278830d0f5d027e000800b24d9015600580151f2a44d402a913912761374024913301ee002c0d785fb000600049e9901b098a410a02ac1af0016015489984811a4e190c3f54055835e437c302913b03ca002c00a8f9501e622e489a806f0bf6000c25980430102200c4048807115a276442893632142278c2a7811d032a5a3c0bd8a1112ce10bc898925908062ab2024c1af0bf6000caef92b9128100560cd800e801706bc2fd8003000206fc005901b03a2437c86881df002a44cc024913901f6083c42788072bbe41947ca4049802a44cc005901b21be074486881df035e06fc2fd800300023bec33c8f95008603cc107884f100e027c04040158016406c86f81d121a2077c02c81bf035e000400a80a500aa17ec0018efb01e6083c4278851100e012488996e3225a028e7ff89608093171477d975905c20bac896912b117242aa00ac00b2036437c0e890d103be06fc0d785fb000644e407d820f109e201c00a80491f2a24ec95540158002005402ac0551f290056005901b21be074486881df035e17ec00181bf227203ec10788511bd20052005c1bf001644cc0518f9521be030c89c8089256224ea061c00b226606bc77d89610c861202052c4f1257a1a3429040a3801644cc024c00100a9003689e82ff2259002e00580f101d644e433c8f94801706bc000800b214241940248473037e17ec00180011f2a40ec89c90df03c225b4839884f100e410ca7984f10a424114006912c801711cc0d781bf0bf6000c0008efb023a065494e913b00163e5481d913921be0794107884f100e410c04fd4f309e2270a044c0fb0006410c402881128e5020e07d80030bed002e08e80530322002a031c001018a0bf489e936b2261017e1ae96b723e501560cd80de808f048c090845f1df618fc8e18c770ad612aa00dc0272e7d005640480f300064a9c889400d85960b3c169912b13e6444a001c00321bd001608e8e2e800700148508183030a41540018f9500a60004045400580063e540c18005001a44e400080df22664ad42a7901f054a0aac89a9537222644b480d82d325410036002809700063e540c18001054a5ce4a9b82ab2226415480d912d011a03b40e4924b251a44c4407901f06aa4c4c89a913b117244f403781e5131d00160018f9503060004002800c80270004006d69f253a44ec82a800101be44cc02690d103823bec02a95372226406c076826b226e0aac896924b251a44c440781f902f205eca9f862d226a22e42cf806f253e0bfc89e400580063e540c1811d004e5a8a001c18300f2062c4f59055023a000c002856d272a05ec39480e309590016001807913d60014589800c801f009c0a9400d80f205b445c9135031641544f5811d01e6060c0bd854f004e38bc89994f300864f349b1400580f205b445c80032276) (ReplayFast.packedGroup 6 0x235204fd13d0db600346a54063802244dc0f99673022d011e05d800b20aa00ac899804d002244dc00180472142018c7ca809f226a53cc078409f85ee0004278856d268e12b401893892262199c185913c80c7011c850812300af000417e82f905fe44c4895913d01324c4a023c0c1002244dc015913308a2002c82a804d002a07940498003021e57f49a180471f2a03dc80d8051225a003402b405180a20a74889821d0241015e008913700020bf417c82ff226244ac89e809f09ea17ec2924047a38e2024074400d8e7e1cc4006402b80ae42840059055002a011cafe8831109e00ac0018063017625b42fd800101ee406c2e2851d0a3e0d2427a800c80c7005402b90a1008e002c82a810f002244dc27281e50126000c77d88b101ba03b4079912d20363e5402885c51ffe0d242ef40478a9e15540234057a34e3e5402b90d103e6025c079800b20aa00fc0158011226e005427281e50126000c000807f2546202417b885101ce03ac27a913d0a3a0bfc39f912c80af3e540059055002244dc2e88014808f254c89a402b801641540df81c927aa406a00ad13b002244dc049800b20aa000c00a913500de138c22a802b008e44e406f893b01f612c480d8149226654dc15582a5032e44b488990a10096043c02b913112c644f417f871f247a037491687810926154c1b1821f120e533a02bc011226e024c02b850b126e31bc43b4047817e44ea015d13b0002599c001800b20aa44ec0158f95007e03cc0408803107a201c0578015226a037c80d805d008e42840f0806303ee4b048684047a27602bc06f901b00ba02540238d3f002a44d4008913709c61154001800b20aa00ac7ca803f01e6020440188ad09361df4403806f0126000477d81fb00c6077c1ac81e321a244c4092945126d60ee489e84650c9a00e410c87e9022604543a7855880c70254008913709c601bc049800111de0bdc03180e7225a140489e80b90243526c895402b815e011c05f802b017e037c80d9139015e05240238011226e005489a84e300de024c09090d103ee053c280913d02460bfc38f8274829f025407d8011226e1154271806f012600042f880e70b260bdc40e813f917e130a090c0010016068c0ea93d281bf002c82a81c901bd02fe0009666815f000405784f30242147a057c011226e005489a84e308aa011c8998121015e231c40280bf093601bc04980032272274c07d85131f2a04fc40e814983be078411a413f8e3a192c17b86db227a14049388718824344cc0089137002a44d4271800b20aa000c2fd8605227203ec00d85111f2a231c465881110a2089480d930d2a6e06fc0cb896d214102fe0238011226e005489a84e3115e495c46480af0bf6181489c80fb0a2102be0089137000202bc69b9138815f22fc42b859324e217ba023c015226a004489b800b20aa153c2b4966d0242428200ac001008e159400a944f0d16020e2b28586808f13f430285250d12513a008c011008e5ba489d40118022406c86f800b20aa072405f80de808f437c0f280112036002c82a81c901be13bc0768003000246fc2a7856d21424ab43304011a1be0044899800b20aa000c0008149227203ec02380e309b213dc27c84fb226a44ec09f913d09620794300820f037e070498680af21a23e5400f95df2782020c0de8803127e164c47286d70b99011e0a4913921be0044899800b20aa053c023854f0aca15a489a90a109ba12c49b18121a39257f2023c121029e002c77d80471f2a4c3497c81690c0e07549e285a109a505a60238f95261a053c00583a503a9011e0a4913921be180c00181492272004489995df1012214426e806f029e437c07d809b00164154000804701ce0bdc0b490d10b421bd42fc9261004611bc0b593f1247105a604781df03820ed20a7d0df029244e407d800b20aa000c89d81e50c02116409fc84b027e0484425813f029e000c0089133109e201caef8f9524ae44ec86f800b20ea029402489d90027004c850414f802244cc25881208293437c0008efb09de02fc233970b2682553ca0c413f8a9e004489988ad105a41d489a8565011244ea095cf9502470aac8964121a37e44d2008d4270022406a08bc00b20aa07cc0c090de81e35c3404040dfa27203c40059055008a000c06f8f9528d651ca06fc1172272002c82a80030002037c86f8197214207843018490822f44e40059055008a000c899903b20923e5440992571052045c2a5813e822f002c82a810f022242848688197203e4ad421091348113002c82a80030a9e15b4b8a90a080c303ac86f40118022018489c80bf21bd018604480611f29022608b90df001641540e4808880c31184030411788c2140c030893a80235ba489d9041237e00048d58593002244e4b848681090100462a7800b20aa000c26f856d2142004412e410da14203dc0f0800b20aa000c24885fb020b00049a08d372c3d03de00590552bfa0f6441740c3abfa428205fd13509de000477d80bf01ee3e54b3485210a3e44ec061901b00a2141491c40f7817e44d4277800b20aa000c000807901e603a44018809115a214407b81bf0392406c057966327aa28c401185a1226653cc268913b1172113c4ec84992142153c0f99451248a0b04a9540f789de000428f80eb800617ec302820f03ca44ea074c00b00fe415205fc00b20aa))))) (q (q (q (ReplayFast.packedGroup 6 0x16d429587fd0b5a2cd409895591ab9044e8a986d7213e2574ad185c72b360bf419685111392271c13c410d97562ec42da85ad213e2bb465b8bac80f31dcc3cd89312332153c4e7868d1a961b04b8f86212bb6192415182a50472097c082810d00f21b5c5d8410d8f3624cc44186c10c42192411c837b0e960e044989199127223f406f89c919da339c4ae95bb22a6427c7ae8139027a152c17e832d09ba07c49518fb0820b33cc06f8bb481ef03ec2cb40f185821d5ca0b86c481db1f4c3c1822281d31dfc36b80e881d724ac85840e98802319206fc79b126624e443887fb0193463414a959a814f0d1415040898f4e41b2007d58511e6246c47891990dae427c18091531eae59ec391400b9f22003c2eb87d70016236438d853315b1003e345800ba992175cab480eb014e02243c192cf2106002c39587350a364e6c0fa80de801702243d380890bae420cab494c901d61034b5a871b0a06003c2bf800b01ce041c347848124e216143b387831ca225c43eb9149004e55949e28a9d129e2a0c53183f914ae1aa4ac440898fae17ac05395692992022407495690192160400780eb01e21d6c3c6969128a256740d082a301d903c600580e9163253242eb93b50d261da43b285412c5603b606d8b4c801755a4075875928aa002a064c53302b1029e00795590bae221c3eb87cf014e1c6ca01875b2d220fb40fa875d0852081487480c90d822b62075c5d709de13d4a00400f81d2003c2c2802701d203ac2eb8ff12da2349c4fd8af08017002c38a940281d703a4ab480ed280613d40758bec81db55a42eb875b0b46009c0ab93b081d7175c3eb87cd0016500c0fa85990e2903a69f281b50fae55a4a0184f50016175c06f910902cd037e3528bec819b29ac25d8a628193221c34940c384ce2bf2060c16b284502fe11c80da8177421c1a140b98afe06ba057c173074502b60568f8701f23eaa056c0f501e643ba052c3a702f9028e335886509262982044c51b0e01021e3bb877d1c4d02061408bde80f32ed44ab95a70b722eb49da833880c710542244005832a0012030c1b50da2210c16182b1097e51d41fb405d83e2102a02bc6d1083d01562f1862480a35a3c0d5404d8e0e5952024c137026a301a023c1d71036040c03c402baa6e28aa00dc173187100563b8881f0cb1004e24a86190cad004601b802304d10036b0b8fba8017175ca01831f1401000e3b8838c8003437c00680df2036000403580692142257c7ca4001802a003489c860101f6004489b84e503ca024c0059055000600040e593308003006c899802b214200040098049227a0bfc023912c8027003406f901b226a004c4af893a8027004489b8455100e495c006913901f6002c82a8003274a004c7b98f948093117c01ec56d2b41000600680df2036006c899805d012a005489c860101f607942dc8011226e002c82a80030002213c464820f042a46e40df81c1064e02b4868912d05be0b9409291bd010e55142d1402b801a005489c860101f607940059055000600ac8968047227a00f4418884f08b100f60059055021e006c8998015000600f2023c00d01be406c00d913300ba0c14090402b80164154087801b2266005400691390c0203ec008913709ca0794049800305d244f40158515119220c401ed5fd0c36153c9e391348057002c82a810f003644cc00a800d2272180407d81e500060c9c10a8119109e44d4418861a8037003406f901b002a44e430080fb002244dc27281e50126002c82a800300363e54a9b802b096244d40cb82ab054a4284896806b021e0ba489e843d0a9e02242c188b1106e0bdc46782b7048100ae07d85111196214402a820e801b003400a81e5002244dc00590550006015c051802b203603b411284911026203c40885bb1062033403095fd00d244d48508f9509e202240f9803c8057015c006802b002a07940089137001641540269135008e296c0408831009253ca026c00d002244dc015913308a2002c82a804d002a13940f280930006000477d80630a9e15b404490a1238e01ac08780c90fe20374079912d00a23e52040c00d001641540159133009a00540f28011226e000c0238a5b24ae201c04040a3802244dc015913308a2002c82a801509ca028c80d80a5226a04fc0304081810259b40098f94814b004489b84e50016415400180011df6018c2a7856d214209742fd9340814711441128ccf0985018e9a3802309e201e4031409f89e201e432a934080f30c34058406392c21ebc29287db0b0d01860068011226e005427281e5012601bc023881c80af004489b802b2266114400a800b20aa43442cd8ff3108a230c419404992be0294061404781e603e4095400d801a3e5402380010a9e004c89a93470046022c17b84f10062039c77d81970092434408681f5203644c417e830b225a44f40518cb4809300347ca8015008e00042a78013226a4d1c011808b032e428405d8011226e002c82a81c10b363fcc41e884b01d60412009c015001602942aa80490025003603c802b0002015ca7984f1001a148202bc02b00f2011c2a780bb05ee002c82a9133009a00540018001010220244288057226a13c49a3803101ce018c0d0851f00c206fc013866a80af000c0059055009a02ec040880305ee004489b84e52782276432590a100ae44b404f873524e2) (q (ReplayFast.packedGroup 6 0x3c5405282cd24ca3bc200bc4e90b721364272803d0356016c0b683a70332005c3568ddb07aa16320b6c4e90b721364272803d0356016c16580372ec606640c741258f52112498e401789d216e426c84e5007a06ac02d8199002e1d6c1d8856f2ec616540be40178b72136427484e5007a06ac02d82cb006e005c05281990e621e9c092859f0cbe5d8c286845702da1642092c09b024a00cc00f8035024e4b7426b41258e62066493e81eb2a9a280439940a59d3e3c2c1678f14806f0c6435882c9006e4a9202dc2cb22ae016c3588fe1002e0cf488d405ba2ae0b2c8a79059059a499488d403d807a45cc2b6843c807b00f402d8125023a435c83e90372219016e01e91611e720664165927d2302065402d92b5014a05f486b910d07260ebc1d891452622485483e91511f9a1d942d391ba80b700f48b08f390596158c2b781c122a20b3c16690352246025402d8406838315bc2b1819924fa00f479c8fcd266e291c86b910d206e41f49f98152832b00dc01e8f39059607042b1856f032a45447e68319059207ac35380cf104d06560118f3905960b3c1669035224617140ca858e8383008c0cc927d256a435c886931120fa291c0aa403d833215b401e803520be06f63b3858c836f199c34941ab88ce4e2a057c47f00fd024e3a687b881234e840838b4080c710540d6806303aa075ca4e83f4811f2e045be86d11709003e00d800e811b0fec1df401b811e460c4fb808d0b5a024c00d843313fe16d418e8988811b02bc0de808d0b5a08e40138883135227fc2da838108ea2622046c0af10e2006c0468091133e0b5c3468a22815f282c438808d0122266c7bb80271351024e5078093011e06ac9f5409381262924057868d14a502be047809314920a0400d80af14aa47ec4998871011a024416b82591349024e0478093035746144854093815e024c50681ab036e1a1452741ab8126283450986811415024e0498091039502be0e080af141a06ac4998909011e02440f39269141d079e34680930122294c0e5c6170d3d07060578a0d035624cc484808f003610cc00c8093012229249348617084e292cae986a0815f06ac499808f003610cc00c86851492109c484834f0d9a4dfc0d7401b811e1e7c4e68933003607044848a0b27d6023c0578a0e8383009c4998909110607048f4808f136a070c4e241c182e652844da8a53037a08e4049809125c60dea00dc9cd0036023c1d181c11415070e53d94288383023c546899b011e0e8c4998871011a024416c8239011e0a0450541bd8502023a00dc08f126624244e681bd27d607045ff8027003507064e68933037a24249f580a7038102fe05f86368383023c05789a4837b24cc0de81c102e6283a0e0c08f012249a43428a0c837b24240b98a49036e0d3c7b58a4e836f023c0498091210a47ea0d5c79f011f06f44e681ab011e06dc0e0899e835706bc50b81cb035616d42c2896e835706ac0e58a17011a024410081350386450c348868f149506ae01381cb0b6a26b2047c08f036e06ac4c685ad131506ae2d789fe811f06ac2d9808f0016280a047c08f143506ae04781b7132e002c0d5899083bf002c0d7408f83be023a0e5c1b71311023e04786c3142e49bc501408f836e072c0f381ab141e024c048869d121e212450b81b7011e02344c48a030b0a25ac0138201135204d40e741e7942e1d9c0ef8a030a0a284a0efc1b70355072e0de89cc836f285c0db81ae8387023404881ca834b504c160837707ea10ac060404d815202ac18e81ad03620b04125804d034a041443e41b78386009c9378585036d072e16b9591073106de4fb89a9011a02442d6899b12d606dc09c86c12286282a0dec1af142e06f44cd81c3ad4a4e044fb80930122276c50590dd141d07062da897e837b27dc17389a90b0a25ac2da82cb011a024409c91430b5a26241738585141605340dbd73713fd04de09b8a82835716cc4c440ff86d2098204cc0990136035c06c972a8117022c07f81d6834b00dc361862f057e06920d3c03929fe5b920d2c6b71fba1aea0cac6231ef5064675787ae809329640248b1502722bea0c7c3f729660fd20c0cb6905d905ee90492f702f254e40e9412d8e6e04b20bbc47b213105c618381ed072e4c0c0b8416d8f1a28020b5c2a9120505a65ed931482cf43047e58189221505661be8c3882af0c4c26a4151804e31220a7c947113a246ca3041498bf606ba09fc6d10802579c1ae877b129225444418909124e228c8f9869908b6045421c8549039620aa095c75513cd048e3ba95f480271df400940a5824e0292043c771010d03de4f880f6824309b42c8411780824a8a089c5e3036d04363b4825a820b189c0a840799906351434780791a9a0dbca5c8281151a094408240b59a8a320c03c868f021a02d412c8112816b1a343428457107635341408a6d04720a8c05a89332062220c1c081cd166104366a2810d04a2044e1408d4c821b0dbc88a8769021a0964546829b1ac21d64115410d8d0a0dbc3468457107627bc6b0828114da08e4151893322e2220c1c0854b1a7904164f794aa80f31a3c0d78d4d0d1a352cb8f81730c420dbc3b482810472096412f825125c234fc3b98105021a1a1403c410dae3e18843b4836f25c21a346a585fb08e629f469f81730ee61e6c498919912721fec08681131aa2) (ReplayFast.packedGroup 6 0xa9c9c283fb051e0a7431587d703be095467a95eb27f21e6c4998931042e53a42c0888311162e5453991f3030a048a15fc2a7270a0fec147811303be009ca878c3b0b5a33d4657835d0b02481c56491eb27f10a9e147829d053616b401382bf0ee6002c3cd82a712650afe5e38c4117fe375214dc76905350a3e3eb836f084e56549d385b929be1e7c49888db00160a3c2978d4117922f6429591ff057304345f1428f851e1e7c3eb800b03be0954a7491a2851f044c005951084e71b4c60b421784aa009c1478cf4822709cc12a82170f3e24cc15c842d085e0954ba2868d004e050c1788ac101ce044cb039757015215841a08154842f5d143eb800b053a128c37c857b0d7e1f2410b85e307da148ca5b8e3885730ae4479868d0016009c31e930726ea518c15b94c085731a3400582a7804e0a869839697052b251c5db427584aa33d4a748bc884e7002cb914255804e06bc005930704e60954153829504ea06bc005878d05420ade5449696854f0a540d7800b0f1a0a0411c82a1a50e1f2a14ac78304f109ce3c1878b0f121e340d7827500160a74296829505423704139876d24e238dc23d921f06ba0f1a150c29d0016009c630429d83be006214ac1af0d1a002c3c18391035e002c3c18275004e31840d7800b0f0609d43c683c7035e002c3c1878b04ea0a542d68e14852b06bc3c187891b82002c13a82950d9e51f214ac35d0f061e246e081af00161e2c296876d052a3504720849310bd0a562d68275835e1e0c13a81af052a1e343a881df00320a6e3609314852b06bc005878317be35fc3c681df0eda1e744998019035e1f5c00587890ea2009c9e29271052a251c983429588d22f3a13bc1af00165a5a12ac7590eba0952139c6110c2e398212ad3ef0f864fc2117c22f054d00de8108037202e40920efc1df035e0a043b48645262908c608780dc84270a8c10941df83be1074114c3a32d2d089e6fc8df52bae37da042c08504ed084e14f8442839b086c107416fa4a24074276840106ba228c4448231086e10e4a1491db01f20794120412981fa137c10940158dae18441c9879f002a428c4ae94ad233a24e452888fd0ff649e47ae95a309ba03f4114410d850a23d495a96f082031a1408084631be22ffcafd41018d0a06d41fb81d9050a06d43cb81d7103648e497c81012ace0aba05ac05d0501028644b8212813b10ec21b82db03c616aa02ec2390506247443980c900ba0954113878d0c425c7c3b4825f013a58ac6cc87650252109ca8c409d82e61e34b8f803506de04348d1405d84720a0c439891d01921884b8f876917fe094412f817300ba0ac416a82d9064a0cb404e871f014258ac1b78d0518a6255c67b85b90b8614f467c40a182e608e4141894b16f21c343cd893311060dec1c0874b06be073402280a0813b05cc12f82510d825c7c3b482390506247439086cd0d0a3f5404e962b077a02d44b0954a813b0274141891d16f21c343cd893311060e0409881cd02de568c96a8b2e82df4b5459540a182e62de4386879b127223f41c9871f0142204c407927904e619643428d3513aa5b240b7895680bb08e41418873123a03240b9971f17fe0e4cb2f93530d9a1c8c3908325065a140c05a962b16f21c343cd893311060dec1c0835f00ba0b640e680450142204c93c82730c8e0a5202ec239050621cc48e80c902e62ffc9a9965f0d9a1c8428180b50e460c9402e8b22852b01e442a82a5051a27d205ac39308ce118415182a5120602d202ec1732e3e1a5411c828312960e4cb158b790e1a1e6c499888306f60e041af8131057221b444a82952d9201744ab4295aab2368a12ac23905062474b2f86cd0e42140cacd935304aa1e3427d86212e3e1da4128825f02e60a5482082a3054a240c6724295aa660dcc2df4283a3ce524213cc1af04eb002c5ef413f8ea61da4b8b401b803604fa138c01b076909b600d8a68822f006c08b426b80365ac2134c01b2661099600d923484c7006ca9341638036058a130c01b04e1097600d87fe84b7006c63740c5803603120b7c01b02dd094e00d92a2849f006cb11411b8036046a036c01b00d9090600d958e81bb006c06e423b8036490a11bc01b148908d600d87f48467006ca90422b8036551a114c01b20a1089600d87f08447006c3f6421f8036209210cc01b1039085600d92588427006c411420f803648fa106c01b246d081e00d8942840b45240d08aba840753842ab41ff8bc2148a0fdc85b184107e630281ae83eb1e9c48141f38e62221a0f6c7b10d22079a0f4c0bd2a19079ea888d7b03ce07a405281af0b0a06bc6a0847b18d21f4c3b393c515624dd42bf81392a0e1f846c541e983d207ae0138c3083d3350463481e908f607ac0f688f911f6235c444805b14ea04e483d854c83db350423d95850d162f8a0f5cd4108f64fec63441e9804e310c0e58bc883cf468caa08c6883970cac4a38a87113a4c820e0c68d2d2d06ae62f8be717fe38d20cac7d70f1a109c39e93a7070654b42f08282831f006c3ba832b17fe28cc94387f90ca21e6c7b1872704760c2c1ff8131126624f4270887111460e6407d882310de0ae416b809d0392076c5b3416d86563d8c1328576814b009c983405b8b0a06ba01ec5632c2900de81088e305a2445a00bc4e509d2136416585b9007a06ac01b80171e16))) (q (ReplayFast.packedGroup 6 0x3b6478e8ec309d60c2c103412f80d25b8c40196f71e563b7479b84eb04b502b63b385910b1a181447040178ed21d9c00781c702be192c05e876b042e16342b68017122e04740a991d5037e075cae39719015a12cc0db8f12815b02f478a8f2d1dbe492c74f40178ece085c2c6856d0b2218142fd800f038e02f43a8812f09663c547968f21015a3b7c75a8f3d05fa0a5c0f1843503160e1c09f8017022d04be3b382170b1a15b42a785910c0a057c32580bd2dfe0a5cb7b8f2f1e563c4c76e8f351dfe0bf407a81e309d204ba10bc00f038e01040af814f017a060c0cc8b2d154a5bdc79084b31e563c4c79b8edd03c609920e3c15f029e1da4776800f038e082677884b309023bba0e3c0bd1dd203d43378b2d1dce080c75f81c703123b52101c76703325f6a0dcceab0786001a0dbceff07863a720d2cb471c0d057e3b487670d2505760c180bd033a066473b8ead1d563ac41f28ea4829f0a8c0a783a91e3d053e7418043029e3ca405e8f0f0ece0a34000815d02be46fc2c3858d1e4618140c184e71e4e3b6c0f2825c82bf3a0c05e8f0f1e5215942b68f271d8a13b40f780f104b905763b487530ea21d9c992414f81ee3a0c79081438966003a07bc7690ece06da05ec0f70ed212041548f1f001e02f482282a9096e3c9205ec2a91e420aa400784b51e4a5be439f8a952d6a02f207bc2a905563a0a078cec51d06062476d407980f21b843678e64816b39641eb8e5a80f3224472f40618b0206ba02bce7f1d12194c74840139e4a12d4790400f801e018493781ae801f057403080b500c203c4009927100ae2ed400784190656053c4a38a87113a246c1cc843723220c2c27080f680af003c672801300c2015c6a586bf0ece080ca5c405780262ea454386d700c21a2c6a3401b8dae2a1a009c1af2b5a004c03091051a961b0c6a486d1003616143c3863324e21d9c1ea868b0afe115c1df90b7084a21aa009c061220a352c3618d490da2006c3c3815b00260d6c3a3816b12020f5434583c106ca351a009c061220a352c3618d490da2006c2c28aa70726015c47f89490d1615fc6ad8d4729de34fc10487b70026091c0af806c80af01842c28aa711060df409c8d3c803701848828d4b0d86003c64195ad1a92275c672835d0da2184caf384010af2015c4a48951048e08fc44188a32516006a02bd5e7195a42ea007c06100f2015c0a191050d861b2464492711a8a35cc007868b1ad5003e4f28d4b0596003ca2f8d5282870694030868b1a8e06e46a2927100f2085c6a5806107c60b9c3d58143191a29bca784143837235141ae8e251751015e02b8142842f1a44030405780ae56b20dcc68f00c1015e03080b500f206e4173843300c21a2c6438c270ef60d74b18805715222ec20dcc6330e3a1a54219806103720fec69586ca83731ddc02b41a585ce30820a1c06101e31a446a540b58d1e351203cc31500c3353405a802700f235143cf893311e6018461c81fb2a0901866a680b5035e01e46a295ad0cf625945ff8ba91a8a28246a48d3d0f3e24cc47995050ede091c11c8bff121224c45ad847929960d6c1b089d707fa12fcb2d81b500c206e421192550286352a03ccd4d0226353405a81af01e218cc547807881e3009c61c868d1a9603c40ef87e5091503c60138a8d170e30e43468d4b18220cac9c68685184d03b6368816a816b06bc6a680b501da268c0b994b9016a03b46a58d4d13460dbc3cf893d1146009c6a280f119ea308c5ff896508a62eaa078c36f0f3e24f44518d45004e16b40788fd1063a596c08095ad07f6478c6a340f1984233a45ff896508a62eb2076c0b51a8a49c46a686bf034a0e8c0d780ed0dc603c4641948117510696a5c8d4d016a06940138ba905e20f2a0d2c79f1266009c6a28947184102d66a68027034a088405a868d1a9502d63cf89390ff624cc43880b5050208e40648216844306941c98633044201e40898d4c844335340138a8d170d085e0b98c10839708e406f41ad9eae05ba0d2cd4d004e320c0d2893311060a0411c9429184106966a69195190505ae485894b179503b6a0c81ae81d71a2c3eb82550afe2444348800b0b0a05ac0d2927104ee12040d687bf1af2124c07580ed06d906b68b581bb092635e20d2c585155d05ae34892710afe1f5c13b82550d1624440d281ad02d6090c2408b3f22d503ae1c9816501d505ae3458027086631345c5815106561844b0091570c6a0aac126810908e605aa0d2c027034a31042498150835b1f5c12a857f0d16244493885850ece002c013911b054a004445e928328de27044a78fb31f9226140578aa0834b04cc0e591a8832b090c88d412384be0a02089c113035d03061ba934c812f0a7404ac2c10d86025417992b7068e095c04b82210136069204bc2c10d8602541798257256e0d1c04b80c0812b025405480ab034a03060d881ad0181044e091821702261e5c0ca421782461f5c73381130f2e0a74a0d8692832b085c091811329be065210bc3d30fae399cb7386928247002c0ef8255051e048c26482170f3624cc44182a704ea09cc14d82b728510afe0ef800b09921e6c3eb8bff29d2346a139c7d70016009c139427583be002c09184c9042e1e6c3eb8274854f1f5c0058c7f29d22e5a14dc29b0539085e089828f0246009c005829d053606aa091c5ad057e) (q (ReplayFast.packedGroup 6 0x3340908591268206740818eb3015e3a72066c5fb019a03c427684e51e6e3cc482086f7270503c676e85fb019a03c43988f3681e3080c763818903ca02f478980f505fe045c1518eee819b3b740f280bd1e2603d40348f2f0e6213a479b80c505fe20c410f88e9019a3b1c0568555031206748cd8eb2819b3b740f287690ece1dac0cc858d0a9e173c3d98f2b03261b640668eb281cb003c02b80350026005c3b480f11d9a080c07240f19dc606240f080bd1e361cc47a482ff01ea003cb7b8f35008612cc1298f3d09ce3d0c068c6892081015e02b80350026005c3b4800f01a214642408f1f09663c842b686890959034600787690ece161c2b68f2109665bf202bc013006a5bfc02180171e4e02f47628f0f03de1cc479482ff09da03c405e8f0f01ea094a01ace8f006a004c73c80d11d12155402b8e8281a31d9c3b484811d0e0e240078503091a1e7ca3284bc80ef13b406240359d1e004c3b38e83006a16342a7856d00af3a24274806f017a3a0400b8769090239ec74381e5089e1cc474880c524ae128414b8056806b06647414013802601dc01a8e790ada3a2474696f71d0e031e258800e8027004c3d4876712f1004e05e80170f521eb43a1803500ee031c2b681990025031e76588e1001e046425b8ec6806b00d403bc7a90ece18342c340419e5e3ccc25a8e86806b005c344815b0e3a238482080c7008200d40f78f471d1e10fc7a14041802e1c7405e8f191d0210fc78b40358f5a02f400b868902b6238482087a90e86031c42a8023006a153c007806b0e3a03447468e8f008203dc17d80771cfd03de26f8149046903463b584b71e8e3d0427280d11e0a08dc0c1818702aa3ada063c0bd002e1ea43d6874302b6238442a8023006a04642a78f331d0e3c4c79a84df03de031c11b8eff052e3c7a063c76b0306061c0aa8eb2808302f4b8980fd1d01005e007876900822afc02096fb002e010474684b11d121da43b386930cce3a44270864b01ee03f40638e7f017a0abc73e8203048239e40f08e7a808303dc0638017017a1da43b3971300823c14b7b8f3309663cec349864b1e4a0a8c1018ef31d965c149188803254e06247704041818e1da425b804109023bfa020c4b5096e01041518f1f1bd23c82020c0f705f612dc0638017017a1da43b382af0d2604940208eef08be2c3408c8f7f0406122474b8ef71dea3afc75484e103de4afa092c64b05f612d425b80bd2e261d9cb829231243a200c95381832dee290c333858d04063cdc2b28ec709c208cc79a40f7818e005c05e87690ece3c647408ef901ee200c918800f096e12d47898f151bd204643498ee92e0e5a9a07bc0bd04f65bdc78940d1852e3c92063c15f00ee005c33782970025010653f8ef28027004c00740178ed21d9c34980f7024a03442dc8017018e053c05e864b025e4bfc1578eeb1db63c3c5968f292e320c6c02080f303ca0bfc4ac84c101e2094a097c0bd02ea0a5c101812f1dd23b6478e8ef91d8613b4b838206825f01a407a812f1daa3bdc7738ebf03ca13b4062822b03124b32097c12f09da13947848f4507865c2c751412f81ea04bc76b8ebd03de0902097c0f503ca09047848ec105fe081a07bc12501a2005c063814f017a13d49978aa509ea4cbc3d6831f0e2e4d9432585b9017a1da43a887670ed61d5407b8669024204bc0ae819926024e2436c8103019a3ab40dc8ea882bb13d4997864b063e02f43ab80ad030627a42188b1b07da07747fa815d03423bc476f8f011e72139413141a181ea13a40d08ebf04823b020d0c4e90aaa08dc78182bb1da1057605e8f151d863b4c15d8f16825f0f4c1d580ac824b03442dc87510f521f24063800f029e02f43b487670d2603dc3348aa5024a3c5425984811e2504962dc87550ea21d9c090800b0c96003c3b4820901ea16e43a887a90f9213d408992bb017a1eb417a812505a63a6474a8e9f05f6086c0f284e9041d04963b38bd481a3005c063814f025e034409281f902b905d63a88767052e04fa0aec00f0ed21d443d487c901ee039679e84b309023cd2068c017029e02f43b4876701a2039418f83170636149430286931dea3c6c7838f491e1a192c1e197791d421a5cb858f42825f053c05e876707265c6415783d3075616443028f1b1dc63c1c48a8ecc824b02f43b48767024a04bc77a8f1b1dc61a4c14b864b1e0e5c1491888032dc601fc0c48eb903263b32097c76703fa18144dc8430824b02f497f8f2703fa10c2063c017029e39ec06386051d1e01dc0f287690ece1a4c325814f1cfa02f47408e7f0786098c73a84e52e163a2a063ce7b0ed21d9c349864b1cfa02f474085910b0e060c2a780c71cf2078403b82af1cfe0674b828e772d162182063c0bd0ea21ea40cc81750ad24bfc1578aa50f920c6c2604017802e053c73e8e85017a3a040af864b1cf6078c03b8e7f0786098c73a84d902065c2c2928e8b0c0a13947474077852e3a0a00bc1c702be192c0a780bd002e049428e85fb0c0a01dc0d08b2d015901de05e87a908921d443ab8297078a4c740c1815d00ee03d4b718803101248c442897051e0e3b5c77e81f1018d01de05e8f111db23be403b8ec2824b04c405e87510eae04bc3378b2d078a0574092412f817a003c0568183033a2a9409784b31e4104be09796f71e5d04be05e812f1e22) (ReplayFast.packedGroup 6 0x1c844ab872307f6100c20280fd09be17f41f9824f0a9e0432048c0130c4e1e441b787650a520a148fd893311e61dbc0df86cd0dba1b7c33f848d001e11dc04a83fb128a1fe41978090812b0dbc3c88285078a0fcc2b9810c812347ec49888db0ede1ecc2ff93f903ca093c13481630ab501fe03f80410d860d2c0048bdf010601fc361834b0ede1ec4033801784960ad400b406b97be020c8fd89312332009c0338c17012202546048b991eae1b3403540958106024401389af00120102048c01300ce009c60b8bdf23f624f445189390ff61dbc5c6832b048a57b4acd95cf18b60fec3668c090c4e0a141b787910eca19fc96f83c50ae60e0a041cbdf00d3044c634404380ee01a4634802718b2019c68d869517be010404a8be1031e32fc3c682bf008501a603b8a3517be01048fd8931127a4664041800900d1020e0098bdf23f624f445189390ff61ec40338d1b17c20cacadf839902da09148c895cf07f6100c20287b30d9a1b7471880fb197e37fc313820d0f220a141b782a9225e1d9433f93c912d102065ef807700824a1c4b28a35197e1e7c141893310e6227c441837b06b600245f0918d289656fa03fc23900ee009c5ef8c3112ca5a5a03bc067234636845ef81130102094411c8bdf00ee01fc634876f01be004c5ef862102465c7c5468b970f3e24cc441837b06de1d2c970868517b22f8c318800e80ff2a340138b8d0f3e24cc49c88710ff629ec064407797be2a340138775050208e403b80df250e2e3203bcbdf151e317a035d65518b501a60208cbf00ce346c5ef809718d203fc7ab816f18b1019e5ef807f00ce01ac05383a280cf019c0b9807680cf019c0138bdf03be31a43b7806923f60d6c1b78933127224c41d18883121223f48cc8a33197e316471885f51c66185caf49193220e48348f992870cae08742a4811508b6012c2a88539044901de03b8bde80ff2f7c6458077874601ae033969680d3019c5ef81df18d201042ab91fb0fca24cc4988c0f121246641d18e312b6238ca033c067029a06ba033c06917be009c033868d0fca317c6078a8f198901a60d78bdf03be31a43f28a05004e30e46078a8f1985019e5ef8041151a155a02bc47b001d01360bb81e6808735043cf893d114624e43fd83932322566c1cc95bf2b861384287830b03c6103c51780a0808326ec6bd4035804e12ec54280da802f006416086c307ea19cc02680da8027005c0098035054a0ab40cb81bd05323ca4000856d0082194c79040358086015c00b80bd0f521eb401a81f90e8500d600b80130ea21d9c01a404380ae005c00980bd0ed21d4c3a887570ece1eb40218f7f2dd2159400786b50b1a067c10882990782006459c8f1e80af004c02b806700d206f404888e080d3004c15282ad00d601a4775406b8336004a034c01300d25bdc0c18299055a003c03f81bf00ee005c3d487ad1e523b147938f1f0322000476d82ff00d607bc276804f021e086c07c80c50432088c414932a80ff4c3400940698ed2004c3b380670d261c7414c82ad00ee01a474d4077817a3c3a034c017017a47d417f97071e11019e3258013054a005c05e82ad05323bac7948ec51e4e3c3c00084ed03de098c76d4057802e004c05e87690f521d9c3d687430d260ab414c82a50c96005c05e8eeb1e523b147938f251e1e000417f84ed03de03f40e64041802602f4a9b8eeb1e1e00041e18e9a806b0a6409f4017802e0ab40094017835e02f478780351e4a03f400b80130ed21d9c3498299054a192c33380011dd63c8417d83c30436137474d820f2a6e065c76d81e11d8900d627a8013020e148400bc7310f52005c7908667289e183200bc00f1e4a1da425896fc802700d4741803500261d9c0208e89001e5bdc74384b11d1a18142c385691cf2005c3988e9109d602f474082ff0b22060c2a7819d1cf608c473b4035806a0106009876700821594302858680871d9c04140418026005c05e87a90f5a4a043a14035801e004c01a84b7096607e479d4035801e1da42408013002e02f43b380411e263cbc30287311dba161c2c88f370a9e15a40c182ff09d63b1c06e8f1f021e067475940138ed21204009805701ca003c01a8017017a1dac05784b300ee14640218edf1db2080c07a87311d7a3b940f782ff09da0a8c76a81170306061c7e392b31d4d010e021800f09661da43b38b3900fe14642fd871d0ed61cc405680690306062c15180db037e019c06682031f8e4acc75240cd9d921b64796406983ca1da400785fb096601a40668f3f1d920bfc276819904e21aa4af840ad8e62010c00784b300fe0794079851b0bf601a40ad8189019a3cfc05682ff09da067408b82711d6a3bc40df81c927b63a7a066c043019a13b427280d11e8903360f2825d019a0bfc14b8f08819b0794079825280ff079407980bd1e2a1cc41018f1d1d8613b40c48253017a5c1c14b8ef880ef00d400b801300ae03943a887670eaa04842c385910406153c0c1819d00ee01a405e8ed91d7a3a9c07a873103de466c772883105fe13b410a407780ae1d9c2c8819d030600d400b801301ca02bc02180bd01e6079403b8ead0e623aec17f84ed04a501de07281e50ece16440c185870a9e015c3aa87510242080c01a8017002601a405e807f1006201c416919b1d861cc403b8ece815f3b743a887670eaa)))) (q (q (ReplayFast.packedGroup 6 0x1fc0d784bb0f2e012c00b85ad13c2010200bc01300fe02843b7804d022602440d78019014a029c60389bd0a0a005a052c07f014247ec498888b1266220c04881af0bf612ec0df8c2d08021dbca1491f3048e42ec3fc862927f1028602581130f3e24cc6c4888319422af4b278c3e8097024403f804d0306029409880ad009602bc050404b835e17ec25d81bf01422e647b384ed009502b60098113009a006403f84bb012202940a386c3028206bc2828105026202dc8fd8931233202b492886cd27e102de03f804d015a02be08987750f3624cc44191f3187d029625d8019014a076c05580ad015e16b418e8040815f004c3ba84bb035e52ec00c8505022602bc6288017802e2592057c7750f3624c48cc893d1ece494405785b90d9a02ea057d307035a5442056c01909760c743e540a5814a02860509182814f044c6038cb32b0e2e52052c4bb0eea1e6c4998097052a30b2025c4010eea1e6c49e88a31262222c8cc804b1712269ca7d8437148203e41918268814330144a38b928123003c03f804d19ea11ec0d780910016028425d87970f3224cc46989e10b0233dc29584750a9902863b787751901024602691a280ff013403f8027012200d4b544091812233f204bd55900d502460df8183022602444d98c0d18e210048ca9477128a4674498893d0b72079427691991146573c07c82ff04d2557c2de8c5529060102048c18302260244498893d2332222c64b81131b76012e328928700960d743ba83a111464b145cc8401128a3efc0b795cf23b613b417f81e50c9e09bc07c821502362fba03fc04d00fe02560138c3480ff044c0488931111624cc441807f012a0b2c05080971952332c67a40a1812224f445189311116466454c897529ea2a8c80e81ad073a573c17d826a812b044c03f8379012224cc4418095037e24f445189312332028454c897529ea2b0c53b8aa3203a10dc8ce947703ca0ca419184ed0b6209a2050c113012224f44518931111624cc441809719ea32a485d94fb030a47ca04bc113012d01fe08980a4809b0b9c026807f0141029666a8add29b237f2050c3a3156608a41d181df012224cc4418095014232a423a86508143077c1d18097812224cc441964f192d0256531861d23e65a62048d1fb2e99020e1f0833680ff020c03f81af002659441f087e504220cdc2c089bf010a09f4188860d270e0a241f6814702821d2455b86ca810706bc00982e700fe1f9402683a30f2e020c8fd8933110659d43d780910262025450280b706fe08e41a295732cae56a40c080ab03a20b8cb6c4095802604c460e83a323e63342048c0132cea30743f281df2ab2076cbab8041068a02ac10895a907f655cc4a2919d0db216e42e186cd00f2183404f9637217e386c35c8e5881070e8c0ef8dba8103004c282407f809a0e8c06d8239250e5aa203bc013183901ae2d68040809b0e8c1738c348083010402640678dae149a020c04105ce1f7c03381af0afe16146498c311af6362c558835d0f020594aab888d073e0fecb1a40699206003a033c041062a0136020800f00ce01dc68e86911a4201a468a8cf50d1e013468d4069801e019c02086911a4215fc68c850b00ee347467a80690d1e346a034c00f0082079c23d830080cf009c983806700b60102033c06700d62ac412181af00fe01dc0348639001d01a603580691bca006c6f0407f80821a1c02087dd00d6090c0348ab100fe003c31c94431bc101fe00988f111f64664476888906f60e041ad81391bc256c4a198de280d706bc0358bba80ef1a2c020406b80821a2c0348067002601043ee93c50afe06ec0078d9f1af61fcc6c54069808231a40f6806780821a3cb4b4043a2f24acc255404197be01a45ef80430082561c052404183820102021cbbb0026010428281ae80832f7c0208a8d03d62f7c08995110086367c033804317be00643cf893518d21dbc0359603065e5a5c0208bdf18d2580c3b7879f12624664a1b89390ff657ccad981f109be0b2c499890912ca08fc42189fd145901ae68d8d1f0da20dbc0b540418086010403b807f17762f7c033879f127a228c49c87fb17fe346c71995bf275e0cac0b6946107f638c4b0186cd00d638a203fcbdf00fe01a4021804117be020c040960281072f7c03380190f3e24f4451893310e2347c5f295bf231a0dbca25408197be1dbc033804300321e7c499888300ee01044989199121202041958d1f06f650dc1b7874b07f62c841f8408197be1dbc03380190f3e24c48cc89390ff624cc4848ba313422f94193832f286e57ccad9836f07f6101426f85fd049e56c41f9854f057101fe53d8bde80ef01045ef806700861e7c49e88a312721fec0138c1718722e340d795bf275e0cacacd83fb18b6580c366806ba6fe31a2020c041004e317a020c0430082155c5ef8379035629ec009806717be010c71f80190f3e24c48cc89331212220c1bd874b06b601ac71d95b102d231a2035cbdf06f21a140d5404397be009c03b80430356010c51d80410012004c3618bdf00ce010c6908a3b00ee38d466281af0eea4c5403594ad002f08e400b406b8026010c5ef81af00ce1b0c98a8c69198a348471d96550d9a2e62021c06719f22f7c021806b17fe020c8fd8931233224e43fd893d00820204123823f035a01fc5cb89a1002a2f8c1b78091233a) (q (ReplayFast.packedGroup 6 0x16b402096db06f60d6c4f7409998d6025c8fd8931233224cc4848883012a01dc346806b06de026411c825104be0e0409d85ad008227bc04e94572e421bbcaf1409da3f624e43fd92d70d0a264c4c18981048a265204cc28100ed025e03b828100ee025c089868d013201ac050879f127a228c499888310e202542d6804106de31ac2fd823904a20e044f785b5027204f46d38af917060cac04e40a18226328204cc077151e01aa04bc077050208e4089806b00ee4a1c3468281012e328402e8bc4812f044c6e6409580d6044c04a8bd700ee1a34706828104a2025c02e836f2dbe27bc6d1409780ee0a0411c8113012a01ac9438cb2812b01dc04a8cf5029a01dc342809519ea01dc346811308e246741fd82130501025603b868d012a01dc34291fb126246644998909022610cc00c8471012e4674202840312ae47ec49c87fb11fa24cc484843300320e4c3b7959b1ec61c844ce8bcf17a204a430b8a650e821a6a04bce012ca6381204ac0770d1a01dc14082390ede028203bc077002a35fa00bc1af18d6005a03bc017012a01dc048c131012d01de3cf8933110601ac48481af012a044c013801506fa0d6c2d6804126e65c3cb2d8091036a02bc212842326f60ac403b8db32bd236d204ac0152bf501ae1ee8027022630fc0d7802701322a340358b8b012a30ec05d8c390da2580c8ce832106560fecad48cf48177009c04a8c3b01322a340358b8b029a33d4195895d0d0a0542035c06b035e02640138095187602ec2dc90a3004e02643428c368177009c61d80bf017630e205fc1230686094414040bba3f624c48cc876f0d2a580ca1b832107f656a44bb80188133009c00a8c34812b0054346809480ef36ec00ac0bb002a12ec03b8a09035e020408986c30132039205dc01500ee06bc50480810746044c67a8c8f1b0a36245cc86d70d9a59546c0401581a202ec08980770d86026400a80eb00ee1b0c3cf8931233224cc47987e705820fec3a285ad008200bc05f40eb81a202ec08980770d86026400a85b5169e0396017806a81a3009c00a85ad00821e7c49988f30226039431a854b00ee18dc11c80db08f211f44848883297603ac03b81b512ee0fec06840eb8596372450c8c3f06de06d41be83f706c20af422087ee81cb1e7c49988830e96184c2da8b4926ea5564013813102b1005605d8d850226362400a8d810ede1e7c49a807706de03b46c187e710ea5952068c9450b72206c7f540bb80ee027e36380c9035d01de03b83a3079a06bc208833680ef06bc25d809f1fa201da04fc4bb02260094014809f0c6602bc03bc0270f3e24cc3198076815f0dbc0da89770dda2dbc06083f703aa1fbc40d81d71c421674359949d25f2029407283b71241027e25d8113004a00a465e80af036a1bb42ec943506ee027a057c79b126618cc0138076813f06d45b780c1006102461b78fd1020101de02085ad054101c6182826880cb1024b2b9573068a56a436c83e30fca0f3c0138077297610cc0078091090200ac55d838901f202dc08683db0492060405480ab05c60194b61852101ce059c5b2831b1c2216342b2856713ea192c9858b27029624b430a8761031206cc05d80fa80cb0f8c2c685db16ca027c27a86b90d2500c640d8038805f06d4160831d07ea318c2838c4a803b198c33680a4802715fc43d801d0026041c007401d803a17842f1858507be00bc0ab8070805f1e9c00580410d1e0844087401d80261f743064013805e002c009857f0b0a009c95991bb02a6181444384f50f06280400e926f008e0fac05286a3081a187c365402f8c0a07ca009c013005e1a3407e81da805f002c02085ad0c0a221c3c184f5002600bc3d380ea805f52ec97494788027181444384f50f0608f4ace86050f06221c013801d0f4e15fc345868f140200bc00587dd0062004415793a7002500be20b802e806318143c1823d110e13d4013801d0b0a1e9c2bf843d10f61a2c206868f1402003c0058a21129e295c018801f0a8a02bc07e8064815f1f8c4c282cf223e0fa40684031838a261416782d3223e18241ca401d803a0a9400e8259004e161400e80310fba02bca2c81530afe1814082888709ea003c24087a70e621484084844b01d64e9c49591491506297c09d894e820b10f444340318afe0414018410d815e5162018c00f006212040fa403184b200760868347021a00743ee80d901c617840f4860c803b003c2bf8585022a007401883df094e120c0fa86050a421cd4443411582ae039c2f389b70a41043e2d680ea821b1e0c3ee810d05da15fc08a8117110e15c4374810d0f060bb42bf8115022e2804215810e822f002c2f181fe822b009c00581150b0a010401596be81d703ac67a41158afe1a3c0828481021a1a4400781f50c0a1a2c06986730819043e07394692c5d0436348857f0b0a1a3c07e800f2a6e1204083c1f5020b1a2c4b840ff801e008c9a581f481fb181408188f70a4103ee7d089d12ef23e3a009c013045d027e009809e81f3004c72b40f780264f1207ac0130de503c600994e081cb004c1d640df80263f8a06ec0130de103460098712819b004c98a40c980265062062c01318ed02f600994b48177004c8af40b780261d22057c013267502b6009933e814f004c3d740a580261d92050cd8501be2eda00bc027002d0136b23800e802f) (ReplayFast.packedGroup 6 0x10608280410069011e1fb83f503fa5122020c113022a545a01dc14122f500560868040800701ac02880210006053402a80b716ca009c01d80d3008e043404780150012026405f863a80771f94031805116ca52ec01d95a90826000c06e80210202312c92283ed09ea0ccc35e40038076493c0288b65007656a4038802100aa01cc07383fb0a0608441e680950d0a034400189ab010101ce014800880e3014405640558042019405a405180760d340138021012e014402a83fb00420f342dc8015013a02043bd880123e5015601d95a880a3084401dc02100a2008402a803b05520d4406d801500e20d748f988812332222c2dc8351016a52ec080833703ee0fec97791f723e2176c03f4071816a04040fb814f013900ee010809f06a61f9401d8a370c1900ee01d80710f1e322c039815b0afa16b40824073804e008404b80730552008404e80150ef60d748f98881111659641cf407380aa008404040718042163202ac03b0fca1c3c20b8055106900ee01d802121d501ae01080b480cf3eec8b8814322f100ee01d814d06a6008405780d100ce01c403c83530642005444180730eee1ed44a687fb0e4647cc035407180e201e648d83530642008403c4071804202541a980670642220c03980710ff601e2035cc6b00d501c60108353064201c4480891d00f31c8c0734073802a47cc635807880e325340108015068a0d4c219949703e201cc03880e680e7008404c40719212220c8f982b280cf0084028c027012d00ee0108345004e034400a8097001202643088ba480571aa455940218d1e1a442bf868b07c6009c00a87e50bf6019c0df94bb00ca00ac108833700e6037c45583db00a20404365848125de06c41f686950416136407d895b004241a48798fb1215e42e48b8914d23aa078453c80708043009c037815528de4754010803b13ba00040448f9f001a3e347a682d1121902260a190f5149a42c2037cf61028641aa033c57f0d160f8c01380150fca10cc0a9848120d2008c04486052d8e41bca1f904720d613a40f2806f02863d8491d82ab054a0a640039061209e20840004023818e04bc83589871ec1005600a87e500460f8c34580130b0a009c05988650eee502c225844711520fe419083fb123e1eda011c0150169007e04990ca802b04c40ed80650fca03fc30681030a0603c40ea801f0afe160497c85212d6a039c27884f524f600540bd80e50d72034415495a907f6052c086401f8262076c3f280ff0c1a040c03281bf086617ec97c92390076007ca6383cd083605cc45582110a7e060c2c2804b21fa28fc7dd401f8262076c3f280ff0c1a040c03292390046007c97c850301e20754a28828907ce0fec1f58157042203948a483210d16004c086868f0f420494052860f02b22b6c56b806715b90566354863511f222ec00785ad12462b247a58ac482af0f8c2c6414f8fca0214a5d83cd04224bbc2ed88aa81ff1f940428027026203fc06d80970272027a07fc7e5010a01940ed83e30afe01cc302953724724eb407f40f18d1a1f941a9844b0f4e03c400440ad815a43b20a5cf4b00ed0526859818521f105068be859b21a9003e25c800e827f123c007413d896a003a097c4b7001d01f603e800e80f701ec00741298926003a092c5930a8901062d38040824716a402041218996010208dc4cd008104662ea8040822f176402041158bca0102089c5e90081043e2e98040821b06d402041098a820102083c5430081041629d804080cf1ddc03340fb81c603ea080c065270d03f613b8dfc81f703640d4408f8b5a023a050c1af0017004c00580a081f316b404f40778b5a01da004c0091b7103ae004827881cf00246e540e58012081206dc009157503460048dc0817f00241c440bb8012365a05ac009169902be0048e10814300245ef409f8012361a04ec009193d02660048bc2812f002461e40958012371a048c0091a05023e0048c4e810300246e7407f8012389a03cc00919c501de0048e0e80d7002466f405daada039a025c00906a60d140258db9034a16d4014808e809700241a986851c2100d62d28040805f3174020401980f202d200bc36f01490056635838a80130024546805c8013002400a8ab3022600546dd806b0ede00d4a1c823901b600d42d68041002e002402e8027297600bc0da80192a860fec4a285b9092d00d63b781af006a017404091fb00d600546fc801719ea24c449e9199035a32a404883fb12ee5a5a01ac017002a009c67a800900d6298c01a8b57195208043cf93f9240e24cc49e83fb06be211c44188a32a860e0421d81a30f4a073a004c05d151a06bc03f804b00ee0174040858107a6003c02e94bb022600546db8dbb1b1e14ac32e800906de36cc6da846b11e9012e013804a80ff01dc00a8d5e80130f2c004407780ba2a3402e801500fe027c00a8df901220dbc03b40918f3e24c48cc8113002a37f43b7805d286e46748f18df70d9a59546fa40778f3e24cc484801500ba0fec9f788f507e20ac4113405d835e01dc04c814d012e01dc03591fb1266220c0e18091013a025c04a85b501321dbc03b805d05022bac0e58b1080bb01ac04a85b500ee0264140805d15dd027603b868d2ce2024603b8a7b012a025c8fd8933110601ac04883808133025c8fd89331106025403b806b01320a0411c8251250e))) (q (ReplayFast.packedGroup 6 0x1c403f807911422f3c04692328043002c1c99061000e2174827401da09e0b4c8304017801601e4b0d8f51002d002e004803b00160074030856d00aa008401281792d5600a2012c01500ca00ec005801d00c248242b4856d00aa01dc01080e1019e038c494927300d24cd41438041006a023c23094a501ee021200ec05b001600f40bf817d01c200cc0938025003a0a1a012c00b02fe038c0be968d019e0084012802d01090096005817d2d1a05fc07180cf005a009c01d88bd055d008604592f30015004e85890f5030a41aa007c00f2c965612005c1af002a008402a807f0016004c4c384ad010600947d7401380fe009c0098039001602cc02a85fb006e01140248a8301463ecc01f90f5149a04ec00f4049804e004c0b04045806e00e4009805500fe009c8588161014500de03f8027002600e40248865001602cc0108055006e0004022804b0ca642b485b808300124cba022c07f0bf601148584037aa6e009c8c7828b052200dc1768a56808b54dc816804521ea06140e481e10b55012e43280a30252194c0c28c0b00e500e6010802700fe004c0a980550016419c81c8083095a41ac82381e1007254dc15282ab0532001c004904f20c20004077932f043609b48384039804e01fc00981530042419c005904700aa020c256906b207200e40178f61229200140798a83124618149ea906f13da15540398d91152e017c09f82608043009c009807f02a6015400580212072012c7b08051004e002c03f80130042054c02a903900963d84835802f0072001430293d520de45248238a790aaa13a4541892300e62a5c11d805e809754dc00382a505560a64827906115aa0002010c0b3009210040408021026e01c2009c013002a0154025804f80fa2aaa025c0090076005404a807f00d2140c302804b229200ac04b404b802a025401d800900d218142818055037e01fc005807d0bf6009cb168097013242d402980f70e5a012c02780891f663dc42aa80731b22026c02b8ddd10f204cc65184011d25026e0398bdd1c3e38740748cb880a7002c22b80531bdd026603f802a812f015403f800b217242bc8b5916f0aaa248c6c88acf06022b4204ac07f2a6e009c5154093ad0a2e22048cdc51b9a1b846df408fad561184a998487055d022e02a81ae80430084061408780421f12042c0210b81020e0108a66810300841334003ad4a000a03fc585000501f63ee800280f31e1c00140778f0a000a039c02119ed01c60108cf480df008467e406d80423062035c7a7000501963d1800280c7008450f401f837e007a02dc05b00050016001805b0009014e00c805708e10016001887b000a000a009c87b000500168b680050d1e00aa002d0f9004e004c7db818303164eec836800500d215b419880e32566129a009c02700260524836805303065a8c0a9811f0115004e00180b90006009c0c1805d20da4ad486a81112a6e1624b50902f03a6004c1c98691008a02cc1fc868b05320a944c38865000244748ba813f00da3d2a02ec11d2d45007e001858500c6017400f86e70042018c67a88852db5007e01080270ef233d46038a8308020594100801f29f6171c2e4889f113620e444788df233206341cf839b0252494403e83630612083a031c3dd0042000c01381af0b0a054c67a83d50dce080409a904680bb06bc6bc80558afe000a028c5372d8e41a4097906c8097446c88c81431f19011e3bb87791b2100ee3478002804306bc0018585004100e67b0813d20d500a628e8068804b14dcb639165025e45a200ac68b000500263488003816a03ac01280390e3a00240d787e5029a000c4f48083010a4c9c30680950b020c8419f804b0a0602dc1ed924500721c9448c9199017600541dd8076804b02d40758081008e0244165803900760cac012836f0052025405d86d1013e1de42d695af021a503a01cc03901cd00ee01c80e7014202040128095008e0244633809c807302d43468008801f04a400740358076281c09e917721a6166c8b9403180623ec409e916a8063031c0978fb2805f01bc8344029813e02d401285570b5a0414087810d0069009600486c10051002600480f9004900a6017809e804b0144086802500c60304014911507ee1aac0ec8123071e041c0ea8039028e4fca014c10d0182018c3b183770246026c018400980120144014404780a20262017c5ad004b043402e802f0136032c06a80d701b2009400a80b72a2d00be053802f008e03040318055020e00c202ac6070069011e02880470ebe1d843ac80bc808f00bc03280c900a2011c00a81230ec60fcc1fb91d72aa2412c028822d05620fec08780c900ba01ac095805480d754043244047805e02dc02e805100d600d40eb881b1f825664023406b805e019408484d080cb014408c8035002a1d8c090961907ed00be02e80510aae00bc090801502461404085402f80a2155c03180c103aa206ca2994ff00720fdc0178107153e51ec09186b30ace0312031c1090236048a02ec0cd035d0146050805101f2043202ac09500120344057808721520202028c0f903ae06bc0328025015602a402a811900a2045c02e4051835e019401280ab00aa02a40284055805e00d408481a680a306bc03287c102322a7c04083fb012a04341fb87630eba1d841b78123006a12fc9c18047200e35c418d867f01a1) (q (ReplayFast.packedGroup 5 0x30bc0078c36801706bc00a8055004e01fc0038005256612ac01d8481000636ec6d98d8f00de36dc5df86d702520cac0098067010e455a003c027035e01fc01d8001001a000c00a80552e92002c55a8a7115722af43bb86d7000d002e01381af00fe00ec000800d0006005402a8139012630fc61b8c3b008e002a006c02b00ae5d1a002c1af00761204000801500aa01fc834805724fe00340118db70dae001409690708017002c02a807f00f2009c36b800700da02346324007ab0a184447888f311d6246c32b959b025201ca001c1af002a000c22b8007000200ec00680111b8637343678dc8801b015c6dd4007800206bc01d80150006115c003800d00ae004404886d7028900462409170801b06bc00a800308ae000401d805500fe009c00c848122e200ac09c8db31b1e41c40948042800f000c013870b090245c402b8c34800306bc01d801500aa009c0008c47189a31440a88c410c2204a47ae88ff11e607ecac24001800206bc02a800b002a001c01d800308ae11c424091711afe011c3df80751af2360c30881291eba0dbc48080ec800f06bc01d801500aa377407e8e030252000c22b847122f214dc0269170800306bc038803b002a01540008ddd1c1a03f45eb8e0302521df41958611128e389444e88dd11fe1d341af84370cb605c42ad4001835e01c401d801500fe00045628ac91586006c5394001835e007c038803b002a01542fd801100022f3c5e68bd3178e267430881291eba28f448289010b92170c2e388a3123a47847ed85b7043100060d7803b002a0154009800d00f600040038051090200ba003c01500aa01fc0138a1d00b2013c0588068800306bc009800d003a00ec00a8055000e0a4c0318087000212b400b904f20e241ac12186531be90076005807f00aa01e413f803b002a009c396968900a200ba003c0130076005400b801d000d005e005805500f20dbc07a807f0bf6009c0a98a1d006201a438186050112025a009c02700fe54dc15582a50532000400b805d004100460d7803b002a015403f8029002254dc15582a5130e004c0998df9032a2f4a009c131003e01c400a805500fe00940c280130656429c8ab92b503a614c2009c13100aa01fc0138a57179e2f1c0e98129256a004a008c1af002a01540068bcf178e013c0948fb2801b06bc00880710076005402a832b1f4e0a7c1498063010e3e34256800d048637d2008c03b002a015401381331bf22f4c7d98243095600447c6402980aa005402380710076062c0c38025026638046fc8bd31bb2090c4a3889d11ba1c242ae8438804b01c401d8015004a1b5c6fa8bcf128e5912012c0550016) (ReplayFast.packedGroup 1 0x3580a1001206bc02a807f004e005401d8001000612040038005256612ac005805722d600341638bc0801b00ec240801500aa009c009863b0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41719 : (runProg 6 (evenMask 217) (s41719,get4 s41719 0) p41719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h80 h84 h93 h94 h100 h102 h106 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,Z6916,(R u1 Z3 1)⟩,⟨Z770,(R (R Z4526 u38 38) u102 102),Z770,Z770⟩,⟨Z1560,Z5312,Z1560,Z1560⟩,⟨Z2463,(R Z5780 u106 106),Z2463,Z2463⟩⟩,⟨⟨Z163,Z3563,Z7155,Z163⟩,⟨(R u84 Z947 84),(R Z4787 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5442,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u116 Z2693 116),Z5986,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3787,(R Z7455 u80 80),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R (R Z4941 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R (R Z5605 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2859,Z6422,Z2859,Z2859⟩⟩,⟨⟨Z545,Z4056,Z7776,Z545⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5054,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2275 108),(R (R (R Z5712 u38 38) u102 102) u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3034 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3386,(R Z6972 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4569 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1589,(R (R (R Z5352 u38 38) u100 100) u102 102),Z1589,Z1589⟩,⟨(R u121 Z2538 121),Z5810,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z269 u38 38),Z3617,(R Z7217 u28 28),(R Z269 u38 38)⟩,⟨(R u84 Z1010 84),Z4830,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,(R (R Z5463 u38 38) u102 102),Z1791,Z1791⟩,⟨(R Z2745 u61 61),Z6090,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z3830,Z7541,(R u65 Z421 65)⟩,⟨Z1182,(R Z4979 u100 100),Z1182,Z1182⟩,⟨(R (R Z2079 u100 100) u102 102),Z5629,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6542 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z593 u80 80),Z4221,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1365 u28 28),(R Z5237 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,(R (R Z5729 u38 38) u102 102),Z2336,Z2336⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6821,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,Z7050,(R u1 Z38 1)⟩,⟨Z881,Z4654,Z881,Z881⟩,⟨Z1641,(R Z5373 u106 106),Z1641,Z1641⟩,⟨Z2596,Z5833,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z312 7),Z3665,Z7271,(R u7 Z312 7)⟩,⟨(R u93 Z1058 93),(R Z4860 u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1883,Z5483,Z1883,Z1883⟩,⟨(R u126 Z2803 126),Z6182,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z467,Z3868,Z7607,Z467⟩,⟨(R u84 Z1215 84),(R (R Z5004 u38 38) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2126 121),(R (R (R Z5655 u38 38) u100 100) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2924,Z6654,Z2924,Z2924⟩⟩,⟨⟨Z653,Z4338,Z653,Z653⟩,⟨Z1391,(R (R Z5263 u38 38) u102 102),Z1391,Z1391⟩,⟨Z2407,(R (R Z5745 u38 38) u102 102),Z2407,Z2407⟩,⟨Z3246,Z6851,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R Z7118 u28 28),(R u65 Z70 65)⟩,⟨Z907,Z4742,Z907,Z907⟩,⟨(R u65 Z1692 65),Z5395,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),Z5858,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3722,(R Z7414 u80 80),(R u71 Z330 71)⟩,⟨Z1108,Z4897,Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z5507,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2836,(R Z6330 u80 80),Z2836,Z2836⟩⟩,⟨⟨Z499,Z3967,Z7712,Z499⟩,⟨(R u57 Z1245 57),(R Z5020 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2217 108),(R Z5685 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z2962 121),(R Z6738 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4483 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1437 84),Z5286,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2435,(R Z5763 u106 106),Z2435,Z2435⟩,⟨(R u126 Z3304 126),Z6888,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3355,(R Z6933 u80 80),(R u1 Z7 1)⟩,⟨Z775,(R (R Z4530 u38 38) u102 102),Z775,Z775⟩,⟨Z1572,Z5319,Z1572,Z1572⟩,⟨Z2488,(R Z5785 u106 106),Z2488,Z2488⟩⟩,⟨⟨(R u84 Z184 84),Z3570,Z7175,(R u84 Z184 84)⟩,⟨(R u84 Z998 84),Z4793,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5450 u100 100),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6002,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3803,(R Z7465 u80 80),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z4947,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,(R Z5610 u106 106),Z2038,Z2038⟩,⟨Z2864,Z6446,Z2864,Z2864⟩⟩,⟨⟨Z551,(R (R Z4079 u38 38) u102 102),Z7811,Z551⟩,⟨(R Z1336 u94 94),(R (R Z5197 u38 38) u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),(R (R (R Z5716 u38 38) u102 102) u106 106),(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,⟨(R u121 Z3055 121),(R Z6788 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,(R Z6992 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4594,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u93 Z1594 93),(R Z5360 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2547 121),Z5817,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z3632,Z7241,Z287⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4839 u100 100) u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1814 u100 100),(R Z5467 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2752,Z6114,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z428 65),Z3837,Z7558,(R u65 Z428 65)⟩,⟨Z1196,Z4985,Z1196,Z1196⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u116 Z2905 116),(R Z6566 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4271 u38 38) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1372,(R (R (R Z5247 u38 38) u100 100) u102 102),Z1372,Z1372⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5733 u38 38) u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u126 Z3200 126),Z6831,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R Z7074 u80 80),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),Z4679,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5377 u106 106),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2611,Z5843,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z317 7),Z3691,(R Z7294 u80 80),(R u7 Z317 7)⟩,⟨Z1072,(R Z4865 u106 106),Z1072,Z1072⟩,⟨Z1897,Z5487,Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6206,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z478,Z3882,(R Z7633 u28 28),Z478⟩,⟨(R u84 Z1221 84),(R (R Z5008 u38 38) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2143 46),(R (R (R Z5659 u38 38) u100 100) u102 102),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z2945 57),Z6706,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,(R Z4423 u100 100),Z663,Z663⟩,⟨(R u84 Z1422 84),(R Z5269 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2420,(R (R Z5749 u38 38) u102 102),Z2420,Z2420⟩,⟨(R Z3258 u125 125),Z6860,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3519,(R Z7129 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z4748,Z915,Z915⟩,⟨(R u65 Z1700 65),Z5400,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),Z5866,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z334,Z3754,(R Z7427 u80 80),Z334⟩,⟨Z1118,Z4921,Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z5590 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2840,Z6358,Z2840,Z2840⟩⟩,⟨⟨Z515,(R (R Z4006 u38 38) u102 102),(R Z7736 u28 28),Z515⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5034,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u108 Z2222 108),(R Z5696 u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6743,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4503 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1484 93),Z5290,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2440,(R Z5767 u106 106),Z2440,Z2440⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,(R Z6940 u80 80),(R u1 Z14 1)⟩,⟨Z781,(R (R Z4542 u38 38) u102 102),Z781,Z781⟩,⟨(R u93 Z1580 93),(R Z5340 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2509 57),Z5791,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3579,(R Z7189 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z4798,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1770,(R (R Z5455 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6026,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3818,(R Z7471 u80 80),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z4953,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2052 u38 38),(R Z5614 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2872,Z6498,Z2872,Z2872⟩⟩,⟨⟨Z574,Z4095,Z574,Z574⟩,⟨(R Z1340 u94 94),(R Z5210 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),(R (R Z5720 u38 38) u102 102),(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,⟨(R u121 Z3059 121),Z6799,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,(R Z7000 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4622,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1604,(R (R Z5365 u38 38) u102 102),Z1604,Z1604⟩,⟨Z2556,Z5823,Z2556,Z2556⟩⟩,⟨⟨(R Z296 u102 102),Z3645,(R Z7250 u28 28),(R Z296 u102 102)⟩,⟨Z1023,(R (R Z4851 u38 38) u102 102),Z1023,Z1023⟩,⟨Z1819,(R Z5471 u106 106),Z1819,Z1819⟩,⟨Z2761,Z6134,Z2761,Z2761⟩⟩,⟨⟨Z440,Z3858,(R Z7588 u28 28),Z440⟩,⟨(R Z1203 u20 20),(R (R (R Z4991 u38 38) u100 100) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2097 57),Z5644,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 Z2910 116),Z6606,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u93 Z631 93),Z4286,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1377,(R Z5253 u100 100),Z1377,Z1377⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5737 u38 38) u102 102),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3211,(R Z6840 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3472,Z7088,(R u65 Z62 65)⟩,⟨(R u84 Z894 84),Z4697,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1666 1),(R Z5381 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,Z5848,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),Z3703,(R Z7322 u28 28),(R u71 Z321 71)⟩,⟨Z1082,Z4873,Z1082,Z1082⟩,⟨(R Z1920 u102 102),Z5495,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2827,Z6242,Z2827,Z2827⟩⟩,⟨⟨(R Z488 u106 106),Z3886,Z7667,(R Z488 u106 106)⟩,⟨(R u84 Z1225 84),(R Z5012 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2200,(R (R Z5667 u100 100) u106 106),Z2200,Z2200⟩,⟨(R u121 Z2949 121),Z6724,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z683,(R Z4431 u106 106),Z683,Z683⟩,⟨Z1427,(R Z5273 u106 106),Z1427,Z1427⟩,⟨Z2427,(R Z5753 u106 106),Z2427,Z2427⟩,⟨(R Z3263 u125 125),Z6868,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3528,(R Z7136 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R (R Z4773 u38 38) u102 102),Z935,Z935⟩,⟨Z1706,Z5407,Z1706,Z1706⟩,⟨Z2651,Z5871,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),Z3775,(R (R Z7444 u28 28) u80 80),(R u7 Z338 7)⟩,⟨(R Z1126 u94 94),(R Z4927 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),(R Z5595 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2849,Z6374,Z2849,Z2849⟩⟩,⟨⟨Z523,Z4014,(R Z7747 u28 28),Z523⟩,⟨(R u121 Z1276 121),Z5044,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R Z5702 u100 100),Z2226,Z2226⟩,⟨(R u57 Z3020 57),(R Z6754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4511 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5297,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2449,(R Z5772 u106 106),Z2449,Z2449⟩,⟨Z3323,Z6896,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z6958,(R u1 Z18 1)⟩,⟨Z811,(R (R Z4549 u38 38) u102 102),Z811,Z811⟩,⟨Z1584,Z5346,Z1584,Z1584⟩,⟨(R u57 Z2521 57),Z5800,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3613,(R Z7195 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4807,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1787,(R (R Z5459 u38 38) u102 102),Z1787,Z1787⟩,⟨(R (R Z2740 u54 54) u61 61),Z6050,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),Z3826,(R Z7523 u28 28),(R u1 Z401 1)⟩,⟨(R u71 Z1171 71),Z4960,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,Z5625,Z2064,Z2064⟩,⟨Z2876,Z6514,Z2876,Z2876⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4210 u38 38) u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1361,Z5215,Z1361,Z1361⟩,⟨Z2306,(R (R Z5725 u38 38) u102 102),Z2306,Z2306⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6810,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R Z7043 u28 28),(R u65 Z34 65)⟩,⟨Z864,Z4632,Z864,Z864⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5369 u38 38) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5827,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3656,Z7258,(R u7 Z304 7)⟩,⟨(R Z1049 u29 29),(R (R Z4856 u38 38) u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5475,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2769 u125 125),Z6158,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z456,Z3862,(R Z7592 u28 28),Z456⟩,⟨(R u84 Z1209 84),(R Z4999 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2105,Z5650,Z2105,Z2105⟩,⟨(R u116 Z2917 116),Z6630,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4323 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1386,(R (R Z5259 u38 38) u102 102),Z1386,Z1386⟩,⟨Z2401,(R (R Z5741 u38 38) u102 102),Z2401,Z2401⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z7100,(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z4736,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1675 1),Z5391,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),Z5853,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3715,Z7378,(R u71 Z326 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4890,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,Z5502,Z1977,Z1977⟩,⟨Z2831,(R Z6306 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z492 u106 106),(R Z3927 u100 100),Z7698,(R Z492 u106 106)⟩,⟨Z1232,(R Z5016 u106 106),Z1232,Z1232⟩,⟨(R Z2212 u44 44),(R (R Z5671 u100 100) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2955 121),(R Z6733 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4470 u38 38) u100 100) u102 102),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1432,Z5277,Z1432,Z1432⟩,⟨Z2431,(R Z5758 u106 106),Z2431,Z2431⟩,⟨(R u126 Z3294 126),Z6884,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z7147,Z141⟩,⟨(R Z942 u20 20),Z4780,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1720,Z5416,Z1720,Z1720⟩,⟨Z2657,Z5962,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z3782,(R (R Z7448 u28 28) u80 80),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z4936,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R (R Z5600 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2853,Z6406,Z2853,Z2853⟩⟩,⟨⟨Z540,Z4038,(R Z7753 u28 28),Z540⟩,⟨Z1288,Z5050,Z1288,Z1288⟩,⟨Z2234,(R (R (R Z5708 u38 38) u102 102) u106 106),Z2234,Z2234⟩,⟨(R u57 Z3030 57),(R Z6769 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4516 u38 38) u102 102) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5307,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2453,(R Z5776 u106 106),Z2453,Z2453⟩,⟨Z3333,Z6904,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z6917 u80 80),(R u1 Z4 1)⟩,⟨Z771,(R (R Z4527 u38 38) u102 102),Z771,Z771⟩,⟨Z1562,(R Z5315 u100 100),Z1562,Z1562⟩,⟨(R u46 Z2469 46),(R Z5782 u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z164 u20 20),Z3564,Z7164,(R Z164 u20 20)⟩,⟨(R u84 Z948 84),(R (R Z4788 u38 38) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z5443 u38 38) u100 100) u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u116 Z2694 116),(R Z5990 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3789,(R Z7460 u80 80),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z4942 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R (R Z5606 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2860,Z6426,Z2860,Z2860⟩⟩,⟨⟨Z546,Z4072,Z7777,Z546⟩,⟨Z1317,Z5055,Z1317,Z1317⟩,⟨(R u108 Z2278 108),(R (R (R Z5713 u38 38) u102 102) u106 106),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u121 Z3045 121),(R Z6784 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3388,Z6975,(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z4579 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u93 Z1590 93),(R (R Z5353 u100 100) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2541 121),Z5813,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3619,Z7220,(R Z270 u38 38)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4832,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1802,(R Z5464 u106 106),Z1802,Z1802⟩,⟨Z2746,Z6098,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z422 65),Z3832,Z7546,(R u65 Z422 65)⟩,⟨Z1184,(R (R Z4980 u38 38) u102 102),Z1184,Z1184⟩,⟨(R Z2080 u102 102),Z5630,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6546 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z599,Z4222,Z599,Z599⟩,⟨(R Z1366 u28 28),Z5239,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5730 u38 38) u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6822,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3446,(R Z7058 u28 28),(R u1 Z39 1)⟩,⟨Z882,Z4662,Z882,Z882⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5374 u106 106),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2598 116),Z5835,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3670,Z7273,(R u7 Z314 7)⟩,⟨(R u93 Z1060 93),(R Z4862 u106 106),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1893 u38 38),Z5484,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2807 126),Z6190,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z469,Z3875,Z7609,Z469⟩,⟨Z1217,(R (R Z5005 u38 38) u102 102),Z1217,Z1217⟩,⟨(R u121 Z2128 121),(R (R (R Z5656 u38 38) u100 100) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2928,Z6662,Z2928,Z2928⟩⟩,⟨⟨Z654,Z4342,Z654,Z654⟩,⟨Z1392,(R (R Z5266 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2413,(R (R Z5746 u38 38) u102 102),Z2413,Z2413⟩,⟨Z3255,Z6856,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,Z7120,(R u65 Z71 65)⟩,⟨Z908,Z4745,Z908,Z908⟩,⟨(R u65 Z1694 65),Z5396,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),Z5859,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3743,(R Z7415 u80 80),(R u71 Z331 71)⟩,⟨Z1112,Z4899,Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z5508,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2837,(R Z6338 u80 80),Z2837,Z2837⟩⟩,⟨⟨Z500,Z3998,Z7713,Z500⟩,⟨(R u57 Z1250 57),Z5026,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2219 108),(R Z5693 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z2963 121),Z6739,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4486 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1438 84),Z5287,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2437,(R Z5764 u106 106),Z2437,Z2437⟩,⟨(R u126 Z3305 126),Z6889,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R (R Z6936 u28 28) u80 80),(R u1 Z11 1)⟩,⟨Z777,(R (R Z4531 u38 38) u102 102),Z777,Z777⟩,⟨(R Z1574 u29 29),Z5320,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u108 Z2497 108),(R Z5786 u106 106),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R Z189 u100 100),Z3572,(R Z7178 u28 28),(R Z189 u100 100)⟩,⟨(R u84 Z999 84),Z4794,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5451 u100 100),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6006,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R Z386 u80 80),Z3805,(R Z7467 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1149 7),Z4949,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z5611 u106 106),Z2047,Z2047⟩,⟨Z2865,Z6466,Z2865,Z2865⟩⟩,⟨⟨Z557,(R Z4083 u106 106),Z557,Z557⟩,⟨(R Z1337 u94 94),(R Z5198 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5717 u38 38) u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u121 Z3056 121),(R Z6790 u80 80),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R Z6993 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4602,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u93 Z1595 93),(R Z5362 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2548 121),Z5818,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z290,Z3635,Z7243,Z290⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4841 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1815 u100 100),(R Z5468 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,Z6118,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z430 65),Z3839,(R Z7568 u28 28),(R u65 Z430 65)⟩,⟨Z1197,Z4986,Z1197,Z1197⟩,⟨(R u57 Z2086 57),Z5639,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2907,Z6570,Z2907,Z2907⟩⟩,⟨⟨Z626,(R Z4274 u106 106),Z626,Z626⟩,⟨Z1373,(R (R Z5248 u100 100) u106 106),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5734 u38 38) u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u126 Z3201 126),Z6832,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3469,(R Z7075 u80 80),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),Z4683,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5378 u106 106),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2613,Z5844,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z3692,(R (R Z7297 u28 28) u80 80),(R u71 Z318 71)⟩,⟨Z1076,(R Z4866 u106 106),Z1076,Z1076⟩,⟨Z1911,Z5488,Z1911,Z1911⟩,⟨(R Z2821 u102 102),Z6214,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z480,Z3883,Z7636,Z480⟩,⟨Z1222,(R (R Z5009 u38 38) u102 102),Z1222,Z1222⟩,⟨(R u46 Z2154 46),(R (R (R Z5660 u38 38) u100 100) u102 102),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2946 57),Z6713,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4426 u38 38) u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1423,(R Z5270 u106 106),Z1423,Z1423⟩,⟨Z2423,(R (R Z5750 u38 38) u102 102),Z2423,Z2423⟩,⟨(R Z3259 u125 125),Z6862,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3521,(R Z7130 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z4749,Z917,Z917⟩,⟨(R u65 Z1701 65),Z5401,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),Z5868,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3756,(R (R Z7434 u28 28) u80 80),(R u7 Z335 7)⟩,⟨Z1121,Z4922,Z1121,Z1121⟩,⟨(R u7 Z1996 7),(R Z5592 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2843,(R Z6362 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z518,(R (R Z4007 u38 38) u102 102),(R Z7741 u28 28),Z518⟩,⟨(R u121 Z1270 121),Z5035,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2223 108),(R Z5698 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6745,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4506 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1485 93),Z5291,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2443,(R Z5769 u106 106),Z2443,Z2443⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R Z6941 u80 80),(R u1 Z15 1)⟩,⟨Z782,(R (R Z4543 u38 38) u102 102),Z782,Z782⟩,⟨(R u93 Z1581 93),(R (R Z5341 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2512 57),Z5793,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3609,(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4802 u38 38) u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1773,(R (R Z5456 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6030,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u1 Z395 1),Z3823,(R Z7491 u28 28),(R u1 Z395 1)⟩,⟨(R u71 Z1165 71),(R (R Z4955 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u38 38),(R Z5616 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2873,Z6502,Z2873,Z2873⟩⟩,⟨⟨Z575,Z4104,Z575,Z575⟩,⟨Z1341,(R (R Z5211 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2295,(R (R Z5721 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u121 Z3060 121),Z6801,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7002,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z4625,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1606,(R (R Z5366 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2560,Z5824,Z2560,Z2560⟩⟩,⟨⟨(R Z297 u102 102),Z3647,(R Z7252 u28 28),(R Z297 u102 102)⟩,⟨Z1027,(R (R Z4853 u38 38) u102 102),Z1027,Z1027⟩,⟨Z1822,(R Z5472 u106 106),Z1822,Z1822⟩,⟨Z2764,Z6138,Z2764,Z2764⟩⟩,⟨⟨Z446,Z3859,(R Z7589 u28 28),Z446⟩,⟨(R Z1205 u20 20),(R (R Z4992 u100 100) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2099 57),Z5645,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z2911 116),Z6610,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z632,Z4289,Z632,Z632⟩,⟨Z1379,(R Z5256 u100 100),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5738 u38 38) u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3231,(R Z6841 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3475,Z7090,(R u65 Z63 65)⟩,⟨Z899,Z4711,Z899,Z899⟩,⟨(R u1 Z1668 1),Z5382,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,Z5849,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z3708,(R Z7355 u28 28),(R u71 Z322 71)⟩,⟨Z1088,Z4875,Z1088,Z1088⟩,⟨(R Z1921 u102 102),Z5496,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2828,Z6250,Z2828,Z2828⟩⟩,⟨⟨(R Z489 u106 106),Z3895,Z7668,(R Z489 u106 106)⟩,⟨(R u84 Z1226 84),(R Z5013 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2204,(R (R Z5668 u100 100) u106 106),Z2204,Z2204⟩,⟨(R u121 Z2951 121),Z6726,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4442,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u84 Z1428 84),(R Z5274 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2428,(R Z5754 u106 106),Z2428,Z2428⟩,⟨(R u126 Z3291 126),Z6869,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3530,Z7138,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),(R Z4774 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1712,Z5409,Z1712,Z1712⟩,⟨Z2652,Z5872,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),Z3776,(R (R Z7445 u28 28) u80 80),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),Z4928,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5597 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2850,Z6382,Z2850,Z2850⟩⟩,⟨⟨Z525,Z4022,(R Z7748 u28 28),Z525⟩,⟨(R u121 Z1277 121),Z5046,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z5704 u100 100),Z2230,Z2230⟩,⟨(R u57 Z3021 57),Z6756,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4513 u38 38) u102 102) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5299,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2450,(R Z5773 u106 106),Z2450,Z2450⟩,⟨Z3325,Z6898,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R Z6961 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z4551 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1585,Z5347,Z1585,Z1585⟩,⟨(R u57 Z2524 57),Z5803,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3614,(R Z7197 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),Z4811,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,(R (R Z5460 u38 38) u102 102),Z1788,Z1788⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6062 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z3827,(R Z7524 u28 28),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),Z4963,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,Z5626,Z2076,Z2076⟩,⟨Z2877,Z6522,Z2877,Z2877⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4211 u38 38) u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1362 u28 28),Z5220,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,(R (R Z5726 u38 38) u102 102),Z2310,Z2310⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6811,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z7045,Z35⟩,⟨Z869,Z4640,Z869,Z869⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5370 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5829,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3658,Z7265,(R u7 Z305 7)⟩,⟨(R u93 Z1051 93),(R (R Z4857 u38 38) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5478,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2770 u125 125),Z6166,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z459,Z3863,(R Z7594 u28 28),Z459⟩,⟨Z1210,(R Z5001 u100 100),Z1210,Z1210⟩,⟨(R u121 Z2121 121),Z5651,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2920,Z6634,Z2920,Z2920⟩⟩,⟨⟨(R u93 Z644 93),(R Z4330 u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1388,(R (R Z5260 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2402,(R (R Z5742 u38 38) u102 102),Z2402,Z2402⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6847 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z7102,(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z4738,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1677 1),Z5392,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2637 u52 52),Z5854,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3716,(R (R Z7401 u28 28) u80 80),(R u71 Z327 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4891,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5504,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2832,(R (R Z6310 u28 28) u80 80),Z2832,Z2832⟩⟩,⟨⟨Z493,(R (R Z3931 u38 38) u102 102),Z7705,Z493⟩,⟨Z1235,(R Z5017 u106 106),Z1235,Z1235⟩,⟨(R Z2213 u44 44),(R Z5675 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z2956 121),Z6734,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z4471 u38 38) u100 100) u102 102),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1433,Z5278,Z1433,Z1433⟩,⟨Z2432,(R Z5759 u106 106),Z2432,Z2432⟩,⟨(R u126 Z3301 126),Z6885,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨Z156,Z3547,Z7149,Z156⟩,⟨Z943,Z4782,Z943,Z943⟩,⟨Z1726,(R (R Z5432 u38 38) u102 102),Z1726,Z1726⟩,⟨Z2658,(R Z5970 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z3783,(R (R Z7450 u28 28) u80 80),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z4937,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R (R Z5601 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2854,(R Z6410 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z541,Z4042,(R Z7754 u28 28),Z541⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5051,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2235,(R (R (R Z5709 u38 38) u102 102) u106 106),Z2235,Z2235⟩,⟨(R u57 Z3031 57),Z6771,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4518 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,Z5309,Z1553,Z1553⟩,⟨Z2454,(R Z5777 u106 106),Z2454,Z2454⟩,⟨Z3335,Z6908,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z6922 u28 28),(R u1 Z5 1)⟩,⟨Z772,(R (R Z4528 u38 38) u102 102),Z772,Z772⟩,⟨Z1563,(R (R Z5316 u38 38) u102 102),Z1563,Z1563⟩,⟨(R u108 Z2485 108),(R Z5783 u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R Z166 u20 20),Z3566,Z7166,(R Z166 u20 20)⟩,⟨(R u84 Z952 84),(R Z4789 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5448 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5994,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3792,(R Z7461 u80 80),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z4944,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R (R Z5607 u38 38) u102 102),Z2035,Z2035⟩,⟨Z2862,Z6430,Z2862,Z2862⟩⟩,⟨⟨Z547,(R Z4075 u100 100),Z7798,Z547⟩,⟨Z1322,Z5056,Z1322,Z1322⟩,⟨(R u108 Z2287 108),(R (R (R Z5714 u38 38) u102 102) u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u121 Z3047 121),(R Z6785 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3390,(R Z6982 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),(R Z4582 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u93 Z1591 93),(R Z5355 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2542 121),Z5815,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z271 u38 38),Z3620,Z7222,(R Z271 u38 38)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4834,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1805,(R Z5465 u106 106),Z1805,Z1805⟩,⟨Z2748,Z6102,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z424 65),Z3833,Z7547,(R u65 Z424 65)⟩,⟨Z1186,(R Z4981 u106 106),Z1186,Z1186⟩,⟨(R Z2081 u100 100),Z5631,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6550 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),Z4239,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1368,Z5243,Z1368,Z1368⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5731 u38 38) u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u108 Z3116 108),Z6824,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3449,Z7061,(R u1 Z40 1)⟩,⟨Z883,Z4666,Z883,Z883⟩,⟨(R Z1654 u94 94),(R Z5375 u106 106),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2599 116),Z5836,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3689,Z7275,(R u7 Z315 7)⟩,⟨(R u93 Z1064 93),(R Z4863 u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1894 u38 38),Z5485,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2809 126),(R Z6194 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z472,Z3880,Z7612,Z472⟩,⟨(R u84 Z1219 84),(R (R Z5006 u38 38) u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2131 u106 106),(R (R (R Z5657 u38 38) u100 100) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2939 57),Z6670,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u46 Z656 46),Z4359,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1393,(R (R Z5267 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2415,(R (R Z5747 u38 38) u102 102),Z2415,Z2415⟩,⟨Z3256,Z6857,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z87,Z3506,Z7123,Z87⟩,⟨Z909,Z4746,Z909,Z909⟩,⟨(R u65 Z1695 65),Z5398,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),Z5861,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3750,(R Z7416 u80 80),(R u71 Z332 71)⟩,⟨Z1114,Z4901,Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R (R (R Z5587 u38 38) u100 100) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,(R Z6346 u80 80),Z2838,Z2838⟩⟩,⟨⟨Z503,(R Z4002 u100 100),(R Z7733 u28 28),Z503⟩,⟨(R u57 Z1251 57),Z5029,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2220 108),(R Z5694 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6740,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4497 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1440 84),Z5288,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2438,(R Z5765 u106 106),Z2438,Z2438⟩,⟨(R u126 Z3306 126),Z6890,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R Z6937 u80 80),(R u1 Z12 1)⟩,⟨Z779,(R (R Z4535 u38 38) u102 102),Z779,Z779⟩,⟨Z1578,Z5321,Z1578,Z1578⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z5787 u106 106),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3574,Z7179,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4796,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1765,(R Z5453 u100 100),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6010,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z387,Z3806,(R Z7468 u80 80),Z387⟩,⟨(R u71 Z1158 71),Z4950,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R Z5612 u106 106),Z2048,Z2048⟩,⟨Z2866,Z6482,Z2866,Z2866⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4091,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1338,Z5200,Z1338,Z1338⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),(R (R Z5718 u38 38) u102 102),(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u121 Z3057 121),(R Z6796 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,(R Z6994 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1597,(R (R (R Z5363 u38 38) u102 102) u106 106),Z1597,Z1597⟩,⟨(R u121 Z2550 121),Z5820,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z294,Z3642,(R Z7248 u28 28),Z294⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4848 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1816 u100 100),(R Z5469 u106 106),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2757,Z6126,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),Z3840,(R Z7578 u28 28),(R u65 Z431 65)⟩,⟨Z1198,Z4987,Z1198,Z1198⟩,⟨(R u57 Z2089 57),Z5640,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,Z6574,Z2908,Z2908⟩⟩,⟨⟨(R u93 Z628 93),(R Z4275 u106 106),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1374,(R Z5250 u100 100),Z1374,Z1374⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5735 u38 38) u102 102),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u126 Z3204 126),Z6834,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3470,(R Z7077 u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z891 84),Z4686,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1659,(R Z5379 u106 106),Z1659,Z1659⟩,⟨Z2625,Z5846,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z319 71),Z3694,(R Z7298 u80 80),(R u71 Z319 71)⟩,⟨Z1077,(R Z4867 u106 106),Z1077,Z1077⟩,⟨Z1914,Z5490,Z1914,Z1914⟩,⟨Z2825,Z6222,Z2825,Z2825⟩⟩,⟨⟨Z483,Z3884,(R Z7644 u28 28),Z483⟩,⟨Z1223,(R (R Z5010 u38 38) u102 102),Z1223,Z1223⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R (R Z5661 u38 38) u100 100) u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z2947 57),(R Z6721 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4427 u38 38) u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1425 84),(R Z5271 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2425,(R (R Z5751 u38 38) u102 102),Z2425,Z2425⟩,⟨(R Z3260 u125 125),Z6864,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3522,(R Z7132 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4750,Z928,Z928⟩,⟨(R u65 Z1703 65),Z5402,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2648 116),Z5869,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3757,(R Z7436 u80 80),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R Z4925 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5593 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2847,Z6366,Z2847,Z2847⟩⟩,⟨⟨Z519,(R Z4010 u106 106),(R Z7743 u28 28),Z519⟩,⟨(R u121 Z1271 121),Z5037,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2224 108),(R Z5699 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3018,Z6747,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z722 7),(R Z4509 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1487 93),Z5294,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2444,(R Z5770 u106 106),Z2444,Z2444⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R Z6945 u80 80),(R u1 Z16 1)⟩,⟨Z783,(R (R Z4546 u38 38) u102 102),Z783,Z783⟩,⟨(R u93 Z1582 93),(R Z5342 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2515 57),Z5794,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3610,(R Z7193 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4803 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1779,(R (R Z5457 u38 38) u102 102),Z1779,Z1779⟩,⟨Z2719,(R Z6042 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z396 1),Z3824,(R Z7502 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),(R Z4956 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2054 u38 38),Z5617,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2874,Z6506,Z2874,Z2874⟩⟩,⟨⟨(R u108 Z576 108),Z4112,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1355,(R Z5212 u106 106),Z1355,Z1355⟩,⟨(R u46 Z2297 46),(R (R Z5722 u38 38) u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3069,(R Z6808 u28 28),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,Z7016,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z4628,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1614,(R (R Z5367 u38 38) u102 102),Z1614,Z1614⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5825,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z298 u102 102),Z3649,(R Z7254 u28 28),(R Z298 u102 102)⟩,⟨(R Z1044 u29 29),(R (R Z4854 u38 38) u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1825,Z5473,Z1825,Z1825⟩,⟨(R Z2766 u125 125),Z6142,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z452,Z3860,(R Z7590 u28 28),Z452⟩,⟨Z1206,(R Z4997 u100 100),Z1206,Z1206⟩,⟨(R u57 Z2100 57),Z5646,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2914,Z6618,Z2914,Z2914⟩⟩,⟨⟨(R u93 Z635 93),Z4303,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1384,(R Z5257 u100 100),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5739 u38 38) u102 102),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6842 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R Z7097 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),Z4719,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),Z5384,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,Z5851,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z324 71),Z3712,(R Z7357 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4885,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1922 u102 102),Z5498,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2829,(R Z6294 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R Z490 u106 106),Z3915,(R Z7689 u28 28),(R Z490 u106 106)⟩,⟨(R u84 Z1227 84),(R Z5014 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,(R (R Z5669 u100 100) u106 106),Z2207,Z2207⟩,⟨(R u121 Z2952 121),Z6731,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4449,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1429 84),(R Z5275 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2429,(R Z5755 u106 106),Z2429,Z2429⟩,⟨(R u126 Z3292 126),Z6875,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3534,Z7140,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),Z4776,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1714,Z5411,Z1714,Z1714⟩,⟨Z2655,Z5954,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),Z3778,(R (R Z7446 u28 28) u80 80),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),Z4932,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),(R (R (R Z5598 u38 38) u102 102) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2851,Z6390,Z2851,Z2851⟩⟩,⟨⟨Z529,Z4025,(R Z7749 u28 28),Z529⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5047,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2232,(R Z5706 u100 100),Z2232,Z2232⟩,⟨(R u57 Z3022 57),Z6757,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4514 u38 38) u102 102) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5302,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2451,(R Z5774 u106 106),Z2451,Z2451⟩,⟨Z3326,Z6900,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,Z6964,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4562 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1586,Z5348,Z1586,Z1586⟩,⟨(R u57 Z2525 57),Z5804,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z247,Z3615,Z7208,Z247⟩,⟨(R u84 Z1008 84),(R (R Z4827 u38 38) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1789,(R (R Z5461 u38 38) u102 102),Z1789,Z1789⟩,⟨(R (R Z2743 u54 54) u61 61),Z6070,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z3828,(R Z7526 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z4964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5627,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2878,Z6530,Z2878,Z2878⟩⟩,⟨⟨(R u108 Z588 108),(R Z4213 u106 106),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1363 u28 28),Z5221,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R (R Z5727 u38 38) u102 102),Z2332,Z2332⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6813,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,Z7046,(R u1 Z36 1)⟩,⟨Z871,Z4646,Z871,Z871⟩,⟨Z1637,(R (R Z5371 u38 38) u102 102),Z1637,Z1637⟩,⟨(R u116 Z2587 116),Z5831,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3661,Z7267,(R u7 Z306 7)⟩,⟨(R u93 Z1054 93),(R (R Z4858 u38 38) u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5480,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2771 u125 125),(R Z6174 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z460,Z3864,(R Z7596 u28 28),Z460⟩,⟨Z1212,(R (R (R Z5002 u38 38) u102 102) u106 106),Z1212,Z1212⟩,⟨(R u121 Z2123 121),(R (R (R (R Z5653 u38 38) u100 100) u102 102) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z2921 116),Z6642,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z647,(R Z4332 u106 106),Z647,Z647⟩,⟨Z1389,(R (R Z5261 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2404,(R (R Z5743 u38 38) u102 102),Z2404,Z2404⟩,⟨Z3242,Z6848,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z7106,(R u65 Z68 65)⟩,⟨(R u84 Z905 84),(R Z4739 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1680,Z5393,Z1680,Z1680⟩,⟨(R Z2638 u52 52),Z5856,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z3718,(R Z7404 u80 80),(R u71 Z328 71)⟩,⟨Z1103,Z4893,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5505,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2833,(R Z6318 u80 80),Z2833,Z2833⟩⟩,⟨⟨Z496,Z3939,Z7707,Z496⟩,⟨(R u57 Z1239 57),(R Z5018 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2214 u44 44),(R Z5682 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z2957 121),Z6735,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z705,(R (R Z4474 u100 100) u106 106),Z705,Z705⟩,⟨(R u84 Z1434 84),Z5279,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2433,(R Z5760 u106 106),Z2433,Z2433⟩,⟨(R u126 Z3302 126),(R Z6886 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z159,Z3548,Z7152,Z159⟩,⟨(R u84 Z944 84),Z4783,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1732,(R Z5433 u106 106),Z1732,Z1732⟩,⟨Z2659,Z5974,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),Z3784,(R (R Z7452 u28 28) u80 80),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z4939,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R (R Z5602 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2855,Z6414,Z2855,Z2855⟩⟩,⟨⟨Z543,Z4046,(R Z7760 u28 28),Z543⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5052,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2241,(R (R (R Z5710 u38 38) u102 102) u106 106),Z2241,Z2241⟩,⟨(R u57 Z3032 57),Z6772,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4521 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1558,Z5310,Z1558,Z1558⟩,⟨(R u46 Z2456 46),(R Z5778 u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3337,Z6910,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,Z6925,(R u1 Z6 1)⟩,⟨Z774,(R (R Z4529 u38 38) u102 102),Z774,Z774⟩,⟨Z1571,(R Z5317 u106 106),Z1571,Z1571⟩,⟨(R u108 Z2486 108),(R Z5784 u106 106),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3568,(R Z7173 u80 80),(R u84 Z181 84)⟩,⟨Z969,Z4790,Z969,Z969⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5449 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2697 116),Z5998,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3801,(R Z7463 u80 80),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z4946,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2036,(R Z5609 u106 106),Z2036,Z2036⟩,⟨Z2863,Z6438,Z2863,Z2863⟩⟩,⟨⟨Z548,(R (R Z4077 u38 38) u102 102),Z7809,Z548⟩,⟨Z1328,(R Z5196 u100 100),Z1328,Z1328⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R (R Z5715 u38 38) u102 102) u106 106),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u121 Z3048 121),(R Z6786 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3413,Z6985,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4586 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u93 Z1592 93),(R Z5358 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2544 121),Z5816,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z285,Z3627,(R Z7238 u28 28),Z285⟩,⟨(R u84 Z1013 84),(R (R (R Z4838 u38 38) u100 100) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1813 u100 100),(R Z5466 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2749,(R Z6110 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z427 65),Z3835,Z7549,(R u65 Z427 65)⟩,⟨Z1191,Z4983,Z1191,Z1191⟩,⟨(R (R Z2082 u100 100) u102 102),Z5634,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6558 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4269 u38 38) u102 102),Z621,Z621⟩,⟨Z1370,Z5246,Z1370,Z1370⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5732 u38 38) u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6829 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R (R Z7072 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z884,Z4670,Z884,Z884⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5376 u106 106),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2602 116),Z5837,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3690,Z7284,(R u7 Z316 7)⟩,⟨(R u93 Z1067 93),(R Z4864 u106 106),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1895 u38 38),Z5486,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z2813 126),Z6202,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z477,Z3881,Z7613,Z477⟩,⟨(R u84 Z1220 84),(R (R Z5007 u38 38) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2141 46),(R (R (R Z5658 u38 38) u100 100) u102 102),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2941 57),Z6678,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z657,(R Z4421 u100 100),Z657,Z657⟩,⟨Z1421,(R Z5268 u106 106),Z1421,Z1421⟩,⟨Z2418,(R (R Z5748 u38 38) u102 102),Z2418,Z2418⟩,⟨Z3257,Z6858,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z7128 u28 28),Z88⟩,⟨Z910,Z4747,Z910,Z910⟩,⟨(R u65 Z1698 65),Z5399,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),Z5864,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3753,(R Z7418 u80 80),(R u71 Z333 71)⟩,⟨Z1115,Z4902,Z1115,Z1115⟩,⟨(R u7 Z1993 7),(R (R Z5588 u100 100) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z6350,Z2839,Z2839⟩⟩,⟨⟨Z514,(R Z4003 u100 100),(R Z7734 u28 28),Z514⟩,⟨(R u121 Z1265 121),Z5030,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2221 108),(R Z5695 u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6741,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4501 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1443,Z5289,Z1443,Z1443⟩,⟨Z2439,(R Z5766 u106 106),Z2439,Z2439⟩,⟨Z3315,(R Z6891 u28 28),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3372,(R Z6939 u80 80),(R u1 Z13 1)⟩,⟨Z780,(R (R Z4539 u38 38) u102 102),Z780,Z780⟩,⟨(R Z1579 u29 29),Z5326,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2507,(R Z5788 u106 106),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3575,Z7181,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z4797,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1768,(R (R (R Z5454 u38 38) u102 102) u106 106),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6018,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3809,(R Z7469 u80 80),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z4951,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2049,(R Z5613 u106 106),Z2049,Z2049⟩,⟨Z2868,(R Z6494 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4094,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1339 u94 94),Z5207,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5719 u38 38) u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u121 Z3058 121),Z6798,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,(R Z6996 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4621,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1598,(R (R Z5364 u38 38) u102 102),Z1598,Z1598⟩,⟨(R u121 Z2551 121),Z5821,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3644,(R Z7249 u28 28),(R Z295 u102 102)⟩,⟨(R u84 Z1017 84),(R (R (R Z4849 u38 38) u102 102) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1817,(R Z5470 u106 106),Z1817,Z1817⟩,⟨Z2758,(R Z6130 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z436,Z3854,Z7585,Z436⟩,⟨Z1202,Z4990,Z1202,Z1202⟩,⟨(R u57 Z2095 57),Z5642,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2909 116),Z6602,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z629,Z4284,Z629,Z629⟩,⟨Z1375,(R Z5252 u100 100),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5736 u38 38) u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z6839 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3471,(R Z7085 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),Z4691,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1663 1),(R Z5380 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z5847,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z320 71),Z3696,(R Z7300 u80 80),(R u71 Z320 71)⟩,⟨Z1079,Z4870,Z1079,Z1079⟩,⟨(R Z1919 u102 102),Z5492,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2826,Z6230,Z2826,Z2826⟩⟩,⟨⟨Z487,Z3885,(R Z7645 u28 28),Z487⟩,⟨Z1224,(R (R Z5011 u38 38) u102 102),Z1224,Z1224⟩,⟨Z2189,(R (R (R Z5662 u38 38) u100 100) u102 102),Z2189,Z2189⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6723,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4429 u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1426,(R Z5272 u106 106),Z1426,Z1426⟩,⟨Z2426,(R (R Z5752 u38 38) u102 102),Z2426,Z2426⟩,⟨(R Z3261 u125 125),Z6866,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3524,(R Z7134 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,Z4768,Z932,Z932⟩,⟨(R u65 Z1704 65),Z5405,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),Z5870,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3763,(R Z7437 u80 80),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),(R (R Z4926 u38 38) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5594 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2848,Z6370,Z2848,Z2848⟩⟩,⟨⟨Z522,(R Z4011 u106 106),(R Z7745 u28 28),Z522⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5038,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2225 108),(R Z5701 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u57 Z3019 57),(R Z6749 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4510 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1490 93),Z5296,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2448,(R Z5771 u106 106),Z2448,Z2448⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R Z6949 u28 28),(R u1 Z17 1)⟩,⟨Z784,(R (R Z4547 u38 38) u102 102),Z784,Z784⟩,⟨(R u93 Z1583 93),Z5344,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2518 57),Z5799,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3611,(R Z7194 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4804,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1782,(R (R Z5458 u38 38) u102 102),Z1782,Z1782⟩,⟨Z2735,Z6046,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),Z3825,(R Z7512 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z4958,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,Z5624,Z2055,Z2055⟩,⟨Z2875,Z6510,Z2875,Z2875⟩⟩,⟨⟨(R u108 Z581 108),Z4119,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1358,Z5214,Z1358,Z1358⟩,⟨(R u46 Z2300 46),(R (R Z5723 u38 38) u102 102),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3071,Z6809,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,Z7017,(R u65 Z33 65)⟩,⟨Z859,Z4630,Z859,Z859⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5368 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5826,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z303 7),Z3651,(R Z7256 u28 28),(R u7 Z303 7)⟩,⟨Z1046,(R (R Z4855 u38 38) u102 102),Z1046,Z1046⟩,⟨Z1831,Z5474,Z1831,Z1831⟩,⟨(R Z2767 u125 125),Z6150,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z453,Z3861,(R Z7591 u28 28),Z453⟩,⟨(R Z1207 u20 20),(R Z4998 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2102 57),Z5649,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u116 Z2916 116),Z6626,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4321 u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1385,(R (R (R Z5258 u38 38) u102 102) u106 106),Z1385,Z1385⟩,⟨(R u46 (R Z2370 u38 38) 46),(R (R Z5740 u38 38) u102 102),(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6843 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7099,(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z4734,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1674 1),Z5390,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2634 u52 52),Z5852,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3713,Z7377,(R u71 Z325 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4889,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,Z5501,Z1923,Z1923⟩,⟨Z2830,(R Z6298 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R Z491 u106 106),Z3923,(R Z7690 u28 28),(R Z491 u106 106)⟩,⟨Z1228,(R Z5015 u106 106),Z1228,Z1228⟩,⟨(R Z2210 u44 44),(R (R Z5670 u100 100) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z2953 121),Z6732,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z4469 u38 38) u100 100) u102 102),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1431 84),(R Z5276 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2430,(R Z5756 u106 106),Z2430,Z2430⟩,⟨(R u126 Z3293 126),Z6877,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,Z7145,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u20 20),Z4778,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1715,Z5412,Z1715,Z1715⟩,⟨Z2656,Z5958,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z3780,(R (R Z7447 u28 28) u80 80),(R u7 Z341 7)⟩,⟨Z1129,Z4933,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R (R Z5599 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2852,Z6398,Z2852,Z2852⟩⟩,⟨⟨Z535,Z4030,(R Z7751 u28 28),Z535⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5048,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2233,(R Z5707 u100 100),Z2233,Z2233⟩,⟨(R u57 Z3029 57),Z6759,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4515 u38 38) u102 102) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5305,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2452,(R Z5775 u106 106),Z2452,Z2452⟩,⟨Z3328,(R Z6902 u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,Z6965,(R u65 Z21 65)⟩,⟨(R u1 Z821 1),(R Z4568 u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1588,Z5351,Z1588,Z1588⟩,⟨(R u121 Z2535 121),Z5806,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z268,Z3616,Z7210,Z268⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4828 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1790,(R (R Z5462 u38 38) u102 102),Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),Z6074,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z3829,Z7539,(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z4965,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5628,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2888,(R Z6538 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u108 Z592 108),(R Z4215 u106 106),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1364 u28 28),(R Z5235 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,(R (R Z5728 u38 38) u102 102),Z2334,Z2334⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6819 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,Z7048,(R u1 Z37 1)⟩,⟨Z873,Z4650,Z873,Z873⟩,⟨Z1639,(R (R Z5372 u38 38) u102 102),Z1639,Z1639⟩,⟨(R u116 Z2589 116),Z5832,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3663,Z7269,(R u7 Z309 7)⟩,⟨Z1056,(R Z4859 u106 106),Z1056,Z1056⟩,⟨Z1871,Z5482,Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z6178,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z462,Z3866,Z7605,Z462⟩,⟨(R u84 Z1213 84),(R (R Z5003 u38 38) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2125 121),(R (R (R Z5654 u38 38) u100 100) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z2923 116),Z6650,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z652,Z4334,Z652,Z652⟩,⟨Z1390,(R (R Z5262 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2405,(R (R Z5744 u38 38) u102 102),Z2405,Z2405⟩,⟨Z3245,Z6849,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,Z7111,(R u65 Z69 65)⟩,⟨(R u84 Z906 84),(R (R Z4740 u38 38) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1689 65),Z5394,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2640 116),Z5857,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3719,(R (R Z7413 u28 28) u80 80),(R u71 Z329 71)⟩,⟨Z1105,Z4895,Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z5506,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2834,(R Z6322 u80 80),Z2834,Z2834⟩⟩,⟨⟨Z497,Z3947,Z7709,Z497⟩,⟨(R u57 Z1244 57),(R Z5019 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2216 108),(R Z5684 u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z2961 121),Z6737,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4477 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1435 84),Z5285,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2434,(R Z5761 u106 106),Z2434,Z2434⟩,⟨(R u126 Z3303 126),Z6887,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3550,Z7153,(R Z162 u20 20)⟩,⟨(R u84 Z945 84),Z4784,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1734 u38 38),Z5435,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2665,Z5978,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),Z3786,(R Z7454 u80 80),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z4940 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R (R Z5604 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2856,Z6418,Z2856,Z2856⟩⟩,⟨⟨Z544,Z4055,(R Z7762 u28 28),Z544⟩,⟨(R (R Z1312 u28 28) u58 58),Z5053,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2274 108),(R (R (R Z5711 u38 38) u102 102) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3033 57),Z6774,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z768,(R (R Z4523 u38 38) u102 102),Z768,Z768⟩,⟨Z1559,Z5311,Z1559,Z1559⟩,⟨(R u46 Z2458 46),(R Z5779 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3339,Z6912,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41719 ok41719)
