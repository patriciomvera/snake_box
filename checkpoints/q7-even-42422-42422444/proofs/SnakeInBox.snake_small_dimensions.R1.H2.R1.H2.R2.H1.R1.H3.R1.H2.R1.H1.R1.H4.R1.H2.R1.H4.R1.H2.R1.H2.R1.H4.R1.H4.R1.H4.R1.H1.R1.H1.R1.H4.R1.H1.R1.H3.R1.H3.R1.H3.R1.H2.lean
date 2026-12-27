import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s27186 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116991672963498036) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 9150539922645040398388) (lf 2886000675) (lf 2886000675)) (node (lf 182524098199564) (lf 1103512762401538096) (lf 182524098199564) (lf 182524098199564)) (lf 2007267)) (node (node (lf 352267) (lf 1035940071326973963) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 123151745351738) (lf 1417261) (lf 1417261)) (node (lf 14564352199) (lf 96766418878476) (lf 14564352199) (lf 14564352199)) (lf 3227925)) (node (node (lf 7748434236364146507923) (lf 954846689523990552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1035940071326974024) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195679) (lf 107763548586026) (lf 123710025195679) (lf 123710025195679)) (lf 3490133)) (node (node (lf 981871590588432522) (lf 1080958476085690412) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624729795) (lf 1103492968507588616) (lf 13624729795) (lf 13624729795)) (lf 1071984270166769830) (lf 981868290979348504))) (node (node (node (lf 1597575) (lf 116557561364538) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 954863182198292534) (lf 15369281699) (lf 15369281699)) (node (lf 130305886822541) (lf 1103512763743715396) (lf 130305886822541) (lf 130305886822541)) (lf 206716307161192)) (node (node (lf 13758734477) (lf 1035953267681312868) (lf 13758734477) (lf 13758734477)) (node (lf 1062946280693907620) (lf 1080987063388209210) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769429) (lf 8560172037099036901396) (lf 66526963769429) (lf 66526963769429)) (lf 3178789)) (node (node (lf 14295408773) (lf 8855446045267516456984) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 1117012562409111624) (lf 1499191) (lf 1499191)) (node (lf 15101304993) (lf 122058944790596) (lf 15101304993) (lf 15101304993)) (lf 3440993)) (node (node (lf 2214846491) (lf 1080958476085968940) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 1103509461450686476) (lf 117111747289283) (lf 117111747289283)) (lf 136905372803303) (lf 94567060275244))) (node (node (node (lf 4630683653) (lf 105557948629003) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 954863182198407222) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16107962512) (lf 82472499068936) (lf 16107962512) (lf 16107962512)) (lf 15973728446)) (node (node (lf 783713206245867654) (lf 6715425574329711493144) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 11879702695) (lf 105560230395968) (lf 11879702695) (lf 11879702695)) (node (lf 16711884953) (lf 91269800181786) (lf 16711884953) (lf 16711884953)) (lf 3244337)) (node (node (lf 18143619768341) (lf 9150395803058917769260) (lf 18143619768341) (lf 18143619768341)) (node (lf 483373) (lf 9150539935839179931724) (lf 483373) (lf 483373)) (node (lf 1603336999258325028) (lf 8191327254005001420868) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003)) (node (node (lf 14966579355) (lf 954862082686664756) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 1103489671180615706) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676941) (lf 1035922479140667403))) (node (node (node (lf 581639) (lf 112155286896651) (lf 581639) (lf 581639)) (node (lf 127555161342116) (lf 1035927976967716918) (lf 127555161342116) (lf 127555161342116)) (node (lf 48933972369477) (lf 7969885227341442498568) (lf 48933972369477) (lf 48933972369477)) (lf 3293449)) (node (node (lf 1319057) (lf 8412535036313332006936) (lf 1319057) (lf 1319057)) (node (lf 132503030849709) (lf 8412697187890150195264) (lf 132503030849709) (lf 132503030849709)) (node (lf 999919527894007962) (lf 127554355527716) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260743)) (node (node (lf 119307280507017) (lf 7527136367765052981292) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362477601) (lf 1080989262411546724) (lf 4362477601) (lf 4362477601)) (lf 61029942616135) (lf 3408249)) (node (node (lf 15100813471) (lf 9150449850652492824628) (lf 15100813471) (lf 15100813471)) (node (lf 12101532535098123534404) (lf 1103509463061299236) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 62129856913457) (lf 918833289358835764)))) (node (node (node (node (lf 548875) (lf 100064618414134) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 8486511179185817124916) (lf 15235063971) (lf 15235063971)) (node (lf 14832738507) (lf 16443326538) (lf 14832738507) (lf 14832738507)) (lf 1859763)) (node (node (lf 1400971) (lf 1035944471588290644) (lf 1400971) (lf 1400971)) (node (lf 3020251173) (lf 131948912115770) (lf 3020251173) (lf 3020251173)) (node (lf 14564253847) (lf 127552744914956) (lf 14564253847) (lf 14564253847)) (lf 3227927)) (node (node (lf 10182981044251920580612) (lf 83569997840408) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 981901273039798344) (lf 12148170899) (lf 12148170899)) (node (lf 1827035) (lf 7453367404769078444074) (lf 1827035) (lf 1827035)) (lf 3342681)) (node (node (lf 14832328853) (lf 8855355984270085161004) (lf 14832328853) (lf 14832328853)) (node (lf 15235375299) (lf 1103512759717183496) (lf 15235375299) (lf 15235375299)) (lf 66527500755045) (lf 1026904286984699928))) (node (node (node (lf 1335443) (lf 125351036928011) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 1035927976698921014) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 1103509465343000646) (lf 7449731147) (lf 7449731147)) (lf 16712106216)) (node (node (lf 647185) (lf 1080989264223535204) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 1080989262411497530) (lf 1433647) (lf 1433647)) (node (lf 66526426865689) (lf 8191327227616722354196) (lf 66526426865689) (lf 66526426865689)) (lf 3211559)) (node (node (lf 30238650343447) (lf 8855473066865280729112) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 1117015860944044104) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181475939) (lf 118760544075846) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 2080595991) (lf 819754093060210740) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 16442884116) (lf 117111747289221) (lf 117111747289221)) (lf 16175145189) (lf 918828887084204043))) (node (node (node (lf 11074084997) (lf 1008911878976176192) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1080963973643829302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933395) (lf 96766150443016) (lf 5704933395) (lf 5704933395)) (lf 3252619)) (node (node (lf 3288473613) (lf 7527082313574408159256) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8043699256020504772672) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 7969903251635556663322) (lf 1794139) (lf 1794139)) (lf 3522869)) (node (node (lf 48930482233367) (lf 819749697295401004) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 8560289158177139441734) (lf 130307497681061) (lf 130307497681061)) (lf 3309935)) (node (node (lf 1318945) (lf 98963160514612) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 1103489671583268896) (lf 15503777987) (lf 15503777987)) (lf 1957999) (lf 1080958477897957420))) (node (node (node (lf 1630343) (lf 116553870278667) (lf 1630343) (lf 1630343)) (node (lf 127555161325704) (lf 918839882200645690) (lf 127555161325704) (lf 127555161325704)) (node (lf 12544182333624451366932) (lf 8560262102494514708488) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3244301)) (node (node (lf 1812111379) (lf 954846689523875864) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 1008911876761583680) (lf 12953460909) (lf 12953460909)) (node (lf 1810651) (lf 104464745218086) (lf 1810651) (lf 1810651)) (lf 3162443)) (node (node (lf 119307817394313) (lf 8412580083304722071596) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953567392) (lf 9150666050922397696102) (lf 12953567392) (lf 12953567392)) (lf 108203214782563847118798918) (lf 3506553)) (node (node (lf 12953329817) (lf 1008905279020531764) (lf 12953329817) (lf 12953329817)) (node (lf 99739700883462732043010058) (lf 1103500667102363686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194349) (lf 981883680853491723)))) (node (node (node (node (lf 1106053) (lf 1080963975187660854) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 8855464075059188760628) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 16443621486) (lf 112713566560397) (lf 112713566560397)) (lf 2007269)) (node (node (lf 9887797105876965343236) (lf 1117009264881107028) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702989) (lf 112157300195386) (lf 3288702989) (lf 3288702989)) (node (lf 14966907031) (lf 91269397528596) (lf 14966907031) (lf 14966907031)) (lf 3490073)) (node (node (lf 12147925139) (lf 8265060162915189489688) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 116555346772040) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 118759067680816) (lf 53332690018337) (lf 53332690018337)) (lf 3473755)) (node (node (lf 14832377997) (lf 9150539918246993887276) (lf 14832377997) (lf 14832377997)) (node (lf 55530505150531) (lf 1103478675124649996) (lf 55530505150531) (lf 55530505150531)) (lf 66527500755017) (lf 1116976279532273688))) (node (node (node (lf 872488965) (lf 7114014731) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 7527136373262611120182) (lf 15369281669) (lf 15369281669)) (node (lf 16175079629) (lf 1103503968992739416) (lf 16175079629) (lf 16175079629)) (lf 2007261)) (node (node (lf 1187979) (lf 1117019160485757030) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1117019159478976570) (lf 7449485359) (lf 7449485359)) (node (lf 66526426767385) (lf 91269531746326) (lf 66526426767385) (lf 66526426767385)) (lf 3326247)) (node (node (lf 10256632915856673923078) (lf 7084360466799689891884) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 104465887019174) (lf 1117018059967332424) (lf 104465887019174) (lf 104465887019174)) (node (lf 15369789603) (lf 118760812511306) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 6375596055) (lf 8264961099116549947444) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 1103472078725873686) (lf 954875284410613892) (lf 954875284410613892)) (lf 61030076604459) (lf 954857688331354156))) (node (node (node (lf 13221601413) (lf 1035933476472012864) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 954863183674900534) (lf 11879637129) (lf 11879637129)) (node (lf 14295916739) (lf 118756383326216) (lf 14295916739) (lf 14295916739)) (lf 3326211)) (node (node (lf 9731940489) (lf 8412526029114077249560) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 8855355995265201438784) (lf 16040583343) (lf 16040583343)) (node (lf 12765570287405265141786) (lf 108862389141536) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3547567)) (node (node (lf 48929945329673) (lf 954857684640153644) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575607) (lf 9150666041026793046100) (lf 12953575607) (lf 12953575607)) (lf 130307497435301) (lf 3482023)) (node (node (lf 53330676293657) (lf 7527136372163099492404) (lf 53330676293657) (lf 53330676293657)) (node (lf 40136939708425) (lf 1103478676735262756) (lf 40136939708425) (lf 40136939708425)) (lf 61030076833839) (lf 98959939239947))) (node (node (node (lf 9740205138888510980100) (lf 123154362794056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831861283) (lf 1026926274868150330) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510599237781) (lf 82472767504396) (lf 121510599237781) (lf 121510599237781)) (lf 3162383)) (node (node (lf 10134659219) (lf 1116976278525132824) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 8855464081656258527296) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804045) (lf 118758396592166) (lf 14832804045) (lf 14832804045)) (lf 3375437)) (node (node (lf 972861642219094152) (lf 9150449846254446313516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4765294659) (lf 1103472077786349576) (lf 4765294659) (lf 4765294659)) (lf 131407277777063) (lf 3416479)) (node (node (lf 15101075617) (lf 1116991671688036404) (lf 15101075617) (lf 15101075617)) (node (lf 981896882577490058) (lf 1103509463463952426) (lf 981896882577490058) (lf 981896882577490058)) (lf 16175177961) (lf 1026919680415924276)))) (node (node (node (node (lf 1597573) (lf 9328721978) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 9150666023434607001652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906480325) (lf 1103490773510832196) (lf 15906480325) (lf 15906480325)) (lf 8121147447)) (node (node (lf 13758505101) (lf 1035951068658057312) (lf 13758505101) (lf 13758505101)) (node (lf 97318390243469) (lf 116555346772026) (lf 97318390243469) (lf 97318390243469)) (node (lf 122060287819926) (lf 127553281785876) (lf 122060287819926) (lf 122060287819926)) (lf 3178785)) (node (node (lf 14295441557) (lf 9150539907251877609496) (lf 14295441557) (lf 14295441557)) (node (lf 134152566751396) (lf 1026940568519524424) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101321437) (lf 118760007204926) (lf 15101321437) (lf 15101321437)) (lf 3277151)) (node (node (lf 120957017735308) (lf 8855464070661142249516) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042086981) (lf 1103490769752735756) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642313) (lf 94561892663307))) (node (node (node (lf 1409392645) (lf 136347495383051) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 8486367065097252634678) (lf 125906229436549) (lf 125906229436549)) (node (lf 16107962572) (lf 1103512766159634536) (lf 16107962572) (lf 16107962572)) (lf 1949918)) (node (node (lf 1302667) (lf 774702703623634968) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 981890277923422272) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 118757322850326) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 12282159251) (lf 8264952087519248678956) (lf 12282159251) (lf 12282159251)) (node (lf 3959775259) (lf 131948912394312) (lf 3959775259) (lf 3959775259)) (node (lf 1876069) (lf 130857453863016) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 12819112095) (lf 8855256909476329340980) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276964839556) (lf 1103490770423824406) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1630361895557480490) (lf 1008900883859898412))) (node (node (node (lf 1105927) (lf 105562445267008) (lf 1105927) (lf 1105927)) (node (lf 15637815461) (lf 8486511180285328752694) (lf 15637815461) (lf 15637815461)) (node (lf 1728659) (lf 7305793433487435923464) (lf 1728659) (lf 1728659)) (lf 3178761)) (node (node (lf 10805715081) (lf 7084369463003828371480) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 954868681233039424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 999920078253867210) (lf 8560262115688654241824) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342661)) (node (node (lf 84122774184073) (lf 94565114003500) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 9150612004428334268512) (lf 12819292319) (lf 12819292319)) (lf 9003074083391570215076) (lf 3424627)) (node (node (lf 87046201075363972919787536) (lf 8412580087702768582708) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745221) (lf 1103490771363348516) (lf 57730333745221) (lf 57730333745221)) (lf 16175194287) (lf 98965106786356))) (node (node (node (lf 684626317392527492) (lf 9329000520) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 783720904639398026) (lf 1116998268757737530) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406036) (lf 7305658327697637818380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293455)) (node (node (lf 10403111059) (lf 8265006119719660945432) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 1080969471202246720) (lf 16174686353) (lf 16174686353)) (node (lf 12913153249393756454942) (lf 7305793449980110340134) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375445)) (node (node (lf 10404224882845061103626) (lf 1008900880974020652) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13356277955) (lf 16442785800) (lf 13356277955) (lf 13356277955)) (lf 131407143297191) (lf 83566776221707)) (node (node (lf 8265006124671624741008) (lf 8855355988668131672116) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1679437) (lf 1103490772168654896) (lf 1679437) (lf 1679437)) (lf 974947) (lf 98965375500340))))) (node (node (node (node (node (lf 286725) (lf 100059450884103) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 8265123228703135580212) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 16443228222) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007251)) (node (node (lf 614411) (lf 1080976068271767563) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 125351037042746) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564352151) (lf 107761535320076) (lf 14564352151) (lf 14564352151)) (lf 3326229)) (node (node (lf 1220629) (lf 1008889885857742872) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 112157300195400) (lf 3959873587) (lf 3959873587)) (node (lf 1843423) (lf 108863060230186) (lf 1843423) (lf 1843423)) (lf 3178841)) (node (node (lf 10805797013) (lf 1116987273641525292) (lf 10805797013) (lf 10805797013)) (node (lf 14161600707) (lf 1103500665089097736) (lf 14161600707) (lf 14161600707)) (lf 1071983720075411622) (lf 1008889888475185176))) (node (node (node (lf 1204363) (lf 119852807700491) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 981884780365168694) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854107422429315212) (lf 1103492972668338246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 206716307161176)) (node (node (lf 7527046280383705464964) (lf 1035953265466703883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 1117015860944044090) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287332377) (lf 7969885233938512265236) (lf 53332287332377) (lf 53332287332377)) (lf 3195173)) (node (node (lf 14295670933) (lf 9150593950447406153752) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 1026943867054456904) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272225) (lf 127556503011396) (lf 15101272225) (lf 15101272225)) (lf 3473761)) (node (node (lf 2214846487) (lf 9150666019036560490540) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 1103472078591655956) (lf 125907840311491) (lf 125907840311491)) (lf 16175145191) (lf 94562832187403))) (node (node (node (lf 4630814725) (lf 105562444988480) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 981884780365283382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 87970057289736) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 1187857) (lf 810731499703140376) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 1080969471201968192) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930389) (lf 104463939911706) (lf 136904298930389) (lf 136904298930389)) (lf 3260721)) (node (node (lf 13745439023113) (lf 819749694074175532) (lf 13745439023113) (lf 13745439023113)) (node (lf 532533) (lf 8412724216084984234060) (lf 532533) (lf 532533)) (node (lf 1603338648727093284) (lf 8560262135479863541828) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457387)) (node (node (lf 12819095703) (lf 1008905279020417076) (lf 12819095703) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 1103472079396962336) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15906676909) (lf 1035922481624170540))) (node (node (node (lf 1122439) (lf 112159514787912) (lf 1122439) (lf 1122439)) (node (lf 1044931881714614408) (lf 8855473083357955145782) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933972254741) (lf 8191246156226359771144) (lf 48933972254741) (lf 48933972254741)) (lf 3326217)) (node (node (lf 1450129) (lf 8855256894083166552088) (lf 1450129) (lf 1450129)) (node (lf 12953460911) (lf 981890278997311552) (lf 12953460911) (lf 12953460911)) (node (lf 15101305051) (lf 93469628776486) (lf 15101305051) (lf 15101305051)) (lf 3293511)) (node (node (lf 88520954912905) (lf 7822284272944942678060) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691323553) (lf 1117018059967381604) (lf 106115691323553) (lf 106115691323553)) (lf 61029942616103) (lf 3424633)) (node (node (lf 123705863954585) (lf 918833285130944564) (lf 123705863954585) (lf 123705863954585)) (node (lf 12101532535098123517960) (lf 16443031590) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 202317723713640) (lf 954862082686615559)))) (node (node (node (node (lf 286739) (lf 954863185889493046) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8855446060660679245876) (lf 11476983971) (lf 11476983971)) (node (lf 15906480331) (lf 16443441240) (lf 15906480331) (lf 15906480331)) (lf 1728691)) (node (node (lf 1663115) (lf 1035944469373550603) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 136347495497786) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967005383) (lf 8560199054298754662412) (lf 14967005383) (lf 14967005383)) (lf 3277079)) (node (node (lf 10268876947) (lf 1080947480969412632) (lf 10268876947) (lf 10268876947)) (node (lf 12282388643) (lf 1008922871206674504) (lf 12282388643) (lf 12282388643)) (node (lf 14967070879) (lf 7969903260431649685546) (lf 14967070879) (lf 14967070879)) (lf 3359067)) (node (node (lf 14832328845) (lf 9150503889449974857772) (lf 14832328845) (lf 14832328845)) (node (lf 8338874188302428700867) (lf 1103464381473275916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731273498697) (lf 1026904287253135384))) (node (node (node (lf 1597587) (lf 125353654517818) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 100062672142390) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 1103512763877933126) (lf 6375989319) (lf 6375989319)) (lf 16712106200)) (node (node (lf 385031) (lf 1117018060974129252) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 1117018059967332410) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769417) (lf 8560262109091584475156) (lf 66526963769417) (lf 66526963769417)) (lf 3227943)) (node (node (lf 84022336846697872777953286) (lf 9150666008041444212760) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 1035953265466703944) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181492323) (lf 122059079008326) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 4228112411) (lf 7527091336166825705524) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 1103489670777962516) (lf 125907840311429) (lf 125907840311429)) (lf 16712016101) (lf 918828891312324652))) (node (node (node (lf 13221568645) (lf 1026926274868150279) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 1116992771199664182) (lf 11879637157) (lf 11879637157)) (node (lf 6107586579) (lf 107761266884616) (lf 6107586579) (lf 6107586579)) (lf 3260675)) (node (node (lf 2214731785) (lf 7822230218754297856024) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 8412634137495366893632) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 91270202834976) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 48929945346057) (lf 864785690750566444) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 9150593983432754987092) (lf 35738356244535) (lf 35738356244535)) (lf 125909316706469) (lf 3408241)) (node (node (lf 35736342749209) (lf 1080962874132086836) (lf 35736342749209) (lf 35736342749209)) (node (lf 126457193447558) (lf 1103490771094913056) (lf 126457193447558) (lf 126457193447558)) (lf 62129856929895) (lf 1116987273641295883))) (node (node (node (lf 1122313) (lf 116557561364552) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 954868679756480570) (lf 1400875) (lf 1400875)) (node (lf 1531272257522401300) (lf 8781623031379431981064) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260685)) (node (node (lf 1812127763) (lf 1008889885857628184) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 9150593972437638709312) (lf 11879686289) (lf 11879686289)) (node (lf 15101305045) (lf 107763280150566) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 720660063086346376) (lf 8486367059599694495788) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115624206496) (lf 1117024657037197418) (lf 106115624206496) (lf 106115624206496)) (lf 108203214782563847118798886) (lf 3539321)) (node (node (lf 15100813465) (lf 1026919677798449204) (lf 15100813465) (lf 15100813465)) (node (lf 99740291179273090748661770) (lf 1103503965637296166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194345) (lf 981883684142137396)))) (node (node (node (node (lf 1138821) (lf 105557411708939) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 9150611980239078457396) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849485) (lf 1103489673596534846) (lf 121509793849485) (lf 121509793849485)) (lf 2007253)) (node (node (lf 81000834017446539126980612) (lf 1008926169741606923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1080976068271767610) (lf 97318390292621) (lf 97318390292621)) (node (lf 122060287918278) (lf 107762072190996) (lf 122060287918278) (lf 122060287918278)) (lf 3162395)) (node (node (lf 14295408787) (lf 8265096191712208519192) (lf 14295408787) (lf 14295408787)) (node (lf 3557072917) (lf 1080980466318344264) (lf 3557072917) (lf 3557072917)) (node (lf 193520556818520) (lf 127555160834096) (lf 193520556818520) (lf 193520556818520)) (lf 3490139)) (node (node (lf 14832279693) (lf 8855419034664868462636) (lf 14832279693) (lf 14832279693)) (node (lf 46734412161093) (lf 16442818572) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642341) (lf 810742494416699403))) (node (node (node (lf 1409359877) (lf 9329000506) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 7822284278442500816950) (lf 99517413499013) (lf 99517413499013)) (node (lf 15101173905) (lf 1103509466550960216) (lf 15101173905) (lf 15101173905)) (lf 1941725)) (node (node (lf 1187975) (lf 6641602569237720039448) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 131948912394298) (lf 3154468903) (lf 3154468903)) (node (lf 12691792317210304249880) (lf 7305658333195195957270) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162411)) (node (node (lf 100615582834835) (lf 810742495758942252) (lf 100615582834835) (lf 100615582834835)) (node (lf 104465887019158) (lf 126450951569480) (lf 104465887019158) (lf 104465887019158)) (node (lf 15504007363) (lf 127556905664586) (lf 15504007363) (lf 15504007363)) (lf 3539301)) (node (node (lf 6375858207) (lf 8412535051706494795828) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 1103478675795738646) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1630363545429098570) (lf 981879282806915083))) (node (node (node (lf 11074183301) (lf 1035933476740448320) (lf 11074183301) (lf 11074183301)) (node (lf 15637815463) (lf 8855392018564662329398) (lf 15637815463) (lf 15637815463)) (node (lf 14295916691) (lf 122054918258696) (lf 14295916691) (lf 14295916691)) (lf 3482023)) (node (node (lf 10805715085) (lf 8486313005409049673752) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8265096213702441074752) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 118757993938976) (lf 122610245066955) (lf 122610245066955)) (lf 3178821)) (node (node (lf 48930482233353) (lf 1008900880973905964) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575599) (lf 8412724223781565628506) (lf 12953575599) (lf 12953575599)) (lf 9003074085041039229124) (lf 3506545)) (node (node (lf 10625612834976808763408) (lf 7822284277342989189172) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57730333745223) (lf 16443015204) (lf 57730333745223) (lf 57730333745223)) (lf 110620845065368920025317422) (lf 98965375107124))) (node (node (node (lf 9740205143286557491204) (lf 125353654517832) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 1035933474257109050) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 87970325725196) (lf 119311307415701) (lf 119311307415701)) (lf 3211535)) (node (node (lf 10403094675) (lf 864774696171208728) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 9150611986836148224064) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810645) (lf 122056931524646) (lf 1810645) (lf 1810645)) (lf 3391821)) (node (node (lf 972865490711134344) (lf 918828887084433452) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5033730115) (lf 1103473177297993736) (lf 5033730115) (lf 5033730115)) (lf 128108608413863) (lf 3383707)) (node (node (lf 106113677861009) (lf 7822338320538517733428) (lf 106113677861009) (lf 106113677861009)) (node (lf 112163810721930) (lf 16443113520) (lf 112163810721930) (lf 112163810721930)) (lf 16175177905) (lf 1035926877187244043)))) (node (node (node (node (lf 1138823) (lf 112155286781963) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 864791188308705334) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758931085) (lf 1103500669115629636) (lf 13758931085) (lf 13758931085)) (lf 7986798647)) (node (node (lf 112711552868493) (lf 1080987064931844192) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 1026943867054456890) (lf 130304007577741) (lf 130304007577741)) (node (lf 122059885166742) (lf 7305793440084505690132) (lf 122059885166742) (lf 122059885166742)) (lf 3211553)) (node (node (lf 99516071190661) (lf 8265123213309972791320) (lf 99516071190661) (lf 99516071190661)) (node (lf 134152566751380) (lf 1035947767908483144) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101321433) (lf 127556100358206) (lf 15101321433) (lf 15101321433)) (lf 3318163)) (node (node (lf 120956615032972) (lf 9150611975841031946284) (lf 120956615032972) (lf 120956615032972)) (node (lf 55530505150469) (lf 1103492968776024076) (lf 55530505150469) (lf 55530505150469)) (lf 13282196222757368004680) (lf 94567328596012))) (node (node (node (lf 2483134469) (lf 136348770959418) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 864791191127326774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15034056848) (lf 76974940848136) (lf 15034056848) (lf 15034056848)) (lf 1949886)) (node (node (lf 1433739) (lf 7822194189957278826520) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 1008911876090298432) (lf 7449468967) (lf 7449468967)) (node (lf 14564368537) (lf 122055857782806) (lf 14564368537) (lf 14564368537)) (lf 3326251)) (node (node (lf 12282224791) (lf 8412526040109193527340) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 136347495776328) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 7969885260326791331908) (lf 57731139018789) (lf 57731139018789)) (lf 3309929)) (node (node (lf 14966595743) (lf 864790088797077556) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 1103500666028621846) (lf 1630279) (lf 1630279)) (lf 16175177957) (lf 1026915279751708683))) (node (node (node (lf 73735) (lf 1080969472745799744) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 1008906379203444790) (lf 15637717129) (lf 15637717129)) (node (lf 14698569923) (lf 7969876220142187741192) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 11879456905) (lf 819738699897421848) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 8855392024062220468288) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999920078253867162) (lf 91270471270436) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162439)) (node (node (lf 119307280507029) (lf 1080958476085575724) (lf 119307280507029) (lf 119307280507029)) (node (lf 864796144030826654) (lf 9150666047623862812768) (lf 864796144030826654) (lf 864796144030826654)) (lf 9003074085041038983332) (lf 3473779)) (node (node (lf 10625756967207516176400) (lf 8486367063997741006900) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 48933166948361) (lf 1103492970386636836) (lf 48933166948361) (lf 48933166948361)) (lf 16040911023) (lf 98960878764043))) (node (node (node (lf 1138699) (lf 131950724382792) (lf 1138699) (lf 1138699)) (node (lf 95669055742090) (lf 112155286896698) (lf 95669055742090) (lf 95669055742090)) (node (lf 9002984002601856041108) (lf 7453232280287582666764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223)) (node (node (lf 12013723795) (lf 8412580072309605793816) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 954875276826345544) (lf 132504104607889) (lf 132504104607889)) (node (lf 1576312652513787934) (lf 8560181054193896308774) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3391829)) (node (node (lf 10404368998033136959498) (lf 1026915279751938092) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 1103486371437723656) (lf 13624713411) (lf 13624713411)) (lf 1071984270166999238) (lf 83572212318232)) (node (node (lf 1335331) (lf 8265096207105371308084) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1103500667773452336) (lf 42336231399437) (lf 42336231399437)) (lf 974931) (lf 1080962874132037643))))) (node (node (node (node (node (lf 155655) (lf 100059450884107) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 8855419039062914973748) (lf 11476967587) (lf 11476967587)) (node (lf 182524098150412) (lf 16443277380) (lf 182524098150412) (lf 182524098150412)) (lf 2007219)) (node (node (lf 1155211) (lf 1008922873824018516) (lf 1155211) (lf 1155211)) (node (lf 3288703019) (lf 126450682888250) (lf 3288703019) (lf 3288703019)) (node (lf 14967054535) (lf 108861046964236) (lf 14967054535) (lf 14967054535)) (lf 3162391)) (node (node (lf 46732801155093) (lf 1026904284635660312) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 1080976068271767624) (lf 12282405043) (lf 12282405043)) (node (lf 15101321375) (lf 118758665027626) (lf 15101321375) (lf 15101321375)) (lf 3227993)) (node (node (lf 10805797005) (lf 8412634126500250615852) (lf 10805797005) (lf 10805797005)) (node (lf 15235342531) (lf 1103503963624030216) (lf 15235342531) (lf 15235342531)) (lf 1908841) (lf 1008889885857349643))) (node (node (node (lf 1335435) (lf 119856096297018) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 1008906378532044854) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214727) (lf 1103500669249847366) (lf 5302214727) (lf 5302214727)) (lf 206716307046488)) (node (node (lf 253969) (lf 1035953267949748324) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 1035953265466703930) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426865737) (lf 8191246162823429537812) (lf 66526426865737) (lf 66526426865737)) (lf 3227941)) (node (node (lf 117110136283269) (lf 8855464059666025971736) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578662) (lf 123152416637000) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1013431976714764448) (lf 130855037943876) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490145)) (node (node (lf 4228128799) (lf 819754092120686644) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1103473178103300116) (lf 125908377182403) (lf 125908377182403)) (lf 16712016103) (lf 94567328710700))) (node (node (node (lf 9463472261) (lf 954868679756480519) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 1026920777310076982) (lf 12282355879) (lf 12282355879)) (node (lf 6107603027) (lf 91268592222216) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 1140957193) (lf 7084360455804573614104) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1116998268757803072) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493337) (lf 118757591285786) (lf 123709622493337) (lf 123709622493337)) (lf 3309873)) (node (node (lf 48929945346069) (lf 7084369473998944649260) (lf 48929945346069) (lf 48929945346069)) (node (lf 532525) (lf 9150611993433217990732) (lf 532525) (lf 532525)) (node (lf 128108474425541) (lf 8191327255104513048646) (lf 128108474425541) (lf 128108474425541)) (lf 3506539)) (node (node (lf 14966579351) (lf 1026919677798334516) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 1103478676466827296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15906480301) (lf 94565113888779))) (node (node (node (lf 1237127) (lf 116553870278663) (lf 1237127) (lf 1237127)) (node (lf 127554490237064) (lf 1080963973644107830) (lf 127554490237064) (lf 127554490237064)) (node (lf 1531272257522516036) (lf 8560181037701221892104) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178765)) (node (node (lf 1204243) (lf 864774695634288664) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 8855419045659984740416) (lf 16174686383) (lf 16174686383)) (node (lf 14832853205) (lf 96768163708966) (lf 14832853205) (lf 14832853205)) (lf 3342663)) (node (node (lf 119307817394325) (lf 8043645201829859950636) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115624206496) (lf 9150666049822886068324) (lf 106115624206496) (lf 106115624206496)) (lf 57731273252903) (lf 3449251)) (node (node (lf 123708011454623) (lf 954862082686779444) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 1103489671985922086) (lf 1663051) (lf 1663051)) (lf 1657386792662138928) (lf 954862082686615563)))) (node (node (node (node (lf 548883) (lf 1008906381418037302) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 9150593965840568942644) (lf 12013854883) (lf 12013854883)) (node (lf 13758980237) (lf 16443490398) (lf 13758980237) (lf 13758980237)) (lf 134155586912434)) (node (node (lf 1155085) (lf 1035944471856726100) (lf 1155085) (lf 1155085)) (node (lf 3288703013) (lf 954875276826345530) (lf 3288703013) (lf 3288703013)) (node (lf 14967005335) (lf 82473304375316) (lf 14967005335) (lf 14967005335)) (lf 3293463)) (node (node (lf 99516071190675) (lf 1116976278525247512) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 1026937269984591944) (lf 12282388627) (lf 12282388627)) (node (lf 1826975) (lf 8560199070791429079082) (lf 1826975) (lf 1826975)) (lf 3391835)) (node (node (lf 10805747853) (lf 8265096202707324796972) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 1103469879031496716) (lf 1613893) (lf 1613893)) (lf 66528037642343) (lf 1035911486239457304))) (node (node (node (lf 1597603) (lf 126450682773515) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 1080963973643714614) (lf 12148056197) (lf 12148056197)) (node (lf 7449731143) (lf 1103500669518282826) (lf 7449731143) (lf 7449731143)) (lf 136905574121688)) (node (node (lf 647199) (lf 126450951569419) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 126450951569466) (lf 3288719399) (lf 3288719399)) (node (lf 53332287234073) (lf 8560289130689348747284) (lf 53332287234073) (lf 53332287234073)) (lf 3260711)) (node (node (lf 10256524826167014998022) (lf 6715425585324827770924) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642841239) (lf 125351439925320) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504023779) (lf 127556637229126) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 6375596059) (lf 7822239241346715402292) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1103490770289606676) (lf 125908377182341) (lf 125908377182341)) (lf 16712081641) (lf 954857684640038919))) (node (node (node (lf 10000375941) (lf 1026926274868150283) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 918834386655871030) (lf 11208532105) (lf 11208532105)) (node (lf 1745107) (lf 108860778528776) (lf 1745107) (lf 1745107)) (lf 3293443)) (node (node (lf 3288473609) (lf 8043591147639215128600) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8486421113790339317824) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275530) (lf 96767761055776) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522871)) (node (node (lf 18143619751945) (lf 94562832302124) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691372719) (lf 8855464092651374805076) (lf 106115691372719) (lf 106115691372719)) (lf 130307766132933) (lf 3441009)) (node (node (lf 53328528793625) (lf 1116991671687921716) (lf 53328528793625) (lf 53328528793625)) (node (lf 48933166964805) (lf 1103509462792863776) (lf 48933166964805) (lf 48933166964805)) (lf 62129856929871) (lf 1116987274916986924))) (node (node (node (lf 9739988966106397196292) (lf 119855827861576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58826892337187) (lf 981890277923356730) (lf 58826892337187) (lf 58826892337187)) (node (lf 119311307530389) (lf 8560289124092278980616) (lf 119311307530389) (lf 119311307530389)) (lf 3293453)) (node (node (lf 3422740499) (lf 1026904284635545624) (lf 3422740499) (lf 3422740499)) (node (lf 16174686381) (lf 8486529200181396406336) (lf 16174686381) (lf 16174686381)) (node (lf 15101305037) (lf 108862791794726) (lf 15101305037) (lf 15101305037)) (lf 3244363)) (node (node (lf 7969714099905612644488) (lf 864785693569187884) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953452704) (lf 1103458883646619656) (lf 12953452704) (lf 12953452704)) (lf 128108608643239) (lf 3187075)) (node (node (lf 12953329809) (lf 1035926877187407924) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 16443064362) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507192074417) (lf 1008905281906409524)))) (node (node (node (node (lf 1204357) (lf 105562444922938) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 8855473082258443518004) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 1103490773108179006) (lf 130305886871693) (lf 130305886871693)) (lf 2007221)) (node (node (lf 9887797121270128132100) (lf 1035947767908483083) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 95119232770189) (lf 1008922871206674490) (lf 95119232770189) (lf 95119232770189)) (node (lf 122060287918230) (lf 108861583835156) (lf 122060287918230) (lf 122060287918230)) (lf 3195163)) (node (node (lf 117110136283283) (lf 8412670144302153367576) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 1117009263874179144) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1585320401457315872) (lf 8191264192615101841456) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211615)) (node (node (lf 87971266199692) (lf 9150593961442522431532) (lf 87971266199692) (lf 87971266199692)) (node (lf 55530505183301) (lf 1103486371706159116) (lf 55530505183301) (lf 55530505183301)) (lf 62129454227529) (lf 810742500255236140))) (node (node (node (lf 2483101701) (lf 131950455947322) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 8265006136212335362102) (lf 125906229502117) (lf 125906229502117)) (node (lf 16174915729) (lf 1103512765085892696) (lf 16174915729) (lf 16174915729)) (lf 16376496348)) (node (node (lf 1302673) (lf 774702702684110872) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 918839882200711232) (lf 4228243499) (lf 4228243499)) (node (lf 12691900403601361141784) (lf 107762206408726) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195179)) (node (node (lf 10671562903) (lf 7527082324569524437036) (lf 10671562903) (lf 10671562903)) (node (lf 100617260679318) (lf 1080990361923141704) (lf 100617260679318) (lf 100617260679318)) (node (lf 15504007331) (lf 127557845188696) (lf 15504007331) (lf 15504007331)) (lf 3408231)) (node (node (lf 10805829787) (lf 8486322028001467220020) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276495052932) (lf 16442900502) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1630363545429098538) (lf 981879286095626284))) (node (node (node (lf 13221666949) (lf 105560230330375) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 8855419040162426601526) (lf 15637733513) (lf 15637733513)) (node (lf 1794259) (lf 127552476479496) (lf 1794259) (lf 1794259)) (lf 3514795)) (node (node (lf 11879456909) (lf 8855247886883911794712) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 8412670166292385923136) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066907) (lf 122056528871456) (lf 122610245066907) (lf 122610245066907)) (lf 3195205)) (node (node (lf 10330573015638421454868) (lf 1026915279751823404) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953575583) (lf 8855473103149164445786) (lf 12953575583) (lf 12953575583)) (lf 9003074085041039229092) (lf 3359091)) (node (node (lf 10625756950164884619280) (lf 8043645206227906461748) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166964745) (lf 1103486373316771876) (lf 48933166964745) (lf 48933166964745)) (lf 16175194343) (lf 864790088797028363))) (node (node (node (lf 10268778629) (lf 126452897726536) (lf 10268778629) (lf 10268778629)) (node (lf 90068884532267570048622602) (lf 105560230330426) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510330671253) (lf 90169349013516) (lf 121510330671253) (lf 121510330671253)) (lf 3244303)) (node (node (lf 12013707411) (lf 7527136356769936703512) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 1035933474525855808) (lf 12953460881) (lf 12953460881)) (node (lf 1810637) (lf 127554489745446) (lf 1810637) (lf 1810637)) (lf 3457357)) (node (node (lf 972865490711117960) (lf 954857684640268332) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5570601027) (lf 1103475376321282056) (lf 5570601027) (lf 5570601027)) (lf 131407143526599) (lf 83571943604235)) (node (node (lf 123708011454617) (lf 8265060178308352278580) (lf 123708011454617) (lf 123708011454617)) (node (lf 119860459298954) (lf 1103486374122078256) (lf 119860459298954) (lf 119860459298954)) (lf 16175145137) (lf 98965107064884)))) (node (node (node (node (lf 1204359) (lf 112159514787898) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 100060390441014) (lf 11611185315) (lf 11611185315)) (node (lf 14832738445) (lf 1103503967650562116) (lf 14832738445) (lf 14832738445)) (lf 2039929)) (node (node (lf 11610988677) (lf 1117015861950873696) (lf 11610988677) (lf 11610988677)) (node (lf 130303739076749) (lf 1035951066443415610) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 7969876226739257507860) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 117108257235077) (lf 8412724187497681911832) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 119853881704520) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321377) (lf 108864805060676) (lf 15101321377) (lf 15101321377)) (lf 3342687)) (node (node (lf 120957017686156) (lf 1035922479409578028) (lf 120957017686156) (lf 120957017686156)) (node (lf 97926090784102505085681668) (lf 1103500665357533196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132506789404901) (lf 864785690750451723))) (node (node (node (lf 4630618117) (lf 105557948628999) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8855301946572114755638) (lf 1368103) (lf 1368103)) (node (lf 16107798672) (lf 81372987424776) (lf 16107798672) (lf 16107798672)) (lf 1818814)) (node (node (lf 1433735) (lf 8264916047727113371672) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 1026926274868215872) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 127553416003606) (lf 16711950553) (lf 16711950553)) (lf 3178801)) (node (node (lf 6715326495144419672198) (lf 8486313016404165951532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532539) (lf 1117024657037197384) (lf 532539) (lf 532539)) (node (lf 1603338648727339076) (lf 8191246189211708604484) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359083)) (node (node (lf 10671579287) (lf 98960878813236) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 1103509462121775126) (lf 56630151028807) (lf 56630151028807)) (lf 16175177933) (lf 1026915282369413164))) (node (node (node (lf 188423) (lf 1080969473014235200) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 8855446061760190873654) (lf 15637815433) (lf 15637815433)) (node (lf 14698569875) (lf 8191237149027105013768) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 1187977) (lf 7822239225953552613400) (lf 1187977) (lf 1187977)) (node (lf 11879702701) (lf 9150539929242110165056) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253801626) (lf 93469494558756) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211591)) (node (node (lf 88520954929289) (lf 1116987273641410604) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581121) (lf 8855473108646722584676) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 3252619)) (node (node (lf 10805829785) (lf 864790091615698996) (lf 10805829785) (lf 10805829785)) (node (lf 57729259970569) (lf 1103500666968145956) (lf 57729259970569) (lf 57729259970569)) (lf 131957436235950) (lf 98965375221812))) (node (node (node (lf 106507) (lf 136348502523976) (lf 106507) (lf 106507)) (node (lf 94569476931722) (lf 116553870278714) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002017000365523092) (lf 93467883945996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 12013756563) (lf 8486367048604578218008) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 981896874993221704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101321435) (lf 96768432144426) (lf 15101321435) (lf 15101321435)) (lf 3424597)) (node (node (lf 14698143899) (lf 1035922479140896812) (lf 14698143899) (lf 14698143899)) (node (lf 14161584323) (lf 1103489669972656136) (lf 14161584323) (lf 14161584323)) (lf 1071984270166999206) (lf 83571943997464)) (node (node (lf 2617548835) (lf 8412670159695316156468) (lf 2617548835) (lf 2617548835)) (node (lf 182524098199620) (lf 1103503966308384816) (lf 182524098199620) (lf 182524098199620)) (lf 811091) (lf 1080962875944468532))))) (node (node (node (node (node (lf 286731) (lf 100064886734902) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 8412724202890844700724) (lf 12013838499) (lf 12013838499)) (node (lf 13758980293) (lf 16443293766) (lf 13758980293) (lf 13758980293)) (lf 1859795)) (node (node (lf 1269899) (lf 1026937272601968724) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 7114129466) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967054487) (lf 118756651761676) (lf 14967054487) (lf 14967054487)) (lf 3211543)) (node (node (lf 10182836929063844724740) (lf 1035911484024619032) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 1117004865827602504) (lf 12148170915) (lf 12148170915)) (node (lf 15101321375) (lf 127554758180906) (lf 15101321375) (lf 15101321375)) (lf 3277145)) (node (node (lf 10403094669) (lf 8486421102795223040044) (lf 10403094669) (lf 10403094669)) (node (lf 14161633475) (lf 1103509461182251016) (lf 14161633475) (lf 14161633475)) (lf 62129454243941) (lf 1008889888743620632))) (node (node (node (lf 1597579) (lf 123154631229498) (lf 1597579) (lf 1597579)) (node (lf 12148121765) (lf 1026920777309962294) (lf 12148121765) (lf 12148121765)) (node (lf 6375989323) (lf 1103503967784779846) (lf 6375989323) (lf 6375989323)) (lf 136905574121688)) (node (node (lf 385041) (lf 1080989262411497483) (lf 385041) (lf 385041)) (node (lf 1062946280693858444) (lf 125351439925306) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972287513) (lf 8560181044298291658772) (lf 48933972287513) (lf 48933972287513)) (lf 3162407)) (node (node (lf 7822230218758660702340) (lf 9150611964845915668504) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 1080987063388209224) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 111063962566726) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 6375612447) (lf 7084369478396991160372) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 1103478675661520916) (lf 125908377247941) (lf 125908377247941)) (lf 136905372803301) (lf 918828891043889196))) (node (node (node (lf 10000343173) (lf 954868683447631936) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 100062672257078) (lf 15503646887) (lf 15503646887)) (node (lf 5704933443) (lf 7969741112153366380552) (lf 5704933443) (lf 5704933443)) (lf 3227907)) (node (node (lf 2214731789) (lf 810731500642664472) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 7822338327135587500096) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454554264) (lf 127553684439066) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3391797)) (node (node (lf 18143619768329) (lf 819749695013699628) (lf 18143619768329) (lf 18143619768329)) (node (lf 434221) (lf 8855473095452583051340) (lf 434221) (lf 434221)) (node (lf 128108474425509) (lf 8560262136579375169606) (lf 128108474425509) (lf 128108474425509)) (lf 3285391)) (node (node (lf 14966841503) (lf 1035926877187293236) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 16442982432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1080994217999302828) (lf 1080958476085461003))) (node (node (node (lf 1368199) (lf 116557292929096) (lf 1368199) (lf 1368199)) (node (lf 127555161342088) (lf 105557948629050) (lf 127555161342088) (lf 127555161342088)) (node (lf 1531272257522515988) (lf 8191327221019652587528) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195149)) (node (node (lf 1543675923) (lf 83567716024344) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 8412724209487914467392) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853197) (lf 8781442903887011250214) (lf 14832853197) (lf 14832853197)) (lf 3457353)) (node (node (lf 119307280490633) (lf 8265006130714777223212) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953567408) (lf 1080990361923174502) (lf 12953567408) (lf 12953567408)) (lf 61029808136231) (lf 3473785)) (node (node (lf 10805780625) (lf 981883680853655604) (lf 10805780625) (lf 10805780625)) (node (lf 58829979623499) (lf 1103490771497566246) (lf 58829979623499) (lf 58829979623499)) (lf 202317723664432) (lf 954862086377865268)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920777309929483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8486529193584326639668) (lf 15235080355) (lf 15235080355)) (node (lf 130305886871749) (lf 16443572328) (lf 130305886871749) (lf 130305886871749)) (lf 2040053)) (node (node (lf 9887652990688889487364) (lf 1080980466318344199) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 1008918473160097850) (lf 26941055082509) (lf 26941055082509)) (node (lf 14161600663) (lf 87970862596116) (lf 14161600663) (lf 14161600663)) (lf 3326231)) (node (node (lf 117108257235091) (lf 7822338305145354944536) (lf 117108257235091) (lf 117108257235091)) (node (lf 819754100241744018) (lf 1035944469373550664) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843297) (lf 107763951239216) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 14832378005) (lf 8855392013067104190508) (lf 14832378005) (lf 14832378005)) (node (lf 46734143692867) (lf 1103472078054785036) (lf 46734143692867) (lf 46734143692867)) (lf 62129454243913) (lf 1035911486507892760))) (node (node (node (lf 7158066364012550996100) (lf 126453166161978) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 864791188845625398) (lf 15369412773) (lf 15369412773)) (node (lf 7449862223) (lf 1103509465611436106) (lf 7449862223) (lf 7449862223)) (lf 2007277)) (node (node (lf 81605370723245044590002182) (lf 1080990363735162982) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1080990361923141690) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769369) (lf 87970996813846) (lf 66526963769369) (lf 66526963769369)) (lf 3309863)) (node (node (lf 10256632912558071889926) (lf 810742494819418156) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642742935) (lf 1080989262411497544) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 130855172161606) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 4228112407) (lf 8043600170231632674868) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839618) (lf 1103509461987557396) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1117024664621465828) (lf 954857684640038923))) (node (node (node (lf 11074117765) (lf 1026926277485690944) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 8855355989767643299894) (lf 15637733541) (lf 15637733541)) (node (lf 14698586323) (lf 111059801817096) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 3288604689) (lf 8264952076524132401176) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 918839884214009920) (lf 16040452263) (lf 16040452263)) (node (lf 1558295504352788506) (lf 107762877497376) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3350935)) (node (node (lf 48930482233365) (lf 918828887084318764) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691372703) (lf 9150611997831264501844) (lf 106115691372703) (lf 106115691372703)) (lf 128108474179749) (lf 3457393)) (node (node (lf 53328528744465) (lf 864790089333997620) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729259987013) (lf 1103473179177041956) (lf 57729259987013) (lf 57729259987013)) (lf 62129856929839) (lf 819754091852234763))) (node (node (node (lf 79791760533807327459983364) (lf 119856096297032) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 1008911876090232890) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237829) (lf 81373255860236) (lf 121510599237829) (lf 121510599237829)) (lf 3326221)) (node (node (lf 5570224147) (lf 83569997725720) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 1026926275271098432) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843421) (lf 111061815083046) (lf 1843421) (lf 1843421)) (lf 3342667)) (node (node (lf 972865490711134356) (lf 8855301941074556616748) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1597507) (lf 1103469878763061256) (lf 1597507) (lf 1597507)) (lf 131407277777095) (lf 3219847)) (node (node (lf 15100813457) (lf 1080962874132201524) (lf 15100813457) (lf 15100813457)) (node (lf 120410282221763) (lf 1103500667370799146) (lf 120410282221763) (lf 120410282221763)) (lf 16175194289) (lf 1026919677798285323)))) (node (node (node (node (lf 1335429) (lf 9060286522) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 9150620987438333214772) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832738501) (lf 1103509464806129726) (lf 14832738501) (lf 14832738501)) (lf 8121147495)) (node (node (lf 11611021453) (lf 1026943869403299936) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125901) (lf 1026937269984591930) (lf 130303739125901) (lf 130303739125901)) (node (lf 118761350283414) (lf 118757188632596) (lf 118761350283414) (lf 118761350283414)) (lf 3244315)) (node (node (lf 12147957909) (lf 954846691000483864) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 1008926169741606984) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556769312) (lf 8781623053369664536624) (lf 193520556769312) (lf 193520556769312)) (lf 3244383)) (node (node (lf 120957017735316) (lf 8486529189186280128556) (lf 120957017735316) (lf 120957017735316)) (node (lf 55531042054213) (lf 1103489670241091596) (lf 55531042054213) (lf 55531042054213)) (lf 66527500738633) (lf 819749699509993516))) (node (node (node (lf 4630585349) (lf 131950724382778) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 8412580088802280210486) (lf 125905692565637) (lf 125905692565637)) (node (lf 16175079569) (lf 1103509466953613406) (lf 16175079569) (lf 16175079569)) (lf 16040845503)) (node (node (lf 1433745) (lf 7084324427007554584600) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 954868679756546112) (lf 7449468971) (lf 7449468971)) (node (lf 15101272277) (lf 108861718052886) (lf 15101272277) (lf 15101272277)) (lf 3244331)) (node (node (lf 12282175639) (lf 7822230229749414133804) (lf 12282175639) (lf 12282175639)) (node (lf 104465886920854) (lf 1117019159478976584) (lf 104465886920854) (lf 104465886920854)) (node (lf 1035953273856082082) (lf 130856380121176) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424615)) (node (node (lf 10805829783) (lf 819754095341912116) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 1103489670912180246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630363545428901930) (lf 1008900880973791243))) (node (node (node (lf 13221798021) (lf 105560230330379) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 8412724203990356328502) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 130851011411976) (lf 1728707) (lf 1728707)) (lf 3547567)) (node (node (lf 1187981) (lf 9150395792063801491480) (lf 1187981) (lf 1187981)) (node (lf 11215908654132681342992) (lf 8486457142587358347328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 127554087092256) (lf 122610245001371) (lf 122610245001371)) (lf 3227973)) (node (node (lf 88520954929301) (lf 1035922479140782124) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819292335) (lf 1026943867457142880) (lf 12819292335) (lf 12819292335)) (lf 9003056068993060733092) (lf 3391859)) (node (node (lf 10625756967207516225560) (lf 8265006135112823734324) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 57729259986953) (lf 1103489671851704356) (lf 57729259986953) (lf 57729259986953)) (lf 132507192058031) (lf 864790093830291508))) (node (node (node (lf 10268844169) (lf 126453166161992) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 1080969471201902650) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406084) (lf 91268860657676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260687)) (node (node (lf 14161191059) (lf 7822284261949826400280) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 8855473088855513284672) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 130853024677926) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 1269787) (lf 981879282807144492) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1103478674856214536) (lf 5033746499) (lf 5033746499)) (lf 127008828350631) (lf 774702708119928856)) (node (node (lf 123708011454609) (lf 8412634130898297126964) (lf 123708011454609) (lf 123708011454609)) (node (lf 119860392116362) (lf 1103489672657010736) (lf 119860392116362) (lf 119860392116362)) (lf 1085498367919587504) (lf 98963160465419)))) (node (node (node (node (lf 1335431) (lf 116553870163979) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 918834384642457654) (lf 12148056227) (lf 12148056227)) (node (lf 15906480269) (lf 1103509465208782916) (lf 15906480269) (lf 15906480269)) (lf 1693419988264484952)) (node (node (lf 112711552835717) (lf 1117015860944044043) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 123152416636986) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332425) (lf 8191237155624174780436) (lf 53332287332425) (lf 53332287332425)) (lf 3277089)) (node (node (lf 12147925125) (lf 1008889886529028120) (lf 12147925125) (lf 12147925125)) (node (lf 134152566636692) (lf 1080983764853276744) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305049) (lf 118760409858116) (lf 15101305049) (lf 15101305049)) (lf 3408225)) (node (node (lf 1302559) (lf 8855473077860397006892) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 1103503963892465676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257893) (lf 864785695783780396))) (node (node (node (lf 2483200005) (lf 105562176553024) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199971) (lf 918834384642572342) (lf 30239724199971) (lf 30239724199971)) (node (lf 131956429389968) (lf 7305577260705321746440) (lf 131956429389968) (lf 131956429389968)) (lf 15973728446)) (node (node (lf 1433759) (lf 9150359763266782461976) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1035933474257174592) (lf 11879702699) (lf 11879702699)) (node (lf 15101272217) (lf 8191246163922941165590) (lf 15101272217) (lf 15101272217)) (lf 3211569)) (node (node (lf 1253401) (lf 8855247897879028072492) (lf 1253401) (lf 1253401)) (node (lf 483381) (lf 8265096220299510841420) (lf 483381) (lf 483381)) (node (lf 1603338648727339044) (lf 8560181070686570725444) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391851)) (node (node (lf 12819095707) (lf 918833285130829876) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 16442933274) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16175177901) (lf 1035922481355735084))) (node (node (node (lf 319495) (lf 1116998270033264704) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 1026920777712959542) (lf 96768164659336) (lf 96768164659336)) (node (lf 1744981) (lf 8560172030501967134728) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 11879587985) (lf 8264961083723387158552) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 8265123235300205346880) (lf 106114751783085) (lf 106114751783085)) (node (lf 990912328639266970) (lf 118758262374436) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227975)) (node (node (lf 119307817394327) (lf 864785691287486508) (lf 119307817394327) (lf 119307817394327)) (node (lf 35738356162593) (lf 9150621013826612281444) (lf 35738356162593) (lf 35738356162593)) (lf 65428391796839) (lf 3375481)) (node (node (lf 12953329823) (lf 8855301945472603127860) (lf 12953329823) (lf 12953329823)) (node (lf 57730333745161) (lf 1103503965503078436) (lf 57730333745161) (lf 57730333745161)) (lf 1974385) (lf 918833285130780683))) (node (node (node (lf 221195) (lf 1026932871938015243) (lf 221195) (lf 221195)) (node (lf 95668988559498) (lf 119852807815226) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002018649834291348) (lf 8560054939110678544396) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195157)) (node (node (lf 14161240211) (lf 864774698452910104) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 1026932871938015304) (lf 3691421747) (lf 3691421747)) (node (lf 15101321435) (lf 104465013653546) (lf 15101321435) (lf 15101321435)) (lf 3473749)) (node (node (lf 14698111123) (lf 94565114118188) (lf 14698111123) (lf 14698111123)) (node (lf 15235326147) (lf 1103490769484300296) (lf 15235326147) (lf 15235326147)) (lf 1044962122311188646) (lf 954846692946640920)) (node (node (lf 2885984291) (lf 8855392017465150701620) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 1103509463866605616) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1666396739890462770) (lf 1116991671687872523))))))
set_option maxRecDepth 524288 in
private def p27186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174098412b80ba04aa1f4c08307d1024603e809084eb020413a47378eca1d62396c7650e6d1c9e3b2872c8de71dc437946478eba191a382c75d0e091a963ae86a48d031d7434046e98eda383a321c76d0c851b463b686e88d931b4436447258e4e1c92389c7270e251c0639387008def1c9c37b473d8ea21d0a39cc7510e711bd63a886f48dcf1d44373472f8ea21cba328c7730ca11c763b9873c8d9f1b3c38e47098d9e1c2236cc6cf0db11c6e38d87488e771c6c39d47198e8e1c62383c7470e0d1a7e3a3869e8c8b1dbc32246d58ede1b52351c76f0d4517fe3ad85fe8ca31d542ff400f8ca2003a326c64d001d192e325800e8c8f191c00746458c8a003a321c643001d382e065805b1c153936164827e9b4f13cc6d34e438342390a6ccc0891b3109de04482769c9703742204d7b81c235ea051c085014515563088554863b185418e43f381160fca124c067049109fe044827e84f3022413c427b811209ea13ec08904f911e63098478827b019409e45538c22154a2adc6110ab5155e30885568ab318442ac447f8c2611fa23dc61308f511de309847688fb184c23e431b8c2a0c6a18fc615063d18a630786289c93012c6c14d4b80ce352a723c2d1018139162e086349c17382c03646ad836e01940ab86ac9c8701fc07481789c83106c21e4e3f883e35da71ec065036e057409e4e3b855e033c1af82d69b7701140318dba9c73148c2204e3781c2110271ac0e108791bbe36786ee8d271db43494e3380fa0324147803b011d38c60738141025538be0158015076938b60db80c09c5700b41db4101826604026b6c04b1ad9090e02f824280f3018c03c467780c638aa057c677015d38ae25f80789be337c40494e2985ca0302713c35f03a5389606b819c9c471b6c32c42db80b60b6a39ac7570e6938860a981d48dd71dbc3754e1f81120afc06043f581160fd2179c2f301813876060808503311a16342876d1ba9386e0bb81989c330b146df4e1784320d0c16b4dbf81c60302001c3230005362e018809285b70b6c6c58dbe9c2b035c153467b8cf602ba338c0af0ce21db432c80709c2711cc0ad84c69c23016c0a3812c87db16c41f64e0f8ce202ba6e1cdc304851d5e3b887570bfd383602d803500d9379602d8dcc9b9f016c01b83dd00dd1abe1af82da8007016c6f2871b0d5e090400580031b9d379602d86610d1a37926ebc0891bad1b5e3ae86d68dcb1b3c3724df19be202ba339c673015d0b1e04482c69c1737dc0e94e0980b60314047806f1c0f19743344e058686272619e89c88d730cfc1a18a748cdb1ae438d866c858f082c163827e9c07111425486549c03364c28a470d8ee21c323b1c7650ec519e633c80ae8df71dc437d4dff848a0cc26fec24b066137ee0da80c09bf307c41b54d5f8b12357a33fc67f0ede196a359c76d0d651aae3ae86aa9bef1a7432ec75d0cb9377e070852303f11ad635a8ddf05b1199e3b786668d7b1af416c4dc98bfe37243944df58ede1ad26f9c1f106d937a602f8de89be319c43b686649bdf032414782d88ceb19d40574ded815e0f0433a86df8eba1b7a6f5c6af0e361b8a6f4c201048536260238d889bcf03840604de580da00040954de3811e0b5c6f0c6671bbf1dbc35f46c581160302344c75d0d11193e32786c49bbb1db43424dd180ba37426edc05d006a032c0a38dcd80da1d3e057874f0cb11a9e6e686a69bb31db435346958ede1a526ebc20504fd1b6e3b686da9bab1a640ea4dd3819e074c057874f0d3137460758649815e19d4324868902591ab6078813c8d171a2c3a386ac9b9f04ac03686851b9b1db432c4dcb8ede19fa6e4c7730ea9371e0678dbc9b8302246e043f781160fda6e2c64f0d5d1cfe3b8873e9b871abc057864f0cf13706164827a8303021c0c04dbf840209020c0c0f9030136f616b86bd815e1af43a7c76d0ce1194e329874e9b77034403c4db9845e0c626dbc0870301365e6b884968d9b175431d4657895616646cb462b8cae1b32107c613097218aa106c20d041e18326cdc4f51b35195623387010c4619543b44db5826e0cd26d9c6170b22187a363c7710d8d36c630a8305063536be4b4833d12a936b630785ad0c51189e30786269b57081c0174da98dfa119a365c7730d95369e0f38119032d3696309844d097613cc08c84789b470f241c547598eb217fa37ec7650df91a4632a86909b431be4385c7730e15367e38587730ebd189e2d0862685cf0bec17380c09b3b00a401585369b3707b404c819884ef0b2413b4d99858e09e26cbc61f1b2b144c6c9c7630eca1c826c8c01500560ec26c7c38107e13636045838107ed0c6630a83189b171a9c3b686bc9b13018c06c816300f1361e3708d858e8e1a2a103c207041218321e5c0690795360e06c806302d201e26c0c165098d35fe2e286348c5b183c3164d7d8c1e18aa6bdc51d088135e606f82fc87e3022c1f84d778a4218d26bac5190c6935ce30a822f0ab535ae045837b1ad535c60348379079535be03183ca9adb018c06e80789ad7101c1f84d6988ae116430586030632359e11c8225005d359630c84af0c45358e27a86349ac30f9c2db4d5f8c4214fc6aec7610e571dc43954d5b8c0635662e28d5789da18d26aac60b1aa7091c19a4d5187ce133a6a7c6190c4535362288453005d352e10582c70491) (q (ReplayFast.packedGroup 6 0x342c19c8cc886970d2c406c1e906d10d2e6628da50112021c405834b19fe0ce4661480b810a021c27781eb03310d2e40684a1108e0d2c405480d90920d2c4064cc58112021c6628d05067634627c6c023017204f47c586551f1a07a46be885f867a217a7c6c023017204f47c58085010e065408b8d7d067e200232ac023017204f47c586551afa20ea32ac023017204f47c686ad020636944108807010a021c30c819909d213bc4128827088a128432a4f8d804602e409e8f8b1b4a20840428087032a07ac4138085010e066c27a84e9103a20940458d7d107620cc25083e71a613e2e042808702b6057c0ca4f89895620627c3c4c11af93e1602880a29b2f04dc2268d9708ed084610882130c193e0e071843e8c87017c0fe86429f03159c1e34f7f8106109c3744f7d81aa0a4c0514f7b81be3de60dc80c09eef037c0dd80c09eeb17d421e4f7383720b0c1b1835a966b165c2c98b349ee30d145784f6f8b1a16442c48b2e9edb35743104f5d80ca3d727b5c4ef096e3b6e2268eda8a8314a42a04f698c32187a7b3cee50b693d962f28f638ca61d9a7b0c7610df6119a4dbc9b7068628ea7afc34311813d7603484989eb712141c286390aea0f2a35ac5b10d693d6626583e89eaf014c0934f558b620faa7a9c51d08753d463cf83430f293d3e72a86689e9b381c0474e6b808239aa7a5c089059203027a4c3db08c612ca33fc3db08c601bc33f810881fb03f46db464980ba19227a3c057005d3d16299860c9e870aac0ff828304e50f06216856107813d066f082d89e7f06fc164835a9e7b144c38f87210df61d8c2358467079e17ec30f4f3b896e0ec279cc29b1e6f03540514f3589ea02840ce4f339d160db2798c5270a7d3cbe27785249e5b0ba41b64f2b844e0c62794c11706353c9e27584769e4b115426d4f238e1a3be2790c38107953c7e2df843887ff0e541ff4efb8a7a0ee63938740875f0ebc00c83b887ff0ffc77d8edc9e3b10441dc4f1b81ae028a78cc05108223c5e1bd83b09e2b18242ac4f1389ca113c23c4f118df61cac29e85fd08c93c3e30886349e1b08d418e4f0b826e126a784c2f70bed3c1e226847a9e0b08bc18f4f038c0e15542a9805706fa0ec2780c44d08f13bfe30a86349dfb07c41b44efb8e3a1bc277cc71f0a253bde298802e9deb01fc0418ed7088a36a66d4870e9de70bdc1b64e458c2239120e8c1d10a2d3bc6090847c9ddf14c4297802e9ddb12842338103033a3bae0e485169dd3113c26c42f385c20bca773c5d91dbd3b862ec80c083df07bc0f080c0912b048c18e488b823211e2440c2d10bb920b63a286f708011fce20586348f8322043e086350c2a1fcc19f882c910301fc041807d09e613a427a888b112a220476b87110dea1002456c20504f11f0677087c09147020c03e84008f8322b445185c30f8122b64568edd8106020476e4ee1810601f43a286f71dc217143e0c7c1068220b2772c7630e813b8e17483669dc310044404edf886e030276ec5290b713b6e09184789db30c6c02983189daf1114267400780be1b8c36f8dc50cea001c1214ed5810610a43744ed3810a034c0604e1d89ea366c70e47358e6a15aa73fc1d31cfe023a768c6670db93b3e71180709d9b06ec6f34ecb9bba1992764c4ef03393b1e2e284229d8b023c73f81d49d87120c26c4ec186be06947054ebf88aa138c27e84d89d7b04f424381748d6b0a0c0ff86b49d77147c31a4eb98062024275bc5ef08813ad62ba860c9d6714dc3064eb189e23abe30986349d5b13cc31a4eab85860bf2754c38507061832753c1910c693a9622684769cc30a6c7304ea38626041a750c30506313a7e281863c9d3b01bc74dce0701211a860e2813c84331a8410c4e2d80ca38b274cc5f30c693a5e062803100d93a5615b86749d27071c1ad4e91883a18d2747c5bd0c6905e619d81ab02f13a362df82a49d170b0c0e38dbe9d13071c72346b783fe09cc35b821a9d0f036c03c4e8586e20efa741c1c300ca391a740c1d5012239fe333869a9cfb0cb43064e7b8d0219a273cce73088119b60678039050e19b273bcddd1cb539d60968d850c951dc673980d30ee139ce2f886349ca3394432c4e71805a0eca737c60f0c6937563748dd49cdb044410f802e871f0e3c0844e6b88c60422734c4f10c69399e103823a9ccb012403c4e6386b60b4431c4e61883e028a72fc1c31cbb03c409e4e5b835203ac0964e598072023a35ac2ab0d6a09ca72bc70b0999395632e806c9ca70de41d94e519bba1d1a727c0d70836028a71fc54f1c630de41da466d811e19b41394e118d1204b21bfc37f06fa1832707c04f053a10840514e098a0618e235bc6a50d6d37c609384f30331378e1568ddb819200ec147876c9b87038421d4d8b872611923b9c33f020d1dc62208e3f08791dbe6f583c08edb01f46f1476580fa37c23aec05f1b851d6e023807885b70ab416d47598346376a357c2af0d5d0fb604183ec8eab01f47044751834638c23a4c0691b7d1d1e0d18e108e8701f46c5407180b601c2036c05b00d901ce02d807280df016c037417980fe05e2120c05f0481024e03e8092812b01f404a4273810209ca0bdc07f02f50f0e03083c2878301841e0408f80fa023a1f5c08307d50efe03083be878f01841e343c580c20f12096c05d025904be02e812e8263) (ReplayFast.packedGroup 6 0x17d42038d371a2234c4216856706ee001c1e342bb9fda02cc03482bb098e184c23984711cf21efe3df83dd07a234b23dfcd1d07ae348a15dc4bb20320f5c1e880b30876400463a80b308820f5c1e8806700c6008400882bb076a3fbc2d4826519ea099c11585ef05ee34e42b387be857702cc220806700ca01646758d23196a333c7f585f50196068c6928d0f00da10b415d85670cba19d4004c00700120f1a63ac031006a31d46028e91190531d60108011076a106c644854f18e9406680080b3087601a46038d62a02f39cc74c8266a02b00c47a7cf4f01213fbe2ce8fee8ebb07f43ae4e01804200442de85bb0765214670086248f7f21441a287be87d30ddc1f44dd18352374273dc0911cf60422809c5bd07e5404615d82ad18ae17b4624500f8b76154a806c2f106d9402e2738efe991f01940318c8ea0130cfc40b454d804200442a683b4a00f04142354c6b80d2018c635856718c140160348065089a125a0a4cc5102923102647cc8f200a30f4032806302823102802c065191e018c6214c8f991e051c0a68c8c991f323c0a18caea007051c66a5001816611042de843a9fff02cc7fec4411ff710ec27a8e729cd316f47344ff980d2019c2ea85809fef105c31a47899fde1e227fac4e90c693fce034806500c632dc626814719a13fc62e182351e2b3c5418c4fed8c5202cc7f64fef80d2019c296857e9fdb16b42204ef99f963be27f5c0b31f61001e15680068ebb0ab43ae4fe989d206727f3c371079a0efa7c9c1fd1b170aec1214a55824e13cc23b4a5381d205ea527c2b1019219d226ac4d51b6d216e22b83890c1920d626b8d8e9023186474f8e090a060b44408885b09de28b41ac8837106a030453b83450686256c0f789cb012e18541828fe30866115475f8fad0c19216e7e98a2c902313bc19e8a55067e0d042818e091d3e186442d881113be25bc524c6151afd20461688fd306aa20447f2485b867a3a7c30c885b149e0d44568485b8c323a7c19e86ad14a617ec2fc885b0e821bf452484a51b1529567cb885c949329241a88ac294a7294c1a88ada90b738242e4850314aa216c7e98f9314c93f9621980c09fc706647648fe181e636da7d6c38907e51ab62818e091d3e12dc7ce87e71f5a1ab4196844d0c26124c23b8eb51ae12b9639e871090b7295474f8e0905a2172442d885d147a0d640608af90b660f9c2198ad094ab38242e48e9f14aa0d445728ebf1fc22be252ace090b92295475f8a651fc30f942d94fdf8ec21cac29e4fdd8baa18e27edc6170c3d3f66226860c9faf0e5c7eac5290a793f4e1a8863c9fa3115426c8f2109353f3e1ca85970a793f360dc8f4a9f97127c2ca8fc9872e3c427e3c6331f8b06640cb804d01453c5e2aa855300ae3c5a77dc5291df616ca7e1c309022a0c727e0c5cb0a5616ca7dfc5c501420a8a7dec103063d3eee6928c5707a234ba685cc4519d60f44676474d99c633bc2d88cf68e671c9c3a646c98b4e1b242c28d0b1f4220dc115882b0b2618a441d46c9900e169c0428089010e342c10a82e9044e08ac15187d3105618cc17f88330a5214fc39986c9062a040c0cd4d0b8b4e02140448d0a9f3f3c242d34f89810a02242e1823505493c26042808905d2089c14f4eeb844e0c7a2d3ceeb0b4e20ec7848837100e18643cd8f890c42188c2c9882b068e1f4c7cb8f05104e048c25088209f133e5c41387690e4a1d9c32988371f123e7c27b86390b92178c7dbc59910313e7e7cb8513104d3c267db802501763e7c12482f701623c241b64f9f85ee3edc775879b04c23eec1178f9e9f773edc17b8eeb0b4e20ec3cd80b106da3eec4178f098baa3c2431c85bd1ea53eee41582f7010a02242c48fb99a0e32241438d129f6f3bac2d3883b0f3602ec01285850b520bdc2d1882b049220bc40c8f97104e12ac7db8db31aba3cc27dbc0b10026085410b825f0fa601e418f816306d9169e7d785a69dd73edc7d78eeb0f993ede77585a70f9931f61478c7c8b4f02c410786290b4e10ea7dac0b108813ece045808709d213722d3c4f50b4d3ec62f584408b4f02c40458085004e004c2d383b5084617c422045a78162169c2204faf897a35f2775c3411dd53eb62268fab8a0612527d4c1f506d93e9e38084649f4b16ec31a4eeb8f2e3e9c77587b09f33138c7cc4eeb8c323e5c3dc84a10c461d843b486fb0e4a3bac7d24fa789e60214043819b02460cfc3ca4fa5810a021c0cc819509d2040c7c787b49f4708ac14f4fa1810a02241788cfe9f2f02140438f969f3f0d1c3e94f9d89d612dc7804f9b8a5214fa7ccc08b010e13fc26e4f9789de07c40cc4f958c120c727c9c3e70b653e462518f8f888a119a7c5c08b010e13947c547cd86821f327c6c52904de0f9c2dc4df1810a008c00980871be206527c5c44f09bd346631981989a170ba414f4cff8b7e0a8a664c6330c5702240428cc8864f0c9c315862089c3022c04384550a121382664c2e90545331611382a48ed718643b54cc383ea1f9a3b5c3270c4618ae315876a9093095c1b647eb8e02119a3f3c5030a491f86045808708aa137a32ac03100de381c3a1434b8caa008c05c813d1f163e341a58f8d004602e409e8f8b1b4a195405d801b010a021c1ad81e91c3a202c0ca8199022e13a419f87e70fc21fb43f584a10ff2022c044808707ce))) (q (q (ReplayFast.packedGroup 6 0x33ea656c06500d2019c65980e7016610ec1fc8033194a19a4344874699533134003814d019600cc6548e550d3932a62878c4d000e053406581d4989b01a40318c4c840302041008644994b031c0484ca389e63c02633c0390211318e340869689db008400884eb09d9226e01c80c71cf511262a9860708f9002665384c6800f112405984410012319c003806900ce0194031805916f230f46268c451882312c2158c4703620dc47f585f51f7631242b383c70dca226c61d81931ce5226e03e82ad019219ea224c4490012226c031852318851126224850f0012319c44d800700d2018c0d38b79189a312c2158c470a3e1b3c6518c631875328e33780b300c6016403e80c7007a19ec808843d07f20242367c06300d2313421586cf09f5318e31a88998166107c631843c889300240338063188900260348067001233b4004889b00d2112444c851f180e18d244cc00918ce01a43df8c071ffd112622480370012319c44d8007017a02cc034806500b2007c3df8cb70be222643bf81b1087a349c7f98cd10b8a020c21380cb04f2340c1598dcc99370a3c049477f8a464002224c06918ce002468e42bb8ece1892004cc67113601941e880090576326c65a42bb87a2319c0348c05057500261eb83d1000e10ac633889b016601a4033806300b2328c0d887bf19d611242208feb0bea3eec6878567019a00244424449885612fc0d8849d0a1e12f425b87910efe18943b086fb08d21124222812d09f21b3c3474ca380ca32d264dc14718db148c6674c6b8cf61b3c27c4c67987e319c44d8021002211bc20b83b098b30f541e68c4a9137001c27b8f5c910b033415686e90c921964000806c8a9b0f4c1ec8c5888eb11d469d83df1a7d11d61ed83dd1a8d0f861e883d707aa350a003c3e1000e153444d888507a20f5423a8c6b18ce347a23ac4750a323502635cc3f183522162a68069110a34a244bc40d07e1221600383e10a9a226c44b851d00d2019403183db1a3a05cc802888498cf18d4632c0b30832380421e489d883218d244bc0b300d2351461383db07be34f46a4889d112d22160108011110911d6010801108ea13b627683b091370f84003854d0a06226a35ec28f0d79317e63283cd18bd318e0088f1b18bb16fc31a4c3f8042004430986110769226e034806318ce318c1e68c5d113622760108011082e11d41d8489b80c601a46318c67079a31741e98c6d170a02cc44bce730c6a106421e454d800e018c2a6851b18a5153600388970a99226605985f1081610f244bc3d100d2146c695454d800e146c2a64885876a0ec42e090288a9b147c25b8d21004200441da8e45076111c630885c11ac5001e1f080071fda227480c854d093a225c44c85910c2e187c3b086fb11360f44238849d0976221244dc007112e22647f6889d0b22018c62a8007112e226480c806700c631142b38feb18ad22162358884912f15341f08007112e30fc7f6889a988f31541e78c4a91372274031889b18a930fe05980690042004444b87bf08e611047f783b4912f02cc811454da00a40640038fed113a02cc0338063110a12942a68c47187e316c1e7839718d2225c6358440987f001c7f6889d110a12942a69019004200441da806700c6311c0598441187e31ae7f5859d18d6226261fc06700c6311c6348ff90aca22622a6c0071fda227444284a520320f441eb88850a9a189244dc5910b2e166444c88971fde226a5d6c4f11d4922c6059843a8a9b1d8437d846a87c3018c034854d187e329400388b107c2146c65183db175a326a64fce7308792eb6034851d0a322eb464f43e1800e1534458858500c601a461f80b31fda2274220843b0b52168c44b889907c212741ed84a51936221420b8f0087c33fb444e86170c3e1d9c37383e1071a0e5c4428ca789e23286226847c9163018c0348c3f194a02cc65383df1946146c7f6889d088216442cb88b08a9b02cc6d983d107ae0f54748854d19563284656851b204115366d983d10a9a3a4464c454d9b660f441ea854c993f02cc7648e731c8132762cf83b48a9b3a4401080111f3a32746548c9f1e7615346b14c9d9f3a3a4401080110a3632742a68d63076136ce0318c3c916322647f788968f1b19443af400780c6143c0038c3d0a1e001c0348063189a3fb48128fed000e02cc0338063188a1e342208c551fd6407c62b478d8166018c003844118a2019c6228fed004200441e78565189611cc1da8fef11623cf444447898f2236cc312878d0b0a165c3c4502d8a5a1552815c607092d40a600e8011024e409e30a8d62a03f159c2d1901e80070ae400150258956127c256889102321e42811c5a30881408621d90011fed407e80d88b0a03b13c4780501b9b2a1892748c0210022184c30883b517553266059843b2002358a64ac4091ce5324e0188dcc800f02cc0348007192a2ea4220843b07a20f5c6498c991907105c7394007800e320c0b28470990702cc0348c83181634a41e8843b20023fdc68f4c839fda12ac24f9005112131d663a83df07aa34b263acd2907ae34d2238cfed00d2131c239861305773ffc3df40079fda0194003813f095a3fcc1e882bb098e11cc65a8147199d0aee65c814719a5001e7f680b300d2019c0328063057605cc3c884ab1a5232e46788cd307a20f5c0d184410876032c68f8d350bd6) (ReplayFast.packedGroup 6 0x3cc23ddc0d71cc11d0e062874289ab070426a47b7822e36c23d9c5a307951ebe1fa83f3089e0dec23e47a9859603023d1c343067e204a261c3ff09860cfc418479d867e0d1c3cc46f1868e1e8a261c33f068e130c2e1879889870cfc261808300fa0204378882d0b711c4e1748df88de314a441444c38986170c2e086f08b6f16ac31444c3898621fc2e283470f75130e26185b70e2616f438ec3470f8d1c4e2db86f1868e1ea22dbc5bf0b8a220a261c4c3068e16dc2e288608b6f1e8c261c3470b2a18cc2db85c50f8a3b7429487410e8a1cfc3b187270e261c943a58fd70a7a0d0c3d7838d0f3a1bc43e58d7d093a130c3db85170bce0724169836c8de301fc04186210c4a17ec24e84cf08ee11543d945b7867e206a1ffccb7197a1fec3ed83ff0f2616dc3ef85c10fde1fdc2ca8cd08b6f020c03e84010de21c74385807f01021fdc2dc85fd1aa216dc3f44cd58b4a18a21ffc7db010601f42e185c50fde1fdc1ff87de99a33b742948741051a1c9c29f45b7810602042db8ccd8b9232fe2848638997b020c03e8cbc996f020c03e8cb70ff632f62de85bb0fee1f7c3f78edd0e8a1bdc65e8402996f32fc65b87df0b8a333265fccbf0fde170c666c79306821f4265fc5950fb532f61ca87da996f228c37b87530bcd32d61a8863a99673b943114c998bce3d8c31246a78d4e01b264ac60b06690f0e1b883c299030a0c71d4c7b8596177263ac5091e4931ce19f833d118931b62c9858d154915061cc854096bf13ac23c458f8b2a163c2cc8b5e98cb124419a4c5d8b0e16542c98b3698b32cc47b78b2a987f00c461f44d581fe1352627c06301a2391a345c68b026131360b08dba989718341bf8c498a6a00ba623c56f0795082e1058d98987f03147a6806c987713bc62e4203840609225f3c04b00f1221630b85271fbe18823c6c78d0c411efe2b38d8a8d4b13d40ce421b8cd21a9410d478989e211f23c1c5c10c22355a3bfc44508c91dd638f85168d9f00e474044ed8c06126a010c1a3004108fe0638e7e84031074739412b80fa020c63d405985621ba2010c0cf0c91001e0038063004201640958143028a3142095c059110a01940318c4107aa32e202cc007020600846478063110a01940958c41176a0f4402c8cb48257001c01081430256018c5bc8007020600846478885188e148c7ff412b80c6008400381430206323c5bc805981661dfc2918ff70875008603180650402310444280070206008462c8c5102561a3c6c286e5047e05ac621877503460164287851b0d9e314a02cc06300ca31040d18885188e019c62280b300d201642208feb202217d47dd8c49085a033c057423f910a018c625837118b231446238067188a01a42918feb1f7610b47c0412b80c60804442802118b23144059823f0a4610ec4428063004208046238c5918a208fc29180b308822de42768c3b192a04aa276c41d0ee108fe0318201000e019462080e71886068c096412b910a018c1008c4f084a0fe4003802118960dc462c8c5100ca31040338c4516f201640958c430efe358a010c0630402019c5bc80b30042105c2769017088104ae01c807d01ce068c65280c70cd2199434486470dd208fc09544ed80420fe4003806304022de42768c3b0072019462080e70ea2310c0d18ca51c2219a23a8c52317cd0086003810301660084008843b1f3a0ec2276cc650166106c21d84ed0c69080644280b300d20f5c10080c501961d443df8c751912335c20d852308751d4610080cb019a031444283d10ea2343c6408c9919991d4610080cb018a22141e883d5016617d421e84410ea2106c6368d1e8ea331cc2918c868403001c019806d110a0f5c0038033017a02cc034806700ca016400f865b0cce1e0c3df8c7519ea32f43a8852301ce10ec1fc8407083634cc64483770126080414082791a0d1e0e6268751187e02cc65f85230876320c22047518cb2377432d8007006622141ea810300ce0194031805902d61dd43c18cd3197233c465987510346039c698842506ee1e22642c1a318e3039c0964789990a19123c1c063000e040c032816b187e196c333888500660f540598c651d7610ec3c183f9083631c465b84f71fda36543c44c71995e32946384cb7800e19646ee80e7196e3354667c1b1025932de00380e71ca1321611f86e8989b19646ee888507a20f5400380651a3e32d40738c4d0a461d1c6674c4d910a0f440338ceb0cc2193c32c8dd9017a02cc0348063003e11047f585df0bea3eec687856705620b646f4828104f23402442c0b300d231344428c0719a232143df85231ff932166688c4d000e01940348cb70286221401980b30a4610ec1fc841b190a03147a74cf98cce0242668cc4d00d2301c4428c75197f2f9c7ff4cb380420044656c4071ad632a678983b0993330fc0c8877098f30a3c0474c2b89e632825f3c51d1eb92ee61ee8c18910b01a44428cd0800706bc001489988be0422442c8850346019403481a7197e2ee4003810317ce35d428c889903392f9e032806917723262442cc4d000e02cc654843b20022f9c4428d630206308e318819c910b02cc220900108760534034806500b2106c206841d0c6a2ee460c8c2307ba020c61485f50bd62fe4615842911092f9e059844108763134034800700ce2f9c6568c790836107467c8e7307ba)) (q (ReplayFast.packedGroup 6 0xc141bf50e18276126a86fc4ef1cdd03d607a80f70c1939ee0f38e7aa1bb06ec0cb50db833205940cd4ec789ea3b1a86cc4e909b10c0618082ff1449435e0798198a1ab025c0cc50d383de030404b8cc2a1a3117426d50cf84560a92866c4ef0c69432e04b82ef0545432622d83f2a18f0d1c4f74917919612c44f248b9922e129425488b8922f25d425888ba9213245c25284a91211245e58884b1122d42de01190b68d43125c35084929f9f14a47e750c5800e0d1c3d050c184d64302861c28f187d43061f285b8a17f16bc13150ada15a286285ec5290b6541961338e6504c12da62c58b68a087419482150bba1560c6285cc5031fb942de009812720b942d60f88ef29dcf3b9c31c50b38b0e172c1464dc78b9e371a858c2e706d942be0f48ef2a15b16544f84c498c1a14cc62444678df2119a825c38d20950aee15d853ea157087c116802e88070234201454187323fbc2a050a988ae3d12853c343136542962ea8fdd21473a2c2fb46438da2199215dc72f0575086632181fd04310a36146874b0e561cfc7cd82890b6935766ae8624a143187c6aecd5d1f3525261a28948a09f1764173904f0181395e72b8728a13f05dc0cb4ef9893e3be21dcc347133d0a3629485e5050a0a341dc85b4a0cb0d0c8325043a086277a2dac5290b69410e1a3896e9bd316547e58de8a03f16143144ae595ca16ca80cc34712f5273e80c89cea023407c1a19010a03f407c4ec49cfa086273a80cc34320314276081846a9cc30dfc1d9454387321dfc7308542a06f0e6481b509b832e066484cc04d024d425e2568b14a12b129c4f450938b9213dc31c50918e1e1c443b1873d0c4217e42da508f859618ea846c0e1087d3c8e79184cca11708bc2ab508988ae1832843cdcb0db942161a28978a107047c11c831c8ea71c943a940d381a64206028819aa0ff04147c84fe38a5a155a37ac5bb1fc511962dd855a87fb11141f3849f072611941fe86f50dfd034e0cb819b01a6028a6a8c4451aa141f600b802d076141ee0258262a0f316a4118855aa0ef0e8c2ac4b29965241ca812c4a1094a12a44814f679ece1882811d025204541d61a389829653128c2538b2899f741d45694a0199f627c4506849f140133ee83b8cfb0956279283bc9e9094a27ea83ac4ab156d41ce4919071921a127c48c477d800e1df2837c53104421562836c4ab118d41ae25889e89b4f13cc08c8da71f0a066a834c52b0b9616d2833c3451259419649f834513bd418e0dc8196a0c316644f6505f816202e40fc8df0a0bb021c042819aa0b7065c0cd80d303f141661fb8422a0af0afc13c5055871600ba6b0c5c90e7e35827d2c6111f493fae2dd8feaa0a70dec1f949a3868e268a828c5990c49413e0f6836aa06b046481a504d848e14b42cf857ca097110c23b44cf82ee133a824c5a50c592d865b085930b322cb25b0cb610b2e2ce2811d02313c114d629a860ca08f01e41345045830e11f2821c34712bd3a9624e8ea4a083357430f503f8a6208842aa503d8b7614b42ce85528ebb033c3ae503b80ae014c23e4f6d9eda3f5281cc5c91c1140de7d38fd49faf0e5c7eb8fa79f4e1cc238dc71b0dc540d60f4819ca0670e641cb8b02a063127c1cb8464a04b0d0c812502f868e266a814c3991e2140961a38970a0470d144a04fef9fde1cc26afc5270c2e357a77bc55b0aaa0eac77b502185ee0d9a80fc34712d140661a28932a0230d1449d5005826e1252714c2f91c513ffe2cb8fd69ffb0ec42ac4ff78b2e273a7f7c70108d50e261c485369fd716a42a94fe38a5a16742aa4fdf87020fca7ecc22b054121c600388709f831ae44e44fbb8b26165c4f74f818a2a364e6c9861e9ef7164c2ca8b3a99a33dec6684ef189e20ea47784f7b86860cfc5334f75800e21f241fc007107d3dbe0f88cc29ebb0cfc54f4d95867e36527a6c02b0032049a79ec44501423cee2508e6d0c493c4e19e89c69a8f270c4ebc33d13ad35166a2833f1a8d3bb61a1833f14dd29b619f8a6c95e70d0c5794ec585fe0c5275ec4a10c3e1d84736872b0bfa14fc10a8d3e9d230d0c56a4e7f85da0a9a73dc1dd018139b627a87610ed21bec3928eec8f1b14ac30b878c9cc31c043984e55842608142aa4cb38c2e32cc7e04e518b1a3f6a723c607092539163b086209c431d843124e018e7e37a63a585e29a3f0ba468f4dd988b218326d9c4451dae36842324d9f88b204e424d4d9980ae0ed26cbcd9f0c4136561a18a7893bb128423549c99392277205ec01f017a09fa6c5c2ef054d352602982a69a8f0d0c5354d4593820cf44e94d43817e07e26a0c5171b26189269fc2e9054d34f62cf8554846f0eac11b85589a771cdc3a04d318b5215521dcc3b90a7d34ae24f84a11661349e1a18ac49a431d8430f4d1f84560a9a687c00710cd340e16585f69a030bac15347d9800e1f6267dc49f094227c2668c9cf067a26f2661c4ef1fc532f60638ec4996f071475e4ca5845a39b23b6c0c90ed922162c4888498f3033c63c46cf818e1b3a527c07d149d326e0658e2098cf12ec6cb466d855619b2627c0dd0eb50b6e06682da966b0214627488381d2319a23ac03b19350f861f0847490ff184c7ec48618b122cd2416c0e31ee91fde1618f7a8f9712fc66146af819e1aba1f6c42907d91d5601887548f8f00e465247c58b0e) (ReplayFast.packedGroup 6 0x1844307861323aa475c5a8cb4f16a2165458a51d7820a474a8eac6110c1e249c49585951219474e307861511ae129c4f851d18c0606ec0db8494a39b07a40ba51cb8bb217da0b6c603026a12540dd816ca2b7040c318905c9ecf180c0328069092d03563188e7b018203540ce49218bae379a48fc1eb0a49246e29585cb0b1a3d9a488c5cb0bc523e63098eac8f0f1e1c66a89228f0f1e1c48f48df85ea44ca45ec3511dc51e1e8e6891d0a52456c4908593117a1e1c43888eb067e0cf446788f90c2a453431a902711be13cc27489110c320c0c489891b073211146e48fd4917b23ac8e585c5068222f28e7cf111a4139c600b8e70a397456c21c4e0d819a38328adc8710f0e168c8ad85bf23954736296859f2392472e45e834111d5472611585c30aa9471e27883a708ed450e8a1802ea14716ec851514d86a23f4c8a68cb4a38b143431e4ce788aa0e1a159c2b705660aac6734ddb86be0abc6ed51c3889a470609b8496a31313cc8c440d1808a03428dfc04f1e35395e2228529073214f41f38e56a37b3ffc2529040a3773e7427584b71c2f015423b46a38d521aac35186c11c2d46e62e0855aa36f13cc23e51b58c62065a8d9c2cb04fd46c61238260a35f452c31e4f63872a14f2316c5ad0c5936fe0708524869704dc1a54cb99ec6179a1a5c525038a01941b682e3069636fa10dc03b051e086c23a46c38d3e1b0a0a4c14902a6051c65c43bd80c20ef437451ad8062023a8d5c28705560b5a8d4c03100dd469e05a843ca33f00548cf51a5867e256a8d1c6950d3546862a5919aa33f00ac1d9505b805a00ac187837e8cdf1b64337471ba0b606dc0cb45d38e36174a8cbc42f0a25461e2dd91869a7b14b469e432980ba017c194498b9b76097a4c3c5bf0541136e27184ff09b5261616985e68f5704dc0b947a7a03e262c8cb901f131616143d387ab12e6165c2c88987130938ae02b8e2b0475261e4c385bb22b5467619f894ea337015c11d5199a1ea00bc086831aa32f26242cc89728a6714cc1e4857ea32b048c6d85193a22e126a26fc6071f5a137a8c8c60b092922ee8c888bd094222ea4cac991132a128c45f5191895e12a44c6471589f205ec34a8714a31f0e54399c5e30e6614f28c6c5c10871462e1698266a313353423b518785ee16a42fb5185845e3a828c1cd4b04c1380670085b2a303015c889517f8a1243628bec343140145ee1b980430c9519c602d8670a2f315cc6b85177806603a4065817b227201ba8bac1b118e145ce2158fe6a2e310941bb83bea2df03a40d0817a9d3b0f6c1fd8e9ca2db14440d38c9a8cff00cc33f500381ba146c21d401f80ce018c008801f05ee097c13385a90475314e65d900318a51dbe21681fd0edd222e279888aa0131f6400390089ec73d8c310516b80ce019430483349ec33d8430f51698b7e0bc42fb5167842209fa63cc03918f132160a08c849d8f028476350798b7641e211bc5c5046d2cd60e38b3488eb032423a4e59818e39627fec4e31ff905fe274817e9c230514708476f8ace1dbc3df4dd180fe3742024c0491b5545960ad911685df0bbc16f80c0a2c718e48b0c2d10c79457e2ed863aa2bb038c1b650a39fba1754366859d2145456e85286cca2b317242f1515780aa0ec28aac1f7229534c62dd8d30a2a713145af5151a296453e31d863d229b0da41b38f77858a3dda8a5c35506a603028a4c3530c760b146fc46ad89d61ab28a3cc9718a2050c65c4d8b812e362a630c0850116108a62dc3e118b63184634510d827244328a2c1390669450e8788dd8826704cc19a43ab8b760eac83c40d181a2028a8a0c52f074a154a89fc55b0aaa14bc1d8513d8b760eb483c513b8c120cca429c8530b22210a89cc6950cb544de0f88ec8a26b0bdc21d913383da0db2898c0dd04cd44be500834315b9425e1d69096a25b113c2298db6a0bf13cc82e811920bd395672a827e9a8702dc6a1512b836a36da894c19d033203cc7ab512780aa049a892c1b90329448e13f9121816e10ea66ec53119b90e2e22b838a85c30a9415382e104fd359e11c8d6699fb06740cc811119f9447e2578b3e925f0cf44974ffd89fa3c9267ec087005d33762dd8ffc98fb33f463e8cdca227022c88950d1822e079c0ce417f82fe434288ec2bf04f5446e7858492a23302d421d427d840a09f288bc1bd01f204f288ac1bf1b6d444e1bd802ea1ff43fc54084a5152943fe25090fea2230d1c19f89529ffb005c0168ffca21f0bc415348e9894223a2139c5b104e544361e58496870f0e1c1f8510b860a1832630c3cf18c11176274845d02fe0fcc26f510582fa136a6b3cd6721ea4412884d0f10c19441e160857ca20b044418d510381ce068c324510186f243d287fc4ab14f943f62aa8609063143ee2aa86090a5e14c418e90f9822200ba87bc979094225d287ac307061200ba84bc3a5212d43c618590f09c9f014472750f39306265424f8990a1b3115486c50f1861a00ba86ed0dd120212bc58550dd895212844815097824643c2839d0dd20b52ca65949073212e2d2a878cfc3063a0c1c01750ef830a03e40b550ed82460c7a875c459061a18320eec19d033607746db50e9826e0cda873c117063d3c2e78584c695d712845104add99f62b1456e849f15d533ee67d84a509422aea872c30f0c19438e02a83b1024e)))) (q (q (ReplayFast.packedGroup 6 0x1e523e9c82f017202c43eb81f91f42411c3cac79506821f4a823c0b901621f5c0fc8fa11ea30cfc1a3879a8faf411c4178f511e1e2b943eb8e8d810a02247464ae5802600945724f519e1e20bc00980251ea233fc11d4f51a08e20bc0428089053e1f5e7a88347068a1f5a823c2f7002620bc78780251f4208ec0588585208d3c3e2dd885d89de3c3a417c4e1017202c48f481f909de4174091885d020620bc8f5834123c61e7a42ec4e123d202e405881f909de41740818123105e477419e87cd109e164c42e51dd89c202e405891e903f213bc82e81231f12040c41791dd23d713848f480b9016207e4277905d0206048c19e882f8f9a2054410877b104a380c30b882f1c120d142ea879b1f1247428f4cf9f060a3e7c75091df06c637f28f3c7cd0b2e162443b51e5868220da7c5c7cd0f92164c3de4f099f16006c04280270046004c012812709d233f2572c2ed0475217e1f38ae5099920ee30880b1207a16ec2fb843b082e3a62400c0bb01720d6a3e6c5850c52200441d87cd1e12217a3e6c7cd1075200680f8801067e20ea8f1c2ed19ff02140448cfea3c307a48ed836ca3bf0d441b350cf8b86021404490cea3bb0d043cf4fa3810a02247d151db85d2169a8ecc0bb0172169c1ad51d78162004c03c51d590be20ea8e9c425078d474641588370b2a20628c7c51b0881456e3f887fd0b2a1f7277bc5c11ded41c6016802b061d41062e085529c3f089c87340bd817a387a711d0411fa9381e2cb91bc9ac717146b142df85be3f926f5c5c31e1d379e11382a09b9316548c747439c0e1d0a6e2c0d91cc91f9e308860f048e16ba3c8c5830b5d19367d085a6825f039c097405f8c9a017c8ad87e7020a1e44252915b093a3d9c309834b21b91e46307861320e21e425dfc0731247388c8b847918c1e12743c8834b1245247e89b8919881a035c21e47e7a3a61854353c4a50952231a326c64d00be183c30986a7123212ac48046a78c1e193430984ad095e2c52326c49d1ece1934309805f0c1e2d2c48984b121b919368ad849d069718c474f8e090fce0b448e88de683eb07c429241e39b9214f206ace9f0fce0d4c1aa8de680bf017c48f849d02060354725863103ea0d2c0b740d5893a040c0ba81f503e6110202fc6a700ea017c50c86130c220ed41bd836f123e183c06a85af04b6095412e855d17a62f8c5f98c07181207f41568425048637ac1e340d581aa303a02fc0d5181e183c48f86a700ee18442d7825b04aa09745e9803f0aba12746028be317e6392c21e805f03fa0ab40f183f904861aa46e2866708ea2e4c2068c091d7e020c1b9864d01ce03a45da8181177d47360fe91b5855a090a83ac6670f8d2d6e0d386ce8d4f2de448f9075027e03548da86110c1e184c6078c050b5e0ebc3538c0707aa01cc32c840716b51a9e2ae8a190ade15cc028805718222f8c5c98bd31f26031435351b596f2184c30a846307b627941a18ab6a0eb18443098033007201045be8b6d20b3106c1d7502f8a1e10fa5adc6db22e230224d1c1af18e1247e5ad849d0c62268c48f41e38c62078c282852493472d6c27e81030c621474282849d134605ba80cc63103c6071c2924e7b980a0f346034e259dc238225adc6130c1e18545acd0af225d268e0c08196842f185430786131402184487982170fc32d3c6958b5883cf12940f3416d964634ac58640d581aa05b430a860f0c26280419f90fe8baf18c430886130c5e004c013808501621f841da90590875079e2558b4881ab03540f383d91a4d079e0f3816d01aa12747b385850c621844309862f1a4e118c586886b0b122c3c4d185250a0a175c76f49a3886e18bc0f18b5a83cf05b430981e721ba05b40f3915b01aa161424e81030c22184c712846312022c340a781510b122c3c4d18ec91b762dba4d1cf670c5e474449089a303dd389606a8d278c22184c218890d875e30120f3c6110c2612948ec416d81aa12747b385850c22183c309862f22b6079c1e983df07b205b4594843708620ebc60c8b7d00f236ec00c83cb121a47445adc92113460302486c1031d9105b6486816c96a3012c718416da2b61274081816d00ea301c593cc05143318443098e3082db3d9c317816d16fa2dfc6b880c10baf175c4d1c2e50bed2436308861300ee2df421a83ae920b12440b741e7a2b6040c30786130c2a2c544f88105121a079c48281eb1de6349a0f3c63103ce3892482c60f0c2612747b3862f120a2d6c172843b0bee0b2c7df8a8b068243ca482c49d1ece18bc3018495026a03041728ee10bed035624e8f670206183c4828b2722b62d4423189a3167a2864220849d0c6218443078613016e02d403b81e701aa47340ce8add012e026487983af05aa2fda5adce7b018207048da4a198c1e18544f881eb1d92035c21e840d08363b1c83a49a3964e2d4448281030c22183c30a849f1346284c5ac81eb1d92035c21e840d08363b1c81749a38206183c30a859514322d6c0f58ec901ae10f4206841b1d8e268a5a8c6110c1e184c5a84b278c22184c59391d70b2e16645a64b27920a127408186110c2a12942508b27164627ac0f58ec901ae10f4206841b1d8e4062593c6310b262c9c485c1eb0fcd241630891d523b61294254890b0b2624128edc6110c26475c8ecc4b10b2e24528ebc6110c262c342c98b12a3ab) (q (ReplayFast.packedGroup 6 0x47ce27884768e0b11cc38251f18a46370a8f7c0df03f147b619f8932a3d7125c07886a08a2b1454499833f129914566d68514a3d316ec2aa45159302048c4ba91e912be3a846be8319093a0c1c28a4dfd999632c40a38c448677338c19d8ce88a2b3ebc4bc862919aa1454169836706da36243d0c25f0ea70b341244723842a357a2d2c3511bf914562c285a50b561e843d2897d12f647a44af851503920da41b682f522951456293851506a225344a3861b0a2e1c7c39191e50ca611142f28ccd12ed145631d863d0b9213dc2f287530a2947a619e894c92bb0cfc4ae51e783e645728f2c3030ead478e10a90e68cdf00f41ce866f01213de67bc857ca0ab04842399054a3bb068c0ea5177829e39aa880c14d22ed3a4e8a591c51dc101a6034910098b310a462c470580aa3d341da4703859a3a4a259c029005a41f477b83b4815312cc38187050db61a741df80ad015207528e8ce630c79472e1ed916d1bee347a8e3c0e90cfd2da61e88b689eb3109c7ac515b833201340cb4b699d9e45c25b2c245069a43a2430ceef046a15622c7c8610b1e2d942cb859116b92d962c78b6916c91406280882a96d314e42c78b68a28f059c62748e58b7e239273fc5bf045239fa892c2e52395441687a831c9f2b3e542ab4d1b873214f21d4c3a90f11331e68d8d070676331a86ec2271d41433e2e282a69bfb0c147508dfd06cd411e1a88e9e9f8f0cf455c4d938a1a4382646cf230a2617ec6c94c41838236da61ed147187a32340a88c40987b052c0a28c3c9f6f0bc41b34fa38b7e171421e484f81c611020a4c149109d3c3622691c682230c240888f0c8ab3170c2ac4f918682270a7c5c02f1a9a0e848db4f798c120cc269ec5c3045634f27aac2d11ef13c260678f089ea306fc8924c5d858a17bc17e4c5986e63d52430cc5910c2317459e4f4780a2444a78ec4111f093c5e140820a9e130ac433a4e8d818601c271cc0e10bd638e26f3c379188d377e1eb83c09b53069c7bf40739b0a197c0394241864609022bbc5770c19347e065815300dd33fe0af8dde84e70adc1394cfd803201e238cc677088113ee8b984fb0e321b82662c37307d532be0d282af0dd131ce1bf8f4698870b2c1f9802d04fd2ca60b08d6c932b101c829497189ae3632489c097033923962de8fc685f30be406e826891772ca4457d0dd204a12c4255891291530cfc53548a5895212bc5a4488d92e20cf44ae487b8b7e0bb46f34877904a0d041a289ba90a71204306484f99a6310c0a58cae90770cf44a8483791762652417c13b092920ae2749104904b0d0c1a3833f1295208663988e50686230a40ecbdd102b017c5d1480786e20f021dbc057076d195606286548ffb014430886131e391f4e57282a48f9b148c26347c980a228623ded0710c19107606b841d08751ee62228da909991ed623183cd12011e9e29d8b0c8eef2afc19e8a8485133c5c1d74023805a0ed200dc2890036008c3bb87b50f4e1e923dac2890f7242e43e685910512006c01187770f691ee63e685910512006c01187770b0a1ee43dac7b5068a1f0a3dcc5d510751ed642987cc8f3f1bd412482628eef0a24326801b05123e848c2879480371f343cf85970f6a1e941a387b90f9a1e7c2cb8289003616143bb88430fba347c7cf8ef305ee091c0b182668f731ed419e83450f351e5e09187968f6b478c144479f8f3e1fc43da8343109d1ed63cf87f105123e841a387bc8f3f20ac144888d06821ef2144c79f05111ec612382668f3f1e7c86791e50f911e7e86787cd0b321e7c1a088188f4f0d14421479f8f9a16643d2479789e641723bbc7cd23ce21cc2c888a48e17004c012823b15ca33fa144c2890f9a165c2cc88a885131f3443d859310e5008e1768fa28037008c00d87cd1f6e20da011c7d3010a021c0ca8289003620bc01187fd1f120d043e44023851220bc3e987cd010a008c00980870b0a16642c6870b024e34647c48777205a0d043e14777845e0a22385c1230fb91be62e088ae8513006c14491d10fa602140438d19110e0d047c54289803620bc8ad401b90ee1f4c00d870b111a0cf43cd401b8fa6006c779834510b1006e00987d3010a009400d802710ee33f427a8087032a048c78481030f9a1be414483410df21f4c43b87cd0e160214043819502063c240918013004a006c0138cfd09ea0cf4144470b911a3312144c013004e0edc045808910421dec412881d105612a41cc854107ce342410a82891d1a1e6a37cc0130fa60214012801b004e21dc67e84f509de021c0ca81231e12040c3e68f890eee20843bd8825104e20743cd84451f220f9c37c87010e161da41a284cd1aca205427b8fd3100d1dde00987d3010a009400d802710ee33f427a8f8909de021c0ca81231e12040c3e683410f6a1e9c3bb87b90f620f9c7c884450df21c043858769099a359419e84f70f2e3f4c3cf4d1f9b623e7a662cef30f3d223604280890b7e3312443c085011233123c7c78f095222323c5c78b0952221a457c4f1074e318243bc7d31be120be3e983111be11f4e3e68585105e1f4c68f88771ea221ec2c888af0a5a47241a387c89ea31f4c43b87cd1152165c43d4877905e1f4c68f87cd0b0a164c2cc858d10e621dc29691c9068e1e9268fc7cd0ffa16643ee4833904a20741f388328faf170c68f47959ea2) (ReplayFast.packedGroup 6 0xe644584b1f963e0d0419f898113de22ac65d4ab9800e21f40bb8399191e21bc5908b1d0b263f5419e872b15721d2c8a68a430c32350458b8d0f8a062222647c87d02ee0cf46478341067e32ec2c28593215a22844c14cbb873232ec1f388b09977001c43c8b3b12fe1fd430a914d148e18646a08b25112322448a490d3016a07048d74c8f87322b0456283e70b2622c677d90931cad05de58c8b2d067a2af45988341067e25ec4f5817711571614450c22705d20c7c13483399b120db20bbc00710e64534522861902ee365c6a84177800e21cc19f89eb229a291430c8615068225ec1f3844502ee0ce44488b2309423c8c30f84f70ec2358431c4891800e13bc31a81f121aa456c68c914b1e720daa444d1590c7121f65438a8314fe2a2454583e7073211142c98efb206e1724433487587ce172c2958e0090e30cf4561486da0523882433ce0921fd205e5418a8b143a2a0430c8d40901b0cfc4f5480995121f661a089808efb0d044be47518ea21dd61a0833d12bd1d464a6834514cd1a461a089728d170d044bb449f94fa0d044ba4447867a2ada0edc33d1579055600384ff1f3244e49104149800e42ea059cf25222e3f42033c3511019019627f852480c7358c4a6401fa256067200ec3a123e50046003811f21f1001e0038faf1fda001e40b80b3000e184c279801103e218d400e8123107e1a2c18f401d902e1f64033801e8023007c40b82f7109d001e00f881705ee213c24f877d1eea205c0f8849f00ca018c00e8011191e05240818127093a076c0038ff31a1e202430c8d4f1c061d843b4886d0df61a4427e8155088d1c861b8839c8e2f08d42e190fc893f1c5c804406785d2431200fc817003e019c6f9849f098d019e40b81e906da205a00fc067102e02cc6f9844111623d9c6b1801e80cf019c40b875106d9019e033849fa0023ac4458406790e232ec2c28063102e019c12f822f01661c844558891088221f424f8ef31f9207243ba47219976018c033825f045e21c42c288170166110477985a30392219c390851690cf12ac25088668e431c843b1871f0df63f6c30f8875114222242fd90309977019c031826683b745ac0ed4c9583d20db2629c5132126178a44ac123112a182c8db476b807208fa0edc06700ca32548854129825206cc3b541d783b602940eb4155825232ec0d38154888f143c40b806500c6111c0f88c52888f10ac2234717902e019403181e9246913e610a8fbc88d316347b244479f1e13e438b86df1d0a0efc2238468a47713240bd52398b8623e27b2c6170b963d92867c0a1219d48de052806ea46b045c0b5483f824646dc305831a902f20fc003833d102d48ce2df8efe8b0f149c2c3853ca1ab07b486a508180aa4202918c24f0f2148be1a0897aa45b0b2473444498b820e9c27884489ef717342f14e9386b247125b5ce93229618ea5b0cb6116c63dec5b54dfb810e37ea915c33f12a148a61da83b109a71704816438789a60e1a3dcc3e70f71489e275847ea287353423e5089a112450a6f6c061085a37b21cfc46300820e7a89cc63d1eaa149248dc617123541a68b791392439383e28d84388d17383c0ce43238286324a120c1af06461a2c12047a981121ea26e6c0cd00b60ac42168dcc9dcb162430b8e229ca339447729068a44b12942508978a447115424a4d358b1e16bc69a522189fe18e290fc63b1eee18f27f4cfe90329487601980cb029a01b27f4cfe90301486e04082ab0ce93fbe305845108a642ac44a4d1b87323fbc68d52198c1215f290bc22b0ab142562c585271ec512b61ab915e894712b4251909513f512b646388cf093e232a251c4ad094627926f0c4751bc237ba417c5a31ff11416282882ea0570f2c8154e3f9b1e0e1c24b4c6b80ae38fa361c07f0996109c635421d843a08a401742d7819e0b5c36181d8a42b020c2148020a427113479350ad9f7642b288fc4a9223d0ae6578833d15510ad615c82b519c53eb67d684d89cd318143059166823b184c734410f821e04740175211834248427aac0e11ea944060d09100a39700dc8e54241857209021a5cf67069546ae06491aaa0bf1e5c82f4ff99ff21b321f4c42507d13ade0718eb6a3431714805451982ce1d6a20ec519083921de140887698bb038c62e4cff836e33fa104c209234146a606291a8930f0bc44c351c38976470a8ddc14522e9443e2df910e9dd313947745123889a46ea0c0c1bd0301438e6c890e28093018c02450ef840a448a708c0e71c210b862df82e0a14b03cc8774ff99ff24292847c353211d442e30a910a8a6b0c2c29a438386f20e0c23e4a5394a6318c4414dab80a636aa908c0c703a9483e372866300d946b614391aca41b012c6b6841b1c9e08ac1d983af06fa222a35ec0c90d79473e0df8f4a85970b2c4564f4181923d040474807879e201a6a0c3990942473a4e4c3611a811fd63fa89c88ff316fc47c47f58fea1fe48a7835306aa237c060520b8baa32d2904c09708753cce7998efca40f13144455205848a091c2ee52038b8a23e27b2cf650c41427e081909ea40304fc38251ff848e0cda0fac4ef03e947f64c2836ca3f710dc8a58e9e9fb3170c1748fd89b7f36fc21e402380ae008c11d4c9380fa016c0628c928d4707f414780c900761a8a8fcc50b105547de6ba8635083a0a9a8fac1931dfd))) (q (q (ReplayFast.packedGroup 6 0x138c0aa8fdd093a2a147728a8682ef2a2c541800f1512112c0bb86ff051a1c4450e428d94fa206430c828d137a0d1c4a685c501421ca475e8a808e53001c27f8727886646ba146d1a1129a2a1c666828c8dff05dc545844b14fa003c53d86ff0e2314247e946ff95162a0c40b8a1d09fe1864178849d03e90bc68148d2082ef3344533800f02ee4684178417794fa29ec0bb834521ba25320bbca8307322a2c2258a1d0c323db4543400f801e05dc37f87110b7a409c2a14711929a16f481385fe8dff003c34581768def0cfc4f846919a562c8a345c2ed0b6b433c7df82050a2b09fc8d982c90c75133e0508ec703360f9426744cd868627aa0bbc00f099a05dc007851515121f643078d628a2b16d40bb868b0a2a150a2b4c007097a03522a1c34123d9145600781770a8616d434584010b4a169c31485851afa12741a0897712fe1a4408185151f1e08542b44691800e453c1aa831b01fa366c8a5468b8b722a0a2ffc347137916e6543894d2166335454245b582ee183c6b1800e8b670cfc4f7454382ee183c007855f0a8515a637f872f1f35157e6b187748a87183c5338063868a018a0bbc00f02ee133653e846786820cfc4ba839113c905de007817708ce149c5454467889610041a0833f0b2626041c890ac88972a0c2c98a8882ef05dc007844b08ce1334293c341067e260c1c889f0899b003c0bb844b08ce0d0419f84cd12ee0e444f344cd867e0d0400784450a4e1f7449980a1099a3cec4f444cd800e1332293c5a50c2a11141a084f9060618646b1897f0a52479432887610e52187c7cd91e3117113e66b1894688cf2a24545800714fe111440c8467137a0d1c4a680a11e762a04266c1f1198602d428391ae88cf206443e8a1d0c322a1c266894d051a17244338466899b206443e8a1d0c3218542e28d5721fe119e85084f91ec1112e0078a8308030d0419f897b13d60e4630a8d6282ef003c0bb83908737171405082a482ef1dd42e281768723003c17dca6702ee1714178c34512990b9e56185931589078e42790ce82ef409c668400f801e36b40bb400f82ee003c57e8b0714f62bec57f844503c62ad417d82e70baa3f7465a8b03147e1864178858522d21a42178c5290ca21ca47cd8215067e0d044f189730c2a16fc17891f685cf0bec2228aff160e2c0429385890c2e2c0c17385c9196a1e3451f42fb90c60c0c43e8a3e85cf1cdc32887410e5216d47cd826b04de08544c3897283c70cf453d400f82ee0ebc23388430a86003c2ea8cb507ea078c5848b2114861864173858522d21a2a173cd4121722c5a0f1c0070d9a0d4c1aa81e310d62dac173834112ea16fc06b910f1bae0a8a0f1cfdd09ee175422281e316760f9c45884cd0b0a1c448b4873d191d078e22283990d9a0d4c7ee84f70baa32d40f1858522d209ec17d83e70a521334684870f04de251c18186190e6d0bee8b4834112fd078e00386cd06a60d542ea8cb5116221e452386191a823b7c592400f800e150c007886f16122c8458d85890c2e35048fd8b16801f001c2a181e3162221ac58a8b0f07ce162430b800f1c122dac31c8b0b09ee479c45d8c8c801f001c588852907ce2194435886906ba172458f90bd07ea0e441cd87410e8a1c9c39686f71e6215a42b581fd0abe112c0078b6b0dca02d417d83bf085610046f1904f0c6e34522afc89110bd078e22281e316762cdc29488b10b0a16cc2e4855f196a45a45258983060634ec7c645b38a520f9c42f90bd09ee1d047e98a4b0606186c39b41e383c616142c48b330b6617248b4877c8b670f9c1cc90bd0e821bf4857877f0952241a0f1c44511620e6459985270c2e078c6a08303164a411c523454396322c345988445165a0f9c2d98b2b0baa3f7465a854309ee2914266870f0ec63da42c29169245d16ce1f38445166214ac30b85b30b9232d42a18a45060647942ff87610e7a16e4137897b0c3e16148b445b387ce217c2d984f70e823f4c39b83031489210e2338fc708ce05dc58e8447088a2ce47ee84f7067a2b0442183e71cae13342c287111ff21cf42df8f8d12bd323e7c6898296730e6419e8ac515822afc772858915ba40e458fc3e71df52c760ed84668a8734ac7048b2288cf05dc5418a7d14fe2a2c1cc8445150e0f9c2338a850baa3f7443384f70efe368426644678b1222c20bbc0070a8605dc57e8a7b16060cf455a8afb088a2bfc294886306820cfc8a7897313c635f41a8849d147e0c0c66a84669573001c8a7835522a20bbc89944679602186c77586510206119a2a1c177163e323c2a18b09163a14a41a0833f12ee279c6be8629093a161468d81031dd5224639b84f706063f4c520454382ee323c2a18ab910d62c7c19e8ab7112210e22a1cc8f02ee2c7c1d7854316712246003860f21be22442e34543800e2c44819887907ea0cfc3fa8d7d0c5212742c285430efe085437f831f06321cbc08f860b0c12161c87a8da31665323e0bb8b1f000e21cc1a0833d12f62af48a7835506a6434c21c4b1f950e2a0c53e8a7f1573407c458417782ee2bf45838a7b160a2c0c57d8aff088a14a42c98863067a2ad443e8a3f0c324794722487d800e45323c6c3030f1905de0bb8b0916222c4c5868b150b2614a455c85c910f92ae6704843890fb0f9c7008b1282ef21f40bb8ab9067a2c7c56148b187ce) (ReplayFast.packedGroup 6 0x3043d2915e803f13cc30986350f7a113c229801f08423c1c00481e90d92065a00fc01f03351ef620f9136800f003c27986130c6a001c2e346c9a22a135431e4007800e1b223d7d115238a36da364c069117a01a455c86c9067e1f72187c49b1eb6214c2b48025061d001e0078007053b048c27987af22fd001e007812309e60a740cd819d036a44ac07e80071f850a76007812309e6184c31a829d063d1d1628383530e591c6e3de83f2839b07340e7c1cf1b7917fe72991ea844718e48b185dc80d3003c111905f00d233421c1c5ff129901a60348223001e13cc0918751044e387c18e90730382142407e4233a3a23d4431e406980d233420eec5af04ca3a1c13040df84ca09840258e8680d3003c0918db1001e22c40078223046601a409184f308fa3ca4183830901be048c27990e7045a217c41587451dd202d405181dc81bf003c11182331c3e01a609184f30c2622c423e863f0e36126c1c18de707963ad42bc806900a2015c0259081033a098c06f85db12e51c6e88b871a8467003c8ca82328897112c5454745824620ac3a28da71dd236da119c00f09e6048c1198e6293c707bc06080d71d9125fe0df81b9234e25ee20f8d18846706fc83142238d5a003a003c797024613cc3098d630466088c730800692f3469c8e8497789e6481c08c84c503d6149426a8196800f001c8a147a9800e1ea24b9c0071bf524ce00391509243001c89c491f800e4222483c0071b5522c60038fee9157001c90f421d800e0872087c007021d22460038f5490f3001c8e74873800e3cca438c007229d21be0038e2890db001c82a486b800e4412430c00710c112ce00384b290d3001c6244867800e2daa362c0070d8921960038f4690c7001c639485f800e4602421c0071c3120ae0038f8a85bf001c16f4819800e442240bc0071ddd204600390a28fef001c8c447d9800e24823e5c0071c490bbe00382ee8f4b001c8a5478d800e45523bec00723311dd60038ee08ec7001c7bb474b800e43ea3a2c00722251d060038d668e7b001c87a4737800e425a399c0071fc91cbe00390f08e5b001c8694729800e42c2393c00721551c7e0038ef68dff001c6254691800e3f322dcc0071e95164e00387f685e7001c179455f800e3b4a0f7c00703dd149e0038e1c89f3001c76644e1800e3292233c0071d11111e0038e8a8733001c6b440c1800e0302017c007005d0bee0038d4c83c716fc7fc40d59f3608540f140b3958a0d0c4f8406389fe136c86484dc801f02cc6d6800f01aa139c05985bd0d163bfc2a1806281ab001c06a80b3001e115428484e1105646bc0f690b081ab03543ba806281ab003c05980d509d216fc31a86030a1245fc4158fdf2236474206ac0b300c6003c06a8c3b0ee9076e003863d06b23b9a06ac0071f3213fc30185011dcd02ce00380d50166076c00784e7097a018c1a085430f4a1694314914f06a611542848f87197e31d42ee856f23250b9e10a8f9a83b70354059860f0abe018a06ac00f0a120354059800f1f0e115431e83551fa605fc8bf813d1fbe126a06ac06310e2003c28481db0166018c31c85c9067a2adc55a8399158214a480f87328167018c05985270166018c00780d506820cfc4c091a113dd05de13582d31f7d035605980d500c6003c17381770a12001c27382fb117613848d7809921a20cfc50042fb9fa60d0419f846705f618644a391a113510bee1a0833f088e164c30f876109f2150c2e282fa89f31cfc2738615234213e44bf852923ca110c26c83e5197e172485e444792f246844f442fb81421d84736872b0bfa14fc10a884f054d0b9e003800f016613fc7cc872702ef003c05980630eea468466840b3800e035400782e7016621ac5898b1502ee2c2c17d88bb0a12111a17dc59310d621f4520861905f505de0598b1516260354173800f09fe05dc7e9849d148218642c9861f0ece194c44440b3816610e2223d1e7235d02ce17380d500c6003c0bb849d01662c1459e8811167a0d0419f82f1130222ac4f7417789c613fc6df40b3801e13fc17380d500c60d0419f80b3160e260c4f88b3b115614a40fa849d09c640dc68d84430206247c26c40b3800e138c7cc80b30b2613fc7e9840102ee28fa200c59310d90b9e031844701aa018c200833d156a2b1456e82e70bf22aea200c06310e2003c06a806309fe0cf455a82e707322b047ea872b0e96222206ac063080203522b4c007235d076e0ed806281ab018c4068063161a0cf455e8b31165e21cc43e8a450c320354591869105f61614450922e85f7187c3b387690ca61c9462940d5801e018c19e8abd0c2a2cbc271863501aa161445085c681ab2cc400784e301aa21cc43e8a4502ef186430f87670ca607c48fe40d5800e21cc059c49d01a9018e0318dad0165018e0598a7d1506003c544806302ee29ec27382fb137a12f41a3894c897b171473742fb94fa05dc53d91a10b7105de80f817715020bec24e8d7c85f70e64788828d8e3e1d2c62941779032138c2b440638166183c53380630166003c21c84e3097a0552059c00f02ee02cc2de900b137a0d1c345894c8167003c5418177051a2a2c53e8a7b0dfe13fc2718fdd1fa61f2c059428d95160a3417d8a7a851b29f41cc828d0dff2a0487f85f90b122a142ea8cbe8bf30e646a085f90bf63e9c29e428d89fe)) (q (ReplayFast.packedGroup 6 0x1de1d19040801f0ccc1a7807705f2003a199c34f00ee0be4226801b0b0a16ec89e9141207e00bc88684e514950be6226861100361614296853521d6206203bc07706660d3c007c00f230a2cb203bc333069e003c30e801b0b0a16ec74985d910de2c0403b80c10bee370c5258b211e0635c488d863706ca0be411589cf12790cce1a78611003616142968247209a34f48758533164a3f8c914887d18ba2b12007c34f00362cbc007844d06660eb41d2872f10fe205c886846f1bd6003c38f8585069e0ccc00d83ad074a1cbc43f854b165e2c7c2aa8afa8e3f003c226834f06660eb400d83a50e5e21fc40b8b2f221a13962378fa4826714242728fd0801f2cbc0078e9f1c12103c1ab85dd00ef006c21b87ca801f0ccc1a78b2f06222cc403b81330456003a099c61d098e0d3c2c28133166644fc028871e96672ccc1a7471f869e161400782a5054e0b7472a455586a218ec90280de82670e8c38f8459221901de199834f165e184400d8133045608c4110854b123e182c39783791b2601dc57d413396620ccc1a78b2f0622155438f8133058e0e6c0074555869e16142aa8b338b86003a2aac1370c22155489f8f0322760154025805106a20d5c0b5826922ce0a946bc471f8b821c7a598ce9300361764060834f0b7616145808f030c3a2cbc1998d71223621bc2fb86371b860d9417c822b15f50cce00d833310fa0d3c2e18b2f15f70c444c089cf8b22273a199c34f0b0a156c2a986090a5e006c592813906660d4411588249497006c2c285bb1d26403c83c886f0c1214bc40b85f7079604e46cf8637066517661ab85d90c75206640c8fe314962bea40cc3a510312cbe1a7801b1a7a21f44124b2d965a16348304557845e155a591c33f11cd112627985850b8211248dc811316452c7e25d8c67163e18cc8a04b2d942a16444f74b2b85d237ca49ec93d0682271a4c0c347067e255a0f9c1f3065724fc1a089ca83e70d1c8d2400f83e616342cc800e83e707cc2c8898083e70ee450a4077803616145b280c100ee0bd40f983650656099a592c231044200ba087c2fb021d155e00d85850aae3e54297853102292bee308801b0b0a154c3198afa903314b41d68818821f043c8a94b238b0a4504308801b0aa6181c57d4b218b0a40fc00d8305045e35cc2aa831d0a5e04548ab4b1f889a0f2c8e04b1d803616142ad8555075a205a58dcc51192e0534669471f803616142ad83a30e3d2c668b488911f6d2c5e25d8f0c962714bc8154b0f9b3a03d2207c359081d2c36576859115792c261a18abe960f291c5214b0393b60cfc539496b92d60d045394b018b0a16f4892801b1d2629c621a80c092d336748754777868229c22c0c91d094224521a7c581069e0d0c19e89c521ba0d144aa434f869e29c419f89d921ba25a22c4c33d068a255a2c0c5810b2e16241a787768897138c31a434f88962c0c1a7834d16012c1622a91f8960740842254b0180361ca40604a8788f200ba40cc61305f62062541c33d138104961a28952822b049408a482f886e030223cce1708f116062258585048e2a1c2c082f704c21ec46e2836c8b03112c2c0882f15060cf43934581848e161418285d51fba31942c0482f8896006c41785bf10492bfe31985f695fb448c25b83b324252bee483847c958b015c83d4a87848e16146da85d524312a0e7fb89d88e4f26f42cb89c489c3071c060444b8c3a163c27085970c3a006c2c282470a661c9c225833f215929fe1a18ac294f729ec53ec343067a272a53dca77067e277a364c5030d9127ae4f5833f1505045608a802e86cb0bd41b2415589c60552517c2c3058a3de2099c30d026527f674889fc89c313845178aa921ba0d044cc4a2f89c220365178a1089c320342c6801b1b62437475084e114f6265c1a08c6c94f71614525c2470a6520362cc861d101a112a523c343067a2712522c9c5068224ea521ca4314e125a61a0896894870cfc4ec4727860a36c439380f106691c9e3938ea0945f0cfc55449a9945e0d0c4d4486988ae21a24c0d0c7130129060fb915c947f0b4c65c49f1813a0eca4f6c38d13cf12dc909494d89e63b6a490c1230f2e22c45af48ab814213d40cc487382463baa42fc2e9131634fa27ec4fd03e9150e52084a911b5133e0f88f9710e607d21c1c4f5099d001e1c1885f000e150a007c9ed068e25f2003c0070ff2003a394c0e10e51217e00380d3001d0e0e003800f0ff225341a380d313790a762a1838281a7184c2798123246618d42de829d089a11f48cf87af01a5157e2af829e90a7177431d482ba3ce24ca364c9210c710c3e16e82eb0181077e05b82cf00f2098a034c32b04bd001e0038d7d000e12e4007401f86c622aa003c00f089a1b2400784f300d2077c0cc8007003e044c30986350f5e102c8bf41df801e01a4003801f1b12077c0f681130246048427986131afe399c187847707421f743ca800f0c2600bc06088ab041a457c85f47dd86a21ef68ec87a4861f003c0348007003e184c09181ed022604646bd830e8d93003c0348007003e113427986130c6a108404c818d030e02140918113023211dc187850d0a4e1e9431d82c506d50c3e7e9863d061e0d5472e445389fe102c774440f8a0e18f200fc4f30c2618d482e801f236e1084207819b033a45fc0f681df225603f43068d9d089f) (ReplayFast.packedGroup 6 0x3b1a37ad0f7244a12ac4c644d389a61bd424e8e1f0aae3ca4305888b12520ae237ac4d301a61bd443d85570f6e439c3bb834f042a186485046f59c3e134e30e8877112a134c24e894d106e0ae41a28341094229ba269c89510ee034c43d88b10572134c8c28ea11b621ddc10a81031f36428439885fb0fd5134e43b834f0c3221dc44a80d310f622c415c8751237a1ddc11784d30dea10e2458d19520be048c458834f236e18641c68e230eee08bc39b489590ee22547b588f791720d1447b84a9094a23ca47bc8f709622ada44ac87701a621ec44a8215045e35743bb489590ee3dac15c80d31d420d3c30c861f0ec21bec44a87770b3e14b4845846b871a3ef423548958a72225215cc2b910770d1441d48e78b3e3f8a43bc61d11ce21cc45d88e721ba089c69e892f10ee2b9c69e8a3711f635943b487250ece194c30c8aef1096213414080d3000e078c57889319ef6195c2f185e70a2e069c6e34877925e21cc47382271a7a034c00381e31c42034c3958fc910ee3f3c06a8ac6925f239c69e80d3067a18943b48725125e034c19e86250ed21c943b0872b10e6239c113888101a63f5469e800703c60354412492f953607444764929894a001a477c4b1000d239e11381e321ba22962778503149225e244acfc9000d220619e8a9f03a223ba39bc7970e6d21ee43d896d068229d243dc345067a2562269c59f09a521de54c833d15b1078e2d181e28137171404d8d0090e30a9c15282dd04fd219e1cb8395121d078e2df82ed03c513e67ee835309f11c7e06989090e3e129425885291ec6243a412c397072a2a32112c22512c11af603e86bc8f0f447413042e785ce439a39ec4ab09621e1a0a4c73d029120661a08347139520463d2863a901b07c427790d7226d20263be87d7926e0d044e0477d868e48aa1c1c38d070505263be8029029108e60468404822b048c44a91b7047204523c6c2991e6d1ca64d884a113591c5e1748fa88c473a7c4408e088b233c4c4ed43ad875a27122c4c33f068629ca2c0c4cb20d114ce04e8e7e893f219c05a8728889316244b54437960a14248e84403914a1602101c2f704d2099c10182cd06cd0c6e1a08a6e845b20641a0833f1259004608f822d043e0042184c60b06121a8208fc319063e047c39e401180221cf418d43a78a6629121a7c34f068a0cf44a1434f94360d044a242f9904a21dc49789308573258c1a08a6a844b0d0453440d38c3a1614069822505f2163c38b80d305f20d3c15c858d10110ae64be834105710d3e06982f90c3a163c11285850e2e0be406985990b22267c1a0834e85f30be4112801b0b0a0e9c00342f9844a006c2c282f9074f16ec117874b23d2182484142f98b2e034c2c8822505f2265c1a08aa485f3003c2c2887b044e0bb48c1422585f20e9c003923904490e9e17c80d30b2e16441d38b2d141e0ee62798fa4874f16442cc859705f2034c0078585086e2d745318b670c320e9c5a384490772170c11591410ab62c741c6845d16aa0f9c31183430ec22bdc37984030fad11262588da512510ee62cc859101a60ee21d3c3a7089110de17c80d30b22165c2798fa5093d0be60698585044a10dc3c68007165a08ac17c82e9101a163453f480d81a62c2217cc5c305f11e3621b82250f1a13bc7d280068f1b001c7d284f50b7e2032199c4e3066510de06985990b2210dc50a833f069d10de2c88597044a034c3c684ef1f4a283c2cb80d300360bb421b8343161a1e946fc478d844a16fc2c8859701a616143c68a0f05da08ac17cd0cf05f20a9a3c6c5bf0f1a18446b1880d85da08ac70a843a8f1b16442cb80d3093f0cfc5524225844a0a7215cc34f0b1a2a12112c0d30b22260449e40d381a634f415c4115844a0bea069c49f01a6001c08a80d305390ae600380d3857234f40694557845e439a069c2b9093e034c08ac01b0aae3c146dc83a5060e0452069c59901a607ca397c9b90b830cfc51642b981a616642cb85c10572034c2cc85971552034c2cc85970b0a20322e0c0d30b2e1cba0f1c1e3054d15566dd826283c736ec13440d383c6006c408849f01a6155224fc78d1a7a1704438849e8b8321c43a889330f1a08bc49988710f1a16147f1902d071a17046c88955001e439c18f9025020611ac380876911ce0d046a7894691cf2a0450e8d6511cd21c64cc88710b32256e4b7833d068a256a4b7c96f068229da4ccc9330f1a266411785851fc640b42e08d9112ab255400c837b03e23bf46f98f391a323afc88a4999926621c43c6822f0b0a463481644d3845e134a4aad22922ae014489b493ba0b60ec2499c29d10e216640f948718f1a006c4084819934a0d1c4a1480d91420cfc508478d800e165c2cc878d094a12ac5a690b916911e3600385990b2e16143c681e3101a228415c41e3803616140f1478d800e16642cb861d003620645b0899912763dc44cc8871155224cc6e0826f05ea34141b6878d098d24ee554833d10562bc240cc00f003616147fc86cd1fba42e42de850d226a44841ad47b9820a1ee23e5c2e919291dde3bb8dae8e5f001c2cc872e8eef0d143bb472f93320d045544727a022165c003471f8962129448a45558b2e14cc49d83410e4d14ce19f834712a913968538a36875b0cf44ec4365849a0cd21a7caaf0b222a22199c60709fe3eb217cc09d227d))))) (q (q (q (ReplayFast.packedGroup 6 0x11aa350c8cb0942233a234c6190c261a841a18469050a2342234c0d308d11a861a1860da0da233a2c3c17709623342235c82102ee12a423584e59152274a235c177095e12c4309846b0b86433455d446b91de05da1d6c2ff075911a64f68f6c873713d47d2430987920aee26386a083c713fc44441cd93f60bc44fa4177839a05dc15d8a3b0c3a078c2698a6106121d044a443098c2e299406986250ece194c3b0872b14be1f142c38215071a20fc52882f1149a2524169c985219d0aee0e6817714760aec3a88948857707340bb8a3b14be252417681cd02ee034c0f184d3044e0aec53090cf14b6185c5268d41110a250c52841e3839a26dc0bbc46903c605dc26986228577185461d4177839a0d3c23482bb039a078c26980d30c3a089c18482d3067a289c5108a25145228b42fc8177143d0b4e51e8a390c2e3944169826b073511a60e6834f07fa078a169ca35146628dc6a08a30857707340f180d3107e0e3408a86250ec21da439587251faa28dc47081d114ad078e0e681e312c621dc4d341e383c60aec30882858b8643320f1c0d3039a0a140f186250ed21c943b38653057608ac2e18d3d127a0b4c2f388e303a2297215dc0d3039a0a1427286250ec214a4003834308d1078e3a881e3214d0a160e6822f934e0cfc50d41e38a520aec10a81e312d9073614284d308d60734117862301a6186430f87690e4a22022f2cd9d0c1911ae0e6887b045e073457c86190c3a0a14235874115dd11ae2698af5044e034c30f87610e56161c1c6883f15b20bc45678a3f219d0a160e687f5039a1ae211ec2b1039d08be0e6887b045e0bb40698619039a1d4411e84d3044e433c19e828515322a9c1788a90850b20fc1c68aa7110a2ab211ec22f039a3812117c1cd045e134c7e0422f839a1d445778af50e4625b20e6c0d3039a1d2c117823d09a60a1430c861f0ed21c943118345067a22d40e88952850b18743a0423d85f208bc069874b039a186419e8d3d0456187c3b38739068629f411e89c6845f034c30c874b0c3e1d9c3298761039a1fac2698115045e034c30c895b0572112429585cb196639442f283e5050a45fc4a58965088a4792117c115045e186430f87670ca61d8437d85c3107611ac78a43098b86221c08a822f06111d062e18887045e045430890cd0613131c78a874106320de4184483b95b6244456b47eb85f2034c30c874b0c3e1d9c39c81cd045634f430c8a7b047a2c0a3a5c1cd0b5216ec3a58d4f0ec21bec3f5822f1ae634c41c68609213a0c723a5c1cd0ea21d2c3f5811510751d2e0e685bb0b521fac11781151a62211c3a547eb839a0be43a8c22b1a7a25b20e6c1cd0ea21dda1d6c30313750896112833d068a253a0e6c3ad09a61fac31183ad09a61fac30e81cd08be131c69a47eb875a0ff611385bf05da0a9c30a8d63219a48221d6c75107fa0d0c1d643fd839a1d4458384d315da089c30a87eb15e20bb49198c3b219e13a45738abd15960ff457047eb996605dc1f28acb22fe1faa439c6191c0e001a412c2f11c0e2ad23a8c1cd0c32034c30f87610e563ffc00341cd90e60ae40e6887301a61d440038825067a2a5a412cd4f0ec21cfc30c8e2312c20cf44124751844e186456a85290c3e1d84395873f1faa0e343a84873839a034c30c88730c3e1d84395883f071a3f543bb41cd85f2034c0e6896b0c32187c3b0873f0e562b542948fd51f360e3410a87518ea221365638fcf156d07360e680d3148e186430f87690e4a1d8439f872b1faa25841c6834313ce001c7e788c903a227d22b5c50d0181073606986190c3e1d84395856b039a23cc47d8fcf11e915ae069856b0c32187c3b0872b12fa034c30f87610e7e433c0f182d312c232e457841cd81a625e4069856b0502186430f81e3000e07344e8884b867e29a20e6c7690e4a1d9c32987610e563f3c426884b15e23dec2f185c90b9e179c7048ae7039a145a2b5c6190c3e1d84395896f0ad623cc47d88f5212a23f24b7c6190c3e1d84395861d130234d44b784b702ee0354576498192da25f610a8f9b148525be69a8af1096e03522b5c6190c3e1d84395896f0ad62afa4b7c6190c3e1d9c39c87610e5625bc5658f9b042a08f44b68ad092df186430f87670e721d84395896f12f3085422686190c3e1da439287670dce1d8436390a1157a27647628103236e3e741c68ae70a2e05341f1496f847a25b4003909515e125b617685bf12791d2e304874a92d7353c3b0873f0e561864445c9fd0686222c4f249638686419a4b0d0a10a52388c4aac215071a1d424a3ccab18d2053466c474ba1061d2a4a2c615219911962d4846492870e3441f44698e7e1cac4d98f9b1faa3f3c10a838d0ea226aa08ac22f022905de48d817708d124f615082a71a96262a2b5caed1f9e2b3211ec52b1236172c234826b0ad60b4c14f823d131524ce062893290db14b45894797858228ba2fcc4a10bf11cde06291ac8967009425941158e6e1e5c08a445d8056117203bc52f00ed11b6236886c8d470ab4351479f8b521e7a499c03d1d391c560d68714925f00dc5b444b3802e12ca494c151238d22c60678cae89f710ac27d4895810645ea33fc1510cfd1bd637a90f290c33e2443047418e82047a445c5291faa3e6c7e78e07071a08543a889f290ef0d1c4a247eb87ce2b823a8c39b2182) (q (ReplayFast.packedGroup 6 0xd1453c4457816210ea1ccc56f0b5d0ae616282fc844b47d415241e78eee0ae443d8541044905b60b681e70fc10ce62a18268863f0c7c5a78393072e2d1218fc395072e2d0208ac53f0b32165c49240db8c2a04546dd80db063b02dc08842bb9b5a131a05fc0bf016a0bf211acb05018104567328079008e0c7a088d167053d00ae01581151d4204446d84115805604540f4884921cd04567cf8011003200ac23585568223095c19c402b8b4a00ac77e8df30c2a4334328897f005637cc77e82c31f2e2904060402b863a115c0158115046a04442e18ff11f120e64873831f023e362c1bc82bb1cde063c39144579f42127a015cf9f063a387c18e8011044e0ba4450802d0056115c87684e4861300ac184431d863a169c24f44e589ca097c15d85730b5d1d065a4839316851ce61ca8397167d1c8e1b48e5f093618dc408471f888a3f5a373c2690ae6097a328c4ef1d3115360718e9908790f8675d84388737316c1f0854d073517f66ec8869005d161e45c8991094e22fa235cdc508d515960b78dba8aaf457403c43e389e60f8a2aacf9304860ab468b45438ae2097a202c405201914fe4958595124d052e678814b196114ce29985630aca34ba299cced0ac233da272ccd5074511ae6c4831e88d301541da44619b8a3bca202cfa116310f8e20b83ae8517336c63b828b19c50eb6019803118dd0e8e3d0836687370f8462f438383fa1a8c8da434f88323ac2031c4e300c50c764278e3706d90c6e16285dc85e737a48498ef883b7140c0ed423f93ce265475f422f8b7e0bb412385a30aaa0a9a0bbc33f0fe90526167863a81ab052406a81771c3e0d3a0a4c0d5045e0cf41a189a4821b26b44d885f91355035606a810d10f501962718064821b05dc70f810d01aa3812086c0d5021a13bc42c8177023712fc364410d81aa034c0868af902ee369456c8ae90942186430f87670ca604fc42a88570ed21c9408bc5e30a2e144c2f391970562069c6e9410d81aa18640bb80d30b7e369456c810d086221745678aef15821294178410d81aa05dc6d28ad910b218640698ae90942187c3b0872b021a2b3c050839b1cda2bbc2fe844515c62c1417990cf042a14fa086c61901aa034c0bb8da515b22ba4250861f0ec21bec1788aef15823e941c984e90efe2b8a06ac1770292161c08d811702ee043406a811701a605dc08d8b17047e1e0c30c8343067a27044e589c309421c8a173cf8f0efe040c1c1423f822e0e6c0a44237811202141524149823605244398776829305dc6d282b90237045c06981770c3208fc70f8b0681ab046c2a180d482370c6c0bb80d50c32034c31087610e560b9c3bb410d9f1208dc08d810d10c20e8c0a44237846a171418e82370c1241da11bc2351f120c744358609046d0c6e0bb8e1f01a908fe31087610e7e1cac1d640d585f2045c27a8deb022e05dc27a80d5097e242a06ac23f02ee045c0698619063603521d6c5291eda25547cd431b8c3218843b0873f075a2c1c2948f6d12c211843ab40d58c421d843958da501aa2b5211fc2f9047e0e6c08b423f81a605dc08b86191b4a10c411f86210ec20c6c5738ae11e7a2b5218dc73f0c3a2b744b0423f960a08e417990cf042a186431087610e563e6c58342398b7e022404287d30545045e08b8177097e13bc48541178472045c0bb8da5024b0ae4250831b067a049211cc1771c3e045c0bb8da5047218748be4239822e05dc6d28cfa822f045c0bb82390aae11aa11cc2f9022f05dc70f8239022e0d0c30c80d30e8108e611c81771b4a14ca11cc117068605dc6d28d4f0ec21cfc395861901a608e411f861905e2291a11fc73913ed08e66d2888a822f05dc38f855705f21c7c30c8177027e034c6d284e5046a045c18e8609060e187c2ac87610ece1da41c686e70ca61c943b586fb0de60a04069823f0efe2b2456f846904720b8211fcad3158e2adc289851707c610140d38031047d139630c80d30c3e1d7c38f817709ca0eb43b587eb088a19442958d3d16051fae53689d48ed7170c3a8c6111fe911a63b5846889cb3694272471f82ee1d4438f846a8ea30be438fc17701a61d4409f86190c3e1da439287610df61bcc39582810e3e20945738abd15961dae28b8513072610140d3876b13b91d466d2817688d7034c23587768e9746cc916863a8a6708ac2dd85a90a6644fa3a0c33d14fa1c8c4e147398c32001c7038a828e47272465c40bb816202ec17e453d8a5214f482586508e3f213456a431b8636259a2c3c55705f1150e2ab817688d7186430f87610e560b9a234c83d10822b0c28b85e30a26179c0d391970b9e374a0bbc46902ee2424234854311fe05dc24e846a8a8711a40bb84a90a8612c4588454382ee12c4234849d129a1fd41a18469158111ae4a68e0488d311ac23481770a86237425288da8a8711ac234817711b212744a68f5e88d705dc25884690a8605dc24e8469096225344d4446988d211ac47b817688d711ac23481770b0e12744a68345068622ca2c3c46908d622dc0bb849d068e2534462446b88d205dc24e84b1095e11ac19e9085068624844de446b82ee12c4234895f0682299a234c4690c2a11ac142846b0c32034c31087610e5605dc24e8469129a18540038d590e3d11ae0bb849d08d22534457446982ee11ac2c384690e461a9c46547238686) (ReplayFast.packedGroup 6 0x200c51281cf1455048e08686c3093e04340918625068e1da439287670ca6469419f8c5312a5048e08686ad0c4a048c3b041178252045a091d0290ef9043631287610e5604340e682e90fea14a47cd8fd506ae26ac30c838d0086085447c828107fe13cc309875f0d961d844df830323ca110c1ba847d053e0dac1a48123064a03bc10c429f831a084414f43578c4a1d8439587f50a7208f67e78006839b127c312875f0ed21c940868da511f2073419583ff0d961d9c329835d06ae186427283030652169449c88b30a26179c2f18517025310bc094823c8b4b127c31281cd0ece194c3b4872506560d04272cc5313850d5e496834113490736356810d8a72127c31287610ece194c2d28741021a18640e6835706ba1da4392828109ca27cc7e5800689cb1bcc81485131146179c2f185170fc610bc27247418e82343c4fc4741a052343c4ff45a58b4a18943b090290fad1ce631287690e4a1d9c32989308e5f0cfc50f46cd8d9a04fc0f147239ce2467c43246cd8a7223bc46746c3868e467224fc64d093d1a9e4e184a113811a8e2cb86518a72001a31fce712335187e39e800685e3447c25782f08c1b1a9c48b460785ee168c8d8455f8d22157a286c0dd0879114617a82e323b6030211ad1110a19009e0138234803b114400e45e5810e20ba236c11308d913e627c86cc83bf0b140ef45d58022399a2e7c1ad0d8517361e88c1a8ab306640ce80f32229140e06b8f1b0a06005488a435786ae27e2298c939126a17e449b41cf8c4a32643b387690ca61c9408b85e30a26145c2e785cd034e073a24dc33f151d0df619f8a9485e327ec17888ce86af282c2fc89fe83f312ac28941018e721d0206dd07110b5027604e8d3d0ba902762ea92390c3a126c2f28011225e17542e185e501b6187404e85590ab641bc30386090a5e08dc4388531221a131c08581011b6a0954852409d8baa170c2f2849b01b60044308861d20fa08dc438809d012e0ec41bc837d03f2131c785856b06ae091487441f987620df41bc91c121c636ec4108d9303f22c6a2f4c61d225d17962778deb0ba914c62e185590a62205c04e88708bab126c11245c7867a274224dc0db196a0d4424d91df01b5126e16282f7093617722a6c4f32069145628a87f48a0707c42778fc48937167c12388e721d2037a1e4c5fd005e182c1e4849a89fb0b1c12f427f893a22ec0f487aa83c7369430640db8c22036c27984fc81b7078c00880d30a9a171c13f876b0e5e34f4281833f01b628a2135c26b1235171e06a8cdd04fe17544c3454d8c2213bc27ec27f0b8618d21dcc33f144909fe0f180110459078e30881e30b863ab406a81e30b863f64847827f20fa41ba0f1c1e309fa0ee421c44fd83c6035430c801101a618843b387690ca61c9427e854d03e60cfc1a3911112a212842f4454d81aa13f400880d30c3a14341958a0118a513f62dd8cdd0b52449485782f70f3e35b423242859f4a10e2112c01105f1078e0f1849d1e1e184414280d510ba07d4277854d087a37e406b863704490a160f1849d09fa03520f1c611050a034c30c861f0ece194c68781e28a2b0d1c2e341e383c6035406986190c3e1d8438686fb1e1e004428a86ad03e213bc1a385e48a2b07c438686fb09de1ab428a41e39e1e034c30c861f0ece194c00881e303e5145650289f913fe14543fa45e998a644422f2c9a11312263c28a89928bab423c13f45c7867e25622d2c935068226fa28acd51213e3e3a286cf911271140e4dc89ab136a1fd443a89ae89cb0ac406781a71b7911ae30b861914b111263a18e9685af0abc1af82d687fb0704060439183fa1a8c3df42f189520bc21adc37f06110c9e01280270a6d0c6628d873306ae18f2184c2071d650c1e2b58568809f013c3c64227895e23a2112c1f1101a087c68c40db9446287c2d280db14550846108851483cf0d4c8af4125895223aa091c61906060c9a06dc3e71965004606d8cd501b6048c1828615005642a409291d50021048e18380db024a00ac0f38f2b0c16048c11291d506120042112c02b01b6182411288a48247048c0928226860f04940158e1f08d5089e7758318844b168c7ee86cd0baa1c0c2be414980a221c206dc0db02923a841828dad0c5235f43ab824f066a121c111c5dd0c71052606d802b1f5e36b4111850d089202dc22040db81b60e440f340db8056139486e82271e563bac70f83fd0c160c1c06d874b0292097c112829b05ba214c1ad8f73037e3462272c61503ce16dc6d685c7219a10e222cc4e516c5092622c85e4829309243a9814889a739c41bf853688930d6c4294319805611aa0f3c02b03cd087e88a8db7038218fa0f3c46b024b00ac09290dd01a9049609291850ca1049610f81250b7a409a092c651232a0c6410a8651043e00ac6d88103024a25142f48e08824b04940f343b5804e0ed463043199d42194210fc651232a00ac2698651060a3b6439184490ca20c1418c8215043e1e3c6af878a843f194422483050632087c24e802b0c2a004448f8ea91c8e140c092475786ae37fa391c7b70ca1112601584d30ca20c1418c8215001e00ac710872b12b61ddc3e284488ca300ac06a45a595d628920e8c7690e4a07422abc4eb1e4e11e47294543a22e065a2a0cf9d075d11ae235888c8a7f16a489f44e5955609bc4cd446b8682))) (q (q (ReplayFast.packedGroup 6 0x33c464880f10912121c676834919e6069c1d58e8d0cb2197436d88b1074a3a141df8ce919c633ac1b782f10426015401743ab81ba31140708ccb02a633c46fe813f029a324424480f11a1611cc00891268273037462280d718ee00c407080c302720eac67883c519e61584685853d00de16262438dfc8a7b1584676842d078a33cc0718ce505620374622805b01ae31dc03e80e11996030c32c853d0dd206846604561875633c41e2854d890a33ca1e2c3ab19e204e40718ce50562172406e8c4500b6035c63b803100fa038466580c3085e069c52786df0cba0f146858de501ba03842448dfc878b31148d48dfd09120f1467643ab8186038c06e80d718ee0384665813919d6311401883db1a3e0eac32d866719ca02dc39b808f19c60a04456453d8cb6199c32c813919d6038c67282b101ba311402d80d718ee00c403e80e11996030c29e86e9034632c404883fb19de150e26b81808a7b10b42148ced12e233ba298c0f5120d0eae32d8667091a339209cc0e319ca0ac406e8c4500b6035c63b803100fa038466580c317c614c4676842d027233c41ea8d1f0cb2196c36d88b10dd2199c67481a70342068c6798cc119620eac246ce3319b50eae07c80dd01c202c42468cb7065a0eac431448d81f202c424683bf06de241a09cc0e1199604e4241c1a7034633cc18bc487196104e62988ced085a038c67282b101ba311402d80d718ee00c403e80e11996030c05a80b117c6293c339865d0cce379490e813f1bfa149c7198c91090604e466d8473040e218c18b91268a63038c67282b101ba311406b8c77006201f40708ccb018614c4242848919e637f421781a71bc914c60718ce50562037462280d718ee00c403e80e1199633c40a98531092232c429e8429132a33ba29ec1a301863792298c0dd188a03846658cf102a6038c67282b100b6035c63b807d018633cc288842f034e3752293cccb188a37f40a68e5d192114565d786348a0f08ac04e414382861122281c6111ac513f6558833f0022285a273c7171a7e3d3410e44e583d636ea262c54f075d12f66b6816f00a202146b6841b1c9e042c08c83af102e4722256c66b068e3962254c37307f63d643218090894f10ec61d91a6894311cc893449f81023a5221fc1e905ea0b8c17b843f1dfa110221fc1c7088e3e5c21f43bb8776127c12e825104ae14cc6708cf50ede34e224fcc570ac2159c62a8253188910fe0438527087d0f1674283c51a4a159c675449b81d211e6265871488d7048417d41e38c3a078c5004453951200442d9431985d208ac18c44438b5a1012210c40f095a03021d6c3ad00d910260308083084a19d20a4c05702910ee6102801104750ed606986208757123410343a58192486a1bac4090fe50dae42d83f2864b0674192819a86b309f43c343578e92160a014c029002a08ea1a4cced085633ca194c4e709790c960da91ee8633433c04e42df85be36544e6410f89d6131408782fb074a11da181c5bb0b5240fc1d58077005d0c061bc8b2485e3120c73e42df867a0cfc4f042c7861a451214fc4a7200d08f618680f11aa5089e113894106822732113c34712b9078e0f184af20d5086630e8a0083eb022404282a283cf103c18c41df86b229c20e7ce4d058e0cc2099c4bf026e35547d5412380260ed208bc4fd0541044e2c48590821b128477689d70d4d026606a801f8022005e351810d002e480c00b810d11f2007c20f812308a6141c7b7401f802e184c08685a709ea3a3c30e8539003e07a40f68099089a18ec31e8ef10baa15ac0f385af03bd026600f81ed0f79007e0fa8017021a13d447c853906a60d5400f8219000e045c39e87dd0a4e189404c87610d4a1cfc08987af22fe32fc1f285c9217a145208bc44d11f204cc4bd8117222a044c352411789ea1084822401f89ea04642a68197084244b43c44017821a045c2e2862b0b6a007c27a85c501423cd40cc80f30f96005a08bc117044e07a40e781c9047a18f427b829f0c3208b214fcf81046908f611381ed0fb9089e0fa835508a20db210cce5f0a8507d61b591c508a1005e8948127002e21c20e7c61d106e0d1c0e6c6a1095212bc4fd41298b9a309208bc10d0252045c0914129824613fc28384511bf21f7404c8f6e82473e5c2198568822f07c427a80a1033207047cb82df1f7e37e41648732821b0434091812905d2325424e81170a7207340e784ab000d073e29c81f50c421d8424e81cf1eb907d630f846a839f0c04279872b07721864310853d0ebd07361748c95093a045c092c33f044e049454a41298a72048c086849d068e04a42798da5089a3c0423b84790bfd04a624e81170c3a20dc8f0882a822f045c032c2e900c9048e086849d02460ba464a806502521ca4350861905e101960f88f9703ea37e403287448247043424e8117024604a636684af03c5048e24e81170a620d04353411783e207d4032850708a237e42818f6e821b043424f86250ece194c08b812306ba1cbc24d833f05fe18943af86cb0c320ca41a385391526206c5488739000d048e19f8d0f1525045e091810d093e18943b087670ca61d7c3658b2b068e1da439286f306ba04a430c82ff0652073408b833f039d045e28985e70bc6145c4518116839f1d843958539047a2a7a0e6c72b067e14e411e8ab282530d1c2e0833f100a) (ReplayFast.packedGroup 6 0xf402c850f002a024c09880910cca19ac368869f03aa02b40d381a519e633a441a887908ce33bc3a68cc4824f016424e84cf007a04ac370866b024e024467683f902630fec7ef8cee8257016428780151b0a1a7c72d91dd1982060c665412786e20f3401e850f002a45cc1df917119e602b42168cef0a3a33dc66591dd197a1a6c140866718ba024467283f9050e310c67140f3a352031474d40ef85520302076c6db1bba0efc006812c808f03c40238159024d016602c80ef01da332c0b2809305761102076c1c901e603bc0499147188a032c09580ed032611044728e6e81db04ac0768ceb01de451c622803701e600540498c771a3203dc04886690cba373c8d48cf51a160c4c2d0843b1e4213d4211412b81da33ac0779147188a00dc00a8be30312061c63b80f7012219a432e8dcf19ea39cc18940f781260fe41fd911922421b1467740f381de03b46758059002a2f8c2638d8102ce056c6658c451962032c01b831301e601bc32c8ddd1cb633040c481871d3231dc67284810ea903ce18980ef00b2131c0b38c4501da33ac0498be307ba3fec67a40ef9afa01646788093117611040088b5881db024c07b80ef01da10ea077c16717cd03b607b80f3043633b402c84190606384c65880ed1b02332a076cc45002a106c63b840719de052c1eb842506ee031409583f906020f1c74b81a30cb20ef46ee86d10e8e04c41f580ed01de186c29585d10e690c0e2609027224d0c0662280c50062005490740f7843633b467880f7188a0e9400a841b080e31dc0a88cee81ef0154049807900b200446788093088218b45ac40f3843603dc078849701e232c40798cc1002a396c343866700b236441fc8e2f0602131c6c0816719963114065841b1d7231da180c09317c613043ad80f50a8a152c132421b80b201541bc8e310436006c7da83cb0b3a33d210dc05900aa38c45f1821b0602152c07a43018126042c3ad805900aa38c4180854504c90c065f180f48437016402a8e3106f20ec4017830103f614e410d8303109d086e66d83f919ca086c20d8c7680b301641d2434f99b6005462282650bea3394178c28f08910a460ac8d6c80b301641a78bac82a30f540a5c9232351016627883f908be11cc0a58ceb228e31140498be3199601641ee8e7919e901660658037002a01bc32c865b1bba1b54390839d19da003424487471961005609f805919960a4467880151afa22ec6e1814b823a38da00ac01100b2332c1488015188a052c6788151192204fc0788be31aee120c0c18ffd0a3a33cc66082f118ee00c40628f4d224e33ac2548cef06ea0fc2241c5210a3a279c2268419092636fc7d2855689030a04143828f19c609f466d429180b2332c291801517c60a440c790170627024c220429180b2332c2918be30522370c71b84171d1d0a4602c8ccb027e024c0a2401580b2332c09f80931ada00548a381458a4605140f0cc2b098d05162918dad0881005602c8ccb090233c409f8d6d19d6024c0f082911922489c0a28cb123ae01e473280150032004466d813d062635bc0f784830f2e4192241c059027e35b46758ccb09020a446489227012600447328cdb19e201e47d783130032118c1788c7717c61ecc12e8e3519ca358c147858712e90c4e678846319da0f3418989e4890304fc2408c4f1921120609f8d6d020633c478383c59afa22ea178c2f1083e0164665819107732f8c31a42f185e20e96049843a85e30164665818d192204fc2918cf102a236ec62242138b26099a0a7c0f10941016609f80930426311402c8cb102820e9202cc3b919ea0bc40438213188a04fc049825b189e36ec12e8cdb192231dc672814f00fa031c6ed8e3319e233a43328489090e3a0c6768cf3069233dc03081a700b10ee609f82f1222e06f40438213188a024c2c2800f077212245f3848719da33ac1a483cf1d0a1b8c73290650e76336c421853b0a66166a1dcc13f042631140498cf1029e0e963ad8c9085e3084c622813f05e207246dd819485e3084c6228291827e024c3ad4213839201ac0a98dfd19e2122403581c902a633c42c4834919da05346488dfd01e2032c09f8011094233ac68580371d9e3a12093c011024d04e667780831161030e2488cb0816b1b7c8b840b18d0a3212049c0d701ba31dc62280b51d2e04e467b80dd188a038466580d718ee038c67280c3016e02c45f1865b0cba199c14882f1075633c41098c91078a024c1d28ceb07ba33d42f5856f0bb90e962398d7106f2379c02a8575245212042984093988a016c0188ced1a160d241eb847300aa0e9467a8ce3091a13142a783f907720a0404943c5988a0eac67880310a360f146768d0b07ae015467a85eb08720fe423a809319b60a04143854f0772338a1e2c3ab090a33c21d5c3db07be0f546758cf51bce33b2178c1a70346120c6798cb119e20f541784291827233dc0708ccb0522069c0d28cf306c318dc67442f1892233b2148c0e319ca035c63b80dd188a04e467b80b50cb6199c178829119e2197c34f80e119960d841fc85eb0872143c64d436181c644c2178c65508ea0a041438cdb0596338a148c0e11996120c06180b50cbe1a7c0e980e319ca03841b08cca8427196c33382911cb102d606e8c4500b6035c63b803100fa038466580e319ca02d40588be3027e054c6fe814d0a4e)) (q (ReplayFast.packedGroup 6 0x9ee491806e841331141048cdb002a024c2ef85f5086217ac6728cf7019a0ac470686610c9e37bc16c8c7705023e12104c54f000215041fc841b18ee03140008c91006600547a741d78502336c1478ce5011a4474145410799b60a3c6728001192200e400a81d7020e33d42fa825d087231141fc80f283af336c1478ce5011a0a2c000809303ae17d42f9843104ca037c4bb804b0a7e0eba0ebc2bf050244dc17e41078002324401c800d19b633dc0838ce5011a075c14582bf050209ea0ebc001192200e40068cdb19ee041c672820905da0b940eb82b704f6338a104c001192200e40068cdb19ee041c4278ce483af336c0008c9100720bb4172827b19c6075c29c86b7132a1d320ebcbe307c63a62083c28f056217847a0400d801a311412b8ce5019200046488039020e19940478281050e09f46714107820e08ac00341078db600346228be3020e043e20b889c820f00441048d6d00ae006c2c280930a1a18fc21d85bb0442043c1d8828906f233bc8b88cec801b006c2c28001192200e400a809300d6031407991a90eaa0fe432c865b0cbe0a0436d8dcb0d3e462c672800d198203a4441810708be0c4471582c5108617bc15c8f83033e0d740f281d319950036672828100ae0004648801503ae33dc1628e5319da377c1b7800d11320eda162ccf70b0a152c4ca8cef058a33b42be8d70858b0ddc6ef41d7802a024c2f782c505723e0c4b9835d0a1e075c665448184b233d2215c37b1952363a1dfc6690d12049e0008c91002a122409343bd988a336c00a90c319c90d7e1de800106bd0ef62088f190e4611bc7d2891886930d2420380a3074b47c4665435f99463c621a4c4071fbd0cee03e80011922005404980e70362192463882a90d0e25cc33387c719950c4e6588303800232440738039002a32143438d851b9612b4083418380023244049840d052231dc334866b0cce01f406386810d121a7c1818441062633040c1848905ad0c4e063800119220c0c00a888308be396c65881610575060e0008c910306121c16bcc851961060e67680610002324400a809319e60d240d3867318e20aa465881bd0d89028e676809317c60b5c1898c45200610f421d8cf3030631dc0228c3b01450c4e06583010cbe1a7c049843b06070054287851b03aa069c67943018002487464842d783920004049843b0a3e065a0f7c001192203a400a8cf103de39ac62282d1843633aa148c00119220fe420687c718ed02f604986c50002324434b8e430522339405e82c306750a460008c9101d2068434b817b0992024c362829119ee0b446c68cec85a3068403f8061085a3c22148c015058a0b44672818d19d1086e1bd804b195907be0008c9103b2032c8b6892919e633ac2488d6b19da13241ea910083b306840008c9101d232c40ec8c4501963844494869719d605ec2648d6a83b30724000849d02de32c464880e9002a35b46758e6b032739dc33e418d819e389a0c1c50f0116000464880930072060c665852312e6064c05281b319d20b242c98ce319ca0a1c0478cf10cd21b7c8b9818c832733c427d818d932a33aa0c1c07d085601840008c91002a024c0d380c71baa0754154869d0d8a1a240de8c71196105660008c9101d210ac00a8715099235ac675814ba2e604e68438e6a8263024c044846719e6000464880151122332c43c80cf034e330426581d5234645ba093d1751961046666080eb81d2132c0bd4059802a024c6ed835f05ae31dc0ec82811e3a04e434c403d806e347a000c11919d6000463b818d1996061c66081a100b213bc287801501262f8c01e8c45006e032c0ea869d0cba373c0378cf507b639cc678843d083e3aea01ec00118ee061c660804d00b2024c5f1807902b232c4075803d014503ae075850f17c6103420f8cef1aea33cc26584270e2904660008c7700b2024c5f1841b1c9e00f661d843c8003049c660811919960004622803d19d6015402c84ef01262f8c0988cf108e63aec20c814a8263021c062850f002a024c0c1813119da0f548d4865b0cbe199c34f81d522da06946798ce910f2111c671873719c904c627781311ca5060e01880c517c60fe420c80911aea19ac679869f22d9049e08c808d00b213bc70d41198002311401e8ceb00b2060c6608ffd03d6031402d850f002a14746b58cf319de173c26582a90f0207ba000c03d19d60a44658801500b2143c0938d891996477434d86670d3a1a240d18d6d0232024c277812d000202441fc814b875e04c67d2843c825733dc1588ce4824f031c66581eb1ad900f601e80c5018e31146c48cca807b0164049812719e204ac6588519007a143c00a8c450a46332c0d191dd197a1a7434d865d0cce373c0488cf507f220b42408ce48257049c678803d00b213bc287801501262f8c2438cf30a3231142918ccb034e075434e869b0cba199c6e7809119ea0fe464f4127871a01640938cb1025604c40a58c448263330424e803d00b2143c00a83db01e624cc8d483f919de197c34f9211199614746738ffd1b1e124a095c12719620e3402c8183199604ac67683cd06e204c41fc83fb19de052c62291cb19e6062626b83f48297279c0234131807a0054079866f188a117c023412b8306332c0938cb1007a0164287801502560fe4048866b0d3e07540d3849119e504ae0c18ccb010e) (ReplayFast.packedGroup 6 0x1d3c68f400b800a33ac679809317c6393c20d8fa31aea10ea002c08f19d20af40d280a319e201b467780830002324400a8463014a3114005800500c233b405880ad18ed02c61fd889a801701b46778083014633c40478ce9034a0af40528c450002324400583cd19da02b463b80c707f641d433940ad814633cc0e48001120a36ea005c06d19de020c0518cf1011e33a40d282bd014a31140008c9108c60e34679800b018e033c63b8ce5008a09743dd8cf504ae107466d855b08fe1e9a005c06d19de020c0d282bd014a31141b980011922118c02080150cea19cc76a86810dae37d434c839d07f20fec63b804501a20a040c68e6b19ca002c7be827319c5029602d83db01961d3c01e408f814633c4679806d19de00046488093038e16e4671808f19d601042318373014a311402d83db019600f432c865b0cba1b4436a839d07f631dc042846719ee127c1f681a1034613246608181196102960008c91014633c40478ceb08c633cc0368cef002a024c0528cf7166a119c63b808707f6226c0748cc0814b00040478cf3038e024c2dc80a3039202942238087010a0652052c06d19de338c2d88ceb000232440498be319ca029412d8cdb03fe3d0c33686bb18ee1bbc62c83f9087604e421e40a599ca338c0368cef0b6217240008c9119e233ac2318cf507b217842298aff08fe2c42047ccf3038e024c2dc8ce3014633c40e4806d19de00040478c451ada05bc2488ced06ee029467a801b07a6119c2238cf70e9a0acc2998ce5078217842e940a5838e024c2dc8ce304b6097466d8ce5014a18dc67b40a5819e07fc0368cef0002324404985b10d6a19b42ef8e4118ed023e67981c7012616e467180a319e201b467780830002324400a80cb011e0f541d58ced19ee124415b91031961023e0658001192200cc67981c7012616e467180a319e2347c32d8667014a31dc0478737051633940068480814b196c6e586590d6600046488033038e024c2dc8ce300da33bc00a80851c9e119c270828119ee1d34154827304ea002c3b940a3814633cc0368cef090a33b4212806101060004648809317c6146c21d844107f202b467583cf014a33d42fa85eb19ca33dc06782b10ce6199c3e3820118ed02b6679851b012610ec22080a3090a33b420b841b18ee02b45f38161062502b65f18c4507ae39cc67a40a3814633ca052c1a3062d028e2428ced00da33bc0008c91090e45c40ac8cb080db01b405180b10a99028e05e8c77015a332c0008c91014a33ac020806d002a028c1fc8183188a342c07940b1815a332c0d380bd18ee000464880c700da00540498489024e32c434380b10cce143c148843a817b02f407f41599b0e321209ccc3b01a103fe0568ccb00da024c5f18289014502b603680ad18ee10348f840ad814a01b400080ad02d2148c71b91f101ef329c15d40ad988a03140008c91014a33ac020806d002a148c0568d0b01ee03ca056c00119220294675804100da47c424283f919e60efc04840a9999e1a3c3728e84814b0d24036c001015a31dc036804501fe029467584110855029607f8381015233040528cf3035a000464880e9015a31dc67880151cd619f4349817b0992225a07fc0a519e633c46768001192202a466080e9015a31dc00a814b06be33aa036c0a519e602a466080ad18ee33c41f2809317c6311403680cd01963394665840d057233b40c881591d3240ba052c0a5015a31dc05ec41508260ee2052d05319d60e1c0008c910152330407480ad18ee33c400a8be31cd619f434980bd199606441fa845d09be13240bd80a5035206ac33f8cb119d2311473e8e3c817b00046488cf10152330407480151cd61a0405e81c503b102a60568c7701fe33cc2068cf1030a332c1f985110002324400a836f06f60e046758ced08c60f3405440ff881a0622056ccf10002324400a80ad19960a1c67980ff1982135c6b58ceb08c6150c65880e711360fe471f40ff815a332c1438cf30002324467880e9034207640e280bd0d0245dc0f78ceb0d3635ac34a923a817b1a7405e40ad87ca0b14678800119220054056813919d6118c0b682bf196203fc6608193110503fe89580ff12e2125209cc001043502b600082d119da33c41888cb1000232440738015079a0b6409c8cf3015a3f9c6bd8cf5085a17ac67b431199e2000464880150126057403c804b19d63c1c3da40ad99da0dc40008c9108c6018401c807d002a024c07382d919e606ec09c8fe7078602b42998c711cea1ea4343868f19c61b5438481ff073e357c25a42d9a376361c8b942bf82ba33c40008c91002a024c5f18f2100f23994247804b11ce412423d8ceb1176118c480891510ce102c6bb428787ca0b140008c91007233c400a809317c6031c0d385111d0207541fc821b0d3a33ac36f9173050e33b20b6c001192233c45f18093050e101c675846308160fe4790801508aa0afc679922302da11042878d7716b6332a162cc45018a01b20b6ccf3000232446788ceb08c640742188627207a22ec0b6900501322c545a583db0a2231140ae8cca857f13240008c91002a124426b8cb1198206a452942878702363c143843c8573024c5f1840d0513363c1c08919050f10ec809844a80db33bc049806d08762f8c1ba406d8a1e33c40008c91188a00cc00a806d0cbe1c1c4ca8f4919d5)))) (q (q (q (ReplayFast.packedGroup 6 0x49c676402180b201240058005034e01b467780011922008467680a3081202ac34480a51a15008602c804900da33bc0058ceb06e600046488041000a109c0d38083002a024c24481271962361402e80e7015e192c01080cb19ca3114047804505ca1c62055c049000a069c0368cef014602d420440a98152433421d40a9883e3e8c78d40a7809201b46778005084e069c0418061014619ca052cc4d05ad028e02c800b19d601b46778005084e00046488015018e032c0678c77188a3394626825d196233d407383cf01510166024806d19de002c6758005084e069c0e48083000232440498be319e2118c0528c4500b2330404380ad037a3c1c05183d919ea030405391211c96080435240a799e2002c675806d19de00046488463000a020c21381a7009202946228f0701460f6467a8511002a024c5f184ef099e39cc12e843d19ca3b1c0678dd5111e211416a87ac81470014678851109ee07247978b0a80b303a4265917718c645ba024c0a7000232440058ceb008201b46778015009232c402c8c45014612246768d0b04f5028e6228ceb000a07240008c91002a33c40ba851108c60f6c4819227120101660248cb1000a13dc0368001192201640748cc121b2060202cc04919620164672825719b602ac053800b19d600140d3806d19de00540518ce3056e07fc67b88951d6e1a7c28781d481470124658805919ca0aa40058ceb000a01b467780011922005404480a319ee0af467481c30e9233b40a58cf1189a31dc12e83fb19ea1f1c7688806814701b46778005084e210c75b81bd0a1e11e4660405981260abc15582b119d2338c67b80891d05012605582a900da33bc0058ceb06e600046488041000a069c041801501ce321473a8049188a0c0c63b808f19ca0aac02c8ce3001a098414a827c811f07ec12b8cdb03fe338c149827880b301b46778093055e0aac1588ce919c633dc098850f088101266c2865f060100362fa85eb0255002e0058cb10002324464286890d3a005400680a723ba143c049830318ee106c21d400d800a002c65880011922039c0368cef084e069c0e48083002a2f8c3248021018e032c6728c77188a0974022841b1c9e12f43dd82ed07c1002e0058c45001a33040de808701960004648803300da33bc0028427034e020c00a809301de3792006cc45000232440368cef0b020012005c06d19de00142138001192235b40b08cf10a22002c24d8cc0801735b40258be3010e03e40058ced06f235c40178da5091e012464e84b2801700146b6816119e21444005806d19de109c0d38083002a024c03083d319ea096c12e8cdb19ca033c02c8dd519d20ac47418cf68017002c678800d1982021c04781bd01462ca462240a380da33bc002800119220054049805b0066032c037865901de36a2047c00119220054658808f188a00cc065806f0cb23774642408f801a33040058cf10126012c6b6831318ee106c0c584bb0cee0a141d7400d801633c4002806d19de000464884cb220245bc62286971ada1a240b082d6801700140d38001192200540498be3093a14440058c45001a075406380cf18ee339420d920d1c9e0974253808e801b00140d3806d19de0004648869b0d2a046434d8667001a024c5f1841b0002324400281a70a22002c6228e4f094e1274906818b011e39cc286408f810a0c3c130400d8392000424e8c91000a069c288800b188a35b40b78c77032a021c0de808f04b6003467a408f8002324472c8cdb020e31e44218ce4801700cc68f8df7193500160e4806d19de00046488cf3014633c40028425085233b467b808f001631140198d1f0cb2377424882d68017072467980a300da33bc002842519da00040058ceb092202b60008c9119e2118c0e4806d19de0054658816f01ce36ec0588c76811f33c40008093075631140058ceb07b233d46238491003205bc03c400b920a35b2002c00519ee028c678800b07563114079808f19d2069467981c900da33bc0418001012602b46758d6d02de071424887a919da338c15a806107a619e467a864f04b6097466d8c8119c902b60028cf7014633c400583ab188a33cc1e68ced015a31dc24883128017001467b808f19d206940518cf119e601b467780830002324404980c3188a00cc0658d1f017a196c32f82af056a199c34f8ce50f52002c0e08c7719820a4c4948e4f19d5030e0028cf7011e33a40518cf119e607240368cef0002324404980f30186034415782b519ca1ea412b81c1038a336c660816f01d209746b68cf519d614ec1b99177073e1b6434140c399e60184676805d018503ce67980a30392000406380cf18ee33940428843038a1592068c00519ee023c67481a500da33bc04186e90d3200546ea818d0a1e3adc672400b834a000464880151cb206340e9828119ca0d7462e4005811e33a40d280a319e233cc0e4806d19de020c0008c91002a172415e800519d6002c63b8039018e034405e8c451ada05bc2488ced00c20ddc6f68ed507761a640c68ce4817b016c05e40d1800232440058c77018e023c67482bd034a028c6788cf300da33bc04180d1188a016c1ea867519da384406140d1801631dc0008c91018e0014675808f19d20af40d280a319e233cc0e4806d19de020c049804b00f205bc2488ced00c20f4c3398cf50cce096c0eb8e58817b) (ReplayFast.packedGroup 6 0x233a016c58b014e157430780a9116600b490188cf05e6232a054c0a721661fd2016c02d1ab22322053cdad11a9029645e88b2805b234c3fa802d0b9638046e483e711a21dac46640a3918e166405287670ca6178c2e480a2814b414430686ad03c5028e2cc809d0c22179c05188c50c7232d427b88c10c32011432b85c3219a233a051c2d5045622ca04ac5a908ca35b4134409382b6053a048c4871d85007600e8a86811f09e482b8d0280e707dc0f2844e80df0bdc27c836c80db140c283401780da005c04e822b065501b600b85030655005e508806d08a6005c4ff84a50c4a1d843958fff0fe901b67dd8a10802f01bc8218017142201b4283406f802e284418c81f2802f01cc00b800f00de282c6d288d5095e18943b4872513de07e427b8fd280e701bc50589df1b4a23542578fbb03a21892037ca7b103207c4796893e80db184c6b1832a80b304f407d8248809317640ef863a808b22cc01fc341118500ce66a88d2805b14a429588d11a7a234a010c44505cd0056016801904750036008837d13f5002e09f849d0789001627f9161244100060108c4500160014665806d19de020c0008c91002a024c01f8ceb008a33cc213803307ba0f6c67a8cf10912148c658844101ce06c400685f50c9203346724033808a33cc0008c9100423114019800b002a01240398126809300fc6758005199600046488015012633c47838463120201241fc81eb0875012600a8001007e32446758cf108c600840368cef008a33cc1b98c4500660014665839d0da61b6436886631eb246a4660818518ed011601f8ceb004231140058001192200542488485091605c4678847b08c60f6c480403f808a0084049803f0876082421e403f97c6024c005805918ee01140028ccb00020fe420c80491962122401f8c6b00de35dc220406f80420d3a024cbe30126016463b804500de0124679406f804231140628001192200cc00a81b118e233e43434045804231140058005199601b467780011922024c5f18cf5008a32c402c8c77018a01bc1ef8cf1090a47c467983f9084e06c4093833b0d0e330434a80ea80df000464880e719ea006c0108c45002a46a432c8ddd025a268c0d88ce919e6111c1334059883601440544045801633d400d8001192200846228033000a332c0368cef0106005404981b7092238b467982a9084e011467481b30c82210c67280cd1bc9011667a801b004200141098cca8043001466580010042148c0b48e4923e203dc725402180160014665800117c600846b8804b1ada0de40ae803f076238c420c886d0b3e33d42be903f003617f48c881bb0fb235ea01fd01d1f3a370a010c001192233c4675846300da33bc1b98041000a332c00a809317c600840ae81eb196210ec72580e707f213d42de810908461a0c3b886d919ea0f641ce402180023c1c6488cf119d6118c005806d19de0054049807923ae36ec7328901003231dc08f83cb07f6232c824890f1d8e0d1c2c3400b800a332c000809319da002c010831102ba35b40a2402197c631140108d0b021e2f8c0028ccb188a00846858ced07aa33c41eb8cf50a4600fc63b84390be217d447c84c5077900fe2918191083639cc21c402180023244019806d19de33b400a8bbe8017002c0008c911962039c0368cef19da0ddc2128061000a332c04180450d0e1bac33383e907d6008467984cb1982061463b80390122032404a864519ca0a040fd826d20ae338a010ccb10016011434386670d2a008402c803f198101660028ccb0002324404381850ec631dc67280390192024201fc005199606ec04987a919c6000464880e702f20d82010cced00da33bc1bb84251962002c02c83c7008a1a1c6e580210002324407380150a6633d412d8cdb007e3a8a022c06d19de33b4658800b00b20ddc21283c70042000464880e700c200146658083002a024c5f1812f199e396c4d1832119e63304674808708ce14cc67a825b19b600fc02283eb0dda191c0fd81ff19c6135479f82c904ee0d8c08882971d4d0116049808708ce01b45f1804480b3000464880e700da33bc1bb8425002a024c5f186dd0dc21bac6c283eb199e396c4d18cf3198233a40438467008b1d3426a8210804332c4676806d19de00046488015188a00cc010804522e10086010800119223114019800b1962039c0368cef19da0ddc2128061000a332c041801507aa0f5c6788cf51c7233dc0248cf30362333c73a86870d1e07ec37586e507d60f1c3a685d10c9203340628ce518ee0a4c82b4049800a332c0498be31ea6320c6bd4021800232446228cb100da33bc6768425002a0124675400b80023244658806d19de33b42128015001633ac1fd8c7700423114024cd0b00823a14022c6e10dca3614331923718e100860008c9101ce01b46778425000a332c00a8045030a360c6608cf103520f3473580ed0cf9002e1fc8ced000a332c049800b18ee00846228e491ea61262010c06d19de0054010815119e1008600283a4801732c41fc806d19de33b4212800519960004648801517c606140c88cc10352002c6728021188a00cc066804919e2148c80b843880930f5403780ed0cb100860c88e49241a139421c8e7304c1002e0c880510f763a646bb8438800b01640058ceb000a01b467780011922008463b83fb0f8e19a43338689014e)) (q (ReplayFast.packedGroup 6 0x34c6898c891a0e3ee415591ab12ae267436086bf04e21aac333824300020934028ce3319c101161058358805f011405340278c2613cc6bf86ad005d007691c801d013e009c43f832710f900be3fc8438804f027c0179239003a1134309887f040e0d6c1c489e71d8e01446e1802680a3184c91c809f041e13cc73985ae804f46540179239089a13cc81d8613003a0144103809f06b621fc1c483270fee0c241c28969041e0244013800f09fa03442c580b2812336ec1b2824d03320cc40489114804f335c62a8d2d1a66009c691409f805e08a4901844d003a184c7a2802f24722bf41d984f308fa08f422b890680a3007402891c3089a184c2bb8db480a3470c3098ea9079500be6d2844d005e027c02880ad08fa18cc123885e815b02b404f824701bd0146056809f247200740178f9d089a184c05a86330b8a3d1423e83b300a2091c1928ac4816b027c0178f9d1d5e13c41178438815b027c0179239003a11343098f45015a18cc2e2847d0766014405a82e91dc60d3408840b5805e113423e801d013e184c7a29239076601447ce819d0336350c0da91ef022102b604f801d089a184c7a2802f247208dc05682a5016a27c48db40b5803a21fc2b6844d0c26329c1d482c70dfd02b604f801d10fe15b422686130a6a3934198409fa40600bc22691b724720074029c61309a621fa017d239003a113430988f90b8a16fc43f802f041a014c29b837f013d014e123802f91f217142df9239089a0074309802f1e8a2bf421c402fa47223e410785bf02420772013c0cb125d0076304801d242e083c6d280ad00a603ec186830b060a37c42798121005e03e401380b5016e091403c8266816b03ec27980ad02420c2c18683051be200bc07c8027003a279c7348fbf016a025c78f82a2816b03ec27980ad024203e400e89e706160c341828df1005e009c7348fbf0875009e125829905ba0bac0cc8027016a060419b40f9815a0484185830d060a03ec6f8802f00a6113430980fd05ba0bac01380f881fb09a46dd831d00f103e627980fb00a603e46dd88f9053609a207cc30d0f5e0662056c01d1855014e00e844d236e3694090830506160c3400e805301f61824226861314aa37c4244848507921fe42d74053815a007407d830d0616182422684f10b8a3184029802f071622ac1f780f8815b470c00e89e7061a0c14304844d0c2603f42df82ed01fe36ec08b8239043a0e2c89080ac81ff0bb42df80ff054503f600e809f93ce10e200ec30d003a021407e809f061600bc1d0920881fb027c185830d003a021401783a10c2630ec04b843c803b03ec226801d096e141411f8cc2803b03f4185830d020e0c1400e8438820f0c2c17085bf060a0c3407e801d05da43bc15140ffa242459a00ec44d09e2171400e86f910e23ed457281f481fb03ec239846f0339027e07d830b00aa01440a486330339014e22685c5013e0ea4029887081f7184c07d84b709d6120c31a40fb91f216fc901908c8117096404540f9861a31048708db681ef04540194089803602140448087198e3ee43cd408b8036022c0448087198e20cc69940f3867e0c544048105005903be00f840281db2ea431a40eb9306162c4cd40e9886e1eba070c7f501a63e6a068caf3142500b64788011005a23b43bd882110fa007a063c00f0c4100b64788011005a0d1c41083191169030e2db800680672c8c019403d87b600f205ec0e11ea502d60df80fc816307f42aa40af9d4a22ea056c0d7094e1b12055c0ab157a00ac4f540ab80221332022c33f0089029e0548a0d1a8e08d418c8a07014e007a054cd470152282c221823481531fd43f68d4710fa351c11a80a9140e02ac5068d3d1fb209ac50440ab815216dc50340a99a8e007c50685df087227a42ca8f870c1e08d41948a03015a27a400684a30e3d008637d870d0041029e45e823480cf148c71b404580ce2a8c02280638022018c5378319046902961e58d710a5e3faa033c5b7008b004454d89c3014a2a8c053804511d60d0c0338a6e808b02945518a810962004454d8597008a270c31283470ec2254c37d920301550296022801113862a6c54080a51b5a2a847c388eb222217140548215014234fa054c9c30b2a183c05487310e0202ac056c4f11afd02ae0068397053d02a67cd8a9e808b00444e18a9b15022a3c0228aa3072a335454e820f212a00343988701053e3e1c47540459536004405389c3104e21f402240a79386007c02240a594de018e0088343138501161a18a6e800b02947cc8155008a13fc75f800503ce10341194005800a029491085db09fe18f47cc8063037e278a052c0a509c613fc31e80450152029c26e40a9814a02a4301860b06ea0daa054c4ff0c7a011426d80a7837e4742052c0052442176c7cc84e3081e1ccc356811b00223d341f98ebe800b13fc002845509b614042f28222814730a41e88c1e808b13fc31e804514821f72022c4e309fe115426c8f99014605f402283531fa6278c0c3802b0e660ccc0bf871b0c5e184c27340a389fe138c26d84dd08b6356c1f9404585de37e201fc33f00670044016c02d11a211c4019802d11a100ce01988d7013a08ac0224033814e028c46b8629014616ac46b402d806600b446b40339042026401f80a4805b231c019858b014e00b446490951afa1cac24e828d1f5e) (ReplayFast.packedGroup 6 0x5c006809d046202440f48c95009e095c00f8633003a205c085805102d5007664a8259044208c40108611002224ec2a94017801a0274110823100c60d448ec8021042a007400b8611002224ec7f5401d80ca007431c80d3001a0274110823100c60d448ec802106aa085430e852d0a8e152c00b877503da037405288af098e251c1cd803280cb003404e82210462018c1a891d90042085430880111eae03d42a48635031e3bcc00b40218c22004447c84f305f615442a4847d01ea439200ec09100c60d4400686110042476404e8231044208540548637230e005c47c84f305f615442a484770116328200bc0d30022021c31287610ece1da4329872500ca007400b40658d8e187407982ff0459018e006809d0442024431e836909ee02a40e483f500ca018c47c84f30aa2152465084f3011611ac23b408b890a11b2031c0d30022021c42880a7067e018a043c125039901960458366801b00341aa91c48043004406d83f0803f06647f0819c801b02bc00f809500ca02bc00f8091002200343e5809f01420d4c01081ed1ee642343d2870b0abd00861a980870182025c2ac86330042362a050c0d3002218f427b8027203602ca010c3531bae432c3d2400d812200340f488ab1fc23cd2006c0af003e019427a92030142034c048809f0c4a1d843b48725001a145c28981c909ee156431e400d96a6008400640b3814e2d4c5a1891d16ae1ee4006409f804e03ba043c087010a33240cc4065813e02cc0328f970122146c022856881670d54389409f813e02be00888bd0f2a21f2056c63b086a1e92048c509012102a621f8c94812302b405480d31fa618f431c85c91f6613a400f80910f4a07b404b891302060cfc513861905fe18843b087670d8e194c18a85e3042a443c55440ad9fa6007c00880910fe22ae4054c0911fa6027e00f809580220e9a048c71122fe11c4308801101b60fca024c5eb009102262e389be803b314c053401980321ab400c801d0112004411a4089801e18942558019003a004414e4019801e189400c8089002217a200cc0910266003c312849d003102460088089018e185c089408f89560032044c0c70c2e023c0488137117a00441a891ff10fa02241a387c28123023c00786250c3a00440e68347117a20da047c00f0c4a12742674089801e086431240838c0218443c84007800e3732040c0070eb901fe00388b080fb001c784407b800e379203cc0070ce101de003864480df001c33d4069800e19ca02cc0070ce9014e0038758807f00fc605405183d23fa2022c0b70e5900fe02f8ba88073053401c81a7187e0d14705402d8796037467e401989de004485b86c8802700fc016400780260044029800680270d0c003c05100260064003801f101e186402283b4800f004c022800f000e00649058068800f001c009801900a2229c00f807b10f90146008800700a21fec009806d0e39014600980d30032004c0368059230e16a403e808100a246fc1658c7e80a316ec2d4903f002601b40288083010201dc1fb808f1a1901662d48013010601f4069809d08ca101c7278c8a800f004c02280590c4216640038013008a016431085990b1a1f0400887db1a7a1bc202cc01300a2006403f8083010217ec30c806f00f2003c00887e9196a3f4c2e484f700b21fd203cc0110f9d01be0098619067e201419f80190026003c2fd805100fe020c0408823106232d47e985c909ee016684884d080a3004c00c8051003e004402c87ef07fe1d4202cc0130032014400f8059002601b43ce40698c42185c3e040518e220062022c0510ec20044034804480a31d84008806f00a200443cc83470fa101be2e180110e1a01fc04188f90ed601bc19f881f1dae208a037c07f01061f9476b87e880d31cfc76e806880b30cfc414401380260162034c1771061016600887a30faa014e19e87d0808b20a419f87ee8033204c19f80110fa9004e00980190056130c86f40138026014c02c88390026014c02c833f008901660088f8700b201a40378d7d067e12e440f406f9afa12e43f24069898601a403787df09ea39ba037cd7d093a020c03f8db307261f6a034c08300fe3b5c38786fd20fe0cfc3bc40598fd20cfc41140538026227c4498d7d093a00ac25c8f87015200343c281051de9004e009801880a30cfc1a087928033004400c87fe808b00443ff4019867e20e2009c60f0022130c7fa400985ee0d742ef813f1b5a004c2d485a300123bcc0228019064242d4810805104fe131c61e8d1118a20cb4197800104be0b6c6828205039d014681082f709e61fe408e8ca10c7e01a40294019827e36b400980091de601142d185a905ee42d40128019187a131c0f0811d0ff239c431f83a2803340842d185a90031011685a818f1ce6009630984c71176302a00cc1c300b10026779801304aa000409f8dbb04b636b417b80d91b122f9c03c80190f66009427a8431015e17ac0048c8719be34a468883911a6d009685a8dc2802704fc202804500a2022403780250026193411d8606811335b481e406f80de0112028c04505ee1ec4326806e808b0114101840505ee0d44044887c808b10140228dad05ee0d7409f8dbb0122118409f8dbb080a01146d682f706ba025402880d301d631f422c858b151609bc59d40519a26322468391ab0d7e199c028409189fa))) (q (q (ReplayFast.packedGroup 6 0x183c00a80350b5e157401d856f0ae6015c1ed803300a2011c042834a80af016c0078bfb186a2fa406682b101620e0c35486ab173a1bac06b89190f9210f46168c1b07f231642148bef00b2067c2dc403b801a015c0368c0a806b2e1c5f08c33006201b200bc01709ee005400786110c1e18e413483390b5d005e5bc80150c1e184c30a8005002e383c28d84c70882479c04d9022802f003400786110c1e184c61b8bdf0c722ff42d7806b0ae215746138beb07a20e0c60e9059173d000e5bc8003000f005400782688007000c01d8017002a003c003803500ce05ac3738038806b183c30980350a46360201ac00f0dce003c0068039027e0ce401e800f00c22fe401a8c1880c3003c0308bf5178a30045d9842d057a014a030c05b1c1a196401a8c1317923084216807e806b184430983af0836383432d8667006a38cc5ca8ec1171900e63078613098e146c27640078c22183c00680030076005c2ae800f0c62184c30a8007098e148c24480390e0a03c484c819922ca1f9c03083d1008e2fda030c00f17f230545e58ddb173100e601d8489001a00e401ec3d1180d00e601d860f0c26001c263852300723012003c00d000600d401d8017002a003c09f815f02b61b9c19c8039180e0f446098bf718422f240d280068073184430983af08361a92001c03b002e005400786110c2618545e88be117aa0abc006800317b20f445eb83af080e106c5ed8b8f084a00f45d88093174600e409f815f192606945e140398c1e184c26384870a462f7c01c8bc2807b003c5e882af0c2218540d78323192648045d14003801e2f44066860f0c2615cc5e784891762000c0a3813f0f9a2f0a01dc03d002a003402b8c0b001a005400786110c2601b45bb8b7b16fe0abc03083cd16fa0ebc203841b07f22e045b68425007603241478765034a06cc5b78d7b170901b6006800f0c22183c309862f07b60f5460c8bf9075e106c1fc82a717320a3c224813f0b0d015e5b88bd907aa2f72028c00f16ee0f6c5fb403d807a005a027cba5070631ba023cbe507062e5a01ec00f002a1b9a019c00f088210e404d80d700322fec5f483831739006600686130032085a018c6310c5e00340288a1900aa017c28a4021801e03340628b90802f18f46bd800f00622ffc5c3801517c2033460b8017183e00845e68033007a1984327804704c500f6038803d090a013a023c00f17fe305c6408e3b1e2e2fc2019c1a5001e2ffc15780cd1852018c03880790cc210b43278c39190231ec5f840318c22183c2d74021808e2df40218b70802f18443078d710b5e00545f08c17185235ec5c38035001e2ffc1578bcd034a005c2128c2f0ffa376c5d04017970e003c5ff80cd00f201ec1ea8016802b00845bc8c0500ae00541278c0f143200ca00ac021180a2de402d800f17e6033430886130c2a0004156826718d61314036800d1b32301c1fc840700ca0f5400a8c090062302c14084251c7211243b28bc703961db2010cb790042303c1ee800c80432de4010806d001a0f6c60584850c7101b630886010c1e48c2010c02116f2301c1e8800c8043003c308860f00d6099c2bc802080d71844307839880cb301420d8b9280c701ac00d80a280a30f7c1ed8c1e809f306c1ee8c32808f00dc01a8bd68037006c5dc8b7e80370f3c1eb8b7c802f18c43178615170e2f34619814d028e14540498bbc801f181400d804f0662014402780170c02003c5bc802f04ba15fa007c01b001e0d8c0288137009e005c30080630912011c2bf4063978e183c60581530025011e007801b069a014409d804f002e180424485830bda011a028c04f0036181419a404f8036091c00b4045808a2ed2019cc0707ae003200dc00f08a2003c17a82e301720c1a007c615001e0bb417c400f802e003c05d80bf0036094c07180331d56457a00dc00f002e02fc05d860101c6210c88382fc801f013c0078801061e06e40df88ab234d003e16e82eb0c7a15ac00d800f04b2303a027c04f0276005c3028d52809f181402782c305820cc2027c04f002e18c430286130c2a091c6da90b710dd013e00b8247008f18c430886130c5e038c0198123087900ce300884306ad005e308860f002e16bc019404596f2051c5e34033802e184430780218b1e303a00bc02104ba0bb4308861505ee005c3938c0e802f005c17b860f09fa0bb40008c0f0ac63174608402f8c26011c244803e804317d400b82ed001a1844309861504ca303c5bc801507ba0f5c1e58d991a39007602a8e30802f0944129800d16f2303c1ee83d7180a35c4603400f8c5e08dc05d400d818619440068011053a01b4055400d9516004437b4005803e01b40028099001a00445834005800a01b400f4005803e00140068011001e005a00cc4a5011d005e6a28a7b021a005a007c01f000a0034008868b005e2c1c0078d450bf2007200bc0190ece194c0078d45160e100400b821505a6007604483431095005e00c87610e56003c0708f9b0d71001600b801d003e00440108005081e01142108622804313bc40590b6803f0034112401d802e00742ec840f1e1e001400882390e590076008879503b5005e06a800d801a01b40068471001a00741aa8017013a02441188f1b1edd007600680171e1e00742d3863b003e01cc1b4401f863637e200ed047002f018c1aa835123b2) (ReplayFast.packedGroup 6 0x127430886050c1e184c31786031b6a00bc01f8bb5092a058c120836d1806071c2dc82a117da0354141899b072e264200bc015093a000c627803e802b001c001800f0c5e005400b85f704b6302c0b0825518220004244801b0ace301a00bc015000618c460581611b76451c033819c802b302c00a80070006003c31780170bee03748c74017802e005400186310c0a00648a39003007204fc0b482551de636d400e86130c22008c001862f0c62048c00380dd032e0ff415480e901ca30445da8c09242a2f1a00ec40d033900660038018802f121400ac01d004a005c001802102de001c007862f0bee1844300860f181e163c2bd80150af90076003800f0c5e005c2fb80030c6218443078c0b181e2ed48a3806701ee03b40a08bc6802f000c00e8017005a13b200bc00304b6009400b8bd2804b000c0b38c0a802f000c00b802182d2302a00bc00300ea008400b813f04aa003401180070c6218bc6088bb5181a30140768001178e0ac402e81b1085e010c07381fd019e01f403480770d020e3a010c0030c6200846c1819c8047003c5f940218c22183c00e85af0bbe001c0078c3517f62eec6188b9d056210bc02e81b10d7900762ae800304b6001c0078255003601d46058bd318222ed46068bf30002360c21781b101022f1a00dc003001e36ec5e98bf300020e0c5c940198006183c12a8082800f001c0018019181e03747d84019800e183c012800d000618c430886130c5e006460383d3079e302c60291471c9205841d780ed178e2ed41fc8065190a3b2c3e34019800e183c012800d001e2fcc00186310c5e002c60283d91816451c242816902c2037472580ed181a2f1c5da843b0bbe010406781a700ba039c64283f90d0e1a3434486670c9e1f1c5c9840d18121abc1b98427180601dc90d81fb1c9a2fb2005c0030c22184c5a8400780060374003800f17e61844307843d0016096c03585af17a6301c12a855d00020e0c8e68b9300ca1ac448c83710dca474c604400b8c261844317863100060374003843d02460fe4006850f0c02183c607858f00163014032804b1ada286409f8c070afe0f4c1678c0b0182451c033819f01da1b3c5e3400b8c1e001c3088c0f0b1e000c06e800d001e0f3c1ec8c07181615e425f9064800f184430786130bd610c40068c0f075e3014069831e8007001c005800d16f20f6c6938002800f002c24e86130c1e001c0068b7907aa006c45d8019017a05ca00cc00b001a2de41ef849d0c26180c00383d50036125c018805f07b6003c00c8bab174e106c6b88c6b22f21574027881c8033002c0068b79000e0f5400d83db093a184c3078603092e185450083470dea0064593401b8922301a00cc00f0c5e01346a4400b80162de200bc6110c264162005c00700161214605400b801a001c27b86110c1e184c00b83af0036002c00c831f0a36406c08040198c22184c4864017801a005c01e800d0016018c30980070006003c3078bf71832146c06685eb098e3084243813f056210b45db8dd117822edc0078bf7000617ac61082b107f2177c00c8bd700a637845e48185172d006600185eb027e001c00c8b97030a061c0b5401987f218c4308862f0c2a023422484230502135c014821e802f0fe4003800f0c22183c3098615002e30945fc851b0836131c5cc813f08920a04147802317b1005e00184310c2618443178631024600341eb80170836001c3078613098e184471786310032310486d401988360084203860f0c26131c09f8007090e1844317863102460fe400184c90a1629c41548019202a2e6a00cc021027e016c21283e90dda1bbc32e806f1d2e0eb45c5816503462e3200bcc33000617ac61a80070c1e184c00280ad009218ec38185a317d2159c27e400b9cf604a2003c007178e303400c8b7900061844309800d0016005c21883af180a0f442448c06802f00340d3800f17e6033402d86310c22183c309862f004a056c24481350bae03b460383d1180a0ebc20383f900ca29c460487c705523dfc332400b801a001c5bc86310c22183c3098c0b0a4a0f6c1ea8025180a301c00e8174800f000c5bc8019000e003c5f986110c2633fc605800d07b60f541ef8c05180e00c41d78c6b07f210c40328bd300160bc2003c00f06da18443078613001a001c01284310a460ebc00b8c0a800f003c1b686310c5e001c0af80ed00be302a00cc603092a00345bc801907ba00dc0018c0d001e183c3098bb517e6303c0d885eb18220ac42178033027e1f340224033801e2fcc066807a803313b45bc800f0c621844309862f176a2fcc60287c906f20ebc6cc8b9308d20fe45e980ed051e050a00bc3db1809001e007815706d9000e0018585000d0056308860f0b1e15e40338c2301ae110428d86388007000c00a800f0c621844307800d002e00d42d7855d00762ddc5c18b7100322df41e68b7f0ade15cc5c48b73239a00cc1c186a916da1bac04280d7123210f45c083f918b22dd4164869109c2149200ccb711706003c5bb800d0c62184430786130c5e0ebc20d83f902460a9c5b68019051e11d421985870cd2406435580c1239a0b345b9403b802a005c006803b008e2f741ed8bd71432015440a40478c22183c00a8017006a003c2d7855d007615cc2b7800300ae011c50c87c900aa017c0278ba6808f003400180170c22)) (q (ReplayFast.packedGroup 3 0x3c004801109ea42dc00984f5002200240cb80012135004e1b4836d058606fc060400f9f0e001a005d0af000e00246be800d0575001e00880070006003c0058b2b000a10e2004c011041e0022006c0111f5e0032007c011000d003659580068013009c00340059b5a00440048004801700440024009a15e00ac0048012800b001416f4007844e00160028027003d00060008b0e8007358c000c00d002a001c001800f0c22184c6088bf30562000460383d3079a303c602801904b60ebc2ef8bd307f2378403240018006037400b800d002a002c60283d9181e096c0078bf317a6000c00a83d9181e095400081fd027e) (ReplayFast.packedGroup 1 0x11000e001421c80030001001e7d7800680030be400081ed03e2002c22040018016000400684388003001c23888df19aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27186 : (runProg 6 (evenMask 217) (s27186,get4 s27186 0) p27186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h92 h93 h100 h103 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27186 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5380,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6530,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4535,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z5525 u93 93) u100 100),Z1076,Z1076⟩,⟨(R u107 Z2217 107),(R (R Z6982 u28 28) u92 92),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3415⟩,⟨⟨Z436,(R Z4839 u100 100),Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5658 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2431,(R (R Z7644 u28 28) u92 92),Z2431,Z2431⟩,Z3713⟩,⟨⟨(R Z651 u93 93),(R Z5255 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2664 u123 123),Z4020⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4384 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z5421 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1969,Z6626,Z1969,Z1969⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z293 78),Z4674,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1124 u94 94),(R Z5569 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2254,Z7150,Z2254,Z2254⟩,Z3488⟩,⟨⟨(R u78 Z484 78),Z4886,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1341,(R Z5685 u100 100),Z1341,Z1341⟩,⟨(R u104 Z2495 104),(R (R Z7745 u28 28) u92 92),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3760⟩,⟨⟨(R u7 Z707 7),(R Z5307 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z6094,Z1743,Z1743⟩,Z2697,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4423 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),(R Z5444 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R (R Z6754 u28 28) u92 92),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4784,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1161 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2278 107),(R (R Z7322 u28 28) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3547⟩,⟨⟨Z547,Z5206,Z547,Z547⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5715,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7812,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R u71 Z746 71),(R Z5330 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z6262,Z1788,Z1788⟩,(R u126 Z2815 126),Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4471 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5499 u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2138,Z6865,Z2138,Z2138⟩,Z3357⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4807,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1212,Z5626,Z1212,Z1212⟩,⟨(R Z2347 u125 125),(R (R Z7529 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3647⟩,⟨⟨Z581,Z5236,Z581,Z581⟩,⟨(R u30 Z1620 30),(R Z5857 u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2619,Z3859⟩,⟨⟨(R u78 Z788 78),Z5350,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1839 u40 40),Z6394,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2885,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4322 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5398,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1952 104),(R (R Z6546 u28 28) u92 92),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4570,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1081 30),(R (R Z5529 u93 93) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2224 107),(R (R Z6999 u28 28) u92 92),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3425⟩,⟨⟨(R Z462 u14 14),(R (R Z4845 u100 100) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5664 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7661,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3732⟩,⟨⟨(R u78 Z685 78),Z5265,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1704 65),Z6026,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2668,Z4026⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4399 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),(R Z5426 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1993 7),Z6646,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u7 Z306 7),Z4684,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z5574 u93 93),Z1129,Z1129⟩,⟨Z2258,Z7167,Z2258,Z2258⟩,Z3500⟩,⟨⟨Z499,Z4895,Z499,Z499⟩,⟨(R Z1365 u28 28),(R Z5691 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2512 57),(R (R Z7750 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R Z5315 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R (R Z6130 u28 28) u92 92),Z1756,Z1756⟩,(R u84 Z2705 84),Z4211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4444,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5451 u100 100),Z969,Z969⟩,⟨(R u57 Z2093 57),(R (R Z6829 u28 28) u92 92),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3322⟩,⟨⟨(R u7 Z337 7),Z4788,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5600,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z7384,Z2295,Z2295⟩,Z3570⟩,⟨⟨Z553,(R Z5218 u117 117),Z553,Z553⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨Z2593,Z7830,Z2593,Z2593⟩,Z3824⟩,⟨⟨Z758,(R (R Z5336 u93 93) u117 117),Z758,Z758⟩,⟨(R u107 Z1805 107),Z6318,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2825,Z4244⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4475 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5510 u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z2160 u58 58),Z6879,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3375⟩,⟨⟨(R u1 Z392 1),(R Z4816 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R Z5634 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z7588 u28 28) u92 92),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3661⟩,⟨⟨Z590,Z5241,Z590,Z590⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5866,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2634,Z3863⟩,⟨⟨(R u78 Z796 78),(R Z5356 u100 100),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1893,Z6434,Z1893,Z1893⟩,(R u104 Z2907 104),Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4358,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5405,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R (R Z6566 u28 28) u92 92),Z1957,Z1957⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z269 u14 14),Z4582,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 Z1090 30),(R (R Z5538 u93 93) u117 117),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u107 Z2233 107),(R (R Z7097 u28 28) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3437⟩,⟨⟨(R u78 Z472 78),Z4852,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1288,(R (R Z5668 u100 100) u117 117),Z1288,Z1288⟩,⟨Z2461,(R (R Z7693 u28 28) u92 92),Z2461,Z2461⟩,Z3738⟩,⟨⟨(R u78 Z693 78),Z5275,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1718,Z6058,Z1718,Z1718⟩,Z2674,Z4042⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4407 u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z5432,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z2070 104),Z6690,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z318 71),Z4702,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5579 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2262,(R (R Z7217 u28 28) u92 92),Z2262,Z2262⟩,Z3506⟩,⟨⟨(R Z518 u43 43),Z5195,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5696 u100 100),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u121 Z2542 121),(R (R Z7755 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨(R u7 Z723 7),Z5320,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),Z6178,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2735,Z4216⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4450,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z5469 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2117 121),(R (R Z6844 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3327⟩,⟨⟨(R u71 Z361 71),Z4793,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5605,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2321 u61 61),(R (R Z7446 u28 28) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3620⟩,⟨⟨Z561,(R Z5225 u93 93),Z561,Z561⟩,⟨(R u127 Z1586 127),Z5786,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2605,Z3830⟩,⟨⟨Z777,Z5341,Z777,Z777⟩,⟨Z1822,Z6358,Z1822,Z1822⟩,Z2838,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4486 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1041,(R Z5515 u93 93),Z1041,Z1041⟩,⟨Z2175,(R (R Z6907 u28 28) u92 92),Z2175,Z2175⟩,Z3382⟩,⟨⟨(R u65 Z415 65),(R Z4824 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,Z5640,Z1223,Z1223⟩,⟨(R u126 Z2391 126),(R (R Z7593 u28 28) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3671⟩,⟨⟨(R Z596 u92 92),Z5245,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1663 1),Z5974,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2646,Z3875⟩,⟨⟨(R u78 Z800 78),(R Z5361 u100 100),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1919 u103 103),Z6486,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u104 Z2916 104),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4376 u93 93) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),Z5415,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1962 104),Z6602,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u78 Z288 78),Z4654,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1114,(R (R Z5547 u93 93) u117 117),Z1114,Z1114⟩,⟨(R (R u107 Z2240 107) u123 123),(R (R Z7135 u28 28) u92 92),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3469⟩,⟨⟨(R u78 Z479 78),Z4866,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5681 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u104 Z2482 104),(R (R Z7737 u28 28) u92 92),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3754⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5300,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1729,Z6074,Z1729,Z1729⟩,Z2683,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4415 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,Z5438,Z910,Z910⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6710,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z324 71),(R Z4772 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5590 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2271 107),(R (R Z7253 u28 28) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3524⟩,⟨⟨(R u107 Z535 107),Z5201,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u30 Z1455 30),(R (R Z5702 u100 100) u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2560,(R (R Z7768 u28 28) u92 92),Z2560,Z2560⟩,Z3789⟩,⟨⟨(R u71 Z739 71),Z5324,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1764 u100 100),Z6206,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2744 u54 54) u61 61),Z4228⟩⟩,⟨⟨⟨Z88,(R Z4456 u117 117),Z88,Z88⟩,⟨(R u84 Z1009 84),Z5489,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6856,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3351⟩,⟨⟨(R u71 Z365 71),Z4800,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z5613 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2342 u125 125),Z7484,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3641⟩,⟨⟨Z574,(R (R Z5231 u93 93) u117 117),Z574,Z574⟩,⟨(R u127 Z1598 127),Z5841,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2611,Z3837⟩,⟨⟨Z783,Z5346,Z783,Z783⟩,⟨Z1832,Z6374,Z1832,Z1832⟩,(R u127 Z2860 127),(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4500 u100 100) u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1072 u117 117),(R Z5519 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2185,Z6964,Z2185,Z2185⟩,Z3388⟩,⟨⟨(R u65 Z424 65),Z4831,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R Z5647 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2423 u43 43),Z7605,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3707⟩,⟨⟨(R Z620 u14 14),(R Z5251 u100 100),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1689 65),(R (R Z5990 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2658,(R Z3995 u93 93)⟩,⟨⟨Z809,Z5370,Z809,Z809⟩,⟨Z1924,Z6506,Z1924,Z1924⟩,(R u57 Z2939 57),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4313 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5390,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6534 u28 28) u92 92),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4543,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z5526 u93 93) u100 100),Z1077,Z1077⟩,⟨(R u107 Z2219 107),(R (R Z6993 u28 28) u92 92),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3420⟩,⟨⟨Z440,(R Z4842 u100 100),Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R Z5659 u100 100) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R (R Z7645 u28 28) u92 92),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3725⟩,⟨⟨(R u78 Z679 78),(R Z5256 u100 100),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1700 65),Z6014,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2665 u123 123),Z4022⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4391 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,(R Z5423 u93 93),Z895,Z895⟩,⟨Z1975,Z6630,Z1975,Z1975⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z296,Z4675,Z296,Z296⟩,⟨(R Z1126 u94 94),(R Z5570 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2255,Z7154,Z2255,Z2255⟩,Z3489⟩,⟨⟨(R u78 Z485 78),Z4887,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1358,(R Z5687 u100 100),Z1358,Z1358⟩,⟨(R u104 Z2498 104),(R (R Z7746 u28 28) u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3761⟩,⟨⟨(R u7 Z710 7),Z5310,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,Z6114,Z1744,Z1744⟩,(R u84 Z2699 84),(R Z4207 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4424 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R Z5446 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R (R Z6783 u28 28) u92 92),Z2083,Z2083⟩,Z3317⟩,⟨⟨Z334,(R Z4785 u93 93),Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5595 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2280,(R (R Z7353 u28 28) u92 92),Z2280,Z2280⟩,Z3548⟩,⟨⟨Z548,(R Z5208 u93 93),Z548,Z548⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5732,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7813,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u71 Z748 71),(R Z5333 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),Z6294,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u126 Z2816 126),Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1019 84),Z5500,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2151,Z6866,Z2151,Z2151⟩,Z3359⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4810,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1213 84),(R Z5628 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2377 126),(R (R Z7568 u28 28) u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3649⟩,⟨⟨Z583,Z5237,Z583,Z583⟩,⟨Z1640,(R Z5858 u117 117),Z1640,Z1640⟩,Z2620,Z3860⟩,⟨⟨Z791,(R Z5352 u100 100),Z791,Z791⟩,⟨(R Z1844 u40 40),(R (R Z6410 u28 28) u92 92),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4332,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5400,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1953 104),(R (R Z6554 u28 28) u92 92),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4571,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5530 u93 93) u100 100),Z1082,Z1082⟩,⟨(R u107 Z2226 107),Z7025,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3427⟩,⟨⟨(R u78 Z467 78),(R Z4846 u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1276 121),(R Z5665 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2440 107),Z7674,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3733⟩,⟨⟨(R u78 Z687 78),Z5266,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,Z2669,Z4028⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4400 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R (R Z5427 u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1995 7),Z6650,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u7 Z312 7),Z4686,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R Z5575 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2259,Z7168,Z2259,Z2259⟩,Z3501⟩,⟨⟨Z514,Z4901,Z514,Z514⟩,⟨Z1378,(R Z5693 u100 100),Z1378,Z1378⟩,⟨(R u57 Z2518 57),(R (R Z7751 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R u7 Z719 7),Z5316,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6138,Z1757,Z1757⟩,(R u84 Z2707 84),Z4212⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4445,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R Z5452 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2102 57),(R (R Z6840 u28 28) u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3323⟩,⟨⟨(R u7 Z339 7),Z4789,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5602,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,(R (R Z7413 u28 28) u92 92),Z2310,Z2310⟩,Z3572⟩,⟨⟨Z555,(R Z5222 u93 93),Z555,Z555⟩,⟨Z1554,Z5772,Z1554,Z1554⟩,Z2596,Z3827⟩,⟨⟨Z764,(R Z5337 u93 93),Z764,Z764⟩,⟨(R (R Z1814 u100 100) u103 103),Z6322,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2826,Z4247⟩⟩,⟨⟨⟨Z141,(R Z4476 u100 100),Z141,Z141⟩,⟨Z1023,(R Z5511 u93 93),Z1023,Z1023⟩,⟨(R (R Z2162 u46 46) u58 58),Z6880,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R u1 Z398 1),(R Z4819 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z5636,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2386 126),(R (R Z7589 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨(R Z593 u92 92),Z5242,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5869 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2635,Z3864⟩,⟨⟨(R u78 Z797 78),(R Z5357 u100 100),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1894,Z6438,Z1894,Z1894⟩,(R u104 Z2910 104),Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4371 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5406,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1959,Z6570,Z1959,Z1959⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z270,Z4623,Z270,Z270⟩,⟨Z1105,(R Z5539 u93 93),Z1105,Z1105⟩,⟨(R (R u107 Z2236 107) u123 123),(R (R Z7129 u28 28) u92 92),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3441⟩,⟨⟨(R u78 Z473 78),Z4861,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u30 Z1305 30),(R Z5669 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z7695 u28 28) u92 92),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3739⟩,⟨⟨(R u78 Z696 78),Z5289,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1723,(R (R Z6062 u28 28) u92 92),Z1723,Z1723⟩,Z2677,Z4191⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4408 u93 93) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z5433,Z907,Z907⟩,⟨(R u104 Z2071 104),Z6694,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z319 71),Z4768,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2264 u43 43),Z7220,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3517⟩,⟨⟨Z522,(R Z5196 u100 100),Z522,Z522⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5698 u100 100) u117 117),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u121 Z2547 121),(R (R Z7757 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩,⟨⟨(R u7 Z725 7),Z5321,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),Z6190,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2740 u54 54) u61 61),Z4223⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1003 84),Z5470,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2119 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3335⟩,⟨⟨(R u71 Z362 71),Z4794,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5610,Z1182,Z1182⟩,⟨Z2332,(R (R Z7449 u28 28) u92 92),Z2332,Z2332⟩,Z3632⟩,⟨⟨Z564,(R Z5228 u93 93),Z564,Z564⟩,⟨(R u127 Z1588 127),Z5817,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2607,Z3831⟩,⟨⟨(R Z779 u14 14),Z5342,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1826,(R (R Z6362 u28 28) u92 92),Z1826,Z1826⟩,Z2848,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4492 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1046,(R Z5516 u93 93),Z1046,Z1046⟩,⟨Z2177,(R (R Z6936 u28 28) u92 92),Z2177,Z2177⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R Z4826 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z5641,Z1224,Z1224⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z7594 u28 28) u92 92),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3672⟩,⟨⟨(R Z597 u92 92),(R Z5247 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u1 Z1666 1),Z5978,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2649,Z3881⟩,⟨⟨Z801,Z5363,Z801,Z801⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z6494 u28 28) u92 92),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,(R u104 Z2920 104),Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4379 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R Z5418 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1963 104),Z6614,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z3033 57)⟩,⟨⟨Z289,Z4662,Z289,Z289⟩,⟨Z1118,(R Z5566 u93 93),Z1118,Z1118⟩,⟨(R (R u107 Z2241 107) u123 123),Z7145,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3470⟩,⟨⟨Z480,Z4876,Z480,Z480⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5682 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u104 Z2485 104),(R (R Z7739 u28 28) u92 92),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3756⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5301,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1731,Z6078,Z1731,Z1731⟩,(R Z2690 u20 20),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,(R Z5439 u117 117),Z915,Z915⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z6721 u28 28) u92 92),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z325 71),Z4774,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5591 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2272 107),(R (R Z7254 u28 28) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3525⟩,⟨⟨(R u107 Z538 107),Z5202,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1461,(R (R Z5703 u100 100) u117 117),Z1461,Z1461⟩,⟨Z2576,Z7799,Z2576,Z2576⟩,Z3799⟩,⟨⟨(R u71 Z740 71),(R Z5327 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z6218,Z1765,Z1765⟩,(R u126 Z2809 126),Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4458,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5490 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2126 121),Z6859,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨(R u71 Z366 71),(R Z4801 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),Z5614,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2344 u125 125),(R (R Z7491 u28 28) u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3642⟩,⟨⟨Z576,(R Z5232 u93 93),Z576,Z576⟩,⟨(R Z1600 u93 93),Z5850,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2612,Z3839⟩,⟨⟨(R Z784 u14 14),Z5347,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1833,Z6378,Z1833,Z1833⟩,(R u127 Z2869 127),(R Z4267 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z4504 u100 100),Z194,Z194⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5521 u93 93) u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2186,Z6965,Z2186,Z2186⟩,Z3390⟩,⟨⟨(R u65 Z427 65),Z4832,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,(R Z5653 u100 100),Z1228,Z1228⟩,⟨(R (R Z2426 u43 43) u63 63),Z7616,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3708⟩,⟨⟨(R Z621 u14 14),(R Z5252 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1692 65),Z5994,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2660 u123 123),(R Z3996 u93 93)⟩,⟨⟨Z811,Z5375,Z811,Z811⟩,⟨Z1931,Z6518,Z1931,Z1931⟩,(R u57 Z2940 57),Z4303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4315 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z5394,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z6538 u28 28) u92 92),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4562,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1078 30),(R (R Z5527 u93 93) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u107 Z2220 107),(R (R Z6994 u28 28) u92 92),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3422⟩,⟨⟨Z456,(R Z4843 u100 100),Z456,Z456⟩,⟨(R u121 Z1265 121),(R Z5660 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2434 107),(R (R Z7648 u28 28) u92 92),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3727⟩,⟨⟨(R u78 Z680 78),Z5262,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1701 65),Z6018,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2666,Z4023⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4392 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z899,(R Z5424 u93 93),Z899,Z899⟩,⟨(R u7 Z1990 7),Z6638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z304 7),Z4676,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),(R Z5572 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2256,Z7155,Z2256,Z2256⟩,Z3491⟩,⟨⟨Z486,Z4891,Z486,Z486⟩,⟨(R Z1363 u28 28),(R (R Z5689 u100 100) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2503 u128 128),(R (R Z7747 u28 28) u92 92),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3762⟩,⟨⟨(R u7 Z713 7),(R Z5313 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z6118,Z1746,Z1746⟩,(R u84 Z2701 84),(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4429,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R Z5448 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2089 57),(R (R Z6808 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u7 Z335 7),Z4786,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5596 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2281,(R (R Z7358 u28 28) u92 92),Z2281,Z2281⟩,Z3550⟩,⟨⟨Z550,Z5209,Z550,Z550⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5741,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2589,Z7827,Z2589,Z2589⟩,Z3808⟩,⟨⟨(R u71 Z749 71),(R Z5334 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),Z6306,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 Z2818 126),(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4473 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5503 u117 117),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6867,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z387,(R Z4813 u93 93),Z387,Z387⟩,⟨(R u84 Z1215 84),Z5629,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u126 Z2380 126),(R (R Z7578 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3651⟩,⟨⟨Z585,Z5239,Z585,Z585⟩,⟨(R (R Z1653 u92 92) u94 94),Z5860,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2623,Z3861⟩,⟨⟨Z794,(R Z5353 u100 100),Z794,Z794⟩,⟨Z1871,Z6418,Z1871,Z1871⟩,(R (R Z2900 u54 54) u64 64),Z4275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4344,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5401,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1954 104),(R (R Z6558 u28 28) u92 92),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z247,Z4572,Z247,Z247⟩,⟨(R u30 Z1087 30),(R Z5532 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 Z2228 107),(R (R Z7043 u28 28) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3428⟩,⟨⟨Z469,(R Z4847 u100 100),Z469,Z469⟩,⟨(R u121 Z1277 121),(R Z5666 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7676,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3735⟩,⟨⟨(R u78 Z689 78),Z5270,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,Z2671,Z4030⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4403 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R Z5428 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1996 7),Z6658,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u7 Z315 7),(R Z4695 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2260,Z7170,Z2260,Z2260⟩,Z3503⟩,⟨⟨(R Z515 u43 43),Z5193,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1379,(R (R Z5694 u100 100) u117 117),Z1379,Z1379⟩,⟨(R u121 Z2535 121),(R (R Z7752 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨(R u7 Z720 7),Z5317,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z6142,Z1758,Z1758⟩,(R u84 Z2710 84),Z4213⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4447,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R Z5460 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6841 u28 28) u92 92),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3325⟩,⟨⟨(R u7 Z340 7),Z4791,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5603,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7434 u28 28) u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3579⟩,⟨⟨Z557,(R (R Z5223 u93 93) u100 100),Z557,Z557⟩,⟨Z1584,Z5776,Z1584,Z1584⟩,Z2598,Z3828⟩,⟨⟨Z765,(R Z5338 u93 93),Z765,Z765⟩,⟨Z1820,Z6342,Z1820,Z1820⟩,Z2828,Z4248⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4482 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1030,(R Z5513 u93 93),Z1030,Z1030⟩,⟨Z2166,Z6881,Z2166,Z2166⟩,Z3378⟩,⟨⟨(R u1 Z401 1),(R Z4820 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1221 84),Z5638,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2388 126),(R (R Z7590 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3665⟩,⟨⟨Z594,(R Z5243 u117 117),Z594,Z594⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5954,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2643,Z3866⟩,⟨⟨(R u78 Z798 78),(R Z5358 u100 100),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1897,(R (R Z6454 u28 28) u92 92),Z1897,Z1897⟩,Z2911,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4372 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5409,Z864,Z864⟩,⟨Z1960,Z6574,Z1960,Z1960⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z272 u14 14),Z4631,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1108,(R Z5544 u93 93),Z1108,Z1108⟩,⟨(R (R u107 Z2238 107) u123 123),(R (R Z7130 u28 28) u92 92),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3443⟩,⟨⟨Z476,Z4862,Z476,Z476⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5670 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7720,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3752⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5296,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1724,Z6066,Z1724,Z1724⟩,Z2678,Z4192⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4410 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z5436,Z908,Z908⟩,⟨(R u104 Z2072 104),Z6698,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z320 71),(R Z4770 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5587 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2266 u43 43),(R (R Z7249 u28 28) u92 92),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3519⟩,⟨⟨(R u107 Z526 107),Z5197,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5699 u100 100),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u121 Z2548 121),(R (R Z7764 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩,⟨⟨(R u71 Z733 71),Z5322,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1762 u100 100),(R (R Z6194 u28 28) u92 92),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2741 u54 54) u61 61),Z4224⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4453 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1006 84),Z5485,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6846 u28 28) u92 92),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3337⟩,⟨⟨(R u71 Z363 71),Z4796,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z5611,Z1197,Z1197⟩,⟨Z2334,(R (R Z7450 u28 28) u92 92),Z2334,Z2334⟩,Z3633⟩,⟨⟨(R Z569 u28 28),(R Z5229 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u127 Z1589 127),Z5829,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2608,Z3833⟩,⟨⟨(R Z780 u14 14),Z5344,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1827,Z6366,Z1827,Z1827⟩,(R u127 Z2856 127),Z4263⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4494 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1047,(R (R Z5517 u93 93) u117 117),Z1047,Z1047⟩,⟨Z2180,(R (R Z6949 u28 28) u92 92),Z2180,Z2180⟩,Z3385⟩,⟨⟨(R u65 Z421 65),Z4827,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R Z5643 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z7595 u28 28) u92 92),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3675⟩,⟨⟨(R Z598 u92 92),(R Z5248 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1668 1),Z5982,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2651,Z3895⟩,⟨⟨Z803,Z5366,Z803,Z803⟩,⟨(R (R Z1921 u103 103) u117 117),Z6498,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,(R u104 Z2923 104),(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4380 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R (R Z5419 u93 93) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z1965 104),Z6618,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3071⟩,⟨⟨(R u78 Z290 78),Z4666,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1121,(R Z5567 u93 93),Z1121,Z1121⟩,⟨Z2242,Z7148,Z2242,Z2242⟩,Z3471⟩,⟨⟨Z481,Z4883,Z481,Z481⟩,⟨(R Z1339 u94 94),(R (R Z5683 u100 100) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u104 Z2489 104),(R (R Z7741 u28 28) u92 92),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3757⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5303 u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1734,Z6086,Z1734,Z1734⟩,Z2693,Z4203⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4421 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5440,Z917,Z917⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R (R Z6738 u28 28) u92 92),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z328 71),Z4777,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5592 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2274 107),(R (R Z7255 u28 28) u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3545⟩,⟨⟨Z540,Z5203,Z540,Z540⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5705 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7800,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u71 Z742 71),(R (R Z5328 u93 93) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,Z6226,Z1771,Z1771⟩,(R u126 Z2812 126),Z4232⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4460,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),Z5491,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2128 121),Z6860,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4803,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1209 84),Z5615,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2345 u125 125),(R (R Z7502 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3644⟩,⟨⟨Z577,(R Z5233 u93 93),Z577,Z577⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,Z2613,Z3854⟩,⟨⟨(R u78 Z785 78),(R Z5348 u117 117),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1834,Z6386,Z1834,Z1834⟩,(R (R Z2874 u103 103) u117 117),(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4506 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5522 u93 93) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2187,(R (R Z6972 u28 28) u92 92),Z2187,Z2187⟩,Z3412⟩,⟨⟨(R u65 Z430 65),Z4833,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,(R Z5655 u100 100),Z1232,Z1232⟩,⟨(R u107 Z2428 107),(R (R Z7633 u28 28) u92 92),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3710⟩,⟨⟨(R u78 Z629 78),(R Z5253 u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1694 65),Z5998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2661 u123 123),(R Z4002 u100 100)⟩,⟨⟨(R u1 Z814 1),Z5376,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6522,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u57 Z2945 57),Z4304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4316 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z5397,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1951 104),(R (R Z6542 u28 28) u92 92),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4568,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1079,Z1079⟩,⟨(R u107 Z2222 107),(R (R Z6997 u28 28) u92 92),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3424⟩,⟨⟨(R Z461 u14 14),(R Z4844 u100 100),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5661 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u127 Z2437 127),(R (R Z7650 u28 28) u92 92),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3729⟩,⟨⟨(R u78 Z683 78),Z5263,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1703 65),Z6022,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2667,Z4024⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4396 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z901 84),(R Z5425 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1992 7),Z6642,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u7 Z305 7),Z4683,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R (R Z5573 u93 93) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2257,Z7156,Z2257,Z2257⟩,Z3498⟩,⟨⟨Z490,Z4892,Z490,Z490⟩,⟨(R Z1364 u28 28),(R Z5690 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),(R (R Z7748 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨(R u7 Z714 7),Z5314,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,Z6126,Z1755,Z1755⟩,Z2703,Z4210⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4432,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R (R Z5450 u100 100) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2091 57),Z6814,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3321⟩,⟨⟨(R u7 Z336 7),(R Z4787 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5598,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2294 u100 100),(R (R Z7360 u28 28) u92 92),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3564⟩,⟨⟨Z551,(R Z5210 u100 100),Z551,Z551⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5744,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2590,Z7828,Z2590,Z2590⟩,Z3823⟩,⟨⟨(R u71 Z751 71),(R Z5335 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),(R (R Z6310 u28 28) u92 92),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2821 u117 117),Z4243⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5509 u93 93) u100 100),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6878,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u1 Z389 1),(R (R Z4814 u93 93) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,Z5632,Z1217,Z1217⟩,⟨(R u126 Z2382 126),Z7587,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3656⟩,⟨⟨Z587,Z5240,Z587,Z587⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5863 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2632,Z3862⟩,⟨⟨(R u78 Z795 78),(R Z5355 u100 100),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1879,Z6422,Z1879,Z1879⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4347,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5403,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1956,(R (R Z6562 u28 28) u92 92),Z1956,Z1956⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z268 u14 14),Z4577,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1088,(R Z5535 u93 93),Z1088,Z1088⟩,⟨(R u107 Z2230 107),(R (R Z7072 u28 28) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3430⟩,⟨⟨Z470,Z4849,Z470,Z470⟩,⟨(R Z1282 u93 93),(R Z5667 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2454,(R (R Z7689 u28 28) u92 92),Z2454,Z2454⟩,Z3737⟩,⟨⟨(R u78 Z691 78),Z5274,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1714,Z6046,Z1714,Z1714⟩,Z2672,Z4032⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4404 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),(R Z5431 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1997 7),Z6666,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z317 7),Z4700,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5578 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2261,(R (R Z7192 u28 28) u92 92),Z2261,Z2261⟩,Z3505⟩,⟨⟨(R Z517 u43 43),(R Z5194 u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1384,(R Z5695 u100 100),Z1384,Z1384⟩,⟨(R u121 Z2541 121),(R (R Z7753 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨(R u7 Z722 7),Z5319,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u100 100),Z6162,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2713 u100 100),Z4215⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4448,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1000 84),Z5461,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2115 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨(R u7 Z342 7),Z4792,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5604 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7445 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z559,(R Z5224 u93 93),Z559,Z559⟩,⟨Z1585,Z5777,Z1585,Z1585⟩,Z2602,Z3829⟩,⟨⟨Z776,(R Z5340 u100 100),Z776,Z776⟩,⟨Z1821,Z6350,Z1821,Z1821⟩,Z2829,Z4255⟩⟩,⟨⟨⟨Z163,(R Z4484 u100 100),Z163,Z163⟩,⟨Z1032,(R Z5514 u93 93),Z1032,Z1032⟩,⟨Z2173,(R (R Z6891 u28 28) u92 92),Z2173,Z2173⟩,Z3380⟩,⟨⟨(R u1 Z402 1),(R (R Z4822 u93 93) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,(R Z5639 u117 117),Z1222,Z1222⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z7591 u28 28) u92 92),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3670⟩,⟨⟨(R Z595 u92 92),Z5244,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1659,Z5970,Z1659,Z1659⟩,Z2645,Z3868⟩,⟨⟨(R u78 Z799 78),(R Z5360 u100 100),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1902,Z6478,Z1902,Z1902⟩,(R u104 Z2914 104),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4374 u93 93) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z5410,Z882,Z882⟩,⟨(R u104 Z1961 104),Z6594,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u78 Z287 78),Z4650,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1112,(R Z5545 u93 93),Z1112,Z1112⟩,⟨(R (R u107 Z2239 107) u123 123),(R (R Z7133 u28 28) u92 92),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3445⟩,⟨⟨(R u78 Z478 78),(R Z4864 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1322,(R Z5680 u100 100),Z1322,Z1322⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7729,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3753⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5298,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1726,Z6070,Z1726,Z1726⟩,Z2680,Z4196⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4412 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z5437,Z909,Z909⟩,⟨(R u104 Z2076 104),Z6702,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z321 71),Z4771,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5588 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2269 107),(R (R Z7250 u28 28) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3521⟩,⟨⟨(R u107 Z529 107),Z5198,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5700 u100 100),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R Z2556 u117 117),(R (R Z7765 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3787⟩,⟨⟨(R u71 Z736 71),(R Z5323 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,Z6202,Z1763,Z1763⟩,(R (R Z2743 u54 54) u61 61),Z4227⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4455 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z5488,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6847 u28 28) u92 92),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3339⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4797,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1203 u20 20),Z5612,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2336,(R (R Z7451 u28 28) u92 92),Z2336,Z2336⟩,Z3635⟩,⟨⟨Z573,(R Z5230 u93 93),Z573,Z573⟩,⟨(R u127 Z1597 127),(R Z5839 u117 117),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2610,Z3835⟩,⟨⟨(R Z781 u14 14),Z5345,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1828,Z6370,Z1828,Z1828⟩,Z2858,Z4264⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4496 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1070 u93 93),(R Z5518 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2183,(R (R Z6961 u28 28) u92 92),Z2183,Z2183⟩,Z3386⟩,⟨⟨(R u65 Z422 65),Z4828,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),Z5644,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2401,(R (R Z7596 u28 28) u92 92),Z2401,Z2401⟩,Z3677⟩,⟨⟨Z599,(R Z5250 u100 100),Z599,Z599⟩,⟨(R u1 Z1672 1),Z5986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2655,Z3984⟩,⟨⟨Z804,Z5367,Z804,Z804⟩,⟨(R (R Z1923 u103 103) u117 117),Z6502,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,(R Z2926 u128 128),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4383 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z5420 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1966 104),Z6622,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z292,Z4667,Z292,Z292⟩,⟨(R Z1123 u94 94),(R (R Z5568 u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2253,Z7149,Z2253,Z2253⟩,Z3472⟩,⟨⟨(R u78 Z483 78),(R Z4885 u117 117),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5684 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u104 Z2491 104),(R (R Z7744 u28 28) u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3759⟩,⟨⟨Z705,Z5304,Z705,Z705⟩,⟨Z1736,Z6090,Z1736,Z1736⟩,(R u84 Z2696 84),Z4204⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4422 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,(R Z5443 u100 100),Z928,Z928⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6741,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4782,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5593 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2275 107),Z7275,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3546⟩,⟨⟨Z546,Z5205,Z546,Z546⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5710,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7801,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R u71 Z745 71),(R Z5329 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),(R (R Z6254 u28 28) u92 92),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 Z2813 126),Z4234⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4464,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5495 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2136,Z6861,Z2136,Z2136⟩,Z3355⟩,⟨⟨(R u71 Z368 71),Z4806,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,Z5625,Z1210,Z1210⟩,⟨(R Z2346 u125 125),(R (R Z7527 u28 28) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3645⟩,⟨⟨Z579,(R Z5235 u100 100),Z579,Z579⟩,⟨Z1614,Z5855,Z1614,Z1614⟩,Z2618,Z3858⟩,⟨⟨(R u78 Z787 78),Z5349,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1838,Z6390,Z1838,Z1838⟩,Z2878,Z4271⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4531,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5524 u93 93) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2188,Z6980,Z2188,Z2188⟩,Z3413⟩,⟨⟨(R u65 Z431 65),(R Z4834 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5657 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u127 Z2430 127),(R (R Z7643 u28 28) u92 92),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3712⟩,⟨⟨(R u78 Z632 78),(R (R Z5254 u100 100) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1695 65),Z6002,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2663 u123 123),Z4010⟩,⟨⟨(R u1 Z817 1),Z5379,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6526,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27186 ok27186)
