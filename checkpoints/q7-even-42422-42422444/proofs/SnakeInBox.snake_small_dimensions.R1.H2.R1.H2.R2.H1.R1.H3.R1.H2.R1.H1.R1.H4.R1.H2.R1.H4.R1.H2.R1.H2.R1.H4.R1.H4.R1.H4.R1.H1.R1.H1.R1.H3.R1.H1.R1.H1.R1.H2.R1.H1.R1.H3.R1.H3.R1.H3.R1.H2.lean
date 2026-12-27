import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s23727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105557948629050) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 138001058627616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 137453719216338) (lf 104460584566846) (lf 137453719216338) (lf 137453719216338)) (lf 1080962874132037643)) (node (node (lf 9961448981879765155846) (lf 8412724209487914467392) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 3557179428) (lf 16443179112) (lf 3557179428) (lf 3557179428)) (lf 16510673062) (lf 819740897981153308)) (node (node (lf 828750302433935496) (lf 8855446078252865290324) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738356162593) (lf 666609715630997516) (lf 35738356162593) (lf 35738356162593)) (lf 16712130791) (lf 1035922479140896812)) (node (node (lf 3422904355) (lf 137997836697608) (lf 3422904355) (lf 3422904355)) (node (lf 5167988748) (lf 972867685371691044) (lf 5167988748) (lf 5167988748)) (lf 3227927) (lf 9150611980239078457396))) (node (node (node (lf 2483101701) (lf 1026932871938015290) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 137999715745828) (lf 97318390292621) (lf 97318390292621)) (lf 794719) (lf 136347495383047)) (node (node (lf 12013723795) (lf 1035940071326974024) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 16845176902) (lf 105015777091735) (lf 105015777091735)) (lf 60480320979018) (lf 954848888547246108)) (node (node (lf 14631002258) (lf 1026940568922259546) (lf 14631002258) (lf 14631002258)) (node (lf 5033746499) (lf 7231979437793722482700) (lf 5033746499) (lf 5033746499)) (lf 2056429) (lf 8486529189186280128556)) (node (node (lf 11611185315) (lf 1103478675124649996) (lf 11611185315) (lf 11611185315)) (node (lf 14295916739) (lf 91266445197350) (lf 14295916739) (lf 14295916739)) (lf 3227943) (lf 1116992771199549494))) (node (node (node (lf 13221798021) (lf 1117015860944044090) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 134701315375142) (lf 4228243495) (lf 4228243495)) (lf 6913024035) (lf 1080976068271767563)) (node (node (lf 10537312389) (lf 123152416637000) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 828739306377019400) (lf 136902151184567) (lf 136902151184567)) (lf 7449960495) (lf 8855446047466539712540)) (node (node (lf 990879889489084564) (lf 1080987063388291168) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377247941) (lf 101165002440724) (lf 125908377247941) (lf 125908377247941)) (lf 17248952545) (lf 981883680853540916)) (node (node (lf 10846928735012479320070) (lf 137998642003988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9003002017000365523092) (lf 972878686393663536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3342663) (lf 1035927976699035702))) (node (node (node (lf 1155085) (lf 105560230395968) (lf 1155085) (lf 1155085)) (node (lf 131954281685164) (lf 1130511270421233712) (lf 131954281685164) (lf 131954281685164)) (lf 1099008066820260004) (lf 1117018059967332359)) (node (node (lf 14563860629) (lf 9150566957436944203852) (lf 14563860629) (lf 14563860629)) (node (lf 34088820293658) (lf 7231979435594699227144) (lf 34088820293658) (lf 34088820293658)) (lf 2007267) (lf 9150404810258172526636)) (node (node (lf 53330676293663) (lf 1103464381204840456) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933166964745) (lf 7231844337501482516506) (lf 48933166964745) (lf 48933166964745)) (lf 3260681) (lf 98963160629300)) (node (node (lf 12416589989) (lf 1130493676758532122) (lf 12416589989) (lf 12416589989)) (node (lf 53332287332425) (lf 12348801098) (lf 53332287332425) (lf 53332287332425)) (lf 981870486713761803) (lf 8855419040162426601526)))) (node (node (node (node (lf 548883) (lf 1026926274868150330) (lf 548883) (lf 548883)) (node (lf 11544125602) (lf 137999447474208) (lf 11544125602) (lf 11544125602)) (node (lf 15101305051) (lf 104460987383870) (lf 15101305051) (lf 15101305051)) (lf 864791188308672523)) (node (node (lf 2214731785) (lf 8486529200181396406336) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 138001460576318) (lf 99517816152213) (lf 99517816152213)) (lf 57731273498697) (lf 8264961085922410414108)) (node (node (lf 972878685320429704) (lf 9150611997831264501844) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389105) (lf 666609718046916620) (lf 106115691389105) (lf 106115691389105)) (lf 2039929) (lf 9150503889449974857772)) (node (node (lf 12013838499) (lf 134699302060040) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472097415308) (lf 101166210400294) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3244315) (lf 1080962874132480052))) (node (node (node (lf 2483200005) (lf 1035944469373550650) (lf 2483200005) (lf 2483200005)) (node (lf 792728653582860428) (lf 1130496976098770982) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332690018337) (lf 1008911876090232843)) (node (node (lf 7748434236364146507923) (lf 1026937269984591944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 16845094986) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16175177957) (lf 85769021095964)) (node (node (lf 15944730714125) (lf 8855473103149164445786) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 882782499087351820) (lf 1613893) (lf 1613893)) (lf 2105565) (lf 1035922479409578028)) (node (node (lf 12148121765) (lf 134699570216972) (lf 12148121765) (lf 12148121765)) (node (lf 48933972369429) (lf 972878685991010346) (lf 48933972369429) (lf 48933972369429)) (lf 3195179) (lf 8043645207327418089526))) (node (node (node (lf 319495) (lf 126450951569466) (lf 319495) (lf 319495)) (node (lf 62126769446959) (lf 138001058709546) (lf 62126769446959) (lf 62126769446959)) (lf 15504007363) (lf 1035947767908483083)) (node (node (lf 14295408773) (lf 125351439925320) (lf 14295408773) (lf 14295408773)) (node (lf 12953526453) (lf 828744803935240200) (lf 12953526453) (lf 12953526453)) (lf 62129789796400) (lf 9150611967044938924060)) (node (node (lf 2214846491) (lf 8855473108646722584676) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276964839618) (lf 747680006213517334) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 3162371) (lf 864790089333997620)) (node (node (lf 88859811120685952352403462) (lf 1130493676490096662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973270551) (lf 104465953243198) (lf 5973270551) (lf 5973270551)) (lf 3318163) (lf 9150503894947532996662))) (node (node (node (lf 81000834017446539126980612) (lf 8265096213702441074752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 1130522265537675312) (lf 3557187619) (lf 3557187619)) (lf 1892455) (lf 131948912394251)) (node (node (lf 12416376969) (lf 1035940071595622476) (lf 12416376969) (lf 12416376969)) (node (lf 35738356244535) (lf 882780298453483528) (lf 35738356244535) (lf 35738356244535)) (lf 2023603) (lf 1026915279751823404)) (node (node (lf 10625612834976808796176) (lf 1103472077786349576) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259970569) (lf 855768597904474138) (lf 57729259970569) (lf 57729259970569)) (lf 3195149) (lf 8265096207105371308084)) (node (node (lf 828759099600830600) (lf 138001058578458) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 136904298930389) (lf 12348883038) (lf 136904298930389) (lf 136904298930389)) (lf 85769020735499) (lf 1008906379203444790)))) (node (node (node (node (lf 1335429) (lf 116553870278714) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 1103475378200330276) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101305045) (lf 972885277557735492) (lf 15101305045) (lf 15101305045)) (lf 1035927976698888203)) (node (node (lf 1543675923) (lf 1035933474525855808) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 134703328313412) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 66528037642341) (lf 981870486714007580)) (node (node (lf 50031738724379) (lf 1080980466318524500) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194036617376) (lf 828750301761896460) (lf 869299194036617376) (lf 869299194036617376)) (lf 8121024600) (lf 8486457131592242069548)) (node (node (lf 15235113123) (lf 1130485979237498892) (lf 15235113123) (lf 15235113123)) (node (lf 16175079629) (lf 101166210678822) (lf 16175079629) (lf 16175079629)) (lf 3244321) (lf 100060390441014))) (node (node (node (lf 10000343173) (lf 1035947767908483130) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 1130507971215212582) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510280736) (lf 119852807815179)) (node (node (lf 46732801187861) (lf 1117009263874179144) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 134704670769240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906676909) (lf 8486457122796149047324)) (node (node (lf 17594132365324) (lf 9150666044325327929434) (lf 17594132365324) (lf 17594132365324)) (node (lf 55530505183301) (lf 76973196525580) (lf 55530505183301) (lf 55530505183301)) (lf 1153058959936815324) (lf 1116987273641803820)) (node (node (lf 15369412773) (lf 137998105427980) (lf 15369412773) (lf 15369412773)) (node (lf 48384216432660) (lf 7231979454286396899370) (lf 48384216432660) (lf 48384216432660)) (lf 3178801) (lf 864791191127326774))) (node (node (node (lf 9740205138888510980100) (lf 136347495776314) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446929) (lf 138000118399018) (lf 62126769446929) (lf 62126769446929)) (lf 57731139264549) (lf 1026943867054456843)) (node (node (lf 117110136283269) (lf 1080990361923141704) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 855785093397463048) (lf 16711622837) (lf 16711622837)) (lf 17248952497) (lf 1116978477548781596)) (node (node (lf 2080595991) (lf 9150666049822886068324) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839556) (lf 7969849206241004863510) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 3227907) (lf 8855301945472603127860)) (node (node (lf 127005875298467) (lf 138001058545686) (lf 127005875298467) (lf 127005875298467)) (node (lf 51682952757270) (lf 104465953521726) (lf 51682952757270) (lf 51682952757270)) (lf 3187075) (lf 8486457137089800208438))) (node (node (node (lf 112711552966797) (lf 8855392024062220468288) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 138000521347120) (lf 12282405043) (lf 12282405043)) (lf 61029808365607) (lf 8264916049926136627228)) (node (node (lf 14563942549) (lf 9150666036628746534988) (lf 14563942549) (lf 14563942549)) (node (lf 4362592303) (lf 74773770584072) (lf 4362592303) (lf 4362592303)) (lf 1859795) (lf 864785691287486508)) (node (node (lf 123708011454621) (lf 1130496974085505032) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979607107) (lf 101165807747104) (lf 58829979607107) (lf 58829979607107)) (lf 3162383) (lf 9150566944242804670516)) (node (node (lf 101166882275464) (lf 137999044657178) (lf 101166882275464) (lf 101166882275464)) (node (lf 136354476007636) (lf 7969876249829001691198) (lf 136354476007636) (lf 136354476007636)) (lf 1008900880973791243) (lf 1026920777712959542)))) (node (node (node (node (lf 1597603) (lf 126450682888250) (lf 1597603) (lf 1597603)) (node (lf 26391299309580) (lf 138001058660388) (lf 26391299309580) (lf 26391299309580)) (node (lf 14832803997) (lf 118754638495814) (lf 14832803997) (lf 14832803997)) (lf 126450682773515)) (node (node (lf 5570256915) (lf 1116998268758081600) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 16844931142) (lf 34638307581975) (lf 34638307581975)) (lf 13282196226605860028488) (lf 864776895194464284)) (node (node (lf 85232590957989897410068490) (lf 8486511200076538052698) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027619828400288) (lf 882806691430170636) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1121531563521802424) (lf 8486484153190006341676)) (node (node (lf 55528894341157) (lf 1130493675819008012) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107603027) (lf 855775195645329446) (lf 6107603027) (lf 6107603027)) (lf 3227941) (lf 1008906378532044854))) (node (node (node (lf 11074117765) (lf 1026943867054456890) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 137999849963558) (lf 7449485359) (lf 7449485359)) (lf 6913040483) (lf 126450682888203)) (node (node (lf 14295408787) (lf 1080983764853276744) (lf 14295408787) (lf 14295408787)) (node (lf 12416639157) (lf 16845226088) (lf 12416639157) (lf 12416639157)) (lf 7584211047) (lf 8855419025868775440412)) (node (node (lf 121506572230797) (lf 9150612004428334268512) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021381) (lf 828750302298767380) (lf 55531042021381) (lf 55531042021381)) (lf 770110) (lf 8264961099116549947444)) (node (node (lf 125905692565637) (lf 1130500273425743892) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510330671253) (lf 855777395071238186) (lf 121510330671253) (lf 121510330671253)) (lf 3162439) (lf 954863182198407222))) (node (node (node (lf 106507) (lf 981890277923422272) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 138000118693930) (lf 12953460909) (lf 12953460909)) (lf 55531914428452) (lf 1080987063388209163)) (node (node (lf 10256632915856606773254) (lf 1117024657037197384) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2039993) (lf 972878683709308936) (lf 2039993) (lf 2039993)) (lf 679987) (lf 810742498040643628)) (node (node (lf 6375596055) (lf 1117024657037197418) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 972859989193064470) (lf 48933166964805) (lf 48933166964805)) (lf 3318163) (lf 981883680853655604)) (node (node (lf 11208532105) (lf 137998776385558) (lf 11208532105) (lf 11208532105)) (node (lf 8120901717) (lf 118759604551750) (lf 8120901717) (lf 8120901717)) (lf 819740897712504843) (lf 8265123229802647207990))) (node (node (node (lf 918828892453707908) (lf 8486484164185122619456) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282388627) (lf 16845832262) (lf 12282388627) (lf 12282388627)) (lf 16510673122) (lf 8043591149838238384156)) (node (node (lf 12416458889) (lf 9150566961834990714964) (lf 12416458889) (lf 12416458889)) (node (lf 1573055) (lf 6124985642184786214924) (lf 1573055) (lf 1573055)) (lf 2040053) (lf 954857684640268332)) (node (node (lf 2617548835) (lf 1130507969201946632) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 972878685588357156) (lf 1679437) (lf 1679437)) (lf 3293455) (lf 8855446060660679245876)) (node (node (lf 58827831877675) (lf 1130493677161185312) (lf 58827831877675) (lf 58827831877675)) (node (lf 51683154083866) (lf 972881979022819390) (lf 51683154083866) (lf 51683154083866)) (lf 864790088797028363) (lf 8855473083357955145782))))) (node (node (node (node (node (lf 286725) (lf 954868679756480570) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 1130507970812559392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 137453719216282) (lf 972881979425620030) (lf 137453719216282) (lf 137453719216282)) (lf 1116991671687872519)) (node (node (lf 1140957193) (lf 8486511185782886891584) (lf 1140957193) (lf 1140957193)) (node (lf 3557179412) (lf 16443179118) (lf 3557179412) (lf 3557179412)) (lf 135255434215590) (lf 7084369465202851627036)) (node (node (lf 972865490509791368) (lf 9150593983432754987092) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362584112) (lf 7969660049559096819724) (lf 4362584112) (lf 4362584112)) (lf 16712130743) (lf 94565114118188)) (node (node (lf 6644129827) (lf 1103500665089097736) (lf 6644129827) (lf 6644129827)) (node (lf 42336164282380) (lf 828755801064947750) (lf 42336164282380) (lf 42336164282380)) (lf 3277079) (lf 1035926877456089140))) (node (node (node (lf 4630585349) (lf 1117004865827602490) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 134701181108260) (lf 95119232770189) (lf 95119232770189)) (lf 778331) (lf 136347495383051)) (node (node (lf 14161207443) (lf 1117004865827602504) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 16442572870) (lf 105015642841239) (lf 105015642841239)) (lf 60480320978986) (lf 1008892084880998428)) (node (node (lf 1286173) (lf 8855464095949909688410) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 855760899980902412) (lf 14161584323) (lf 14161584323)) (lf 2056413) (lf 1026915280154820652)) (node (node (lf 12148056227) (lf 1130500272888872972) (lf 12148056227) (lf 12148056227)) (node (lf 14295916691) (lf 91266847850534) (lf 14295916691) (lf 14295916691)) (lf 3260711) (lf 864791188845625398))) (node (node (node (lf 7231862348606289805445) (lf 125351439925306) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 137999850258470) (lf 7449468967) (lf 7449468967)) (lf 15504023779) (lf 1035944469373550603)) (node (node (lf 12147990677) (lf 1080987063388209224) (lf 12147990677) (lf 12147990677)) (node (lf 1515703) (lf 5682263782215928414216) (lf 1515703) (lf 1515703)) (lf 1974385) (lf 9150593952646429409308)) (node (node (lf 990879889489084556) (lf 1117015860944126048) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 101165002719252) (lf 117111747289221) (lf 117111747289221)) (lf 17248952513) (lf 1008905279020417076)) (node (node (lf 10847144907794593103878) (lf 137998642298900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9003002018649834291348) (lf 101166881767472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162443) (lf 100062672257078))) (node (node (node (lf 42334217805837) (lf 1080969471201968192) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 134701986136112) (lf 1466419) (lf 1466419)) (lf 1099004218327990436) (lf 126450951569419)) (node (node (lf 10805764233) (lf 9150593979034708475980) (lf 10805764233) (lf 10805764233)) (node (lf 34088820228122) (lf 855758702299824136) (lf 34088820228122) (lf 34088820228122)) (lf 2056439) (lf 94562832302124)) (node (node (lf 35736342732817) (lf 1130485978969063432) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729259986953) (lf 720660607472500762) (lf 57729259986953) (lf 57729259986953)) (lf 3293449) (lf 1080962874132201524)) (node (node (lf 11879620745) (lf 1130494776270176282) (lf 11879620745) (lf 11879620745)) (node (lf 66526963769429) (lf 118759604600920) (lf 66526963769429) (lf 66526963769429)) (lf 1008892084880637963) (lf 9150566945342316298294)))) (node (node (node (node (lf 548899) (lf 1035933474257109050) (lf 548899) (lf 548899)) (node (lf 1400994) (lf 134700912672800) (lf 1400994) (lf 1400994)) (node (lf 14832853205) (lf 104460987465790) (lf 14832853205) (lf 14832853205)) (lf 100060390408199)) (node (node (lf 3288473609) (lf 1026926275271098432) (lf 3288473609) (lf 3288473609)) (node (lf 1098979476296319140) (lf 138001460740158) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 66528037642343) (lf 9150404801462079504412)) (node (node (lf 972878685320413320) (lf 1035944469642133588) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691389089) (lf 828747003226963980) (lf 106115691389089) (lf 106115691389089)) (lf 8121024600) (lf 8043735273822407524396)) (node (node (lf 15235063971) (lf 137997836943368) (lf 15235063971) (lf 15235063971)) (node (lf 1843405) (lf 101166210433062) (lf 1843405) (lf 1843405)) (lf 3277083) (lf 1116991671688314932))) (node (node (node (lf 4630683653) (lf 1080980466318344250) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907620) (lf 1130500274633703462) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510329944) (lf 1035933474257109003)) (node (node (lf 1220629) (lf 1035944469373550664) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 16845176906) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16175177933) (lf 1080949679992668188)) (node (node (lf 18143888187405) (lf 9150621008329054142554) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412128323) (lf 882782499758440460) (lf 46734412128323) (lf 46734412128323)) (lf 2007277) (lf 8855473077860397006892)) (node (node (lf 11611185285) (lf 137998105133068) (lf 11611185285) (lf 11611185285)) (node (lf 48384216547396) (lf 101166479032362) (lf 48384216547396) (lf 48384216547396)) (lf 3244331) (lf 8265006136212335362102))) (node (node (node (lf 581639) (lf 1080990361923141690) (lf 581639) (lf 581639)) (node (lf 35737416605713) (lf 1130507971483648042) (lf 35737416605713) (lf 35737416605713)) (lf 15504007331) (lf 119853881704459)) (node (node (lf 14295670933) (lf 1080989262411497544) (lf 14295670933) (lf 14295670933)) (node (lf 12953526453) (lf 5903651732698609958920) (lf 12953526453) (lf 12953526453)) (lf 7584202800) (lf 1035913683316555804)) (node (node (lf 2214846487) (lf 9150621013826612281444) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 101165136855062) (lf 954875284410613892) (lf 954875284410613892)) (lf 3187075) (lf 8043645206227906461748)) (node (node (lf 12282290339) (lf 1130494776001740822) (lf 12282290339) (lf 12282290339)) (node (lf 6376022039) (lf 104465953275966) (lf 6376022039) (lf 6376022039)) (lf 3342697) (lf 8043735279319965663286))) (node (node (node (lf 81000834017453136196747268) (lf 8412670166292385923136) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3557187603) (lf 138000521216048) (lf 3557187603) (lf 3557187603)) (lf 61029942616135) (lf 136347495776267)) (node (node (lf 14563860617) (lf 8855473095452583051340) (lf 14563860617) (lf 14563860617)) (node (lf 4362592315) (lf 7969876220142187741192) (lf 4362592315) (lf 4362592315)) (lf 2056419) (lf 1035922479140782124)) (node (node (lf 10625756950164884652048) (lf 1130493675550572552) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745161) (lf 855768598575562778) (lf 57730333745161) (lf 57730333745161)) (lf 3244301) (lf 8486457135990288580660)) (node (node (lf 101166882275492) (lf 1130507970409906202) (lf 101166882275492) (lf 101166882275492)) (node (lf 15101272277) (lf 12348932190) (lf 15101272277) (lf 15101272277)) (lf 1080949679992307723) (lf 8855446061760190873654)))) (node (node (node (node (lf 1597573) (lf 119852807815226) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1130496975964553252) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101305037) (lf 972885278631592004) (lf 15101305037) (lf 15101305037)) (lf 105557411708939)) (node (node (lf 1812111379) (lf 8855473088855513284672) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296204436) (lf 1103500669115629636) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 62129454227529) (lf 1008892084880883740)) (node (node (lf 50031738740763) (lf 1117009263874359380) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231119024) (lf 7231844329804901122060) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1153058410315284696) (lf 8855392013067104190508)) (node (node (lf 8338730055520019054755) (lf 1130488178260787212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16107962572) (lf 101166210727974) (lf 16107962572) (lf 16107962572)) (lf 3277089) (lf 918834384642457654))) (node (node (node (lf 11074084997) (lf 119853881704506) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 1103489671985922086) (lf 3288719403) (lf 3288719403)) (lf 15101272225) (lf 123151745351687)) (node (node (lf 46732801122309) (lf 1008926169741606984) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 16845176926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906480301) (lf 9150539909450900865052)) (node (node (lf 88521223397525) (lf 8486529217773582450784) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 828747003763834900) (lf 55531042054213) (lf 55531042054213)) (lf 7449862207) (lf 9150666019036560490540)) (node (node (lf 15369281669) (lf 1130491477332590612) (lf 15369281669) (lf 15369281669)) (node (lf 119311307530437) (lf 855777392386883626) (lf 119311307530437) (lf 119311307530437)) (lf 3211569) (lf 8855301946572114755638))) (node (node (node (lf 9740205138888510980100) (lf 1117024657037197370) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 1130522265135022122) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 57731139018789) (lf 1035951066443415563)) (node (node (lf 7822230220957683957892) (lf 1117019159478976584) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581241) (lf 882806691161735176) (lf 1581241) (lf 1581241)) (lf 140753663525040) (lf 9150666010240467468316)) (node (node (lf 4228112411) (lf 1080990361923174502) (lf 4228112411) (lf 4228112411)) (node (lf 6912811079) (lf 855766398881218582) (lf 6912811079) (lf 6912811079)) (lf 3252619) (lf 9150449850652492824628)) (node (node (lf 126456052375714) (lf 1130507970141470742) (lf 126456052375714) (lf 126456052375714)) (node (lf 1777753) (lf 104465953570878) (lf 1777753) (lf 1777753)) (lf 3219847) (lf 954863183674900534))) (node (node (node (lf 94568470126724) (lf 9150539929242110165056) (lf 94568470126724) (lf 94568470126724)) (node (lf 12148170915) (lf 138001461477438) (lf 12148170915) (lf 12148170915)) (lf 61029808136231) (lf 8486276978811053899804)) (node (node (lf 12416360585) (lf 8486484175180238897236) (lf 12416360585) (lf 12416360585)) (node (lf 4362592287) (lf 972852293282758664) (lf 4362592287) (lf 4362592287)) (lf 1859763) (lf 864785693569187884)) (node (node (lf 15101075617) (lf 1130500272620437512) (lf 15101075617) (lf 15101075617)) (node (lf 12175256454401242972170) (lf 972878685319921696) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 3211535) (lf 8412724202890844700724)) (node (node (lf 101166882259080) (lf 137999044821018) (lf 101166882259080) (lf 101166882259080)) (node (lf 52232909840411) (lf 882809986878046270) (lf 52232909840411) (lf 52232909840411)) (lf 1035922479140667403) (lf 8855464076158700388406)))) (node (node (node (node (lf 106663500726404) (lf 131948912115770) (lf 106663500726404) (lf 106663500726404)) (node (lf 24741830492172) (lf 1130507971080994852) (lf 24741830492172) (lf 24741830492172)) (node (lf 14832738461) (lf 6980091974) (lf 14832738461) (lf 14832738461)) (lf 7114014727)) (node (node (lf 10134659219) (lf 9150666030031676768320) (lf 10134659219) (lf 10134659219)) (node (lf 34088551858214) (lf 134704670638150) (lf 34088551858214) (lf 34088551858214)) (lf 61030076801099) (lf 8043645193033766928412)) (node (node (lf 10470252690) (lf 8855446081551400173658) (lf 10470252690) (lf 10470252690)) (node (lf 1597507) (lf 101164465569804) (lf 1597507) (lf 1597507)) (lf 1153058410180837560) (lf 9150566939844758159404)) (node (node (lf 55528894275589) (lf 1130494775330652172) (lf 55528894275589) (lf 55528894275589)) (node (lf 5704933395) (lf 972868784883286054) (lf 5704933395) (lf 5704933395)) (lf 3309861) (lf 1026920777309962294))) (node (node (node (lf 13221601413) (lf 1035951066443415610) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 137999850127398) (lf 3154468903) (lf 3154468903)) (lf 7181475939) (lf 1026932871938015243)) (node (node (lf 99516339626131) (lf 1117012562409111624) (lf 99516339626131) (lf 99516339626131)) (node (lf 136901614297269) (lf 5460866824533992112136) (lf 136901614297269) (lf 136901614297269)) (lf 62129856897071) (lf 9150566931048665137180)) (node (node (lf 88521223348365) (lf 1035951066711900256) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 7231844334202947633172) (lf 117111747289283) (lf 117111747289283)) (lf 17249018097) (lf 819754095341912116)) (node (node (lf 125906229436549) (lf 138001058529300) (lf 125906229436549) (lf 125906229436549)) (node (lf 9003002018649834406084) (lf 972870983906574378) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211591) (lf 981884780365283382))) (node (node (node (lf 221195) (lf 1008911876090298432) (lf 221195) (lf 221195)) (node (lf 16174686381) (lf 134702523875376) (lf 16174686381) (lf 16174686381)) (lf 57181383196708) (lf 1035953265466703883)) (node (node (lf 12282159251) (lf 8043735291414593568844) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115739) (lf 101164197330952) (lf 34638576115739) (lf 34638576115739)) (lf 6577340466) (lf 9150395803058917769260)) (node (node (lf 6375858207) (lf 1103458883646619656) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 972859989864153110) (lf 57729259987013) (lf 57729259987013)) (lf 3178761) (lf 1008905279020531764)) (node (node (lf 12416589991) (lf 134700241584150) (lf 12416589991) (lf 12416589991)) (node (lf 6510288969) (lf 12348801094) (lf 6510288969) (lf 6510288969)) (lf 864776894657298443) (lf 8412697182392592056374))) (node (node (node (lf 139275) (lf 981890278997311552) (lf 139275) (lf 139275)) (node (lf 819754100241744018) (lf 16443179082) (lf 819754100241744018) (lf 819754100241744018)) (lf 135255434215590) (lf 8264952078723155656732)) (node (node (lf 14563942537) (lf 8412724220483030745172) (lf 14563942537) (lf 14563942537)) (node (lf 12886466742) (lf 6493920523659648335884) (lf 12886466742) (lf 12886466742)) (lf 2007269) (lf 981879282807144492)) (node (node (lf 2885984291) (lf 1103489669972656136) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 101166076461092) (lf 42336231399437) (lf 42336231399437)) (lf 3178773) (lf 9150593965840568942644)) (node (node (lf 58827831894059) (lf 1130494776672829472) (lf 58827831894059) (lf 58827831894059)) (node (lf 51683154018330) (lf 104459913445438) (lf 51683154018330) (lf 51683154018330)) (lf 1026919677798285323) (lf 9150620988537844842550))))) (node (node (node (node (node (lf 548869) (lf 981890277923356730) (lf 548869) (lf 548869)) (node (lf 11544125602) (lf 1103489671583268896) (lf 11544125602) (lf 11544125602)) (node (lf 1126020867820241050) (lf 972881980499361854) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1116991671687872523)) (node (node (lf 2214731789) (lf 8855446067257749012544) (lf 2214731789) (lf 2214731789)) (node (lf 29140413874196) (lf 1130511271360757822) (lf 29140413874196) (lf 29140413874196)) (lf 62129454243941) (lf 819740898920677404)) (node (node (lf 972878685320429716) (lf 8486529211176512684116) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362584096) (lf 666609716973174796) (lf 4362584096) (lf 4362584096)) (lf 16577781943) (lf 1080958476085690412)) (node (node (lf 11208532131) (lf 134699301978120) (lf 11208532131) (lf 11208532131)) (node (lf 5167939596) (lf 828759099599880230) (lf 5167939596) (lf 5167939596)) (lf 3293463) (lf 8855473082258443518004))) (node (node (node (lf 1409392645) (lf 1008922871206674490) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 137999715991588) (lf 97318390243469) (lf 97318390243469)) (lf 778271) (lf 954868679756480523)) (node (node (lf 12013756563) (lf 981901273039798344) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 16845226054) (lf 105015642742935) (lf 105015642742935)) (lf 60480320782378) (lf 1026906483658915868)) (node (node (lf 18143888236565) (lf 9150612001129799385178) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 855760901323079692) (lf 15235326147) (lf 15235326147)) (lf 2105589) (lf 8855464070661142249516)) (node (node (lf 15369281699) (lf 138001058463756) (lf 15369281699) (lf 15369281699)) (node (lf 14698569923) (lf 855785095679164458) (lf 14698569923) (lf 14698569923)) (lf 3309863) (lf 7527136373262611120182))) (node (node (node (lf 73735) (lf 1080989262411497530) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 1103478677137915946) (lf 7449600047) (lf 7449600047)) (lf 15369789635) (lf 1080980466318344203)) (node (node (lf 14295474325) (lf 1117015860944044104) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 5903624711100845686792) (lf 16711622839) (lf 16711622839)) (lf 62129856913457) (lf 8486529180390187106332)) (node (node (lf 990878240020267148) (lf 9150666047623862812768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 855765299369590804) (lf 125907840311429) (lf 125907840311429)) (lf 17248821441) (lf 98963160514612)) (node (node (lf 10847144912192639614982) (lf 1130488178931875862) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6376071239) (lf 855780691190202416) (lf 6376071239) (lf 6376071239)) (lf 3195211) (lf 1080963973643829302))) (node (node (node (lf 80999653353768227677749252) (lf 1116998268757803072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 138000521019440) (lf 3691421747) (lf 3691421747)) (lf 9003074083391570215076) (lf 1080990361923141643)) (node (node (lf 12416458903) (lf 8486529206778466173004) (lf 12416458903) (lf 12416458903)) (node (lf 32438948806682) (lf 855758702970912776) (lf 32438948806682) (lf 32438948806682)) (lf 2023651) (lf 981879282807029804)) (node (node (lf 53330676293661) (lf 1130488177992351752) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745221) (lf 101165405290522) (lf 57730333745221) (lf 57730333745221)) (lf 3326217) (lf 1116991671688036404)) (node (node (lf 12416491657) (lf 1130496975293464602) (lf 12416491657) (lf 12416491657)) (node (lf 66526426865737) (lf 118759604682840) (lf 66526426865737) (lf 66526426865737)) (lf 1026906483658555403) (lf 8412724203990356328502)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105560230330426) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 137999447605280) (lf 1417261) (lf 1417261)) (node (lf 14832853197) (lf 972885277557702724) (lf 14832853197) (lf 14832853197)) (lf 100060390408203)) (node (node (lf 3288604689) (lf 8855464081656258527296) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319124) (lf 138001460822078) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 62129454243913) (lf 864776894657544220)) (node (node (lf 1269787) (lf 8855473099850629562452) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 7231817308207136849932) (lf 106115691323553) (lf 106115691323553)) (lf 991336) (lf 8265096202707324796972)) (node (node (lf 11476983971) (lf 134699302109192) (lf 11476983971) (lf 11476983971)) (node (lf 1974477) (lf 972878685722574886) (lf 1974477) (lf 1974477)) (lf 3178785) (lf 9150666023434607001652))) (node (node (node (lf 4630814725) (lf 1117009263874179130) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907596) (lf 134702523793446) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 53332622901280) (lf 105560230330379)) (node (node (lf 29139004465171) (lf 116555346772040) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 16845226058) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175177901) (lf 1116978477548503068)) (node (node (lf 17594132414476) (lf 1080983764853407834) (lf 17594132414476) (lf 17594132414476)) (node (lf 55531042021443) (lf 972854491232157708) (lf 55531042021443) (lf 55531042021443)) (lf 2007261) (lf 9150620983040286703660)) (node (node (lf 15369347237) (lf 137998105296908) (lf 15369347237) (lf 15369347237)) (node (lf 48384216547348) (lf 101166479114282) (lf 48384216547348) (lf 48384216547348)) (lf 3260715) (lf 8412580088802280210486))) (node (node (node (lf 1122313) (lf 1117019159478976570) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 134701583482922) (lf 62126769446957) (lf 62126769446957)) (lf 1876069) (lf 1080983764853276683)) (node (node (lf 99516339626117) (lf 1117018059967332424) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515701) (lf 828750301493461000) (lf 1515701) (lf 1515701)) (lf 7584153648) (lf 8855473069064303984668)) (node (node (lf 4228128799) (lf 1080989262411546724) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878448541828) (lf 101165136986134) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3195139) (lf 8265006135112823734324)) (node (node (lf 15503515811) (lf 1130496975025029142) (lf 15503515811) (lf 15503515811)) (node (lf 6375923735) (lf 972881985465417790) (lf 6375923735) (lf 6375923735)) (lf 3285391) (lf 8265096208204882935862))) (node (node (node (lf 95118293049477) (lf 8486457142587358347328) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 134701986414640) (lf 3959873587) (lf 3959873587)) (lf 61029942616103) (lf 1117024657037197323)) (node (node (lf 14564139159) (lf 9150621000632472748108) (lf 14564139159) (lf 14564139159)) (node (lf 35738356211743) (lf 882780300735184904) (lf 35738356211743) (lf 35738356211743)) (lf 2056403) (lf 94565114003500)) (node (node (lf 12953329821) (lf 1103473177297993736) (lf 12953329821) (lf 12953329821)) (node (lf 50032947060803) (lf 972862188216320026) (lf 50032947060803) (lf 50032947060803)) (lf 3293453) (lf 9150539922645040398388)) (node (node (lf 96768164659336) (lf 1130511268944838682) (lf 96768164659336) (lf 96768164659336)) (node (lf 16711885013) (lf 12348932200) (lf 16711885013) (lf 16711885013)) (lf 94561892663307) (lf 9150593966940080570422)))) (node (node (node (node (lf 1335443) (lf 123151745351738) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1103478676735262756) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101304989) (lf 107759522349124) (lf 15101304989) (lf 15101304989)) (lf 119852807700491)) (node (node (lf 1812127763) (lf 9150620994035402981440) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 134703328591940) (lf 1499191) (lf 1499191)) (lf 66527500738633) (lf 1026906483658801180)) (node (node (lf 85231410240267290920763402) (lf 9150666041026793046100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119008) (lf 720652910891106316) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1153058410315284664) (lf 9150539918246993887276)) (node (node (lf 1351717) (lf 1130491476795719692) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 7231979452087373643814) (lf 1728595) (lf 1728595)) (lf 3178789) (lf 954863182198292534))) (node (node (node (lf 13221568645) (lf 1080983764853276730) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 134701315047462) (lf 3288719399) (lf 3288719399)) (lf 1153045214430691488) (lf 125351037042695)) (node (node (lf 10182836931262867980292) (lf 1026940568519524424) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719541) (lf 16845226078) (lf 106115288719541) (lf 106115288719541)) (lf 62129856929895) (lf 8265123215508996046876)) (node (node (lf 88521223397517) (lf 1026943867457142880) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 7231817312605183361044) (lf 55531042086981) (lf 55531042086981)) (lf 901214) (lf 819754093060210740)) (node (node (lf 99517413499013) (lf 1130494775867523092) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510599237829) (lf 7969849217236121141290) (lf 121510599237829) (lf 121510599237829)) (lf 3244337) (lf 9150449851752004452406))) (node (node (node (lf 1188989885118226438) (lf 918839882200711232) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11216124826914795126800) (lf 138000118562858) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 57181383442500) (lf 123152416636939)) (node (node (lf 1237015) (lf 131948912394312) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 101164197134344) (lf 16711688377) (lf 16711688377)) (lf 811091) (lf 810742495758942252)) (node (node (lf 6375596059) (lf 1117019159479009382) (lf 6375596059) (lf 6375596059)) (node (lf 6912794691) (lf 82470351978518) (lf 6912794691) (lf 6912794691)) (lf 3260675) (lf 918833285130944564)) (node (node (lf 11879637157) (lf 137998776188950) (lf 11879637157) (lf 11879637157)) (node (lf 6510288981) (lf 107764488126532) (lf 6510288981) (lf 6510288981)) (lf 774704900767711243) (lf 8855392018564662329398))) (node (node (node (lf 112160656171140) (lf 8265123235300205346880) (lf 112160656171140) (lf 112160656171140)) (node (lf 12148170899) (lf 134703329247300) (lf 12148170899) (lf 12148170899)) (lf 495453140528414790) (lf 9150359765465805717532)) (node (node (lf 14563844233) (lf 981901274113589332) (lf 14563844233) (lf 14563844233)) (node (lf 4228341815) (lf 5534689831825006821388) (lf 4228341815) (lf 4228341815)) (lf 1728691) (lf 9150449846254446313516)) (node (node (lf 123158188531868) (lf 134702523547656) (lf 123158188531868) (lf 123158188531868)) (node (lf 12175328511995280900106) (lf 101165808025632) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3244303) (lf 8486511179185817124916)) (node (node (lf 1400875) (lf 137999044902938) (lf 1400875) (lf 1400875)) (node (lf 50033349713947) (lf 882809987549134910) (lf 50033349713947) (lf 50033349713947)) (lf 94565113888779) (lf 9150611981338590085174)))) (node (node (node (node (lf 872488965) (lf 136347495497786) (lf 872488965) (lf 872488965)) (node (lf 26391299260428) (lf 1103489671851704356) (lf 26391299260428) (lf 26391299260428)) (node (lf 6510338139) (lf 7382745158) (lf 6510338139) (lf 6510338139)) (lf 7114014731)) (node (node (lf 10403094675) (lf 954875276826345544) (lf 10403094675) (lf 10403094675)) (node (lf 34088551858198) (lf 16845094982) (lf 34088551858198) (lf 34088551858198)) (lf 61030076604459) (lf 8265006121918684200988)) (node (node (lf 14631010459) (lf 9150593986731289870426) (lf 14631010459) (lf 14631010459)) (node (lf 4765294659) (lf 972878683977744396) (lf 4765294659) (lf 4765294659)) (lf 2056411) (lf 8412724198492798189612)) (node (node (lf 10773132750418740527108) (lf 1103475376589717516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 745555) (lf 91265773912102) (lf 745555) (lf 745555)) (lf 3162407) (lf 1035927976698921014))) (node (node (node (lf 11074183301) (lf 123152416636986) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 134701315325990) (lf 4228243499) (lf 4228243499)) (lf 7181492323) (lf 1035940071326973963)) (node (node (lf 117108525670547) (lf 1026943867054456904) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 5682227753418909384712) (lf 12953526455) (lf 12953526455)) (lf 7449960551) (lf 8412724189696705167388)) (node (node (lf 121506840682637) (lf 8855473106447699329120) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 720657308937617428) (lf 125907840311491) (lf 125907840311491)) (lf 17249018081) (lf 9150404814656219037748)) (node (node (lf 8412526040113556504708) (lf 1130507970007253012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9003002018649834406036) (lf 972870984309342250) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227975) (lf 1008906378532159542))) (node (node (node (lf 352267) (lf 1026926274868215872) (lf 352267) (lf 352267)) (node (lf 132504104607917) (lf 138001058758704) (lf 132504104607917) (lf 132504104607917)) (lf 125909316706469) (lf 125351439925259)) (node (node (lf 12215050386) (lf 8486457149184428113996) (lf 12215050386) (lf 12215050386)) (node (lf 34638576050203) (lf 101164197412872) (lf 34638576050203) (lf 34638576050203)) (lf 2023669) (lf 819749695013699628)) (node (node (lf 1318945) (lf 1130480481410842632) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 972859990266806294) (lf 40136939708425) (lf 40136939708425)) (lf 3211529) (lf 1026919677798449204)) (node (node (lf 11879637129) (lf 137998776516630) (lf 11879637129) (lf 11879637129)) (node (lf 8120967257) (lf 12348883014) (lf 8120967257) (lf 8120967257)) (lf 918820090991050763) (lf 8486484158687564480566))) (node (node (node (lf 253969) (lf 8855419045659984740416) (lf 253969) (lf 253969)) (node (lf 1482805) (lf 16845832266) (lf 1482805) (lf 1482805)) (lf 15503999142) (lf 8486313007608072929308)) (node (node (lf 14564139169) (lf 8486511196778003169364) (lf 14564139169) (lf 14564139169)) (node (lf 1564854) (lf 828743704692031500) (lf 1564854) (lf 1564854)) (lf 2007253) (lf 1008900880974020652)) (node (node (lf 2886000675) (lf 134699301781512) (lf 2886000675) (lf 2886000675)) (node (lf 5167988804) (lf 101166076510244) (lf 5167988804) (lf 5167988804)) (lf 3195157) (lf 8486529193584326639668)) (node (node (lf 58827831861283) (lf 1130496975696117792) (lf 58827831861283) (lf 58827831861283)) (node (lf 50033282596890) (lf 104460584534078) (lf 50033282596890) (lf 50033282596890)) (lf 1035926877187244043) (lf 1116992771199942710))))) (node (node (node (node (node (lf 286739) (lf 1008911876090232890) (lf 286739) (lf 286739)) (node (lf 1409195) (lf 137999447310368) (lf 1409195) (lf 1409195)) (node (lf 137453652033690) (lf 104460584730686) (lf 137453652033690) (lf 137453652033690)) (lf 100059450884107)) (node (node (lf 3288473613) (lf 9150593972437638709312) (lf 3288473613) (lf 3288473613)) (node (lf 3557064724) (lf 138001460543550) (lf 3557064724) (lf 3557064724)) (lf 66527500755045) (lf 8043600157037493141532)) (node (node (lf 972878684649324680) (lf 1026937270387376212) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362469408) (lf 666609717644263436) (lf 4362469408) (lf 4362469408)) (lf 136356019617974) (lf 1116987273641525292)) (node (node (lf 11476967587) (lf 137997836861448) (lf 11476967587) (lf 11476967587)) (node (lf 13758931085) (lf 882806693175001126) (lf 13758931085) (lf 13758931085)) (lf 3195163) (lf 9150620987438333214772))) (node (node (node (lf 2483134469) (lf 1026937269984591930) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 137999716040740) (lf 130304007577741) (lf 130304007577741)) (lf 1843297) (lf 981890277923356683)) (node (node (lf 14161240211) (lf 1008922871206674504) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 138003205521482) (lf 135802505322663) (lf 135802505322663)) (lf 58830449360938) (lf 1035913683047874588)) (node (node (lf 18143888236557) (lf 1035947768177016922) (lf 18143888236557) (lf 18143888236557)) (node (lf 124258908405955) (lf 855760901994168332) (lf 124258908405955) (lf 124258908405955)) (lf 2105581) (lf 9150611975841031946284)) (node (node (lf 125905692565667) (lf 1130507969470382092) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698569875) (lf 101166478868522) (lf 14698569875) (lf 14698569875)) (lf 3162411) (lf 7822284278442500816950))) (node (node (node (lf 188423) (lf 1117018059967332410) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1130500274902138922) (lf 1450033) (lf 1450033)) (lf 15369789603) (lf 1008926169741606923)) (node (node (lf 12147925125) (lf 1035953265466703944) (lf 12147925125) (lf 12147925125)) (node (lf 16711622839) (lf 828743704423596040) (lf 16711622839) (lf 16711622839)) (lf 7584202856) (lf 8855464061865049227292)) (node (node (lf 990879889489035404) (lf 1035953265735155812) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182341) (lf 828753600967917590) (lf 125908377182341) (lf 125908377182341)) (lf 1157561459784024256) (lf 1116991671687921716)) (node (node (lf 10847144912193109417990) (lf 1130491477466808342) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376071191) (lf 882809992917844030) (lf 6376071191) (lf 6376071191)) (lf 3342667) (lf 1116992771199664182))) (node (node (node (lf 81000833945388945089052676) (lf 9150503900445091135552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 138000521052208) (lf 3959857203) (lf 3959857203)) (lf 1099008066820014244) (lf 1117019159478976523)) (node (node (lf 14563942551) (lf 9150611993433217990732) (lf 14563942551) (lf 14563942551)) (node (lf 1564735) (lf 855758703373565960) (lf 1564735) (lf 1564735)) (lf 2023635) (lf 1008900880973905964)) (node (node (lf 53330676293649) (lf 1130491476527284232) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166948361) (lf 855768596562296858) (lf 48933166948361) (lf 48933166948361)) (lf 3178765) (lf 9150503893848021368884)) (node (node (lf 12416589961) (lf 1130500273828397082) (lf 12416589961) (lf 12416589961)) (node (lf 66526963769417) (lf 118759604731992) (lf 66526963769417) (lf 66526963769417)) (lf 1035913683047514123) (lf 8486511180285328752694)))) (node (node (node (node (lf 1204357) (lf 1116998268757737530) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 1130494776941264932) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832853149) (lf 107759119417412) (lf 14832853149) (lf 14832853149)) (lf 1008906378532012043)) (node (node (lf 1204243) (lf 9150611986836148224064) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 138001460871230) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 66527500755017) (lf 85766739279900)) (node (node (lf 50029725442067) (lf 9150621005030519259220) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288670369) (lf 693631313126834188) (lf 106115288670369) (lf 106115288670369)) (lf 991320) (lf 8412670155297269645356)) (node (node (lf 12013887651) (lf 137997836992520) (lf 12013887651) (lf 12013887651)) (node (lf 1974497) (lf 101166210596902) (lf 1974497) (lf 1974497)) (lf 3211553) (lf 864791188308705334))) (node (node (node (lf 9463472261) (lf 1026940568519524410) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 138001058676774) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510329888) (lf 1080969471201902603)) (node (node (lf 46732801122323) (lf 1080980466318344264) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 138003205570648) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906676941) (lf 9150503880653881835548)) (node (node (lf 15944663597068) (lf 1117012562409242714) (lf 15944663597068) (lf 15944663597068)) (node (lf 46734412161093) (lf 76972122783756) (lf 46734412161093) (lf 46734412161093)) (lf 1941725) (lf 1080958476085968940)) (node (node (lf 12148056197) (lf 134699570495500) (lf 12148056197) (lf 12148056197)) (node (lf 46734747664404) (lf 101166479163434) (lf 46734747664404) (lf 46734747664404)) (lf 3309867) (lf 8486367065097252634678))) (node (node (node (lf 1188959098322862084) (lf 131948912394298) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62125695672337) (lf 138000118366250) (lf 62125695672337) (lf 62125695672337)) (lf 57731139264581) (lf 1026943867054456839)) (node (node (lf 117110136348821) (lf 126450951569480) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 828753600028393480) (lf 16711622837) (lf 16711622837)) (lf 16175177905) (lf 9150620974244193681436)) (node (node (lf 6375612447) (lf 1117018059967381604) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276495052932) (lf 855766397270605846) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3219847) (lf 864790091615698996)) (node (node (lf 15503646887) (lf 1130500273559961622) (lf 15503646887) (lf 15503646887)) (node (lf 51682952757318) (lf 104465953439806) (lf 51682952757318) (lf 51682952757318)) (lf 3252619) (lf 8412670160794827784246))) (node (node (node (lf 112711552835717) (lf 954868681233039424) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959840787) (lf 138000521297968) (lf 3959840787) (lf 3959840787)) (lf 57731273252903) (lf 774704902646890524)) (node (node (lf 10805747849) (lf 1117004865827848268) (lf 10805747849) (lf 10805747849)) (node (lf 4362592311) (lf 972852292208869384) (lf 4362592311) (lf 4362592311)) (lf 2056371) (lf 1116987273641410604)) (node (node (lf 15100813469) (lf 1103475376321282056) (lf 15100813469) (lf 15100813469)) (node (lf 58829979623499) (lf 828753601639006240) (lf 58829979623499) (lf 58829979623499)) (lf 3326221) (lf 8855419039062914973748)) (node (node (lf 101166211170440) (lf 137999044624410) (lf 101166211170440) (lf 101166211170440)) (node (lf 16711950553) (lf 882809985267433534) (lf 16711950553) (lf 16711950553)) (lf 94562832187399) (lf 8486529194683838267446)))) (node (node (node (node (lf 1597587) (lf 125351037042746) (lf 1597587) (lf 1597587)) (node (lf 26391299309604) (lf 1130500274499485732) (lf 26391299309604) (lf 26391299309604)) (node (lf 14832804045) (lf 118754235842630) (lf 14832804045) (lf 14832804045)) (lf 125351036928011)) (node (node (lf 3422773267) (lf 1080969471202246720) (lf 3422773267) (lf 3422773267)) (node (lf 34638307680295) (lf 138001863524420) (lf 34638307680295) (lf 34638307680295)) (lf 66528037642313) (lf 1116978477548388380)) (node (node (lf 85232590957989897477251082) (lf 8412724223781565628506) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620231053472) (lf 828753600296828940) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 9445854497302812229816) (lf 8265123224305089069100)) (node (node (lf 55528894275619) (lf 1103472078054785036) (lf 55528894275619) (lf 55528894275619)) (node (lf 696403) (lf 855775193363628070) (lf 696403) (lf 696403)) (lf 3195173) (lf 981884780365168694))) (node (node (node (lf 10000375941) (lf 1117012562409111610) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 137999849930790) (lf 4228259887) (lf 4228259887)) (lf 1859683) (lf 125351037042699)) (node (node (lf 12147925139) (lf 1035947767908483144) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 16442572904) (lf 12416639157) (lf 12416639157)) (lf 7584211051) (lf 8486484144393913319452)) (node (node (lf 86322065875085) (lf 8855464099248444571744) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128261) (lf 693635711173345300) (lf 46734412128261) (lf 46734412128261)) (lf 901182) (lf 8043600170231632674868)) (node (node (lf 125906229502117) (lf 1130496974890811412) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311307415701) (lf 855777394668585002) (lf 119311307415701) (lf 119311307415701)) (lf 3350935) (lf 918834384642572342))) (node (node (node (lf 1122437) (lf 954868679756546112) (lf 1122437) (lf 1122437)) (node (lf 11216124835161333678096) (lf 134701583761450) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 57181383442468) (lf 1080987063388209159)) (node (node (lf 3691241495) (lf 136347495776328) (lf 3691241495) (lf 3691241495)) (node (lf 16711688377) (lf 101164197167112) (lf 16711688377) (lf 16711688377)) (lf 811059) (lf 8264952087519248678956)) (node (node (lf 4228112407) (lf 9150666050922397696102) (lf 4228112407) (lf 4228112407)) (node (lf 12027736542807803314182) (lf 82470754631702) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3293443) (lf 954862082686779444)) (node (node (lf 12416508069) (lf 137998776221718) (lf 12416508069) (lf 12416508069)) (node (lf 5973385289) (lf 107764488405060) (lf 5973385289) (lf 5973385289)) (lf 810733698323546123) (lf 9150539923744552026166))) (node (node (node (lf 112161729912964) (lf 8412697187890150195264) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282388643) (lf 16443179078) (lf 12282388643) (lf 12282388643)) (lf 495453140528414758) (lf 810733699665920028)) (node (node (lf 14564139157) (lf 8855419056655101018196) (lf 14564139157) (lf 14564139157)) (node (lf 12886466742) (lf 5903624713299868942348) (lf 12886466742) (lf 12886466742)) (lf 9224480056518695862450) (lf 918828887084433452)) (node (node (lf 1335331) (lf 138001058430984) (lf 1335331) (lf 1335331)) (node (lf 12175328519691862294538) (lf 828753601907441700) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3260687) (lf 1008905279691817012)) (node (node (lf 32438747504683) (lf 137999044952090) (lf 32438747504683) (lf 32438747504683)) (node (lf 51683154083914) (lf 104458571268158) (lf 51683154083914) (lf 51683154083914)) (lf 1116987273641295879) (lf 1035927976967716918)))) (node (node (node (node (lf 1409359877) (lf 1008918473160097850) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 134701180829732) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510338139) (lf 7382827102) (lf 6510338139) (lf 6510338139)) (lf 131948912001035)) (node (node (lf 10403111059) (lf 1008918473160097864) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 16442523718) (lf 105015777091751) (lf 105015777091751)) (lf 58830516477995) (lf 9150449837458353291292)) (node (node (lf 119857237680274) (lf 8486529214475047567450) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033730115) (lf 101164465848332) (lf 5033730115) (lf 5033730115)) (lf 2105595) (lf 9150593961442522431532)) (node (node (lf 10773348923200854310916) (lf 1130496974353940492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698586323) (lf 972868785286086694) (lf 14698586323) (lf 14698586323)) (lf 3211559) (lf 100062672142390))) (node (node (node (lf 13221666949) (lf 1080987063388209210) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 137999850209318) (lf 7449468971) (lf 7449468971)) (lf 6913024067) (lf 112157300195339)) (node (node (lf 117110136283283) (lf 1035951066443415624) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 5903588682303826657288) (lf 12953526455) (lf 12953526455)) (lf 61030076833839) (lf 8486511165991677591580)) (node (node (lf 720662262378037388) (lf 9150621011627589025888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 828753600833699860) (lf 125908377182403) (lf 125908377182403)) (lf 17249018049) (lf 98960878813236)) (node (node (lf 1368103) (lf 1103489670777962516) (lf 1368103) (lf 1368103)) (node (lf 9002984002601856041108) (lf 101166881488944) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293511) (lf 1026920777310076982))) (node (node (node (lf 614411) (lf 1035933474257174592) (lf 614411) (lf 614411)) (node (lf 16174817457) (lf 1130507971886301232) (lf 16174817457) (lf 16174817457)) (lf 1099008066820260036) (lf 1080989262411497483)) (node (node (lf 10134659209) (lf 9150539935839179931724) (lf 10134659209) (lf 10134659209)) (node (lf 34088820293674) (lf 101164197462024) (lf 34088820293674) (lf 34088820293674)) (lf 2056437) (lf 819749697295401004)) (node (node (lf 35736342749213) (lf 1130484879457419272) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333745223) (lf 828750302701420570) (lf 57730333745223) (lf 57730333745223)) (lf 3227913) (lf 1035926877187407924)) (node (node (lf 12416508041) (lf 1130491477735243802) (lf 12416508041) (lf 12416508041)) (node (lf 8120901705) (lf 12348932166) (lf 8120901705) (lf 8120901705)) (lf 954848888546885643) (lf 981884781439172662))) (node (node (node (lf 385041) (lf 9150566950839874437184) (lf 385041) (lf 385041)) (node (lf 29140480991253) (lf 16845832286) (lf 29140480991253) (lf 29140480991253)) (lf 135255434215590) (lf 9150395794262824747036)) (node (node (lf 14564139145) (lf 1008922871877861460) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 666609715362562060) (lf 1581121) (lf 1581121)) (lf 2007221) (lf 1026915279751938092)) (node (node (lf 3422871587) (lf 137997836664840) (lf 3422871587) (lf 3422871587)) (node (lf 42336164282380) (lf 7231979450987862016036) (lf 42336164282380) (lf 42336164282380)) (lf 3162391) (lf 1026919678201331764)) (node (node (lf 90067113590792198824411146) (lf 1130500274231050272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 423388398255423514) (lf 104460987187262) (lf 423388398255423514) (lf 423388398255423514)) (lf 98963160465419) (lf 9150666024534118629430))))))
set_option maxRecDepth 524288 in
private def p23727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37e29082a103ea07f41158195035a152c01b898b09c613ac2418c7716ae01ec11c8cad0ce61adc2ac80df0b651ade2628aaa8ce7147424e88cf1092249c4a989470222131422d86cb066201c447445b39472260403e808b188507f6150805d006e138c275848318ee01ec5ab851d0e321bac39481fd093a28e44f8811302223264339808b01be30ea2a5c2a100ba00dc4c584e309d6120c63b8b5700f608e464885b30d6e0844043854a8d6f01744cd8993132a01f4046814918f116ce03d85b30116021c071895c8b673244150803709c613ac241807b16ae31d44c58c770472147c28e84e309be16cc10887190e02039c28b872d08460f7c55745b380ba266c4c989ad190201f22a5c2390a3a1c643758729096e16ca150c0371316138c275848318ee2d5c03d8239054229945148a4f12e2022c65e899f003a152c1b08a5314a2039c4cf89e5194a148c28e814313fa049c66386cb06de1ada663c149024e02040338cc58ae217442b34cbd854232f2661c387198300ec03b4a65840e299464842a18a3e0be417e82a101c60c6233ec02f00e516fe339867d03321b122dcc4b71091156628e89291096044436640df8a46038c06f81408a97007400280530386156c005854b0b720d5a002c59d0b4a152c2ac855b0b7e001265ec03714ca262c5ab807b047228a44b8808b18ee279465282fd052a071c52a8c818b4205542a98a6f8aea0202532c20705fa088c15081e894c302042b885750a96154c2ad85bd000b001402945b398ee0be417e82ff052a095c2d8854b0ae2167404081c70b6527fe15081ea931701240258a368b67044c4f1430b82ee082a03ec17d038501ee01b8b57145616cc4c5807b00fa32f4523817d18ee279c4ff859f0a9e0c2c53549ff84860124640430b8b8a29920c5c37900ed01f64c5807d0b662d5c01b8a2b048601244e78cbd148e05f45308973011227fc64b830b13ce070404a818b0b45298601b8b570b6632f452e802f1456291c29084eb09c6137c0f2847b14de285c230822b08da298403b4cbf83f2212a530c38714c2299c229849d128d32ee28f84ef09c60abc18c82f6931700dc5158b570b6632f4523817d1976090c02484ef09c60be417e82bd052a0abc0e08c770b42279c2a985751316020265ec20704460be417e82bd03d532ee02d805d13ce291c65ccc65196f0054105430b852a0c2c17b4ca9992e27fa2d9c5b305f932060e1846d14dd0c2e1858a5c8b6700dc5ab8a2b1922081c523817d0486012414a81c10b42154c2ba89a300b213bc27185b3010202144ff8c8113460164040808301c625ca532ca6714ca127419083f306ed16ce2d98c7713ce262e0aa8a6a8b67273c0ac8a6a806f2d5c01b8cb919520be417e82bd054a297428f831905fe01f411f805d134a084412985b10b66152c2a785a70ad2262c6448133024601940018025040212744e04ca996ae32e401b8cb7190e0be417e82a514ba269417f8ca8996f147c65b831905f132a602e8211010e32a265cc0371922081c5248cb7853e0bf265ac04f00020362659c06504a6327e2b485d30b6500de64f81d7006d32c62e78580995f225c25e8892995b148428f84d2995716044bfc5cf0ae9062e0c580d8806f327c64e8b570a3e0be417e82ff06320a9464b8037041a25fc4c5c98b13e605644e2498b82a205544ec497f92fe2972002c00506ad25fe6528ca90116148428f851d03b2073c4b2897f09a6262c61d84c508d624a2654c23918da011c653c04b13a9329602d805d13c900de0c280390a4213bc27684eb09be01dc01b828d015206f400d833d08bd327e64e8b570a42147c27784ed0456327c17c82fd05fe0a7c1528319192e00dc0548ca51492274452e89e9047e054402d84ed09d6011c636808b12ee00bc03b801b070e0c9a652ca5d0277329450c4037827600da652c20f1491328e0238021011231a6027808118d2156a650c5cd0b15327e0e582fc993b06341054c9b86120a7c17b4c99846a01240408c6d0aea0bfc2a982f70b420a540e04c97826a322264ac04f003e270a649c5d10b393246290822d0462323e0c3820a991b17442dc4c8b8ba615ca186c30d05f116362c6816a82d305a40408c690b19322628e811c990f0c2c17c4c858382160c2e685a299070364027857f0ba2156a640c2c3055d31fe2c2817d038231f62ac85a498f710ec2504c798b4a02042ac857898ef14746384c7585420c2c17b4c7382fa0702638c09f024131be1c3845e98db094c635c0810b6231a62e88570806f00dc0394c6783623112632c51d02412d5e173853696ab2d5c5a4846d16a9317e27f8c5e98c70f742874c61872e0eb262fc2710519317628184f90a7e0b0428b4c5b89f214ec28a451389f214ec2894c5989f20b1c28c4c578312006a62ac1650609314e27c82d50a2d314627c8512989f0bbc14d4c4d87ae312e1cb83aa9893003c00b834a988f061c1024c4589fe0b24145451b8a7a146a621c2550b3a17442d8418b8b9a160a0c4c189031613da620c53f0a3530fe2808518987b13e428d4c3b93020fcc4c34c3989fe06c42334c37883614c261ac36f07ed30ce1b784a49863104c2984c2f86de0ff2616c3dd07b22402615c3a10746006a614c26d05d20b7a613c18d03a530961ee83df10b5308e1ee83df0f79308644383db10c9) (q (ReplayFast.packedGroup 6 0x152c0fb80530afe15f44f1457f93d6147c64e857f0dbe1bb417586f3057a0c4a36fc5210dbd15fe4f585210afe1b7e11581d713d1186e33e880c8aff1cec376457d83ee152c28f81bf00f6152c4f5857d101a0bbc2bf879e8afb152c4f584ef09c619f42a9c2c30555152e0fb80de861f075c11541f780a613bc27181f7061e31dc17e855305f20abc12c825f039e1cbc5328728861f014c0fb830f05ee0c244f4430f80a607dc26f84e30a3e0c3c12c830904be081c39789e50a96073c28a89f50e52122c398454b93c608ec532854a861f014c17c81f783ee0c3c4f582eb03ee0c3c4f5861b04b219f412d84ef09c61b7c0e782ab0afa27d236fc71913ed186e18789eb03ee137c27784eb09c6148417582f50de61b7c12f82bd0e5e0aac0ea81cf13ea118439484850e450c3e0fb84ef09c631dc18781db0566186c33e82590e770bd436f467d85ea0bac3d8461b861e091c54683030afb13ac26f81e10a4211842be81db09c61bcc445825b112e121423d88908afb096416a825f0e5e1c8c2488730861f31dc0fb84ef09c60ab418782590afa1b7a187c4ef09c60ab40fb830f0f6215f617a8a72861f07dc1758a7283ef13bc27186ed04b60964427880d05f207dc63b830f055a186a187c84f09be13bc27584e30a42076c0f082b308c21e7c42182ef151a121423d884883ef137c275852113d60bbc3cf89e903c20b144fa846110a21244421405389de138c029830f0afa07dc63b82fd0aa60be4157825f039e213c532884883ef07dc2bec30f00a6137c27784eb0a4215f44f589e903c22784230884303321d1462282b7101a168e177879e8afb13bc2718c770afa0ab43cf867d0b46203233ec51d1066147c18a811d02e220f420f8a7e8afb31dc12384df09de13ac271852103b6078415984610f3e210c2bd880d05aa0b2412f88510e8a15f4427457b85de0c0a187c05309be13bc27584e30a42037c2bd8c770cfa1cec52f830f101a0bbc3cf82b3056e075c3a28a1708c20664421430f841a081c5238c77139e297c33e851f057a0c5c3cf830f0532075c515473b8cfa1cec169880c8e77147c290824d09a6213a33ecc7709de138c28f8313055a203430dc79f0b470bbc539457b93d2279c06f89eb046e014c30e861b041a081c4f2820f13c2075c4f189f502fa080c2d585cf0b4201f423689f684df108429c41f78aa627a203dc2d30625014e27784e300f60b9c02982e504da099c0fb8c7705d609bc2bd81d715420acc3d8457b98ee137c28e84ef09c60ab439d828d013a0482137c4ef09c609bc5508c45055a1cea137c4df09de1d3c3d882b7051507de106820713c9014e10681f704de0bd417585a313d215ec0eb81e112ca278c4fa89e7008a022c63982110b4a264c2e480390ac601dc1c389ed06d2008c02945a393c227a426f84eb0a4211842d187b10fe2066455045a3857a0adc3a78199111515fe16189e884df0bd4137457d83321244512430f83ea0c3c64b86b71346084c50b426f98ee0b9c27784e305d609bc2bf81d7056615f22bfcc770a3a13bc271851f055a1ec418a816d023909be63b852309be147427784e30a3e13b413782ad0fbe1ec418a815d0242047404e81710fd2107c1fc842d07320f4c1de87d284df31dc137857d85a61ec2137c4df09de13ac271852105660af416281cf11321184448888b016b121c286407b85c20b8c137826d04ce07dc2be80b500f625944f4857b83ce07944f3820f13c102d610689eb12f22aac4d38c7713a619f409a8a03029604dc4de804701b215fc2c185d10b9a15ec2d180b518e600a451881d914352aae10982111436078c52f457d955627ac5578a03192e269c041857c955f02242becaaf008a013c2ad855d0ba2174c2ce857d18e628c405a89a70426084450d81d514bd02d628e8137137a02d4091811c826f147409b4aaf8a3a007400f89a7137a04de04e8137023d2aae03d82f913d22a8615e82c90e7501ee4ff82f918ee271426f84ef09c601ec12f830905fa0a3415781cf0f121e0c532c4b916ad294e13682f505c1284e13382e083fb07f44f249ff848e037a4e2c09d18c9262e13382808dd71bac4e28149138d1ade4c586b7133d266606c89cc932b022c043895c931708541088a128b2316442afc5cf0abd0686024867281bf037c01b8553034125fe1e68a5491d3023404589668e33224425c8cae8aa70b4c2a946eb829605444ef46cb898a11b44a941a1834232ea35bc20f133119ce00f804e8aa70b0c17b41a189de138c64382af05f9037e01b81a1006e154c06f8a388ad3174c2b445b398d6095206fc0df16ae1566239846d1541154e63b80df006e2d5c2a989e308da27d22a9c2e70a72037c5ab8553093a148428f851d07e612e4269892c8aa7037c5ab8037145211cc527454f807201ca0d0c20704160bf40d089fe8a970174024817d00fa08042cf85d30b510dd64bf85a0854305c418c4113809201f206fcc7716ae01ec01b85210a3e13ac27184830542152c06f811309a615620c5c33108b5044e107820d00ba262c11c851d098a16e412781f9124e062c040811313e9062e02e898b0ae615d42a785530b8a168403e8a371472283c19083750072062a2acccbf12a5037e150805d006e262c63b8b5700f608e406f89e302fa01f42cf854f0b5208040fec49d13e1) (ReplayFast.packedGroup 6 0x174c2e285a90b0e043c16e8119022e00240038093024607fc1068211041e016c2de8aab0a6601cc4e1803d144d01f61858001193a292c52c81c900b60114376802113ca02042b985d30b8a14cc2de40018392016c02289e1010215c42b985d10ba6156c2c3807d02fa2a1c0e4805b021e0b7408c8001052f0114027417d80fa2a1c4d381c913c20a5c03e817d14b10a5e24f86ec80fb072402d804513c202042ba85cf0b4215cc2e985a90b0e15c42e8855b0dda0a5c4d682dd146201f454749ad89c613ac241810f00b614744198119022e20c40038093024612f40ff89c314c20834108803f00e626c214bc4e309d6120c4f081c90dda043c02d80450a3a0a5c5188a4b151e11cc493889702ee12dc104820d0b650a5e0e4805b008a278404089ad052e28a24d6c1c900b601144f080810ae6174c2e286ed135a127e105849f040d26b652c89b50b79127e0bb820d093d1bb601080df00420db22dcc5331475127e02d8045010215d42e785a1021e31b40e082950b110db652f82a594e214cc53540998a3a24b425e89288043026401081530b720c340e4402181323274010836d05fa0a54152805b008a293c552823f010215d42e78581093d0db6010830b954a2a1c0bec533153900860108099193a2d5c18583cd02f90c2e010809905fa0a9464e810f00b601144e6823f13ae020418589ad0ae5008604c8c9d00b601140108c65010215cc2e985c5013232742de402181323274087805b008a319404085730ba617140108a4b012f2a3c1858a888043016c02280810ae6174c2c3810f0a3a025c01042db85b60db22dec10f00b62ad452a830b1551127e37689d486170c84550417d82fa2952010c533004107260a981551515026604c830d0392026417c8309061629e21bac2f906120c34500430b81322d5c17c8309145e026417e829500b60114121847306ea02020e4c1550292282204cc0991516055404c8a3100b601145448a8713c22a3c1908473010215d42e785bd06ae0d8c546409993c2266c27584e30906269c0a9805b008a02042ba85cf0b42043c28e809908e620c416e82f50a66295418581c88133054c02d8045010215cc2e98587021e147455a8021012f299416e88330232127c04c809709b526b62e985c4934f28ec2998a4293372a742998aa4909f28a439d899a90932a5c52146eb934e1cec52545b9821a05243758a03054a0bf22b1c5b9109511c652c873b13610a5e2b885d10ab601141058187109d087e0228296804315c42e8855b0042087a122c2990ac5090611b8241145505f655a8245047e016c022817d052f11cc44b410f88462ad427584e31552043c044808b0106282453589ad061a2a2c39d8a55093a0b7454e8479156611ac424418194762ad427584e3153a120c2398848821f108c554810f03022a2a122ca3b144a00da0c0c42301be31d417c410f88462ad402d804502a6091404085730ba616a40878c9d03022952087c423156a016c0a98045048a02042b985d30b5228ec0878a55093a0b740be8202821f108c51d8ab500b6054c022824501020fd40878a6b052e1314559436d8936136a14bc245010215d42e785a10b6608341048177112e07042388296821f15cc2e9854d0ae217442b3842300b6011439d8207041626b41068177003a3204032836d021e003254bc46f15712a3e5ab8a8e94c301145528a61152d320600e806898f3022c5074c75861229fa4d1c08b0106268a639cc9d18e9310e6218ab4955b31cc55647e98a661fa263ac183149531ce2998aa883030b7424e818098d727641f989d698cb1f7c525823f151d060e0c18a5898870f344ee4aaf80a607f44fb4aab935626c41f98aa1893a0dda532c53315591f7e11e87de94c3008c1ae8050944b326c53f418184060fd40c04a0f86c6011453041838a6629520c0c1830302136a4f6c571010127964068237149527864f08243048a28c24f0ca4304822a3a4dac533149501f6239807c852f0a5c26d489798f2070a2c4c2ef0b111ea628e87a905ea2012010c045004116d62af85b480ab011402a484f941e0086010804e843f296410f8a2690870114634480d847a08cc52f47e9893a2aa209bc01d003e266c09b89b48fbf091452c45858602095a2b1c0450ac617242d281c1000e000c6414563808a158c2c28cb486eb0dd40e345898a3a0bac3cb415194be0a644e74095812a054402e82dd053204543768cb10b111f4e0068081191615322d7c5c90b5d087e0c3821e8b8316dc2e0473b8442081a397ccc50101087e10f82088e470bd43fc46f38abe15aa376c09501b11b7e1ce841d07f119f602e81fe8c37319404e81468b5b0bac18145a798ee271408045a38b9a16b22a7c2250a9d15fe2e485568afb003c0178147023d15e62bc80808a9727ac63b89d2861f31dc4f441f784ce0a0a029c05303ee152c2be8c77061e274c2bf8a030296011c52f851d024200541058a4b151e08cc02e808d0b661314546457f861e297c28e8121023a325c00a809d0246269c4de8059010e009403285670ba2169c10589a700b2297c5258233040205f40bd8a311436075c539430f98ee147c187861b09de138c29082b3055a32740eb82bd045615fa187c4ef09c6148417f857f0b460acc1568c9d061d168e17f867d0b45186e03d861a8aff1bb417586f28afb))) (q (ReplayFast.packedGroup 6 0x127465c8970800f0004003803712ca077c4f4409784ce136a01bc007000202640038c9d0a4200dc074809703be07641158a7d05ba147452e8a7f07e61b941078a18812f03a416e8037000e32740008137012e075c4bb4097800225cc28e852112d608ac04b4137800230ea074c007193a00044b881df149102664bc81df14e500de0038001006e07744bc4037800e07740be4007806e001c000896501f227a201bc037000e27ac4f1824113ce277c04689f100be053402480810ae217442d8858513ee13144fa4007800e0264539800101f225e204cc007006e2a245018a8f14be02340a48a31046a012402d84eb09c6147c29084d308f62a3404c846d0d960fd444b849b02fe136a04cca8f14be13ac271851f0a42134c23d8a8d098a0262027c2eb009d001e55680e9000e00dc09b82a50a6628ec27584e30a3e1484269847b156613142368caf05d6158a09bc001131e04dc55a40e98a3e00dc189800701d216e407482a509d6138c28f8521057a134c23d85331566131423687230ac503a600080f9131d025e10786e4800f2ab401b81830a3e00dc18b817d0342001c0748a3a800f147c18b851d0602001c04b887b096e32b443e40978a3e0c5c074830107ea13ac2718483153a11cc40582db1121001e04680490482054c02d8ab507e6020404b80070aea0a542e785a103ca07040bc8a26834328342998a088307147c18b800112e603a453541818092070a074c4ef09c60fcc04b800901d20aca09bc3f301f2025e27784e30a3e0aac1898008812b012404a404f8a3a1e7c3cb836f0f2500de0278001006d013e04b8a87009e274c1e68a8a809f00044bc804f026e082a0bbc39d1869025e556804f040e138c0c084ef0566060c04b81768307138c27584830a3a060c5218a37147628fc1f9846b0fb9060e28e81830fba15646218aa483070fcc1fa8ab50ab21fdc16d879c8303013c105813702fb00044c78533130d05de12c8008826f005427784e303ce0aac06e40df8e5e01a204bc3f318d60a6451d407d80fa25e2049c68105de1a3203ec1e714e5013e557804f00fa2ab4544407d80fa2a2c55a82dd093a060203ec4e309d6120c1f9830b00fa025c049407d8a3a0b7429988491061013e000897103ce292201bc96503ce27a2000c04f00020bf414f8c9d006e05f4027804d061a169a000c00101be013a000c04f000213bc27182f905fa0c2418782ae809f013c5448001009e014c03e8a31193a292c04bc49d151d01f6000804f0a9601f40ac8a8a80fb01f40278a5f000227ac28e8121013a26f40fe81a10ab617442b8823500be0114040404f8002014c0278c9d02fa31dc1ba804f193a05f428e8121013a01f40fe87df008a025c4e08a51003e01746344097809e32740be851d0242027403e81fd0fbe011402f80810002014c64e80450ae217442ad8097093a19cc4db40978ae217442ad80451929013e000802100fa025c4f0824503fa31dc10f89e100fa025c1228c7709de138c1598177040e017c28e8121011e07f463b8045010215c42ba85d10b9e156c2c084710306071c09b804e838f017c02280810aea173c2d085710ba216c42b3820d0002014c12a8c6d096a162444b81c706de000c0bc829900d227241118990830701144e781c9145505de28e8121011e31dc0bb8182848b00044f74097812e32740be8c770002014c24f81ff12fe127462141ff83fe277204bc001004201f44f082450a3a0484047801518ee07f404b449f93ae0f3455440978416025a122c00113ee27c44f1802108e6017c00089e70116283c4fa421f947209144eb41fd8112022c65489a2822f20344f28a4680fb00040298117151e01f424e8a8880fb045c03e4183808a277452c8a4302ae0a6463f847082ef1474090808f18ee0004029804500be127451489cd053203642c185cd0aee0204044808313fa325c4cf411782ee32740be8c770a3a048400a811709d6138c23c417d80022aba0bbc00100a614740bb8aa513de048400a820b149e127454c4177800200844f080530a3a05dc63b8121002a023c10580970112020c0c1817d093a281c64b89aa82ef000402989f713c627c40fe805f0e76082c4c981770106087a04bc00100a6011404b805d010215d42e7858108e2127451c81c913ad11c602289dd0392290a04bc045012e28a44e6805f05320204655899886eb055c4ee89d703ff12744e641c9853203620beca0d192e26c208bc4ef09c6074c0ed82ac821f32342ad407d800214744f5807d1495025e000851d13e2294403eccb7024100860ab815b13b231dc4f940018042037c010800101120dd2010c00101160db4010810f0a3a13ac271807d151e2a24543849d151a11e4235892680fb043c010851d05ba20cc3f4810f00fa147426f84eb09c6147c29081d503b6118455c84790a2a20bc4188487106d01f6010810f00fa2a3c544849d012728c4547851d09d6138c2418a8708e6249a03ec51d021e008416e883309d6138c2418831097a290c54b8aa480430004045836d0002020c3758c730002020c4278471021e13ac2718483133611cc010853306c62aca010c51d116d00262c487a8800f0c043d440018042037c185807d0392016c02286ed0042000464e89e5010215cc2e985c5021e025c03e81c900b601143768021000232744f280810ae6) (q (ReplayFast.packedGroup 6 0x159e2b385150c86143c20883dd0ca5159e2b385150c86143c1e985938a9605422c6c40b073e05421ffc42307fd162e1cf809885c70bac171458980b2017428c45878362055a2c2c54304be134a2c1c4af093e18f22c0c3e30a1d15fe0d8808e8afb1504298457784ca0bbc14e457589e205a409b804106460d2a2b9c34101f1159e63186530156016c02c812f0bce159c30c457187b20eb22b6c4b70949159e02d805d05ca294c17182670c220b9c17585fd0c560ad42b1c54502e20c522afc44700350fee20f83fa8a97016c02f8395073e152a2acc05b00be11922abc54304be0c622aac447088a006a2a8c39f0275153616983108a970ff4324437f865e0dfa2a4c3d30a1d148e06781528a3703140a84519849a086228bc0b1025d14561ec850e8a2706c404044ed825a18aa26fc26705c9134625786630936196a24fc05f00b20e0224dc05f00ba119a241c2c9011d04b602d805902ca04b2238c15d0629119e21d84a688cb0e641fe4463807601d2230c5690b75117e0958064880f10540a3402380460d74087c293021e0142202c02f00e9100e25983888803029408d43f58306071c0ba418989ee062400d84450379047604e81330235029e08d811d014e04ea1e1c4190a610f06185834a877f139403e43bd84e202021ddc4d1099e14c21b8c08306e10dde20b853085b712b4117420182f6080416d819e8137026c06e437586160d3a1b9c41702a10dc600e829686db099c16f435780320d3218bc26d05c10c3e145858c861b01942b5855f052d0c2e192832309ed0c26132828085bb14ec61e42db851a16aa152c087004e085415242b1865e0eaa154c2a909d20ac2152c059196501260248896847b017c63c4005809600120a5c14b1945008611e8020853f3094610429980b23202028c04500a1070602481c080d30164034406b80b201aa100c05d0401046602d81188527012c1ab406580b201920e2c04903890a4602f837280cf0164033428f80be0dda0ffc5cf03fd0a362e78598851717444f641c98ba20722129c5d10b8509162db85ca848317242cd42378b9a164a0fec5d303f9087e2e98596801b155c00642038aaa00320ffc551001907f62a6800c8393152400641c789f2146a0e1c4f9187d060e27c8c4082d313ec230415789fe0a3a0a9c4ff0521054627e83bc829b147420141498a3a101209dc51d080104de27d845e822f13ec233411589f6118a07cc4fb08c903a627e83c281bf13f41df40d989fa0eea04cc4fd0781024627f828c811f13fc149408189fe0a2a03ec4f90a29014e27c8518809f13e428b40478a3a101a01bc5010a2500060008972806312bc2984029896608aa010c05d02a60b7408a82030b46162a004c5b70b8d001e03e8a7d000e01f453940078062001c6448133192e017c08684ef09c631dc03e82ad00a6147c01b8313012200241b78021193a045c4e8804702ae013c0ec86b7143226ec4d28029010e037a027c03706d90086003810d18ee01f401b803101221474090808f192e017c04c80e9048203ec01089d101b2160c2e685770102013c04389a4809f29ac1e38a68806301f45398007006e01f40be805f006232740ec8117009e045c52e8a0102ae011c0468301027631b2027c05f18ee329c0a44031800e13bc2718c7700fa0ab428f8037062605f40278c77021a014c09b80310a46137c28e84ef09d614846448121002a02740a3828d00e231bc0de407d806e001c63b800100fa26045448a6713ae077c0f28241008e28e4510829902f207042d285c90ada03e464b8c891356048c02c8087042a009c03240f9800e00dc03e80011302077c51c81e5144205e4544824118ee275c0238299038216742e885b109de138c1598a67021a014c28f8317140e0234180878f04a607e4106820714a101f603e81df03ca03e463b8099021a013c2a58a311406297c5468a1b029602340bc823500be225c2378a86809f147c18b8c7709de138c159805f021a014c004837118ee026412081490a3a0484047809d009e27ec4fc89b3053205e401481c1001a15fc2d2404f8a3a048404e8c890246055c1208c770132013c046830102d1013e04c8a2b1372285c0a88179190a013a0a4cc77138e273c4e4814d011a0c04636820d041e081c4e6407d800225e44b98091046e01f2048c05f191204cc0918c9718ee00044b98963132a25744af8237008e055c01280910e5e0192048c001041a0844103897080fb31dc000897311d2258c4b381570602000463b8963008e017c644812302d1013e04880d8806f000401b81db03ba25da01bc00718ee000427784e3056600dc03e851d024200541058c890266325c086805318ee148c26f84eb0a4213b40a4817d03c611840c180fb077a06841c4804f1559068600b800f069d060e0b68c888293079c0a440e981d227420bec00112ed0526000898112e212744c74037800201f40038cb9006d04de09b8008806f137c28f800718ee13bc27182b3006e079c28a8315029227140828a7d18ee0434029852309be13b402783911912051c1c383c107e1052601b81e714fa271463b810d00a6148c0278c89028e01c413040318062148c28e857c809f00240ff836f009e0a64514849d148504de1b789d1009e03a614c8a2e809f013c3d24099808e01244e54037821a014c0008981131e) (ReplayFast.packedGroup 6 0x13641d540058136042a001c0030009280619a85e693fb10440a849fb884605da4fcc493091a125c4a549f7844a09824fac4b9096e233a4f9c44308f127be3ae88a901621a924f6c4850926124446945fd919a17f4463430d803a0c324f5c39f029127a6225801a831b0634102430d81060c324f3c63904150b4629d82d100f9271620a8541138915ae0c281d2851b099426d419f8ad60a340cf49e5882e0262120c241033d278e5f58be1093a2eaa4f0c33307ae30324efc3691521019e095808500cd2776278809893b3105c1a085598ab20262034c21500d1275e07e8146838305e40e049d583f230a24e9c4b908e9274625c89cf85de14da288c4950a2127361af836515d127064e08c0d06d6303a4e0c3671381272e4e48a9b06ce2a424e4c35d06c60d8460941138476044a4e3c2150b650d66578835915d92716256853093872bbc575835b15e527061b48c16937b0f6c2154481888605a223ec48109ca11f24ddc01d18d126e64dc8b6302522c524dcc12b024a2c3a024c17900910a461908290936f0e641d5410f821e2b1455d81271585043e0878abf02522b2a087c12b024a2af2005c19908b5000e0058003021d26d6254813693670b9c13742c18a060b043f4431d896214c2011c31d004526c625c8534935b26b45d08b9d08d62e8a4d6c9ad183611b460e49ad88de11cc60f49ab85de14e24d3c40f0a61269625881b709a313440404181888611fa024c23500910016002818082330fcc08c49a3814603724cfc11107f1266e2a2853093330e841a64995858a013a4c9c333132310ec22a498f8572317a08ec39f0866052408e858c92e725cc26a84a0930f110c09b4981891225fe21c845492f312dc63d497784ea02fc0a94973883e0fda4b8c2ef060925ae1f5858c92cf2e0c5c5849d1725259628087e892c706a4047495f8a7e0fb4027495d87ce143a493cbad163e08445e148e987de16aa44bc199042d224621e84da909f02ac1d648498a0201f2419c3210fa5203616987e98a7e01f23efc3ef009d1ea60b983188f4b09b43c9c2f50c791e3e0b983148b930bd42e4473b866a0eaa397c4a90a611c8e08886de8ddb2ce4599812715f91bae13282828d9706644c546b78876115a346c0ab0505199e13686668d03107c61a467d83c60c62339c4ff0a61199e08882e08ccb05b418a466385d614e232dc2e90609194e12384ca8c930e641d64643897a14da31ec1f905bd18e60c7819109ed0a2e02f828a8c57031c0474619844201da308c495092223422fec48b091e121c46545f3897223622f3c43b08b1174e12683028ba305ec109867c8b9f112428284f68b9b11ac1494255993e095204fc09f01b9172e0318384844f089c03b45c983f212dc5dc45c7883601c40a345c587de071a238c2e708e1170e0b98411086916f61cb83d5075916ee21c84da8b7310e422b45b787de105421a45b184b20c622d5c2d5030516a616885a7818602422d2c1a90101168606582cb0121166e20880d88b2f027408d454b896e14da111c22307a6152c27686528b0713a42b3c2d10121156627881368a97159c1f7866686a3016c02f83fa8447159c33382230a7a194c1a886430c720f84276c42108550d46111852906a1088e31c805b00be13b432982230b2e190c20583fb0c910d461a8854a84470d44111854b0c85088e2768653044602ac31c85670cce13e42ac86490b36147419985310b06196a276c63909da0d442d0865b0a96190c2d1c3331899152e2a580d88b43159c3338c510c7213b42b3866709f2138c2c1853089db10442cb864287730e5c1eb83ac86a3088c2b3866709f20d4427685f30966168432183b90b4614f429885670b4a199a2d1c3510b42190c11183b909da17cc25985670cce13e42d185310b4b138c62845a38ca60d442d086430682196c27685f3065218e42b386670a7e14ec3158665092612cc22d8195025a13342f3824700e208c22d0c35109da17cc2598329044602ac31c85a10b36194a2d0c5970ace199c27c853d0ab2192428e853089db18e4111832906a213b462686428b3b14ec298459b87c20ec2276c5670cce0d0432d85930bfa033c2f3859b0a7a14fc27686528b37159c33382cf1879164e02c805d094b066410d437f89ae11621a8c63d0652017c02c83828447164c252822306fe160c25983498692004c1a8437f844618e42c9864306fe194c1f085970ace199c27c805f154e1684298853b0725088e31c85930c860dfc32984a507c2165c02f805d0b360ccc197865b0c7a160c5dd84030446045a2cdc6390b26190c1bf865307c2017c60844a58c72164c321837f0ca60f8402f84a50cb60ccc608859d094a196c31c85930c860dfc32985f307c2159c333859b033217f4167808e894b18e42c9864306fe194c1f08583094a168c2cd859d026d168e02f805d086e129c331459d8c72164c321837f0ca60f84020859d0b43017c02c83871659167631c85930c860dfc32983e100be016403b8b2c8b37017c5c044a58ace199c02f805d032a166433184a50a7612dc332459998a213940b4437f8ace199c29e86390b26190c2cb84f900be016c23286490a3a0dfc29844d189e603e21bfc6390b26190c02f805909a20dfa2cbc05b00be01642328649081a0dfe1bf863c8b27016c02f858d0c92164c20883fb0ca5)))) (q (q (ReplayFast.packedGroup 6 0x2dca3d3c80305ea1e9a6afc2ef1abb0bac3d049d78832275c0a84d5b8836100a6acc121027d355e207813a98db219c43f887318da21926aac2eb14852cce1ec8b3290af0f7c42b4d53813e05025bacb7517860c045e84d518f1a124c3b24d4f8912255a6a6c2c90aad352e69680809a9302240284d3f866a34fa533c4b514cd351e39981990f19349e25b8d269a8b1cec4774d438926349a6a0c49306a6274e21c89d29a7f0ccc4514d3d890a12d46934d3b887a128a69cc16d1a5527a622489e89a6f066422b4d35889633ea699cc9b003534c619d80989883150c6204d2f8332346e14382810156135c68d80989a5b068c0d7801a9a570b4c2ab4d29890e16e2693c6b70992083c68b4d25835e054a68fc2bb1a3d348620c8d209a4704340a04d2192be139c55a4c118a76304268fc0cf0121347617385d29a370ca422c4ab5818a2ad2346c68d02811366255857087f313641fc4d198926131a68bc43b094534561ea8c4a9a2712242dc4d11865226d2687c2cd0b4d34361948d0b83620452684c2d50aad341e67a803b028934162938a0c9a0712dc4e74d01884231ba67fc24d09910e0e109838299fb093425b84ca8d030e64340878a99f7073423f4cf98952120267bc4a9022d042e169810a8dbf043436f4cf580ee0512679c32f189933c625b84c699df004400c834a99db229c2874ceb8366045a674c3e711f9339e3f683e10f8d33966728868939327243b2877b07c21db24e4cce713920f9c3ab4ce78eb60f943b44ce587ce215a671c7cd07ca1ef2453c8a707aa0f7467148a7914e0f6467248a792060f7c4534ce587ae2312671c3db11613386030838499bf10f425a84a299bb125c3af4cdb8f12125c3b04cd98a4e05a20aac36f02a932ae20c8caa99af0b640e1442d87b610b266ac4211379334e25b8c6499a3031463b4ccf8a0a33360e7818097c30dbc5f04ccb895215c2617c10d185d33261b7837c947f02ac51f4cc785ce152a662c4af0682261a655c3ed1955310e1268c42997f0ca46254cbd830e081261fc24d187d32ee0ca811499730f542764cb7849a132a65ac443022932ce1a0839299630f4c27643f7873a0fda657ccaf0922125c4644caf929a125446a4cad895e04da655c0c501d132a61f685aa994f06642f34ca583ba11f2651c1990509327e606871a9937141422584f69933107c21545fb883217ea2acc0c50ab1320e1e9850a850b0a146418458992f02ac0974c9581561baa645c447034a05a2643c447034e05a2642c3290bcd320e19480ab01313206287826507a60a0c055858c98ff1bac28780ab07a6054263dc2470af531e629d8a0c98ef05b40a34c75889e136a1bfc37f050131ce020834e98df12f429a4c6d865e0f844db4c6b89ba138423c4c6989d213cc23c4c65884214d262cc43d097a299a621c307188608722afc11702d20d142af4c4382560a1a620c25f062530fe0b2830698770f8c3514c358a0a0aba614c987065231325d0c50517413086177826e983f066451b4c1d8a76304a60dc6eb0fc930462828c109827140c608c2c500f9303e01c8078981b06641844be1887a12f42504bbb80c60e0210dc06304352ee60318382975b00e403a4ba384ca2d8a5d0c1cf08fd2e7612d8b0e97030f4c50b4b63832a0a0259cc1f3080a08c24f8c9f1075d2cce1ef88ac965b02c458ac397075d29660b28a588e770e5c39d4b0f835a08aa579c2ef0f952bc628b85e295df14fc50d4aed858607aa575c491092a1d8a574c4230a712b2e20f8538958b140c62c4ac3892212543554abf896e2af621185349573124424988d6956b0fb40a84ab387d60362557c3eb08692ab605581f6923f12f448f4aab85d60b7a554c15d06092a9e27c853d0a61136626c8280954b096c1184aa187ca143a0c8c0b103ed061e0c88186953b125c2864a99922a22bc54bc3df0a1d2a3e245850c951b0f8c1f288c095170f8c1f288c29513110c54343f788460fda53eca7d12212a1e280847894fb12e44854a798e920bbc39a4a73896e12f44684a71896e12f449e4a6b896e12f44864a5987aa10c22cec39714b115c627c859c82130e5c2b84005800a0422534c2e706d9299e1a9847494cb10842164a6185d6211a52fc9f511a92976175826e830f061c0b44a59816215c252ac0b10dd5294605883ac81f306e407c4a4f89ae0a0a525c4d50755291e36980b11229290e25c8536947f06541434a3b81620a0a51cc48f1265129e21b84a6936310844d84a3781620a1a518c16514570bac1824a29835a045a513c6ad09221aaa512c3330bcd264e2498992944302c42de4a1b84b201ea50cc0b10761285e1d689f189b20a0a4e4c3e107c61d924e0c08902d501a6013806892e727244e04155896e25ca08cc15502310476208811c8b6f05bc2db4611890e184222fc02508bd0ffe1ce83fe80cf0094033495f85ae257a32ec4850b7115fe164857e8533020c14c464180b6017c4f8463f8186263a31dc05b00ba137a300c43d094d17ee0628098893717ec24f805f00ba126c25484af0bff18fc2b686408937126c31d84ab0cbe19742c9c05f00ba15b224dc593093612cc2ff45f585b230f224dc49b0be917fe24d863e8bf7285c30084a90bfe126c2fd4a1780be01742b685fe941f1404506c2d900f92826280880c940f13cc23f4a038502) (q (ReplayFast.packedGroup 6 0x2d454786c0816b12a405a86bc96c719c434e8a090d862d8c25486bd0d46321c2864b638d3a19c43608a0916c61af45dec4af07252d8e36184910a1a1b0a33dc69d032a2d8c35e867b177a1afa33dc65d0d82339c69486c317823074636867a99cf0b5405a86c296c706c433d8b6304ce1a4a5b1c1b116c619ea5e0cd4d0fd2060c27480f101212ea60fa836c8ce31a745d48671178216143608ce70d86143454784910d7e120435e4ce794120b543f486bf09d2139462281690cf61af40cc848516f5321e24484950d7e28243614bc1978216143604bc197821afc0ca8a8f0d86321c32e86bc990f06540d8867b058231b6184868897832824361850d0b0a1b0424b86a2977b28245de407b84be150c03d4ba984b22ea435e8bc1177b2ef43614bc194120b5429f86bf06260b9c52184d30d812ef628684950d452ea612c81ad04562e74361850d02d2110c35f848f0d452e7650482d505822db661381ea96970afc0b68310963b0ad462f4ad9856a0ef24f1c43b13c6115a55ac47308da2f7209ec13d0a61080e18f802d040527ae20589ea8a37106428d4aaf872e0f3a546cb89079a2e3a4f1cd17032a07d411549c3895a150c12e84d28fbf01c46ad468188322ad22e1c4b1145115ce257857280d3021c03445b78a7a16da22fc08508bd15f62588c868aeb140c29e82c70fbd15662a285c28a0f06b4240445d81ba09d404843e787d627f21e0ca8d115a0f9c47f4095895202540d882cd1ae10d164b989c2855f036c1574095871a02520c3c4a9068a33aa04ac4a9012a061c5ce434b888a0cfc09b423b822e05a4222834a82430bac39f40958242150404a818988322aba090c4a9191613ec254809508320484269851f02fa30ac11d8117026e026427984e5017a062211dc09502fa0cfc6b18121012a0cfc1948419041205f403b83d307660edc0a380fb13ae07cc00d81951afa08ea186c2eb0a6d08ee2878c6d1316278a0bec4a9068e33aa090c4a9024212040f181e102fa025420c8d8e824312a412f81210476045c09b81d503c2364211dc121040e02541a3833f04be12a45b282f904760cfc1a3830d00350ace0ed82b2861b0b0c06d82a903aa05a413dc4f309ca0ab211dc447034a072c0c94121812a10640908541155d048604a84190952156404a833f024206940d9823b07a6358a11dc095024206cc03b81e103aa078c103827b076608ea13dc4fb04be04840d281e303c205f422e850703aa0bdc103812309ee355c13d80a50142339c5a54121812a12a408b8169198213c422381d30241030607e80c082431064062815113ae051c060c0fb03dd02562548095061a13ec2ba8ceb022e04dc06084eb0242139427982c30312036c17c82ac818304840ca80c10a82134a186c4a9012a045c0f081d504be04dc27284f31ace12a404a811704be04dc27581950aea13ec2be80c19b260302185c13f013e0402060cd570181050e0b88406812b02542548cc3082a13ec0a14095812a0c2c660830d034a082c16188a707e22f045f1850f1ad90c3625484d30a3e13ec0b484f309ca0f0401a82c303e50c2e04a8cc1040e0c2c0f181d503c20fc4453823b97ca2f645d48b1d15b22e341b1846f010608ec001430b8952048c27d816909d613cc27283c1006a0c3204ac095061606544538bbd0d010c2e27d84a9090205a427584f309ca111c1e0803503a607b2090c54309a5025662484fb012a06cc0d281e303aa07841a5827b02fa0c2c23e85068183143c5b640959982097c62484a90aea13ec240816909d613cc27284470782074c01a81ef114e081c6ab82f70246048406080fd01ca02526c2c50508fd0c361f882c3114e2c741868ba904262de2340c50f1b0a1a026c9c9c90612338a04ac09519cf143c6c14ce399c6339a4bbc34712ed364627984e51acd363e27d83ba828715040b781429b1b082c1174d8b853e13b2557c16f155d173e13885ce93ff098c048485787b2215a000c9ff00013626062896a9b0f083c1814c6d90a2208c41b836f18d93606107836c98db0df44114b6d98da2db46c08d871ac30bac5654d59895205a25e0cba91782084458e4bbd895215d46ab4b9f89ce11fa0a1c1430a612db66b0882c96b3010409b40c1801e03046ac409598062d645cf8b6d012a2ef210bc1f9042d186e0fc84de8287186c0a14d759aea20541f288249aeb0f8c6ba4d739ae61b6a6c3c77b131621024f1c7710ef6278c3c54d858502262c13287a09b07108c210891c9b031dc46bdc98b106d338e67183e71af535861cb8d61075535fe15580ed056535f61d38d569af71ee43de83e30f8d35a62828b6509ed357e6af8d689af30bac3c84d77884221026bac3e7102135ce3a381f90f15278e20f89e29ae305a42798080817702ec00d4d6f8dfa0f8c37c4d6d88421c7a6b5c27304ea006a4bbc33f12ed2d9613b8b64979f1c1c38f83e10e292d9613c801a96972eac5c78b4b16ca02545e74977819e25da0c3c187041535a640782f50f69359e17c82aa92ef25dc0a982730035359642884bd1099358e20c8c2b003602f40a8457d882a15f2340c7670ef61db4340877098db31b44434d61905a208c197881c861b2b641868b1c9abb030c0474ce799ce1f5a672cce510ca21cc1f0888699cb33941f283e310b52dce4e78d5d0a6d200e5e68bc10602) (ReplayFast.packedGroup 6 0x376e1f888a717c93766615809897f70cd41c243c987920f341e38bf887932fec1e48c029baf315c06f4dd5993a08b26e8c3a71ba1374e0b78415028137461d2801a985b30b44a283d51229373e1a989b89b9b218c35581651185372e5388940956b228446e833311c90dde27e837694df2fb455a8b90846701741198a6e8a4713d41d083a31a5a148a5a7c3c5078e2d3a6e4c3eb155a27f26e3c10d029137160ca8aec9b8704445294dc1835a096c67b8d9988c608c2341c4c50605024e04982eb0d0529066248a408d070bd43414d5185d20c5a575caeb1aa110c619783e1076210c409583849b2f005c08f4d31824a28aa694c2eb14252b0e56186c69a47028406e4cdb89e613a464e847a823f046c0a440a5814a047a64dc39d19350f3e1ce83ce9937108c1e74c578172032400d4055811601525cfc4f1173d314e29f8c52966b151466d4afb8a862bea55dc4171a61275e12e8c86938f007459a4551881615424cac4ad1b1915661f585588eef03144eb427784ee326a2b5c42111650c8e2b581f0807b00f462b4255806a34a41c38cc3035a0d341a483230a35021e04389c680cb021c12a806489770f646254249849212ec2644761848e133236cc6d90eee10843b0842a878712b41e1478b87da26523b0c6d90eee0f6c3b0478988423682397c4fb0e5d0606280848103ae06023c1c53d00f9026e4d1809b02a11dfe1f5851a8e9f02ac6914745857a158a36ccd990f0614f43c587890a8a1d3c3a2824d0db214343c48abb09221dfa3a2c7830a8a1d3c18187830a8a1d3c175874499b710546cb4a9d8972131a3c1ccdb1b321e2426384b90f062a743c583ef18a314046284cdb9b3236e466d878a9b730fbc16c81c6953b36643c48a9d0ec1314e2808c52863b13ec18e477f8a0e1dfa6cccd530f162a5c3b04d5387de36ea158c39705612c3e2588259161d2bd62a18af4937726ec4ab84bd12b126ee25b84b912a9020e02c8045010626ea10ec0630439353e20b80d885770aec1de4d33810213a40274cef805e040216fc2e705bd30c66cc845696130ccc1d84b078a7636b2582c3db19310d3e00a801919de157c1a74b03807e0dd2580c2bf0cc920ce02f883295ff0b3457ec4110196054427a83a1074636e22e7c2710b9e34ca57dc4ad16bd27e615d8c5e81fb03f44fc8afb092a123c4a44afb93f2254422689f91a9d2a961668d5c924312ac2a08c30923f247c49041ab895a06ac5524153822a13cc0a942b9868627920abc2710572031c0ab42df83ea0b7a019c03d0066041a57cc1a9166d2466210891895ef108448d4af584ba0c4a55dc78309161e22404c29d078e14e23d7c3290fbd1bb66a981008c23125422d45fd8a52149c0398388847b360c29a41598a52051a07ec5fd0c2227b446c400396022bfc5828b0700061bb455d8b0908d608e40ac823c80072bec5838809000611b4584400390122c2412186ed157603f457f8363000503f63768abb01fa02243d740fd95fe022457b8af507922c0c07e8afc8b9b0d8c2e6428b829e0a2a404c80915f105660ac814f15ea1ebe3d78af68ddb2bfc58283c5079a1bb2404c1db15f91ebe0728afc8ddb2bd40758b02853312b412d8298833f067c37647ad94c2223a3cdc79b0f5a0bd4404479b85de0bac3cd479d8f5e0bbc175879c8ad715ac0f947ab8f560bd44034aa390e61a7c0588752947b2adc54f84731479290601f80d2946b28d4236846f154528d6520846b146936fe19885ca9b7b0bac17787989af30bbc6bc4dbb8a7617d26dccd2d02ad36de0088019069d36d612f81f29b670bac5744db1839e07c26d7c2e90c79144e15c82710a250b6e0ca82da9b5b096c2694c37896630da6d5c2eb0a9536a621e84989b4f10f425a849983f2128a122c01d09322cd4122856496230c4407182a8937326e45884da5974605a26d1c4a909a5281e2748a069b430bd429c4d9f8a0a073c6cec47f09e60aaa2afc4af0abd2bb60e7825b15d9277625685708ae7105c1a089dd0ae5366e1d2813a81f312c41a380f88de7111c0d38572853306a411540ad84d602b4141417f8de60a620bcc17902fe0a026ccc4d70501365e0b8843488c70e1c2314d2b82e634aa6cac6c30162240a6c9c8a9092222ba085c16d021536460ca898a93c7091c4f143c389fa0f0a1abc01106ad363e0db84809adb06b46b3c4b102d1356e20b834101b1299e2468a6696c309a41414b5f89fa1474205853096170fac074402f805e01da405c03900ed141e2588506833f202c0cf8b0a967b12bc08b4b3b8832026259bc2b70779202e0958b0a8f5f202c17a87ae966b020c0284b138a7a0fa46284b0d961a04a40928b12961b2c340958b6096232c4457f4127966a049c59d4b11967a049c59b4b0b96220494585419f82522d7a034c027042a067c034429386420a4a00bc00f002e0d32694c3870809347e35384930d9933ae254858499cf0b4c12c831319b3149c1154c87895a08aa5e0c0cb011d2d8e16781b101021b0627484f319b201f2344c2cd0d111a766b5801b016e0242344c4a90362322c61c816902ae0c9401f80b7003519ee28e840f0ae1173e27f85ce8ce309c468f40b58d3a19ec5b180b50d8619c434486c08ce30b5412f86711a111a2635f84b905821a2429b82f50d2519c60c180fb03e502d65b186bf0ce2))) (q (ReplayFast.packedGroup 6 0x47627f80cf0a82044440e87c711ae062413682f5073222ec28e89c50c7a1c1a088c0cf022204742a685230cb61a3c34c81591b86062c3ac8c0d13861bea34cc2f5117a2b2c0ac88b48d1f205c40a818b0e7e30343718afb102637e4565465b822215642a64523819e148c088811d0a9a1a940c5867713863034337454d823a033c08885230a1e31d42a6826d05ea20222a6c81116ba05cc52a8d4d0e7d0eae0b9854c823b033c08887bf0f220eac0c58735138637ea088c523019e35e442b8c3b023a143c3478c250cb60c140b28a53021a04444f588b28cb71a8c32d84290a711a3e400868f18aa205208ecc3b1af2143c1e98cef1ac61a642088541086a04746e188589ac710442a083d316532ca432d4cef882215044008c8196520c1261dcd790f221a143d18c3b18aa1ef261dc50f07a615042088b2b94562ca60ae843490af033c2878857114d289e61d86a090af35e442b83d3060a05742a08303048e10d429784d28a47148c69c80ce901705bc20389c51242202a291cd79144e148c28783d3018a163457fc5390ad7108c2b54a2799da148e06784150a82143c1e98cee875714543dc40cf8756033c3e3881d0a461ab46e188b99176056617a8159062d148e06783ab103a1f1c29188bb1b121ba2291c0cf103a1f1c1eec2f515d1056608689ea819f0eac06781590a1a2cec70183dd15d6289c2488dc3190222e21eec50d1676380c0ac80cf07561d743528dc3190222d20acc50d1676380c1d581591bd6124417a8d8915d222e20acc50d01fa0eac287815907ba22f20acc3d3018a05bc1f381891bca139c27883a102b200ec23f81cd1ac5033e1d5818b0a46381428680cf07562cac2488b290a1e0f4c32d8aff1b992cae2918e0505ea0eac28783d31656032c2c64b2b916a14e457f841f1179148e59587be819f0eac06784190a4615240a8439984da23341cc88b08f5315143d44b2b96561432702cb3b0a190eae1d588d90f8e207417a854b11ad0eae2868d9307b214346c98b3b1c0a0eac7014e059c060bd4465854b1571278e25b89e287330e6426d843b11ad380e59587be98e310540b7814118e2041263acc750d4135e66bc87a31af20bd440046398c720822700c39f081634ba6ffc75f1bfb30343804dfb8d961b726fcc2e700f50ff61b7839d02220ff26fbc98b103937d618487a29be7318c3ad4df198c622fa6f7c3eb15fd062e065818a815302a415cc2b90035089e0a3803b044d37b62f38ab89bd712446f4cc631185379e1ee875a99eb262c67a876499f733ec6154b3b967620726dfc4f1174133d60cc870699df05bc21a4c838b0222f263ac3d90d5904264f7810897c7318c37e450b816231821d5c39704da0eac2854b5d9aea20725a9c10d03ea137a5a8c19918612cee40b8491103508be2598071045d278e4f184c896571f1424887c69653218c2488864963330743db4b07895a2c1a533c8b11a7e23324fec67703321a924f2c37d114102ee06680ba934b10f453341b7836e12c46b8482185961e3e2a2878e85431514150481f88422f8a349c4bd1a2d162e205858a8d172c4c1f484e713f90f261e48b528ce701c42598230875731d41d545a1819e2cec27a80908b370fac2cd4511895a19ca241c3cd16b906d61e48b508317168424182751a5a14441f581b505a6317c0c586930d16207c24884970f7e1e2445e481f903e1fcc3c48936903f12543e2878911851a2e0c582d318be14441f683eb0d2606d43458695103e124c3c487fe903f14441f6881f0f8d1a56462849312891a4e1698c5f03751a2e0da82d312c614441f68483035e168427a8abb0d260fac345418b85a6258c24181af0b4213d455d86930a220fb41f581b50d2a062c345c93911ce1c9c36485cb0652026420587231249062e2d084f51576120c0d782d312c61a4c28883ed18be062c37087c90d1636fc3e3418b836a14441f684830b4213d455d83eb032a207c0c5878911c5207e28883ed07d606d4374c78911891a5664185118196168427a8151082e0f9c1658c5f072606ee17e8c40836b15642d084e912be13d40658483059606d40dd8099167627942058963036206bc03c8511108e20744118697106e1bbc198841d00c62ca2288c0cb090606c42d084f50376026420580df07a606d464c88130a2220ba0ddc2cb0196258c06584830082168413a8de70376006c065848300820ca42d084f515760cfc41086930dd2172c34a41bb8196120c0208329036a1684274895f04ea13d46f381bb0dde006c55d86931046172c34b41bb87ba032c24185a10376142c2438c6910311a4e06582cb18be106467a816d028e184604f8cee83770ca40ca8610836b032c2d084e912be120c0ca82751bce21040da8041102a006c19f8839092a0ca422d41b58596168427a80cb04ea120c274895f108220540da801b1576207c0ca81bb134a20e4198861083770b2c06584830b4213d4274895f108220540da8dd904ea2cec349852f00362aec40f86e700f2018c0dd834b107106ee24a8331165506d615c81bb036a010401c881f10721b9c59d83310d26018c58c4de784e616824ecc4af13b11e2e281878a9bcb10640744de3896a131a5dbcc0b180212745db4de1895214ec1f685989bbf0f741ec870c995f214c249881c957332bc4a78ab912b1377627e88a71561) (q (ReplayFast.packedGroup 6 0x1ef207bca970a2a029c28480cf01ee0e040d8897687030e0428a889d01ed0e0654b8509014e145407b8419019e110c6f9850f07a6308c63f80c51bca0d1c46540f78a2a19dc6f7867701ee2a5c2848515014e033c66283810a1e0f4c14f80cb0b1a0bbc57f497792ee32d207bc51515862a5c0538509019e331416980f69587145454b80a70a12033c2bf8677952e2b0c28a8aeb014e1424067850f07a619dc20881088cef2a5c28a8411014e14240678cc5065219dc28a8a97014e1424067834708862ca2561caeb0a1e2cac54b819515852cae54b8515014e14240678443196a12041a3852f1bce2ca64658c7e95d7145454b80a70a12033c66283818f861b7434287b700c60e042e5836f06521eec2c5839f08160524055810d025d16762ce858c95870c246f94aa5814e27d6284811091a312cc1bb48cb89ce33ea44ec3eb018a232c6f246a183622a922bfc1150afe319c19f8273017d18460d88bc081ef1064062816d028e18440a0409988c601d404c80f71a9d14563c285070f0a23440d88aa511a2145454b87850886342c0d88481095e227419486a10df1234628a8a97014e1ee43ab8ba30a2a2a5c37c8757014e1ee41328785196a1204194852f095e27d44688ac3050602ac46548d191a2143a4fac3290eae1be44fa8ac30a1e0f4c59a4ac3913a1a862e586a093eb227428782830b960e1451380ab00c231da468c50919c60f046728d6f13aa2d72465c16f1986101a422ca3706121a12405c409023d1e160538509152e033a388c4ff1a1e030c55284ef10151c163d2884488f727a423d459b81e203dc18a455f9096123c40d40d1888604dc23f81d101a11536247848b0e09152637c848f0e21111e19e8cac874712bc2af40d1867e0342161c2c309163372161c763091e1e1208ac1b1119504262a6811501b1029e0848ac3014e333c245849713ea2af42a888b6817b043430d403d883212bc4ec8b3d017a00f208ac3a1074628e2084c5491586029c1618109091e235425e8115068e0cfc6328bdf118611bc5c981cb133d04562a48109091e235425e8ac3014e04540d981a5185631942cd88c2821315240848a9711a1045608a811709e21114223852f18ae0262561c5151586125c245810911552b0e2a481090a2a243424788ae94eb0af412c82a0933712c44cd4a398366069400d499f98561d522a6c115022e13c42a648cb822a054c2228447017d0346221834701a11d5662b83e68cef1b543aa85cb0ced00f61a584fb026e13c427584e5007915261c7854891731d0c175874c8a93029c2548c8b0a1202541618ceb11720d2c0be8c570036036c2a48175020922e62848cec8b0322fc2c088aa90b30f94674422d975a08b242bc34b026e13c42238dd69027006c2aa833d1369157e08b833d0abd196e1a5834113b204dc2238c568213333c053c8591026196c053851102120fac42b84110a8222e42478b2b102d22e654b88c6916b15040c4485982121444053865b1026125424384110a820fac42f8c8105d62062409c81310b2123c28a88a890b3144440988c71542241242bc889091e2172409c511090e1254404c51511551bee24a8a388cb7196c63186fb091e22f23acc165084210ba37dc65b0a22318c499465b8a22121c24a8df08b9f102429840a7821234ac2e7810904be150c2c282bd063214bc173816d014e053432d853904de1ba621189168cb7125457f45cf857a3104084459d873e102c04ec11f013a0522068c4fd185635a205fc0d1017d03a620b80e902a2036419d8c5681d3105c1d08c2b18ae0d0c074444b889613c42248c5702a100f601e80988a23073c23e44918586367a084c50901fa124408485090586073c282827915d6055c4f48d848923144408484910b9e12540e78505058609e42ce88af1b7e0f9c06489e9174114462e78109092a196c37d85108cb704242488ac28b9f042424384910b9e318c49e45cf8212124424a88c3039e0b0c37440bf817e006a084c8091026173c24b87590a121a9459d8109116a0abe1ce8423133d04263ac865b039e14745cf8559055e04246c945cf892e1d6432d885d0b9e22d42118663102d173e20481cf173e14141618279023d0abe28281cf058609e427f81570b9d09e613c82ae8eb31d64409c50901f91d663ac8809952e232a3acc65b092e145445486fb9b7e1dfa374c50504de0b9c6ce465b98c6196a34cc0db0035055e0d781568cb722f424b89368a9b14bc06c452385a61ea2288c5151b25033e06781110f8e207408e85230dd220742ac86ad1162144452a87648a23370c45d84090a3a150c2884523819e047408887c7103a0bd429188c50a9a2b2c45c454d919a15343b282f5159622ec28e840f19ea150c256825d0a62196c347cd910ce5196e45888cd1a7e0d241698a748a9b150c17a8acb1176147420785118a22235c3d287068a47033c695811c82b30bd4565411d82220474462881d0f121f1a08ec1110f8e04743b28159019e150440e826d0a460fac208886516521f1a291c6ad073328ec458415982220474432881d0f8e1d941368283015635440868dd2823b0444067854110ca20743e382f5023a0f4c0ac86ad1b8622ec2048c8082b3150440e88650f8e0bd420a8c80823b044446680cf103a1f1c08e86ad1b860e6445d815911610e661c88d3f1895) (ReplayFast.packedGroup 6 0x1f460e981f086b325cc1ac47cf884624923c2c3cd17bd1dae2108bda8e1f1f0424287be8df3209c0fc870e82231be441082e7069604442a588d882232084663817305961ea41a586d3122a04441cb83d7109d1d8607e8bec8e2707e438a434b85961ea42a2857507de34cc0f1834a8df30b2c37c871307e2229c25b8be68e27236466a89448df30b2c0c1853f18261be237dc42315ed1be629f82cb0df213a404882fd0b351be629f82cb00f91bb663089128d9b235c1eb8912833f067c45683d51181067e1eb83db11fd044604781110a9e067a350c26f11811a4e2668493091a251a33ec0ef0cf91a2613789408cef0ccc339ca4b08a915ce2b98341082e12bc1c480391bb21bcc039406d818a01b232dcd291a6207da308c0751329161e194838485db15cc1a086f30372376214ec2cd0b0d035e17680d7053901b60b78415028e01b42e3877f07d626646f2402f882a05bc3bf80c507d6051c0a08de5013e0d1c1a08103185615f401745978cb204b42f545818a0e06b42588b6d045515fe3b086728abf07e4349454d929a27444a34549895230e228ac341167912ee2068d9a888f111422342a38546348a1d0c3a11575122e0258832869f00441a7420380be080a243cddf179d062e1648611031510c6105822e880309840f941bb859a06ea1bac4ff160634941ba408780b2021a1d4c3a90fa902fe05f8d2d011d0f661668d6b07b10f8e07b850c86170f8c20d830a87c70b4c0b686ec861705b403b830a87b31a7400a8d4a8753244438987a510550e0e112807686970b340b980048587096429142b189ce34d4615427f88421ba20d5c06d035508b6256822d13ad06de41387cf120e1c3c4ea886a82a7108c48c411584be0c8a088c4010b2e0242084ccc1028d02ee08481af034602ea084c081011e03346b540bb817635ac04840f78a1203dc084811101fa06dc07b81110212142407e86a10222054c245854d0222045407b88d50a2a09fc43189d50a9109fe08a810901ee142408880fd18ce15fc27986771a1a12ea0a9c0f7022a04441d4850901fa0424467870104fe22840d88bbb0b960dbc19488b71872342c0a9852f09e2027213fc115022203dc084850901fa06c459e83411011045607b81110a1203f40848115036f0b340db411581ee0444084850901fa1a8424b8111091e03dc395850901fa04243668115127a2a846f7890c822b125c247827f11d610c42e5890d0652045213fc497091e06c459e834115422432088c10904fe0444552417d853206a412d8c27059a07aa088c17d022237bc084417d822204242c084a9069605f46b5868882230424088827f83623564279868882230444247849501ee241447283e5056104461c884ab0b0204240c38c8b102609d4344410981ee0444161827f152e029c28480cf021212c40d6811706820ca46b684f10a2a0e0c2458c630abe230a1c1c8cf114231fc20589e506de22da084c27f021222741f1410984fe0f8c20880f7152e044416185150212122c1c188d4821309fc1f1841107b22a5c07b811107520b0c28a80a70a12033c46787011142143c63f83d3073e042437d88b687c72a5c07b81111be2122c6f443d9952e029c28480cf04fe0e06257865a8223044454b827f01ee1d7c243875d02fa12a46458c2b06961d540888a971be5044654b80a70a1204441c0438384ca22441ca8c7e87030e04358878487031e1413f838308220e0463f84f1061206546ac4383952e0e0c63188c087072a5c1f1838104ca09fc1ec850f050622441e980ab072a0c242c680df06521be45f1876b070618023b5c36f18c622ca37ccc63113d0e0613f878509520d2c0be8c8b18561d540538a9707010f8e1f1878487b32a5c13f80f7014e1f0446787010d4e09941ec84a90df2228428783d3050602ac2c688b710ae1bee1b7832917711be605380f7152e0f8c1ec403d868200f22c0c0f712ba1bea2afc41118fd0f8e254865b04ff03dc053850904fe157c1f180cf0586145433b81ad0b020ea421b824704b21be424588d510c629cc4e746f981ee14542bd885e886f12c421b458181ee295428a43e38abe0f8c05385090223025408843e384fe157c07b83e31156121c35888a887c709fc2c083e28d6312b46e045818a8212b46d643e384fe12b42af80f70b02121c12d83e31905157e13f80f7092a125c247855f1292243425881ad07ca045c1948c4b1219157e13f80f70d622a842af46b1895a123c24a8aa11b8224122afc4ad091e1254482825b035a10de339823100da08ea1f1ca29035a36621ecc7c11bfe231a1e0c32f156909fe1e083e30a1e09fc1ec875684ff0f4c07b827f0a2a1524132867714760ea459a84370916153446a88cb10c510de46787011196217a1d4c6a709161aaa13fc0a70a12044404a827f0df220443dc87a5115909fe422819519ee3564194843713e20ea413f84da8a93157c24588188a2b029c3e0848b0f890f8e1e080f7014e125c247850f07ca0d943b5854910521f44486890b072223742e586b1119634e443643c181ee029c28485150222143c6b789c919c62d741e088591196339469c867715160f8c24588be919709946d748598a1227240538ce304ca289c2c0863d1476122c17488af19d6339233bc8ab091622ba28ac0f7091e216428740f781ee141c3c2438198c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c22040c0790352169413984d10c220e4a03dc583065e242203cc091011e171403d808f01220e440008091036e0a841a4811d00020f8c6af84d100f202440db82f70b062fd459083d900320c6c1048bb1010206542f3873111de018c36840a58bce05ca040c3e300b2357c17b827d01022dfc1318451004e084c0bd80a50bee06742ca84db07360722047c4d104ea023c0d8833d07b1023e04885c500020f8c0488d5f017e06dc1f18d5f023a023c0ca83270b46244a193c6b7144a124c1d4408f811e02040558263014a0ccc1d784d508aa2ae4657863d037509d6000827516c606c404084e907c6357c4f989bb0a6d09d604885c5000209d4150c79b07c602fa13ac091000209d415081c707c626ec6af853685a3357c1f2811e854309d42688079012206dc00081c307c6357c17b811d0692160c59082a1032a0a8e6f6845a85432a1427f808f01022dfc05584f504c613a431c80a517620ebc10984d50376115213ac091036e00041e983ef023a0f8c2c181731322124c65781bb113627543ff41b787d62bf208fc7a705d60bbc3ca40918002024408f8b63064e09d416e8c5b09560f4c27184e90a0215c42b38081081a02ac0ca82a118c206da150c2a11af22bfa150c35905a109d6000811f16c60eb40e182a30f360ef4048811f16c60a8c14b80010f36134419383ad03860bdc13a81a3188e0b2415081b707c23014215841f123d0a8e08f84d100020c9c1d681c3089235e413a81950546179c19485fd187911262688001023e0c9c5b183ad038609d40ca81a305921122268c1af0c550ef6463864311910eb608f8b63075a0a5c000832707a60bdc1de81a3035e311c16482a104fe10aa1d6c11f00020c9c1d68b6305ee0ef40ca81a3035e0b242248d790ad6044460444499a261e7426843bd823e0eb4047808101ea09cc2cd43ad875a068c0d7869d08922a1a1d6c001011e03d42004327823e0e4c1de809116c6316c27284e7035e068c1a483270d390b4668983ad05a20ccc22c459b83a607ba1dec11f010213a462d839284eb0204274805282e7351448940bf908e1fd44a7826d017d047e13a81af0362068c0ca8001012204741f18d5f023e05cc164c4bb0d3905ce0b9818b144a240c3eb88f902b220b208fc275034608241f180011abe02440d8811d05ee0d2408f88a717e22ed42cd8583065e1be213ac275010209cc2798263011e031c05b80ab0002024417b82c91ab204741f18d5f041202941de834b02e602fc584848719c60f843d28840877b0d2403c832f16fe2c845f883bd17610cbe197833311cd160e198833311bd0b26040827304c6023c06380b701220f8c1648393067a1a72164c0011abe047416480a507260d2c0b9899303150ef6109848684eb0204131808f0156000404883d307c6357c63080a482531e944a7411f81220fc205fc8470c7a1c9a052c3bd0e29024600082f701962f0404881a309ea13a413a83e30b06357c05f83a1023e303c0528d8316d22d14592812915d21aea2c1c3ed02a214a4027411f8816047a03dc1b100f5134629c84570872054a1d6c4d508720eb4168445788ae0b2c29c445d84b612b459c43f5884224fa1dec9130c7a20b21d8c51d0b9d0dd66af89bb17a50d663ce85b90f3a12243cd434b8976006a165c2cb0df50d16137871e85a323f456588f2859710840a984850dd10b26399895910a61e943ff42a793ce08a2151c8cf1486235214bc2970e490a863f28839126a172438e42978fe61c144a641bb8e4e124c399418b8d9224944238dc30fe905ce33387fc821705cc3fe4105868a25cc4e683588003042c2c182c90216000408282a103c63572082c0010316030c1648001163a024413a816d01ba0412085c001021614fc0dd410b821600040c585450375062e0c583f08217042c0004193840e064a085c0c302150a2620c841b069106ee0b680c3054500060c5800082e71b444288dc3125d04465398a5e81e303c4236846f17bd03c65c4846b172501ee2548d7080030444165800106960b2c2a181e30cfa0c4c62f82fc80030b2c0888db5022205cc165828918ce34ac03d8d4d04be068c0ae80f103e200041fa88a703761f44153881306ea03dc1a2880883770b2c12f8db1037505ce1658543012213a416882a302e60fc414b42a385960a8c18a434b811e03bc2ab429798be117212bcb77162e084c5c1408b8116095c2da829682230d2c08882cb0b06134434487a903c602040478275015603d45f283bd15720e8c46b859b076113461a58583059604440cf83f109a2311404780ef0d2635c4293831903ba0ef45038be512b2235c24689548d270b2c088834b033e160c1f8881889a304441a58583036213444a789130b46235a2cdc913065e23ba2c1c2cb03061fa407a858286970b24088859b069620840b982a301561a4c344cb330d99166e1648111033e166c344808f01561a4e1f186ec8d1304440cf859b07e206c455c88128b370b24088853f03061fa44b282c116c613a404085670346166c3e882e7048e1a84349868890332ae45f2445d88ba041a333c6d110a2199c49743b18762244a409c2c917c90ef616584d1011e0ef407a80f70a122f9445382fd1041134616580f70a12078c3d48dda867b12bc19e84d082230f8c08845538a0a154a404ca6511890a8e04882a30201) (q (ReplayFast.packedGroup 6 0x230a1d5c57b10c50ea62f988d2822b04540c180fb1a110e962808d04859b140463c42b3878a0f345ad427b85b20b320dcc86505d62072090c1210e91069e0dc81a7003508d627284f3056609ea0e0cb9b078e2d2203dc23503810106020807a87470b4c2d843a189d635b2003c2f7000d0e6e062816f080d0e261f6868109ce014a1c1cb4f07910dd600a800f03790dce3d68ae881f313c407c8c2a86e307d466f436f88220fac4cf8c2b067e03621acc415018a0d04585403980e6003c01c83a2869714dc17386530755061e2548c8b030e111c00d433d891a2a72197c50319990c9e48780b10d9d0c6e3d789908633108453284710a7102761f6878b0a520e7c2c6851b01390c561c48392861b149c18c430b940e30d206fc373069a037a168c3e11895089611281ee859f0fb462e42cd87da070a165c99108b625fc36c81990e510ae6469893f160a24aa0e8c3ed158903262828b651afe0ab40e8869880df147427e839f097609dc62b82b8808701bc064834300850b2635b86d883d308ac64e81e885772b740b98b1e856f0bf418a42a984b206c616981b0854f07dc3a78a12853b2ff42398b9885333034378429787d6167213cc2e7159509c621c8d3684c70b6405d422d85a60c2a054c3a10151086e12e822c83b313e46ee4097872e025a0e5c2bf036305b418c41af897a36a20d4c2bd15e9068e20c8cd0832715f4105418b857e2c420bfc2590b0105ce0bf837082af35e41a9879c820f037408341278a820ec2066c84107aa20b2065c039070502de2498676804f009c00080b6818f09e423d40b7835209c40e782f90aa501ee01d8d8c804f009c1678b6300f606a43388c1d0a06263c15d80ab019a068c093805307a6031c05b8c61039102de5f682cb17d501ee0138b6300f613fc0d48af904e2140c05b80cb02ae304c28f8b030bf902de01389f90351009e01380b6818f37446ab40b7865e062c0d482b7052e01ec18d80ab016e068c0d78391114e0b240b981d9043502de18d80ab065e062c0d48af904e20adc14b807b0362229c0b9821b016e031c0ec834b03960a64272819283b331840ec41b1872201ea0c5c297000206a457c833d032a06c44dd818b061a2134423865d10a5086e35985bd0d85076647c8723120505ce41685bd108101ee03d8027859a18fc01341278a061e0a052c1d9055101ee166802700f605cc168833d034606bc0528529182502966e8809c80f70a5c0b982cd004e2be40ab81270a260c6c05b833d032a068c03d8dd1101501ee03d88a7014a086a093c173059a009c13880cb053a049a0b9c2cd004e05cc60e8575072505ce166802715f20a5c19e81b1064e098c0b982a709121b3c47685cb0e590cf61668b37004d0cbe065831a864f098c153833111da23bc2448c58854f06dc153431b859a0b4662f802680f701ec53342a7957a22ea10dc8e70d921c9c10d80938126253a093c39f0816365c2c54003961a049c00142a185d21bba0c5c89b111e062c44a429984e20aac00082f8852f06a4053c0a70a1909d625c8cfe84e736f43d54263929e239c4a58be1124906de46b84bd11a506a61668026833b235c451836f1175062e44c8d3d0de905f664e847c823b2e7c0a8410b9916166a061c3e31abd02ee1f682dc80f301ec03c848f0781024e42381f90e4d02460498d791b9e1e72040c0dd0201009e01380810e22009c05d802704ea0244040802701860fbc6384091833a00041f182f706e9020601380bb010202442d2829919b605f2048c001004e02040488095023a0f8c6af82f703520ca40c5810b04c635944c081b684c7302c24481b71099087e6058bff06c62b9a0d4c019041200041f182f70b421524048811d1abe042c45383f117e206a45da41b78e5a25543d287fa83530ccc131417392fe26444aa4081803200040138393033a06a42238081065206dc0b9821f022209cc249848912a61cac42587a50ff106de3ce879b036e12246bc40818726009c00c81a9088e0674000808105420a9c10fc21f052d0a9e0008393004e0bdc040819d088e09d41538c0717e6114c2278456854f1bec52181528543111c17b8c0b04ea0b2c6044275874a355a0b9c2f717a5020601385a10726111c0ce800107c6357c3ce879b023e10e4040839718c205cc26d427388b606546ae426392261c4c416421f896e222c2a687f0839329ac53e41a9835210c20dbc79b12fe1e720cec027031731a42d34173815627fa094c46d08d62e5a089c51d134d02061e9808100a5042e42387f502521c9a05fc48917a1024662d808189d216a203cc48f092a241203acc211179009e03c85a509e635b403c85a509d2009c02980790b4a01d403c8c690b4901d61398963035203d42cd402780f206a45e084ff01021694277802709a20f6425d800107c6062c6af8963015601d408e408f896e245203ac921021601d41998b1480eb152c48a402780f206a422e807912c602ac0d48bc100020bdc1a4811d011e0f8c03d802701fa26ec60a40278b4a09cc27484ef09ea06a426884ff04fa11a403a802716fd01d604882a6804f083403a820b16422ec4013817b033a165410f8c930aba044c1b88b9503ba2b82048c40503e5020603c85a5010200042688273059206a45e0896301560bdc08e808f07c60fc44538d831805023e3cd811f05a2) (ReplayFast.packedGroup 6 0x210411d850e84a709ec1318252847708ec42083d3016e36ec129c253107d08ee1ef8814817f205405f8a97108102fe40a8839017e08ec1638c11107e124c13d81c3004a0f4c33b423b9072205405f8c1d107e350441d40bf816e20ec16c80bf05ba16ac41f827304ad02fe11d827305ee02fc40a425785ee12145e84255847616aa0c0c5010a7601f42548180816f140405b8c79107d02de66b83d307da009440a8255016e20e212accd707da009440a82d91092149c6144253902a0cf441d423f8d62096c21b423b87da00043a182d7058225943cc883b004a0e5c146843d107908de29f8272845f0bac44d42018402347c36242018912123436341eb8dc20a8437a416b9312051654f835d1529050e2808b12822b009c3b240f196b205a2044c6ef05d61bd2042c0f114dd019627d899a80a30b9c3a2404581621af2015c41b00e2051411740198032004c0de4025804a01140158868808b019401280510e1a01143e68c1d1202022460985070a4e021447d4089804a01143e68c1d12020b1403288fd09722fb2022c11511fa022401282d900a21c34022807c822b009428082d9141a316c48080510e1a141c47d80650a4e0212044c0250a762744480408593c623fa032c08510d201941758824810b0094015c0510e1a00ac1e440658a6e0094028870d160e1a0c4804051804a019443482c10f9a23fc0288901096e14dc17a882480a301944348051004a01fe16a8a0902290196012807f120214ec013876900ca1f34184857b0332091c6d188fa80ff0934032857b0f99019647f8025183a20940fc8901049a009c3b4889719be23ec66788fc80a3307401240458056140c3e6886913a22c1c480402b95de270c1738a43120100961f18902804730c4164401f97120fd400f8b6f01ce112200fc0250046101459f801f170e00ac5c58b8f029e017c56780891085008e0118acf004b2e241ec8b8e8047007c5c38b8900fe008c0788b90803f2e3c227801f004a2b3c0328b90804b2e240758b8d080e007e11d8025171a11240a18b8b171e053c2028b3f008a007c04480510ab615846468253051608dc0b58b9317120c84149841d097e0a3a012c23b171e053c2028b3f07a610a411f8acf006a00940b58085162e0e1c0f540258b1e15a40128387080a2cfc5c7814f047610a411f8acf006a0f4c0f5c255172207ac30c8967194a03c4467402584762c5c1008405167e117c11d8024847f007c6a48591138108ee2028b3f024604ac228420187ca2e420a1c0eb159d01ae1a7820480cb0d8c5c4402580ca00945c8406596ee08545c2806104ae2e4c202806b099e0e4403281ef116a00d411d834880d708340c18261028612dc354402587ca01840128257041a081a032c20d004e32f44fe4025880a2cfc01283e516ee2e4c0328b8500d6096c100823f040e2e0a035c405167e00941c98b8901e20de45c5829308c201aa100cb77080a2cfc012825b0cde081c5c18289089a259c1004289945a28bc14483ba80cb085411c84c500c90f962028b3f004a116c56781e3170a2e4c11c84c507ca019222dc9c70ab632345c98b8b17120c842e644578a7621221ecc3c5079a0f645c6445188c62c5a227cb47079a2e221fac3f5171911265468b46880b2e245c78405079a03845a34431842a05ca202c4051719101e1af8b90880b2e241fac3c5171d0f961068211042a2e0c6238b7687b303ac5a343c9941223f20a2cb5302890ba61748228878301c425881ad0afa36321d8c533085d0eb62088b0a835306a442642b993160654181836d048e07d46434229955a2aa42e341a9875a262c0d4889505d60db40ca83c1048e07d4107872d057208a41178061045623b4258894b07622fec48743c1835216b444a43b18352225417582b908320c9e515815d054d0b862d682470d1d0ae636781a90cb622520d4c1a9138626ec29a82b90a8a0fd215cc1a90782286a0d4c72d03521fec4aa87a5109906a615c82e10e5a14a442681a90c7e1e1c133816d050602ac0a0810d0c362552170c2b90a5221340d4863f0f0e099c0b682590d1a2d2c08682e705c10ae60d48b01057206a40c4890f11a633cc1c588ec85bf0af42d842b985ce09bc49f41a98352213401381f70f0d06a642681a9004e1e1c16f872d0572156419342b991da099c36782830b9602ac19383290b160ae216fc84d004e1e1c13381a907620afc10d82df15e90ec60138787109a099c0d48283064e15641c941a9909a255401383c90f0e06a41ec872d03f20ec415e8bae87b30f240138787109a0ec44c5819519cd06a64dd83d903521cb21ecc84d13160664675894a87930e341e0c9bb16ad0ec642681f5077a1e1c53483b112ae06a410343b1877a0ec43c343bd991e2b621d8c955096e213436782671476243c157892b052e0fd429a43af949e128a1d6c0270f0d0e0e5f58785169906d61c181b487570eac3af84850eb90eae249848d0ef90c4e1f187fe849708e40a7824b061d060e189818301ee2362189c1830a1a23620c1c18306260b9c1d58863000214fc58082cf0ec61aac45780b103ee206a1d5c31305d6206a189c1830aea0eaa0c1c7c50306091c189886305b226ac1d78c3d07de0eb21d7c53d075b1084461431385b214fc18987a905ce0eae13788c283071f141d5853f05b2060c1e983ef0632))) (q (ReplayFast.packedGroup 6 0x1962155c00707320f7c09685eb13ba32e41dd42058732001c1ef83c30c5a164c317853b13ba12b45af84090c4a32e431441398732001c1ef83c300be017420684d9027218b42b6862e82730e64206800707be12cc55384d90272164c2f4818f825a195209cc597000f001c1be834f000f0f0c6dc80070a060d4402f805d02720b9c1628ba7031a0aac0c7820482730be402f82c71795001e1a8805b00be016400382f707b20b8c2f6860705de2d9c591813907ca187c126826117890f9602f805d0a761cbc30b84670c390b8e17183d980b6184c529860886a30d4402c805f05f22c8c02f8059166214cc597435187b212b433d83510c52016c02e83e485c7016c02e82e286a3016c02e83510c4e0b8c30a43d980e2127c1ec43e585c602da1ecc05f00ba17fa1e1c3c311d20f621efcc890c810f6633583c3071e164c336421980b2017410c43c387b20f0c1a88cd50c610f661e183c980b6017c1ff86468787016c02c839909f214fc2d5802705ae0a2c1f680250936044c57843bb881e102c2ef42d78b560f4c29f82d706310ea6013849a8733009c1a7860486fb009c302434f8c76188a1a5c15317d10cf609685d6866f07fc3b2431580e20c520f2c543078502960f280a486572efc5e4830116e10a8e151801685eb12142448182859f009c11d4277804e0a2a064c419085e10ac0ae83d3028e3794030858680df109c261806f06f20e4a04ec48b06f901be669806f013a0caa037c06f18c6334c157892e813b334c03782cf0a02257c52e82af10f501be16782f518c6108425d85390a6a1e2417382eb096e0cdc0378a09013a1ec2037c39f09fa14743fe889900de0afc13b800f019203a219bc4210a6a12dc195cc63065632e4489432b884214d425b853905d60b3c65c8a0910dd0b3e52e832b1362318c0d484c3084214d43c484b70fee0b3c38c432b8986108429a8cb903910c860138748824b284c09281f685eb0bd452e832a85eb0bd450483208657335442a432198c610844de88a285eb33544d888a085db29c449d42a3802a03a40d042a18606262c1238195175208aa125c2ef0af60c1412882ec846f14f411b423b87c61e3211ac44d0545034628280d084670b5c11d41ff828600ec03a40db90ca0934383403b83fe060c1258c130582149c01d85c3130e045c088819513160bd201dc1ff03a2304c2938c8b158a0f4c16082c506520a842408169041604445be8baf04663634115803b0aaa036c17c82348467060c17a823303f2083c2d6886085eb200465b86e2854306544c58a031021092e12580a703fe207415086ad082a2074133828305ea02ac258816f02821c1c05e88d685eb060c4c58195090206a41d48d5506962192150c267073207dc055896b049f0abc45d424b83fe060c1f188d7047f12dc63288c484671bc46aa870083ff307404a8ceb07c6207435681558cb621920a1c0750286060c0aa8d6d09d607fa0aac7c302aa1e420ffc23f07c61f1a0aac6dd04ce18f46758d78828701d415081430f8612dc2db8c650f79050e306860b0d0a092c3db80ad0f8612dc0a187b901622cb41d78b6106520cdc195854b0a6a170c0ff84cb02b61b74127823282870a843e1824b0f6e050c2a887ba82872f840aa87c102861ef2150c2a101ee1f1a150ccf10f85092e342824b0f72276451f8514849702c451b89f1032a0ca459e41b193e20ca465d828680eb0a841dd807510ba00042a1875d069e0b043df8265050627bc12f81b080eb01d417a87be80eb26ac190812300ea109c177833d0dfe18d431b824a86430eec45486a514aa0c821ddc2a104c60d3a19ec33d069f0f8c466433d960e0a8217ac2a1183a0cf2150c2a110ba0bd43df834f058223321a7c2f5014e1efa19ec0a711990bd619e88a905ea0a544fa88cd05422174000875d04ca28ec35284210b6e22f217ac2a110ba00043ae826505ea1a9419e8a3b11510cf6150885d052a27d4466818307da314c2ac88c7136222f217ac2f5117a0a8442e829513ea233429c82e705aa158a17ac2a110ba0a544fa88cd08560f5469088a885430a843df82ef030618dc181830504a2009c4e882ed0eb90a8615082f48643009c3ae42f5902e297445e42ed84ca26ac1848c4f029e0122150c0a70aea233211fc53b0d6206b41e1823e85170a2c150877913860b22150c6d905920bb43b982f50ef6141c15042f585920bb43b9828b04b22c3c0d68b9c85db12dc68c875a851f0bd42a5428b8db20a3c3bc84b705150a3e1478b0705931b64164877905da1dcc25b86d71a861d6a176c3e30ef60bb4190832f0e710c8636c82c90ef20f8c3bd82ed1412340c3a642ed87c61dec16c877505921de436c84b517da12343ad42c985921dd41f182cd0ef50b2636c86d7035e02da150ca8f0ee9092e2bd853704960c120c9c19319b10a3e1f1877a851722e429b425785de14dc12ac4b70db108ee29f8664817f066462140b784760a3c05b8257004e30743a183090f3102de41f828b04ae02fc05b86e7035a0b645bd40b784aa201c14580b704ea20ea145c815091a02dc41d4257817e20540ca828b107e095c24b848d108220ec2808d0509010a2e11d828b051f21046ba850e851702fc0ca82899ab2139463c4257832a20fc12b883b017e0f8c24083a51081095e6f1883c84a7105c176423b84a6) (q (ReplayFast.packedGroup 6 0x1e42078c0c101e2060c60e811502520664184898b0f2104a602e807f0dba30843784115818201fc08a8db90df9045606080f1030630740cc80c1050e02ac60687c30f7a280434587b881e3017403f852701e2001c06d86dd1af2174a078c07f00ba1bc429380c1181a304c3d1407f80ba14bc2938521018227740c1807f10c2001c60987c280ff0304290852f13ba060c25b84c70182148429789dd030612dc03f852705ea319450788be81b7304c060407f9b72030202ec0db000203040788a0905aa01fc0c1805d022a12bc03a870f07560bd46fe411581b601fc06082d50b8a0e4a078c0db01e2060c03fc07f018103c626180c105aa28240888bec81b70b04060c3e30181034e17582a68183030408a400793a2001a060c0c10306036c06980f100ea235c0ce897881a704a4356840f02521ab40698865103a06e419340db903a04a435680c101a621940c182eb0452036c2d64129903a034c0aa40f181e209f409440f181a6219406081831a06235a069c0010eca034c35681590e0e04f44588205089a02c437580f10f8d04f60ac870700021d9440e813d00021d9440e80d30d5a235c0c088a3030e0ff445d418791ae00043b2881d02b21c1c205839f1b8e186a0c0caad0ae503c600080f082b3056416188c482b3235c0608cd30305054e13382830c36262c055810d032a369c0d48481196a14bc2578d0681a7235c060818301a608fa080c507161e0dc40d440d380021d9440e81710a8a235c069805105be1c1a028c26700a218f2069c8d7103a03040c1828f0f8d033e0b2842e8183207406981010e0e033c0ac86ad0182054a0acc24f1039054e0dc8865103a009c3b2810105721c1a080c0270eca2074080813d8d9601d2080c101052a009c094c44d066d040640e80d3819e22ec3e3838f02b22312067c115019e1c1c0698075033237da069c09502021f1c06980cf103a12a43838309032a12040d481af11ad025e21e80968203034c226827d01e30a5419b40d38d5a033c3838075183e380445840cf822a034c04a80cf11ae2074256898b032a096c576822b035206dc0fa8d3a81a71ab440e8267147622c432d8afb10c903062a1825d039502ee220843f04820032042c84703321d1a01cc3c5090500c629d84fb00721474018853b048a0a240f0807d09ca26d427380850072307412f8027071e15440238d57013e05d45208100810b14ec0f181e7077e356201cc53b0072091416c8a0d09ca35640f18bdb183a12a40c08c8b05b2166c122838f030202140a940398952322c1228c1d0302074c29d80d301760304122825f095202ec1c780390cf605d201cc24504be3074254853b0176078417d807d09c6078c645818103a62c1c284838f089a130c09480f109f604f401c4129848a078c2548c8b183a06040e9825f160e14241c7844d09860b8c17b80f182ae04a2069c59903c230f205dc24504be307417b82d901760e640c384a9071e009c6458245183a14ec03e84e501e235640f180bb0732139c0c081d3160e142422684c300ee0ea406e810101a6355c094c1a7043e04a40a983a0834f15ac0d343a9848a097c60e818102ad0e865718363180d0e6629d807d09ca26d41c68c48848b14ec6d141a7964a2b8c1228c06808311142be84b1034e006c020811686fb025435843518a2a0fc20a1c1430e690d3e1d884c6809326ac177826506060c141848c4f011a053c024429d87c606a2094c129053901ee25c84850872197403d8476859b0b3443883e310e621bc25b8db918ca0092166c34f059a21b4637886e869f0e3c2108024867b364467c42cd859a0f8c439430f89ca3692171c0cb1982045a125c413074201920eac38f049502160ea80848497009466a88b0800f001c12542d1800e0c3a155c0070fa50126003804883fb001c0fe4223800e15e2006c0070019086600385b28297001c0a5421186660b420c7c8490a4e120209cc02713161dc2096cc9502a1017e02f8213042a291202fca110422285202ec53f0b6216ac07d82c112ca09641914031881a00c202dc6d3096e1b42015c0ab005501663b3867f00c61b6a003c3e3004e001c0c783c30732098c13d862f044612e402c8abd0c4d01660038027031e0e641f6805f00b6016464b858c800f017c09c8007043204b42f8400780b2017428c8219004e001c155833d05150aae1cc82d90432017c17186590556098c6dd8c5b181a00941e984e51432344432842e3825a017a155c659183a183a10ccdb90731081660f807480bf001c02f85d90786176c09c85d507323074102405f800e009c2eb83c30bb604e42ea8219061209342f5805f00ba06540cc85e51ab2129c2f44219800e04e410c85d4840b16242f5418f800e0f0c02d80590bb6063c2fc4139840a0aac09c83c885570e6429e813900b6017c02e82ab0ada1804111838f18a219341f484650c890aae02d805f07fe192a102c139000e016c02f820507f61782102c12d02720f0c02d805f07f6189a0c7c5170c4904e61cc800707be04e4102818f0556164c32a840907522a9a155c49f025a17720c7c2050732001c1ef82ab0bd219a44ee8409031d0aae155839905c6001c1ef805b00be016402e834f13ba12b4204840b0bc6009428b84670c020a2c3288d8f04450d3e1ef805f00ba19642048467063a197a171c53b0a7a) (ReplayFast.packedGroup 6 0x1e4492892f199e06a46d3883680f306646bd4055804e01541f187710fc601fc4928c9f00aa0f8c03c892f096e0b0c11e408f804e1dc45a8871a80ff01541f1807f0e36009c3b887e3106e09943c9892e80ff0b4c0bf407980aa0f8c4988055071e017c48e40558b560fbc16b805480bf335400040559952009c14586b50fb22954012401f80aa13e400f8c6b03be01e200fc01f0a56149426984fb09c2137427c8a8108f203f202ac05509f613e427e805f000203044e583490722229c54d836303b1017e4c2805f12c201fc1e3898280ff13e427e83f100aa13ec27e839100020d2403f898880bf25d4296852509f213f407680e5130610d445340558182023c02a801f000207b406980f101b60e1c02f40f186ca0da44c140db92f60dac54940d389f6000406084fd0692041202fc52b003e08c427d84f900bd03060478001018201fa02fc18d07c6017c0dd40c189f613f41a484f907160fc202fc01f00be26844cb820f1339023e02a80c11312288c0478ab0818326240608055003e29b45118a0b03e62adc07682390296276a060c4f909fa10cc1f8408f8002007c27d84fd06ce0d845488a6306920e1c1bc8431135101ee047891280ab01540eb84f909ba138423f807987c606a451a8a3c80ab25d45408a7700aa11ac541405594ee0d8c00f8a5b14f60a4c2e0856500a901ae1b48000803f01e400f81dd03b625d200fcc6b00d6000427d84f9003e03f451a825b03521254390401f8182007c03c80f71311007e635807909f2007c0d4407980d6000427d84fd00f20d241bc807b070e05cc4d7407b89f613f41a4837900d600041b1838702e626a203cc04d00fe0512035c00109f613f427f820d00d600640f18c7301a501ae106806b00f2000403d8cc301a705ac03fc07f13be25f203fc35b06c625ea03dc9af13520d8c4ad407983ba079c26e84e108fe13e40698a8080d701ec106807f01b6000427d84e109ba13e427e806b15220da41b2897d153607741f8847f01fa0e4403c40db953e01fe000807f06c60d740358a9480ff01fc4c480c183ce2a0203fc00106be0d6c030852d09f6138426e84f909fa13fc035897b143a2a4c0ee83f101ea10cc23f8a33137e051c502846f025616fa035c4fd00d501ee00084e109ba13e403d807f06c603040ee847f01a703dc51a81a8818325bc109896880ff288c1098a5680f7287c1098a4c80eb214c25b8850806f12f401b403b928e12dc4a440378972253200fc96d12fa11cc4c64001818236e4000801f03a2030200fc001004e00dc01d807500fe034c319828b1166009414a807b01820b140e781c3003e0f4c0bc89b70c92071419c832d015e07f42cf40d380fe00dc0008cb9114a107c06082c503860f4c215407f80f6036c45f405d85d60a8201dc07b00ba0004013803b0ebd0176000832f018100de00080c1058a01ec01b805d00fe22fc4558a5910bd01fe01b805d0182034c0e183d300fe142c01240d3804e0a2c3a4812118a9017601b8027018216ac1e9807b14121d7c28588aa806f01ec02e80c109f200dc29f8a0902261a9a01bc001018200dc03d80f1117e216c35181cf0386103c18580b701ce034a078c07b00fe036e65c88aa80ff030465881c2806f0304013807b05161d7c5048027024209ba000c0c100022824000807f10b6108401b81830a6a12dc4304037818232c401b407f81b601fc03d80f081af0bbc62780d70606273c121808d05a103c6024827681b7308403fc7bd0002030413d8cb90f71000603d87c10002217c01380490ebd000609e80c10a7e01ec000875f117e22ac03f8a210d4d01fe060807b117e017427c8113046609e445b407b80f601fc23480c113862bbc0888b5680ff01fc06d81831af2290a06dc07b160e030203fc07f01b6060c14a812903fd01fe23480db0222009c03f40db983a030203fc1210a6d01ee060807b0062060c03f80db089a11a408880f1004e27440a140f1818200c40c1844d05fe0a5416281ff1a3a009c0908bd281b701ec03f80c10062060c226802701e21b5203dc075022a17bc06d807f0182055436e8c1d03060bd425c84c914860924128807b05e631f4111415588720a342bb83cb1355045603a80db0182066408a8309183a055425e87c282ab030460e83090a6a36e421087bc81b701fc01386d501b6060c17a827481b7009c02e80c10a76307439a8c7b09a501fe03f800101b605543ab818100ea000406082c10e6a0e5c2dd826d0e7d060603f800101b603040aa87570b560f4c02e880d09ca056665f813682ab01fc09ecca90181036e060807f0b560f4c06d83ef09da1bf2094c2f51539036e06d805d0182045403a81ff061e203208ac2f504e1036e02e858480ff0304378807f00ea009c3a4827103320bd460e8df480ff0c840608031030612e4226853703fe0a546bc405d804e045406080db030601fc02e86d90ebe307453c8642822b0e9406040db804e149c06d807f0db201fc02e8a790a9501fe03f81ff0a4e1484297807f00ea0c7402e81150de2218413287931001045629780c10a4201fc03a8ccb030603c600381fe80ff017429380f100fe036c3d1407f80ba03c403f829881e303c42978521018204540c184d900fe1bdc0cc83091631045603f81150e0604a468186dc8253149c06d41158a4e0664184898b01b6)))) (q (q (ReplayFast.packedGroup 6 0x32203dc3e310a225642e983050e620574150852f054d016e1f1802704be04f412c814300b601440cc807b00020ccc11a414387c61ccc25b873080b70f8c12f807b00b626ec2218027036204f202dc3e304be26ec6678027027a096405580b100b605b40a181b303c608b20a1c481196a14bc2578108827b095411d413b96d6301c1f98c00807735f40174037806e00ea09cc39f005d04c62c5802e811b02340f24127827600ba08ac9eb005d044611c8218812724cc018893c811b147c1544051824e0234088884700a21fd46d08111011a223c04987ce811b1b2408a808d0d92211c09882af005d04c614b8126811b02340178909073a036c5284111822200bc17f8372811b0234093c05f12710236088888f0ab224240138781011a04861dc8000811b02340904111908e023436480270cb61e02046c111108e024c44782eb0a721094049888f05d6109c0918661060a0c0c29b808d04720b42088c093111e24e4530826e8127009c0888127012604c43fa82bf1272081c2108baa82630444423878104ce1c9c3c9894e824f044439382ff00a21fd4013878104ca253c3c98846822304440958127127104462a18110825715140b883a280a3223c53a888f004e1c9c3c0894f00a2211a094cd811315049e4a88cd3129d048636480ab016225ac4844111895a044208ac0270f01044e10080008057262c0fb81950055007e00f81268223007c0894105803e2712080c01f186d03f600f84f681eb0bdc0da82730f3a10744d640ed9a5e0a2a03fc40d005d01c62d6820f15550156169878e805f0154017807100be36e443a405580e2015403f82fd046501fe03882c100e2140c000802f00fe21e41628c5b10fa12341a982c517b901fe017807100fe0cbc43b407f800201c401785a304f60b32017c027005e01fc076873680ff01fc01380f5005e1cdc0388c1d0ede095401780f50e6e01c460e876f01ef346400040f5804e00bc076c0ed04ae1dba076c071160e01c401780271aa63084164402f81da012401740ed80e203b460e80ed01ea00bc000807103a2168c47b40f5805e0394076802f01ea13341268c31032a000407b8991189a23d207bc05506620ccc46d857f0e1503d603882c707120152076c02f00e203dc3ec80ed0fc2098c00082110f9503b607b87d900e203b43ee827b19721f2a076c0f713621f62017c05501ea01c4655807f01fa03b40188341005e0e4a07ec05501ea01c407e8007061226ac0ca827f1bc21bea07ec53d031103d607e80f5184203dc0388031000e246a07ec0f501ee308448b40f780e216dc02a40f580fe01c46dc87cb19721f62078c48d000103b603f87da81a70bac15c407f80e215d400080d300fe3354038891b160e1c5a069c07f01e2034c02a83c109860e4a069c00119aa1c5a03fc0ed00fe034c078c05f122d034e000824d00e2034c246830305d60cbc41840d380e20b141978bed09720d2a03fc07f124601c4197892901a606bc49640ed8aea01c203fcc1d00e30f8c078800101da01fc4928931092601c4470833101e903b603888e100fe2494198819501da12b412d8ce1046103d64c8892e81e301c4470807f124a009c060877081db009c3b8807111c201fc492871b0332030614084d7011e1162053c19906fd023e198800080ff24bc03f808f06fa24c2047c07f0a0e06a441b81011aaa21fa03fc0550e3601fc4988837125e009c0a9877080ff1c6c02a8837018206a467c8195125e1e943f1898b0c7e1dc2038c055011e24c40388095124901c641b805500e21f8c053887f00fe1c6c17480ec814f20dc03887e3011e24c449789c30f4a1c6a038c01f011e24c425580550836029c2a1853101e21c6c038825d192103c600f80550836029c0478931125e150c2558531106e07e43658771077a0ad452440a7906e21fc175805500fe1c6c11480ec80ff01fc41b408f80aa023c49283c1095e24bc38d8837014e12040ca8138811f023c072c4930001023e02a80e5011d03b6013877081cb0c6c49740a79b4e06a202ac0a707c6015435d80e50cb620da053cdb9014d039601380a707c636e43b840db87ae000202ac055014e0f8c6dc887e819f0ccc000406980d204c2053c02701e2029c33c828b02ca03b407240a781e2036c067803101ea307405387da81eb036c0678c1d01e203d4024868681eb033c07880db01ea02c407b87d90093055402440f798aa098c57940f58dd607dc3cb40f1819e036c1318055059a015434d80270e9602c42de887481db033c60e80da819f015406783e310fd033e06783e31239033e1f186bb1b06033a072c9710e6d036e06d80e5106a015443e8a310d71039602a80e501b62014037869a81cb036c01380e50cf201bc3a040e581b6039452e869081cb03940b280ed1456318c41b40ed987e05940038a2b0f2e1b944178307048e06b40c98c1281cb0594182800109260d3a06dc0270516015405b88750cb61ad2053c27f135501e6216800080ab036c03c80a700a9036e160805481a720bc018883480f3034c161807881a701e402a80270ee21aec41b891d00de24c42568543057e2bd4173819111f2360c1b68a7f03ea0ddc10d407980f206a4060c71b106e06bc497407f804e1b2c3b8407980f224c438d8837004e1dc403f86cb124901fe19e883680f31c6c013877100aa) (q (ReplayFast.packedGroup 6 0x50c10b8074802710ec22c899101ca095a007c0df006a003c008801308221d541f5844b09ce11e2007c00f01be0cfc01a847d039a267a007c05101ca014401a800f01be009c11d80e9002e27a45d0831302060124161822c8207003c07483571856009c01a823b00a2095c2088d1a81d30cec0078027047600d420880df133e0fac0e6811d01532ab40c8403f957e01ea01ac0df08fa073c01a80df08fa003c1db803e806b003c6598051006a035404f811501520f4c124841d073a0f42054c0df08fa003c01f403581be11f40078035007f0e4c0e680e8806b037c634847d001e32cc02883b3076a09241c98127039a1b7c054400f81be0ca40c18463035606fc0078343068e00d401f8051071e037408183b3076a05f2081c103020e0b4c0ba417d80f6046c0be82b5029106fe06f82b1071a060c2318329037e01441ab81b1041601ec15ac43b004e0ad416d8458837f06ac0d88ceb01862ba20d8c1e1024d06ae28880de8307037c0c181cf0571060e06f847d0362037c69c807b0356009c0df818309ce13c423c41b1804e037c15c81bf039e073461582bf09c601ec0828d39030701940288419087606c40ec8ca303050afe06f82bf064a11e215fc065071a0d3215cc47d01bd0ad621d84591992069a154c1790b9605c214ac10d0291037e02f80df053a0aa419480f1054e06bc1a0809504220df410282638b9606e206fc26319520aa41c98417056a0a5406f82fb07da026c0da40df81be0aa465982b905de0ad215cc8930296223215ac0df05520ad413181d11966052c3f942b581be074413187f881bf0aa406f83ed056a121456287e718ca12dc3fb42b587da037c26182a901e20e4c1a08ac50fdd037e26182a901e203941c9834106760d0c49983ed01ca03c4013877d0b56222417786eb0156037c5658138856704e40f08150855336e414e82a701e20e3c1a08213071e03c41a3832906de15f466181bb0736172c10042a7853a052c02842a1811e115214dc21f16a2088a0edc179027a076a13cc01f02f20a6c1c78278853708ec09e8cb684f309e40f3429985162724532400186ba000214bc36300010a3e1af800085130d6c000427186a6000212ec3db000105361f08000805f05340174149829200ba023c047005d08d61d3802e8433103c01741e1881600ba0eac51d005d024e049829c82cf00c40ea416186b201b2032c0310129007e032823b03ce12b403d825d005e007c032823b1386078426081ed05d6083411a828b14560c0c0b3816104310976032827104750786032823b13860a2201ec03d06350196261806500a204f407b4145853a01ec4d2800080cb078428e81e7028a0e3c204806504ba08ea0a2c1450497078c65c828a828b092c10f828f05160a5c2108144852f0a3c1458293138608ec0f3806f02e10a4e14581e714ba07b2147c1e1073e1dfc14740d181a20a72147c29703c10a362a5807a84f30a2c518817083c300bc0f381e104e3270c1c781ed1ac20a2a0f0c23b03c20a2c0f382c304bb07b46aa82708497097409e827904960a260f6853704ff0bac0f3427984ba08ec0f0828a84bb0f040b889c3071e07b41458a3103cd08fe02f828a83b701ec0f387a503ca097403d823f00f6097466781da847f04f469d829c83fb331414e41eb871e333c12f823f0a690416082808c807b000401e849300a10786669807a81af0bbc06b8304838301740bf4039807207840e08b5483c311ac159403980722d541e38c18838307041e3846d182d055e0008157023e27843cd41db9a2e01420ecc26704ca06320c1c19304ce060c0f5829a836307940f3817913aa07b20d3c21f0332088a0bbc9bd000102361c6808c825309bc05b408d811a0df4028812902ee07641188789046505de0aa8049031a29740d44129811a03240948155851629740f34129811a0324094821114ba0672094c07b06fa014404684ad0192106402e80b704be31940bb823f005e0e7c6e28d1a8193086c0f68231046610840fb80ab019101ee094815503c2009c36c807b03b6034c0d3407b804e1b640d881fd098605540f081a705d601ea0d8c15503c2196c0d341298362069c0aa81e105d60c0c01381290db109de667805084e3141c14e426d87c63652028c3e300a101d61f1807483ab0f8c0ea408587c6021202cc3e300b1097e1f18d76845f0f8c11741eb87c607aa044c3e3011109761f18d7284af0f8c6a3425587c6291a066c3e30199093e1f1834484930f8c34a424587c632ba121c3e3137509061f18aa2847f0f8c6b2423d87c62dca11ac3e30c0508ce1f1880e84630f8c443422d87c6226a115c3e30f91088e1f18708843f0f8c3b3421b87c6219a109c3e311e108461f188e2841f0f8c357420587c61b0a100c3e30da507fe1f1867483fb0f8c36841ed87c61d4a0f3c3e30e8d07961f1873c83c70f8c3b641e187c622620edc3e312b107661f187b483970f8c3eb41c587c61c520ddc3e30e6506e61f1871e836f0f8c37a41b187c61cc20d7c3e3128906a61f187ec834f0f8c428419d87c6208a0c9c3e30ddd06461f18852831b0f8c3d0418987c620b20c3c3e30c41060e1f186e083030f8c34f417f87c61a5a0bcc3e30db505c61f1867e82d70f8c359415587c6017c4a1815380aa156402d852280ab14dc1738054829712240004145818a) (ReplayFast.packedGroup 6 0x46c011808300f612cc03b8ccf00a203944c8808f01bd046e0118017057a149c0d7825d0631020e0138077199e014411f805f010602da014c0170725008e00b839300ee333c03b8017039e0af408d807b004e096400f80510046065401481e903ea062c68b82e706da01d208dc0510236017c0dc411b802e009c11f81990047008c4c58244802f005c255858481ef084411587890339005e69c8027138633ac02880f7002d046610f81a706fd03de06f808f0572066415440df80be084204bc1e10272346a00bc9c3002e37e429c4077853a01ec0a980771386025c06f8ceb00ed037e0a9829d00f6014425e85350abe097a04bcd01037101de169824300ee1d84045c381001901de0a9839280bb017c0d7403583c2046a015c1390361005e21081b8801b0034013805b0496005c02e821704ce00ac1418017001a016c136402b802e32e4045806f02d5005e00b802b001a04ac05b825905a605b44d983108057005c01580170116130c006812b0725005e0068035002e037c03d809700ee071466787a5039501de00680df0116130c03d8017040e01dc0dc82bf0f4a06a203bc017012e110c006814d142e02ac07b81b302b205b429784af00ee051a07bc16d05a6120465a852f095e089c1864097828a022a00bc017011601440728c30802f0144006827d0116130c04b8523048e039400b84c8812f01440cc81c5197206e2045c08b05a60032045c097011603dc0ca815a8117003469c808a81ef003404580270aae05746958298812f00340458d2b001a022c6758051004e025c0f189c3038a066445383f116f1025e045800d19d601440678097114e312a04bc08b1a560032045ca9900ba32e40d7405d80b60032017c02704ad003602e802f001a2a641678255024100b60678096801b022c0068027005e0904090400d805e022c006802f004e09e2006c07b019a12dc05882870a6e0bac178818714762cb40568b61075e135c01684a1063e080c0068ca10b5e174428b81190a69034e1288163060d033603d8dab02fd022e0c48027059a00bc0b5865b03c500be017807a80e3141c028404185d60c9a017c02f00a2022c25b80f6805f022c066802f00e201046d5819c808336ac0c981ad008103360178071011606dc10d8233004e07b44c5819500f612dc06680418962359c08b80410652332401d40cd83da262c091814f00a100be06980710436022c066823300f612dc0fc8c330946135c01782e482ab33f403d40d380f633f40454071804e034c038802b003d01c603d80d3011605540b2807102ce10ec13b416781a6022c25b849882cb01ec6d3829c82ab01740448143828614da069c23300ba022c0698193049a01d426540d38782014402e809580f6091418d408b80ba0b3c02e822d032208bc04a821303ee262c0ca816f011502560c8826704522aac4c58d87037501c6061805d00e20a3411640718186025403880cd064d0256038805d032208cc003818c80e305f402e8027047609240f2405d804e02541c78155012a0e3c0b280d300ba099c4c5816700e207120b3c98b04ce312c038848682cb0e3c06fc1650311034e1c780d301be059665c80b681bf059404a40d3812a034c0c44095871e0b3465c823080bb009c02e81ed0466025412081f6812b017404a81b7059a037c105821a812b017401381ed065208cc0e8898a80bb009c02e818903c6034c0e2818902ce0ad202ec05d019e0254028420b866a0df402840df8782037a0fdc391037107460ca819919ee014202ec05d03a20e3c1948cb9004e0a2c10281b9183e28dc028819519ed07460b58759071e009202ec027003e01740c4865b02d50176013801f00ba059410585bc82cb009c069801e80bb009c00f84ad00ba0e3c05b406780ce02da0adc98b04160a1a0a7cd17098e132c0fd8453054a0e1208dc11b0291025e072867281172a64616873b189601441948cb500f6025c14e40838d9606e2035c3290759019e0b2817e803b09c414e4009858e15d416081d11826149c29d800915ba2f740008bd707260de41c38b1f00ce2f0c00e8b7b00d62f0c00e8b7b035a0aec623892680d70e1c0138c73003237540f8406787260de4041401d963e085415d4009982614ec2ba82c705820e4c1bc800915aa2f6c0358bd5070e2c6c00e8bdf01062efc262823900ce022c0ad814f0609020e130820d02e5019e11c8082801315d4609853b07260de41638ac505120a5c5698adb070e2b0456b8423079a0a44564800901c2039c2b78ac700ce2b32168c19903710b265e3800117910b164c8807a858709e40f642bf857a01ec0dc80b7199e07e41218bae8573179c03d41ab804e06aa0b7c05b045a02ac0b78415028204340c8822f062e0c4c694863f04750ad636580508563064411783e715d204e2131c201045a196c0c842499a0601ea10cc2630421085e0bf8189144202da105c17f01620622066c4150832082c10b80b7019a10aa10bc4150416085c29c82eb04620f5421542178832082c0c486630599082e2118218837f08640a441ab9a5e08ea0c1c24d01ca13320bec02703d904f61218536820f009c00f4103832208bc013822d045208ea074c0c50efe01ec6e98395185e04e2017c10d005d037e0678050802f04f40a18199002d016e474815280ab033c62540358a46016c02a401780f6))) (q (ReplayFast.packedGroup 6 0x4e4015821f00520672015c03b004600740068013027200ac0178063006a016201dc01d071e00ac0ff8155040100d60148192805f00740068013027207841c283291565007600980230056003409c81e101be007402f811b040a0ca4031813101560a54097401d803a07fa015c0130046003401580c5001a078408481308057004c0068017001604e4032802f005604cc09a82b301f61ddc200402f8026010a015c00d002604e4005802b067e17ea015c013007628e400540238116002a010c00d001603c40fe4013802e002c6d984230a6a14e406181eb00e9002e009800b00be02dc013898b0515004e028801300560394005802100be06bc574802700460b44145402180be00ac0058021040a009c29c828b0cb6097a015c02100160bac02f80b68047003401381d50209004e005801300a200ac06f400b8016008a007c1390051002e00680170016030c20882a71b7e003c55940238042002c175801300a201ec21d82a10339002e0058541001a104401083eb1901002e01380230042014401e800b05d600d4017806f03fd00f6010805102f2060c11d403580460102005c01300a2064c0ce8245011e002a015c08f0589008600b8233004e07b4010803503010086006802100da005c0068013004e0322010c051002e06dc11980270d9607b200ec7590371004e015803d003a01dc00e803d00260bac3ac80b6803b004c0108423003a005c14f83ce807b00ac010801300920c146d980668043004c01e80170056004c01080b704be08cc03380788043005c009804b05d60082025c043021a284a009c0270025012600b8181055e08ca009c0130722008e00f8023002e003405482b08047014407280608027009c0158017058601ec1c8804900a20664006801300460a1a024c179002e06dc01581ff0cb6064a015c0490056041a024c0490056009c1c881da809300ac01ec027002e0a4a015c017009200ac13e800d00a201ec025808d007a040a025c05104fa0074006804b0326021405b825d193604e464285fa80970bac57482eb001a04e42fd8329194e093a024c00d113a01b4006402b801a00ac036802b00832274006402b802e08cc028802b0d9606da015c00d002e0a7c13e801d19360754080808d0a8d007600b804b003a00866c58230803b00840158049003a0b8400b804b003a0084015827d001a032400684190081012e006802100da012200ec05d0096007202ec017018604a40108049001a0584074819c80970124028804b032a01740ce807b011e2bb4122899080bb0084028804b032a0124576809480970144025802a8093014401580490332012e618828906fd012600b8021001a06dc0c98a5d113a06e2015c02b004e007c0bc402b804e0084106800d113a00840f3801703da0bac0068051083201aa010c0270042005c00f802b030208cc01ac267002e003414182af0156078409c815100520f4c27682308057008400f802b095a0704010801f0cb6008400f802b00a20834261803505ce01240c68491003900d60258303060a14dc0af8163022100ae01080510056009c00f80350cb60644024818d00ba01d429b405d80a20b9c17882f309220172037c125060900d606682008057005c0068181045a08cc157806f027208c408380299b920032010c02900a2005c006802b004201c401a8181045a086c01381ed16a2066404b821d098a2af201ac027006a01de175817e806b014413f80bf006a01ea038c017011200aa02ec04b053a27b41aa805c804300ac014801700a200840db82f105e6009c00b81ff044606dc2618179015a03040cb819b011e01c41838163013901c6111804b010e0e12010c02b005201440068071041e009c0b88199012e0a0405383f7084627ec135826906f60fe401084a480e300a4028807100ee009c08c4077805201440138289053501c6028808f0b9500ae0068ae9005500be006807115d200ba038c017001a174c57481e1027234bc0be4035801a084c4fd802f83c204e40d5402980a20034014803500e2050c03d8077005e0b3c574809680ef03946934071806a005c0148071036e07fc62a81fa80e300d4028800d082e009c1c8806b95d209bc09c80ec806b01ac01a802900a201c45a8805f03f501c600b802704fe07b2035c0350052014403581bb16a20b3a035c03500c333c403d4035854e005c01a4029802e00a4153803500a20394030801704de01ac1c8822d059e196c100406b802e081411880270cb6007a030c24504de0e4405b405d9862065c0cd80d3015a0aaa021c115001900a600b8271053a00a401ac2e70922030a014c271053a00340148bd1041a0de401a804315ca00040b98b2708c62fd2021c41701fe03cc08e4035841a105c1bc81cd03be075c572804302e630ac04c8b268053005c17c4023815601aa00bc00d0ab2008c0148017006a0f740d44035884605da014c017084605dc05b4017802e009c006805d00c200a403d803506520d040098050806b003409c8131017200d2030c00d027217ec194802700ba005c030834101060142030c023001a04e42fd832901ee0e1403081a280bb01dc0388023002e048c07b808f00ba0394162412383aa00344688027003e005c01181d9001a04e40f0807b08760a140ca825919b207d468b8075052a137a08dc2190409020e009807a8047) (q (ReplayFast.packedGroup 6 0xe0a001c003000a000402c807d006a0f4c00f8c4b0391000e0008059000a002403780eb00da0ab2000c00d000a0184003803101aa0f4c00980010016000c00d87e48017004c000800d000a018401883d309da0122001c00d0062001403080130002001c07580e1000601f4273809f006a009c610828b1356008421181be8003033c0068007000a027c07380e101d6018401a8031004e003c1458015001607c40f7825b032a153c00c8c73000231b2005c015001a001400380e701c203ac0308035010a0c8c04f803104b6002c0e9814b002236dc35f8073000100560068007000a03ac0308035010a00c400a81d3009636dc0408bef15c20a5c5fa4015800e001407080e7013e04fc006807d09ce03ac03080350062009c0f881ef004a032c00c804b083631cc040814908462fca007c007000a03541e9801a8017027c018825b03a6012c0088db700e6002c5fa400d801e001403080230726005425781f1001a00ba00ac007000a018406e80350342268c1c9804b002a003c07380e1013e008c01381f103de007403387df0002002c02381130275005623e800f809600540298005000e039c0708061013e008c01f85290282003c0038005002a014c01f851f006a008c05080a301fa110c0d08039002e00ca00ac00701ba00540e94025844a07c2011c00701d6001200dc39708420f42006c1ad0112042a003c00700d2001c01181b3034a00a4018800507a60e4c22383830036003464c807f046a049a011c005000e008c08b8029006a0ca400283d3189613b40124023800e00a40188bbc800f00a401d8013000e001401383d3007a008c1458037127a00b4499403784e2015401b89370c9e306c07884b904ea02cc0578309017611d2011c03d000a0f4c2108023008230843f7403d800a0f4c2768041009100ee009800500520f4c01d84ed00aa012201dc005002600f40098029007632e43f2403b85de130c014800713561084049827100962f22009c0290076004c0124041800a00f61e98054800f017c003401399620012003c00507a600a40428013004a00dc013828b000e00f201bc7eb005a1f92003c0250162099401b802d000e012201bc65701ae00da01ec02705162e04002403b806a001201ccbd717aa0a5c569403385922b42014c0610009003617684b91b950016038800500c60194006805104ba207a006c07b00ca0014031800d00ea09c425c80291831001617e8033000a0cac401828f16e9001603d800500ca0e4a002c06300ea01ec00281dd00ba00f4032852909ce00bc0938039070e088406c808d010602442118c0280730174294806300ea100c15180dd007100160198004801b0194025803b0082003404782ef17990106006807b00ea018c3f987f90faa052c067897e801b01ec032804b0076018c006809b00861fe402087ea80870bbc0da404184ba09c45ec403b80c601ec013804300820114035805b0076139c1388bd901b6013c006812c80d701ec0318043006e09c43b54033806600f4273805d0a52149c038806500ea018c03d8393010e049c18a806b054636dc0e9808a806701c4025807b005e01c403a802700ee0dd406e802700ea01c40318033037a061401c4077804e00f4273805d0a5201c403a806303e6038c0778151036a01e400b807702960b2a048c19f051e2eda041cbf917ee2ffc5d9849d033d01d602e8527007a139409b806500f632cc01e84e51ada017429381370652322c03882090122020c68a80748123012c013805d0a4e00f42728169032a2f4c5d28bcb093a1b644c583090f3d00e60258038811f036c12e8024807306d403b80391359022e06e808a802f01d40678078801f005c007408d802e055a005c01701210026004800a8117005c07a40318062002a044c18f0015021e00b8174810b115c0054083846e002a040c01704e501f662d800a80f70b740054079802e1e6a03bc0170f3901d600b811e80e32b14005406f8d82002a036c01705f101ae340800a80d32a240054067802e27da032c1c70015018e0e1800a80c30fbc005405d987a002a02dc53d00150166281800a80a714040054051802e220a027c0170599012e00b82f68093005c4404045802e1d42021c0171125010600b87b2807f01f4005403d80a6002a01dc04f001500de00b8884806b0fb4005402f802e0982015c2d9001500a600b825d110a220444180e513a5007e01b80cf0391005e00582d5002e0b5c005401780b6005c012801f024100860228024803f016c00f8021002e0bfc01280b10169000e5638b41052e2d0a000c00313720004087401f82da002c29f801f056d008e1388aae8043002c2d583d3004e23a4276828a803f0b04005401d802a0dd42cd40179952002a009c27b0015003e0ba8080801b002c29485f48017009c009801f002e002c00e838f089a003403d800f06f20f0412982630156008425b8287075e07dc264817b046605fc2a5830100d1003e03d8013003e007400b800d0046086c11989fb001d008e00e800d0016004c1c784b10046064403a803f047a075426380f101a1008e009801d003e002c1c784b105d63644240813c803b004c005837d0726004c005800d0de603e46ad81ad06a1004e013800b002e004c00e808b0435007603d8013002e06dc00681ed13f6045405e82328027008c00e800d0026) (ReplayFast.packedGroup 1 0x2b00020024001800100b2073c02b80c680070004001804d0011000e00080050006001c075806d0149001e0048000800700140018adf01d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23727 : (runProg 6 (evenMask 217) (s23727,get4 s23727 0) p23727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h84 h93 h94 h100 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5509 u93 93) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,(R Z6312 u28 28),Z1046,Z1046⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z7785 u101 101) u116 116),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z4303⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z5632,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2664 u99 99) u116 116) u119 119),(R Z4952 u93 93)⟩,⟨⟨(R u76 Z593 76),Z5771,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1614,(R Z6895 u101 101),Z1614,Z1614⟩,(R u121 Z3046 121),(R Z5253 u100 100)⟩,⟨⟨(R u1 Z828 1),(R Z6008 u101 101),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z7553 u101 101),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3425,Z5406⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5536 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z6380 u101 101),Z1105,Z1105⟩,(R u63 (R u43 Z2407 43) 63),(R Z4413 u93 93)⟩,⟨⟨(R u65 Z427 65),(R Z5658 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z6648 u99 99) u116 116),Z1373,Z1373⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4992 u100 100)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5824 u117 117),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u1 Z1672 1),Z7001,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3197 126),Z5298⟩,⟨⟨(R u84 Z891 84),Z6058,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 Z2117 121),(R (R Z7630 u111 111) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3501,(R Z5429 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5570 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z6446 u119 119),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2522 57),Z4543⟩,⟨⟨(R u76 Z477 76),(R (R Z5689 u100 100) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1427,(R Z6721 u28 28),Z1427,Z1427⟩,(R u63 Z2840 63),Z5039⟩,⟨⟨(R Z701 u94 94),(R Z5847 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1755,(R (R Z7130 u28 28) u99 99),Z1755,Z1755⟩,(R u126 Z3304 126),(R Z5332 u93 93)⟩,⟨⟨(R Z938 u20 20),(R Z6148 u101 101),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2187,(R Z7693 u28 28),Z2187,Z2187⟩,Z3651,(R Z5449 u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5594 u100 100) u117 117),Z247,Z247⟩,⟨(R (R Z1232 u72 72) u87 87),Z6504,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R Z2608 u116 116),Z4685⟩,⟨⟨(R u76 Z576 76),Z5730,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6848,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2951 121),Z5220⟩,⟨⟨Z768,Z5962,Z768,Z768⟩,⟨Z1827,Z7299,Z1827,Z1827⟩,Z3355,(R (R Z5359 u100 100) u117 117)⟩,⟨⟨(R u84 Z1007 84),Z6240,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2253,(R (R (R Z7756 u28 28) u101 101) u111 111),Z2253,Z2253⟩,Z4091,Z5485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5515 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6340 u111 111),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u126 Z2377 126),(R (R Z7795 u111 111) u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z4319⟩,⟨⟨(R u7 Z339 7),Z5638,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,(R Z6580 u101 101),Z1322,Z1322⟩,Z2669,Z4959⟩,⟨⟨(R u76 Z597 76),Z5777,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1637,(R Z6900 u119 119),Z1637,Z1637⟩,Z3071,Z5266⟩,⟨⟨(R u65 Z845 65),(R Z6022 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1975 u101 101),(R (R Z7590 u28 28) u99 99),(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3445,(R Z5412 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5546 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1123 u94 94),Z6404,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2461,Z4443⟩,⟨⟨Z436,(R Z5666 u100 100),Z436,Z436⟩,⟨Z1388,(R (R Z6664 u101 101) u111 111),Z1388,Z1388⟩,(R u126 Z2809 126),(R (R Z4998 u100 100) u117 117)⟩,⟨⟨Z657,Z5829,Z657,Z657⟩,⟨Z1712,(R Z7013 u111 111),Z1712,Z1712⟩,(R u126 Z3202 126),(R Z5303 u117 117)⟩,⟨⟨(R u84 Z901 84),(R Z6074 u99 99),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2140,(R Z7648 u28 28),Z2140,Z2140⟩,Z3519,Z5435⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5577 u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1191,(R Z6456 u28 28),Z1191,Z1191⟩,(R u121 Z2547 121),Z4631⟩,⟨⟨(R u76 Z481 76),(R (R Z5694 u100 100) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1431 84),(R Z6754 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5045⟩,⟨⟨(R u7 Z707 7),Z5854,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u100 100),(R Z7220 u99 99),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z3317,(R Z5340 u100 100)⟩,⟨⟨Z943,Z6180,Z943,Z943⟩,⟨(R u43 Z2198 43),(R (R Z7734 u28 28) u99 99),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3756,Z5462⟩⟩,⟨⟨⟨Z270,Z5610,Z270,Z270⟩,⟨(R u57 Z1244 57),Z6520,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2613,(R Z4711 u117 117)⟩,⟨⟨(R u76 Z580 76),(R Z5743 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1554,(R Z6856 u99 99),Z1554,Z1554⟩,(R u121 Z2957 121),(R Z5229 u93 93)⟩,⟨⟨(R Z779 u12 12),Z5974,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1834,(R Z7367 u111 111),Z1834,Z1834⟩,Z3373,Z5375⟩,⟨⟨(R u84 Z1017 84),(R Z6256 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2280,(R (R (R Z7766 u28 28) u111 111) u116 116),Z2280,Z2280⟩,(R Z4107 u117 117),(R Z5490 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5522 u93 93) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z6354,Z1079,Z1079⟩,⟨(R u126 Z2386 126),(R Z7804 u101 101),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z4351⟩,⟨⟨(R u1 Z389 1),(R Z5643 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),(R Z6602 u99 99),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2677,(R Z4971 u93 93)⟩,⟨⟨Z609,(R Z5783 u117 117),Z609,Z609⟩,⟨(R Z1653 u94 94),(R Z6936 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5272⟩,⟨⟨(R u65 Z856 65),Z6036,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z2070 104),(R (R Z7595 u28 28) u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3471,(R (R Z5419 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5561 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1128 u94 94),Z6416,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z4483 u100 100)⟩,⟨⟨Z459,(R Z5670 u100 100),Z459,Z459⟩,⟨Z1392,(R Z6694 u116 116),Z1392,Z1392⟩,(R u126 Z2816 126),Z5016⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5835,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1724,(R (R Z7026 u101 101) u119 119),Z1724,Z1724⟩,(R u126 (R Z3210 u94 94) 126),(R Z5308 u117 117)⟩,⟨⟨(R u84 Z905 84),(R Z6100 u119 119),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7652,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3545,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5582 u93 93) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1202,(R Z6472 u101 101),Z1202,Z1202⟩,Z2564,Z4651⟩,⟨⟨Z486,(R Z5699 u100 100),Z486,Z486⟩,⟨(R u76 Z1436 76),(R Z6839 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u104 Z2924 104),(R Z5052 u117 117)⟩,⟨⟨(R u7 Z716 7),Z5860,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u100 100),Z7261,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z3321,Z5349⟩,⟨⟨Z958,(R Z6196 u28 28),Z958,Z958⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R Z7739 u28 28) u116 116),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3866,Z5468⟩⟩,⟨⟨⟨Z293,Z5614,Z293,Z293⟩,⟨(R u121 Z1265 121),(R Z6532 u119 119),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2626,Z4930⟩,⟨⟨(R u76 Z585 76),Z5750,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 Z1562 63),(R (R Z6867 u99 99) u116 116),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u121 Z2961 121),(R Z5235 u100 100)⟩,⟨⟨Z800,Z5984,Z800,Z800⟩,⟨Z1888,(R (R Z7446 u28 28) u99 99),Z1888,Z1888⟩,Z3382,Z5395⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6272 u101 101),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7772,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z4227,(R Z5495 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5527 u93 93) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6364 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u126 Z2393 126),(R (R Z7829 u99 99) u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u1 Z405 1),(R Z5648 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R (R Z6632 u99 99) u101 101),Z1358,Z1358⟩,(R Z2692 u20 20),(R Z4979 u100 100)⟩,⟨⟨Z625,Z5818,Z625,Z625⟩,⟨(R Z1658 u94 94),(R Z6993 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R Z3121 u116 116),Z5287⟩,⟨⟨Z882,Z6048,Z882,Z882⟩,⟨(R u57 Z2089 57),(R Z7603 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3491,(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5566 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z6428 u101 101),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2509 57),(R Z4495 u100 100)⟩,⟨⟨(R u76 Z470 76),(R Z5684 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1423 76),(R (R Z6712 u116 116) u119 119),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u63 Z2830 63),Z5033⟩,⟨⟨Z687,Z5841,Z687,Z687⟩,⟨Z1732,(R Z7072 u28 28),Z1732,Z1732⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z5320⟩,⟨⟨Z909,Z6128,Z909,Z909⟩,⟨Z2180,(R Z7659 u119 119),Z2180,Z2180⟩,Z3642,(R Z5444 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5590 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1219 84),(R Z6492 u119 119),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4663⟩,⟨⟨(R Z514 u12 12),(R Z5705 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6844 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u57 Z2947 57),(R Z5204 u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z5869 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z7287 u111 111),Z1820,Z1820⟩,Z3326,(R Z5355 u100 100)⟩,⟨⟨(R u84 Z999 84),(R Z6224 u111 111),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u43 Z2245 43),(R (R Z7750 u28 28) u99 99),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z4063,Z5481⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5627,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1277 121),(R (R Z6544 u28 28) u99 99),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2660 u99 99) u116 116) u119 119),Z4944⟩,⟨⟨(R u76 Z589 76),Z5766,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z6888,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5248 u100 100)⟩,⟨⟨(R u1 Z814 1),Z5996,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z7527 u28 28),Z1924,Z1924⟩,Z3388,Z5400⟩,⟨⟨Z1032,Z6296,Z1032,Z1032⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7778 u99 99),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4263,Z5500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5511 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,Z6316,Z1049,Z1049⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z7791 u111 111),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z4305⟩,⟨⟨(R u7 Z335 7),Z5633,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z6566 u28 28) u119 119),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2665 u99 99) u119 119),Z4953⟩,⟨⟨(R u76 Z594 76),Z5772,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6897,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z3048 121),(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u1 Z830 1),Z6014,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7568 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3427,(R Z5408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5540 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z6394 u116 116),Z1108,Z1108⟩,(R u63 (R u43 Z2413 43) 63),(R Z4415 u93 93)⟩,⟨⟨(R u65 Z428 65),(R Z5661 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,(R (R Z6650 u99 99) u119 119),Z1379,Z1379⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4995 u100 100)⟩,⟨⟨Z652,Z5825,Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z7003 u101 101),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z3198 126),(R Z5299 u117 117)⟩,⟨⟨(R u84 Z892 84),Z6060,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z2119 121),(R (R Z7631 u111 111) u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3503,(R Z5431 u100 100)⟩⟩,⟨⟨⟨Z87,(R (R Z5573 u93 93) u117 117),Z87,Z87⟩,⟨(R u7 Z1148 7),(R Z6448 u119 119),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2535 121),Z4571⟩,⟨⟨(R u76 Z478 76),(R Z5690 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6732,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2878,Z5040⟩,⟨⟨(R Z702 u94 94),(R Z5848 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,(R (R Z7135 u28 28) u116 116),Z1756,Z1756⟩,(R u126 Z3305 126),(R Z5333 u93 93)⟩,⟨⟨(R Z940 u20 20),(R Z6168 u119 119),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2188,(R (R Z7695 u28 28) u116 116),Z2188,Z2188⟩,Z3661,(R (R Z5450 u100 100) u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5595 u100 100),Z267,Z267⟩,⟨Z1235,(R Z6506 u99 99),Z1235,Z1235⟩,(R Z2610 u116 116),(R Z4695 u117 117)⟩,⟨⟨(R u76 Z577 76),Z5736,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6853 u111 111),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u121 Z2954 121),(R (R Z5223 u93 93) u100 100)⟩,⟨⟨Z772,Z5964,Z772,Z772⟩,⟨Z1828,(R Z7300 u99 99),Z1828,Z1828⟩,Z3357,(R Z5360 u100 100)⟩,⟨⟨(R u84 Z1008 84),Z6244,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2254,(R (R Z7763 u28 28) u111 111),Z2254,Z2254⟩,Z4095,Z5486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5516 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z6342 u116 116),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u126 Z2380 126),(R (R Z7796 u116 116) u119 119),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z4321 u100 100)⟩,⟨⟨(R u7 Z340 7),(R Z5639 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1336 u94 94),(R Z6592 u111 111),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2671,Z4964⟩,⟨⟨(R u76 Z598 76),(R Z5779 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1638,(R Z6922 u28 28),Z1638,Z1638⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z5269⟩,⟨⟨(R u65 Z847 65),(R Z6024 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z7591 u28 28) u101 101),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3446,(R Z5413 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5548 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1124 u94 94),Z6408,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4451⟩,⟨⟨Z440,(R Z5667 u100 100),Z440,Z440⟩,⟨Z1389,(R (R Z6668 u101 101) u116 116),Z1389,Z1389⟩,(R u126 Z2812 126),(R Z4999 u100 100)⟩,⟨⟨Z663,Z5830,Z663,Z663⟩,⟨Z1717,(R Z7014 u116 116),Z1717,Z1717⟩,(R u126 Z3204 126),Z5304⟩,⟨⟨(R u84 Z902 84),(R Z6080 u101 101),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7649 u28 28) u111 111),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3521,Z5436⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5578 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1196,Z6460,Z1196,Z1196⟩,(R u121 Z2548 121),(R Z4635 u117 117)⟩,⟨⟨(R u76 Z482 76),(R Z5695 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u76 Z1432 76),Z6764,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z5047 u117 117)⟩,⟨⟨(R u7 Z710 7),Z5855,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),(R (R Z7254 u28 28) u111 111),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3318,Z5344⟩,⟨⟨(R u84 Z945 84),Z6184,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u43 Z2202 43),(R (R Z7735 u28 28) u101 101),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3800,Z5465⟩⟩,⟨⟨⟨Z272,Z5611,Z272,Z272⟩,⟨(R u57 Z1245 57),(R Z6524 u111 111),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2619,(R Z4715 u117 117)⟩,⟨⟨(R u76 Z581 76),Z5744,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 Z1557 63),Z6859,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u121 Z2958 121),(R Z5230 u93 93)⟩,⟨⟨(R Z780 u12 12),Z5976,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1838,(R Z7368 u116 116),Z1838,Z1838⟩,Z3375,Z5377⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6260,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u76 Z2281 76),(R (R (R Z7767 u28 28) u111 111) u119 119),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z4111,Z5491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5524 u93 93) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z6356,Z1082,Z1082⟩,⟨(R u126 Z2388 126),(R Z7813 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u1 Z392 1),Z5644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u94 94),Z6614,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2678,(R Z4972 u93 93)⟩,⟨⟨Z615,(R Z5784 u117 117),Z615,Z615⟩,⟨(R Z1654 u94 94),Z6938,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z3118 u116 116),Z5274⟩,⟨⟨Z859,Z6040,Z859,Z859⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R (R Z7596 u28 28) u119 119),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3472,(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5562 u93 93) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),Z6418,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 Z2498 104),(R Z4485 u100 100)⟩,⟨⟨Z460,(R Z5680 u100 100),Z460,Z460⟩,⟨Z1393,(R (R Z6704 u111 111) u116 116),Z1393,Z1393⟩,(R u126 Z2818 126),Z5019⟩,⟨⟨Z679,Z5838,Z679,Z679⟩,⟨Z1726,(R Z7058 u28 28),Z1726,Z1726⟩,(R u63 Z3231 63),Z5310⟩,⟨⟨(R u84 Z906 84),Z6112,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2164,(R Z7653 u99 99),Z2164,Z2164⟩,Z3546,Z5440⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5584 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1203 u20 20),Z6480,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2576,Z4655⟩,⟨⟨Z491,(R Z5700 u100 100),Z491,Z491⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6840 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R Z2926 u116 116) u119 119),Z5054⟩,⟨⟨(R u7 Z719 7),(R Z5863 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u43 Z1773 43),(R Z7262 u111 111),(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z3322,Z5350⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6200,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2242,(R (R Z7740 u28 28) u119 119),Z2242,Z2242⟩,Z3868,(R Z5469 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5615,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1270 121),(R Z6536 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2632,Z4932⟩,⟨⟨(R u76 Z586 76),Z5763,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u63 Z1563 63),(R Z6879 u116 116),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u121 Z2962 121),(R Z5243 u117 117)⟩,⟨⟨(R u76 Z803 76),Z5988,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1893 u39 39),(R Z7449 u28 28),(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z3384,Z5397⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6284 u111 111),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2310,(R Z7773 u111 111),Z2310,Z2310⟩,Z4235,Z5496⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5529 u93 93) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6368,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u126 Z2394 126),(R (R (R Z7830 u99 99) u111 111) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u65 Z415 65),Z5650,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z6638 u99 99),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,Z2731,Z4983⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5820,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1659,(R (R Z6994 u28 28) u99 99),Z1659,Z1659⟩,(R Z3123 u116 116),Z5290⟩,⟨⟨Z884,Z6052,Z884,Z884⟩,⟨(R u57 Z2093 57),(R Z7614 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3495,(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5567 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z6440 u111 111),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2512 57),Z4531⟩,⟨⟨Z472,(R Z5685 u100 100),Z472,Z472⟩,⟨Z1424,Z6713,Z1424,Z1424⟩,Z2832,Z5034⟩,⟨⟨Z689,(R Z5843 u117 117),Z689,Z689⟩,⟨Z1743,Z7074,Z1743,Z1743⟩,(R u126 Z3301 126),(R Z5323 u117 117)⟩,⟨⟨Z910,(R Z6132 u28 28),Z910,Z910⟩,⟨Z2183,(R Z7674 u101 101),Z2183,Z2183⟩,Z3644,(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5591 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1221 84),(R Z6494 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4675⟩,⟨⟨(R u76 Z522 76),Z5709,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1459,(R (R Z6845 u28 28) u111 111),Z1459,Z1459⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5206⟩,⟨⟨(R u7 Z725 7),Z5954,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,(R Z7288 u116 116),Z1821,Z1821⟩,Z3351,(R Z5356 u100 100)⟩,⟨⟨(R u84 Z1001 84),(R Z6226 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u43 Z2247 43),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z4071,Z5482⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5628 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1282 u93 93),(R (R Z6546 u28 28) u101 101),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R (R Z2661 u116 116) u119 119),Z4945⟩,⟨⟨(R u76 Z590 76),Z5768,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z6890,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5250 u100 100)⟩,⟨⟨(R u1 Z817 1),Z5998,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,(R (R Z7529 u28 28) u116 116),Z1931,Z1931⟩,Z3412,Z5401⟩,⟨⟨Z1038,Z6300,Z1038,Z1038⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7779 u99 99) u111 111),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4291,Z5501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5513 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6318,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2346 u101 101),(R Z7793 u119 119),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z4307⟩,⟨⟨(R u7 Z336 7),Z5635,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6572,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2667,(R Z4954 u100 100)⟩,⟨⟨(R u76 Z595 76),Z5774,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6898 u111 111),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z3059 121),(R Z5255 u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z6018 u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z7578 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3428,Z5409⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5544 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z6396 u116 116),Z1114,Z1114⟩,(R u63 (R u43 Z2420 43) 63),Z4431⟩,⟨⟨(R u65 Z430 65),(R Z5664 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R (R Z6652 u99 99) u119 119),Z1384,Z1384⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4996 u100 100)⟩,⟨⟨Z653,Z5826,Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z7006 u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z3200 126),Z5300⟩,⟨⟨(R u84 Z894 84),(R Z6064 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z2126 121),(R Z7643 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505,Z5432⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5574 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z6450,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2541 121),Z4579⟩,⟨⟨(R u76 Z479 76),(R Z5691 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1429 84),Z6733,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2885,Z5042⟩,⟨⟨(R Z703 u94 94),Z5850,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1757,(R Z7142 u111 111),Z1757,Z1757⟩,(R u126 Z3306 126),(R (R Z5336 u93 93) u117 117)⟩,⟨⟨(R Z941 u20 20),Z6172,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u43 Z2194 43),(R Z7699 u101 101),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3663,(R Z5451 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z5596 u100 100),Z268,Z268⟩,⟨(R u57 Z1239 57),(R Z6508 u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2611,Z4699⟩,⟨⟨(R u76 Z578 76),Z5738,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6854 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2955 121),(R Z5227 u93 93)⟩,⟨⟨Z774,Z5968,Z774,Z774⟩,⟨Z1832,(R (R Z7359 u28 28) u111 111),Z1832,Z1832⟩,Z3359,(R Z5361 u100 100)⟩,⟨⟨(R u84 Z1010 84),Z6248,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2256,(R (R Z7764 u28 28) u116 116),Z2256,Z2256⟩,Z4099,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5517 u93 93) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z6348 u119 119),Z1076,Z1076⟩,⟨(R u126 Z2382 126),(R Z7799 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z4323 u100 100)⟩,⟨⟨(R u7 Z342 7),Z5640,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1337 u94 94),(R Z6596 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2672,(R Z4966 u93 93)⟩,⟨⟨Z599,Z5780,Z599,Z599⟩,⟨Z1640,Z6924,Z1640,Z1640⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z5270⟩,⟨⟨(R u65 Z849 65),(R Z6026 u119 119),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z7593 u28 28),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3469,Z5415⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5549 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1126 u94 94),(R Z6410 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4455 u117 117)⟩,⟨⟨Z446,(R (R Z5668 u100 100) u117 117),Z446,Z446⟩,⟨Z1390,(R (R Z6672 u101 101) u119 119),Z1390,Z1390⟩,(R u126 Z2813 126),(R Z5000 u100 100)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5832 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1720,(R Z7023 u101 101),Z1720,Z1720⟩,(R u126 Z3205 126),Z5305⟩,⟨⟨(R u84 Z903 84),(R Z6092 u111 111),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7650 u28 28) u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3522,Z5437⟩⟩,⟨⟨⟨Z141,(R Z5579 u93 93),Z141,Z141⟩,⟨Z1197,(R Z6466 u99 99),Z1197,Z1197⟩,Z2560,Z4639⟩,⟨⟨Z483,(R Z5696 u100 100),Z483,Z483⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6783 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z5048⟩,⟨⟨(R u7 Z713 7),(R Z5857 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1761 u100 100),(R (R Z7256 u28 28) u119 119),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3319,Z5345⟩,⟨⟨(R u84 Z947 84),Z6188,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u43 Z2207 43),(R Z7737 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3823,Z5466⟩⟩,⟨⟨⟨Z290,Z5612,Z290,Z290⟩,⟨(R u57 Z1248 57),(R Z6526 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2620,Z4723⟩,⟨⟨(R u76 Z582 76),Z5745,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1559,(R Z6861 u116 116),Z1559,Z1559⟩,(R u121 Z2959 121),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u76 Z796 76),Z5978,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1876,(R Z7392 u111 111),Z1876,Z1876⟩,Z3378,Z5380⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6264,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u76 Z2284 76),(R (R (R Z7768 u28 28) u116 116) u119 119),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R Z4199 u93 93),Z5492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5525 u93 93) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z6358,Z1088,Z1088⟩,⟨(R u126 Z2390 126),(R (R Z7817 u116 116) u119 119),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z4391 u93 93)⟩,⟨⟨(R u1 Z398 1),Z5645,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z6622 u116 116),Z1341,Z1341⟩,Z2680,(R Z4973 u93 93)⟩,⟨⟨Z620,Z5786,Z620,Z620⟩,⟨(R Z1655 u94 94),(R Z6939 u99 99),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z3119 u116 116),Z5275⟩,⟨⟨Z864,Z6044,Z864,Z864⟩,⟨Z2083,Z7597,Z2083,Z2083⟩,Z3488,(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5563 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z6422 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2503 u111 111),(R Z4489 u100 100)⟩,⟨⟨(R Z461 u12 12),(R Z5681 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1421,(R (R Z6708 u111 111) u119 119),Z1421,Z1421⟩,Z2826,Z5029⟩,⟨⟨Z680,(R Z5839 u117 117),Z680,Z680⟩,⟨Z1729,Z7060,Z1729,Z1729⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z5315 u100 100)⟩,⟨⟨Z907,Z6120,Z907,Z907⟩,⟨Z2173,Z7656,Z2173,Z2173⟩,Z3547,Z5441⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5587 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1205 u20 20),(R Z6484 u111 111),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4659 u117 117)⟩,⟨⟨Z493,(R (R Z5702 u100 100) u117 117),Z493,Z493⟩,⟨(R u84 Z1438 84),(R (R Z6841 u28 28) u99 99),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u57 Z2945 57),(R Z5196 u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z5864 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u43 Z1779 43),(R (R Z7276 u99 99) u116 116),(R u43 Z1779 43),(R u43 Z1779 43)⟩,Z3323,(R Z5352 u100 100)⟩,⟨⟨(R u84 Z997 84),(R Z6208 u99 99),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u43 Z2243 43),(R (R Z7741 u28 28) u99 99),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z4055,Z5470⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5625,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1271 121),(R Z6538 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2634 u59 59) u179 179),Z4935⟩,⟨⟨(R u76 Z587 76),(R Z5764 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 Z1566 63),Z6884,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 Z2963 121),Z5245⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5990 u28 28),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R Z1894 u39 39),(R (R Z7451 u28 28) u116 116),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3385,Z5398⟩,⟨⟨Z1023,(R Z6288 u116 116),Z1023,Z1023⟩,⟨Z2313,(R Z7774 u116 116),Z2313,Z2313⟩,(R Z4239 u117 117),Z5497⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5530 u93 93) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6370,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u43 Z2402 43),(R (R (R Z7831 u99 99) u111 111) u119 119),(R u43 Z2402 43),(R u43 Z2402 43)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u65 Z418 65),(R Z5653 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z6644 u99 99) u111 111),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,Z2735,Z4984⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5821,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u1 Z1663 1),(R Z6997 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u121 Z3156 121) 126),Z5292⟩,⟨⟨(R Z885 u20 20),Z6054,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z7615 u99 99) u111 111),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3498,(R Z5426 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5568 u93 93) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z6442 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2518 57),Z4535⟩,⟨⟨Z473,(R Z5687 u100 100),Z473,Z473⟩,⟨(R u84 Z1425 84),Z6715,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u63 Z2836 63),Z5036⟩,⟨⟨Z693,Z5844,Z693,Z693⟩,⟨Z1744,(R Z7075 u99 99),Z1744,Z1744⟩,(R u126 Z3302 126),Z5325⟩,⟨⟨Z915,Z6136,Z915,Z915⟩,⟨Z2185,(R Z7682 u111 111),Z2185,Z2185⟩,Z3645,(R Z5447 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5592 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1223,(R Z6496 u28 28),Z1223,Z1223⟩,Z2596,(R Z4679 u117 117)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5712,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1461,(R (R Z6846 u28 28) u116 116),Z1461,Z1461⟩,(R u121 Z2949 121),(R Z5210 u100 100)⟩,⟨⟨Z758,Z5956,Z758,Z758⟩,⟨Z1822,(R Z7289 u119 119),Z1822,Z1822⟩,Z3352,(R Z5357 u100 100)⟩,⟨⟨(R u84 Z1002 84),(R Z6232 u119 119),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u43 Z2248 43),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z4079,Z5483⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5629,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1288,(R (R Z6548 u28 28) u101 101),Z1288,Z1288⟩,(R (R (R Z2662 u99 99) u116 116) u119 119),Z4947⟩,⟨⟨(R u76 Z591 76),Z5769,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z6891 u28 28),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5251 u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z6002 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z7530 u28 28) u119 119),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3413,Z5403⟩,⟨⟨Z1041,Z6304,Z1041,Z1041⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7780 u99 99) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4295,(R Z5504 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5514 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z6328 u101 101),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R Z2347 u101 101) u111 111),(R (R Z7794 u111 111) u116 116),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u7 Z337 7),Z5636,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6576 u99 99),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2668,Z4958⟩,⟨⟨(R u76 Z596 76),(R Z5775 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6899 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z3069 u107 107) u127 127),(R Z5256 u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z6020 u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1963 104),(R Z7589 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3443,Z5410⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5545 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,(R Z6400 u119 119),Z1118,Z1118⟩,Z2454,Z4439⟩,⟨⟨(R u65 Z431 65),(R Z5665 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R Z6660 u101 101),Z1385,Z1385⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4997 u100 100)⟩,⟨⟨Z654,(R Z5828 u117 117),Z654,Z654⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z7007 u116 116),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R u126 Z3201 126),Z5301⟩,⟨⟨Z897,Z6068,Z897,Z897⟩,⟨(R u121 Z2128 121),(R (R Z7646 u28 28) u101 101),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3517,Z5433⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5575 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z6452,Z1182,Z1182⟩,(R u121 Z2542 121),Z4623⟩,⟨⟨(R u76 Z480 76),(R Z5693 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u76 Z1430 76),(R Z6738 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5044⟩,⟨⟨(R Z704 u94 94),(R Z5853 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1758,(R Z7217 u28 28),Z1758,Z1758⟩,(R Z3315 u127 127),(R Z5338 u93 93)⟩,⟨⟨(R Z942 u20 20),Z6176,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u43 Z2196 43),(R Z7733 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3670,(R Z5452 u100 100)⟩⟩,⟨⟨⟨Z269,Z5606,Z269,Z269⟩,⟨(R u57 Z1242 57),(R Z6512 u101 101),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2612 u116 116),Z4703⟩,⟨⟨(R u76 Z579 76),Z5741,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1553,(R Z6855 u119 119),Z1553,Z1553⟩,(R u121 Z2956 121),(R Z5228 u93 93)⟩,⟨⟨Z778,Z5972,Z778,Z778⟩,⟨Z1833,(R Z7364 u101 101),Z1833,Z1833⟩,Z3372,Z5371⟩,⟨⟨(R u84 Z1013 84),Z6252,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2259,(R (R Z7765 u28 28) u119 119),Z2259,Z2259⟩,Z4103,Z5489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5519 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z6352,Z1077,Z1077⟩,⟨(R u126 Z2384 126),(R (R Z7801 u99 99) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z4343⟩,⟨⟨Z387,Z5641,Z387,Z387⟩,⟨Z1338,(R Z6600 u119 119),Z1338,Z1338⟩,Z2674,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨Z606,Z5781,Z606,Z606⟩,⟨Z1649,(R Z6925 u99 99),Z1649,Z1649⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z5271⟩,⟨⟨(R u65 Z854 65),(R Z6028 u119 119),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z7594 u28 28) u111 111),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3470,(R Z5418 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5560 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u94 94),(R Z6412 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4459⟩,⟨⟨Z450,(R Z5669 u100 100),Z450,Z450⟩,⟨Z1391,(R Z6692 u111 111),Z1391,Z1391⟩,(R u126 Z2815 126),Z5010⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5833 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1723,(R (R Z7024 u101 101) u111 111),Z1723,Z1723⟩,(R u126 Z3207 126),(R Z5307 u117 117)⟩,⟨⟨(R u84 Z904 84),(R Z6094 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7651 u28 28) u119 119),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3524,Z5438⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5581 u93 93) u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1198,(R Z6468 u99 99),Z1198,Z1198⟩,Z2563,Z4649⟩,⟨⟨Z485,(R (R Z5698 u100 100) u117 117),Z485,Z485⟩,⟨(R u84 Z1435 84),(R Z6808 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u104 Z2920 104),Z5049⟩,⟨⟨(R u7 Z714 7),(R Z5858 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1762 u100 100),(R Z7258 u99 99),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3320,(R Z5348 u117 117)⟩,⟨⟨(R u84 Z952 84),Z6192,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R Z7738 u28 28) u111 111),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3854,Z5467⟩⟩,⟨⟨⟨Z292,(R Z5613 u117 117),Z292,Z292⟩,⟨(R u57 Z1254 57),(R Z6528 u116 116),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2623,(R Z4925 u100 100)⟩,⟨⟨(R u76 Z583 76),(R Z5748 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u63 Z1560 63),(R Z6865 u99 99),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u121 Z2960 121),(R Z5233 u93 93)⟩,⟨⟨(R u76 Z797 76),Z5982,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1879,(R Z7413 u28 28),Z1879,Z1879⟩,Z3380,Z5394⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6268 u99 99),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u76 Z2287 76),(R Z7769 u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z4205 u100 100),Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5526 u93 93) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6360,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u126 Z2391 126),(R (R Z7828 u99 99) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u1 Z404 1),(R Z5647 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1352,(R Z6628 u119 119),Z1352,Z1352⟩,Z2683,(R Z4977 u93 93)⟩,⟨⟨Z623,Z5817,Z623,Z623⟩,⟨(R Z1656 u94 94),(R Z6961 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z3120,Z5285⟩,⟨⟨Z873,Z6046,Z873,Z873⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7598 u99 99),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3489,(R Z5423 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5564 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z6424 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2507,(R Z4491 u100 100)⟩,⟨⟨(R u76 Z469 76),(R Z5682 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1422 84),(R (R Z6710 u116 116) u119 119),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u63 Z2827 63),Z5031⟩,⟨⟨Z683,Z5840,Z683,Z683⟩,⟨Z1730,(R Z7061 u99 99),Z1730,Z1730⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z5319⟩,⟨⟨Z908,Z6124,Z908,Z908⟩,⟨Z2177,(R Z7658 u116 116),Z2177,Z2177⟩,Z3613,(R Z5443 u100 100)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5588 u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1207 u20 20),(R Z6486 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4661⟩,⟨⟨(R u43 Z512 43),(R (R Z5703 u100 100) u117 117),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u76 Z1439 76),(R (R Z6842 u28 28) u101 101),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u57 Z2946 57),Z5201⟩,⟨⟨(R u7 Z722 7),Z5866,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u39 39),(R (R Z7277 u99 99) u119 119),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3325,(R Z5353 u100 100)⟩,⟨⟨(R u84 Z998 84),(R Z6212 u101 101),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u43 Z2244 43),(R (R Z7746 u28 28) u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z4059,Z5471⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5626,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),(R (R Z6542 u28 28) u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2635 u59 59) u179 179),(R Z4940 u100 100)⟩,⟨⟨(R u76 Z588 76),Z5765,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6886,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u121 Z2964 121),(R Z5247 u100 100)⟩,⟨⟨Z811,(R Z5992 u28 28),Z811,Z811⟩,⟨(R Z1897 u39 39),(R Z7491 u28 28),(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3386,(R Z5399 u117 117)⟩,⟨⟨Z1025,(R Z6292 u119 119),Z1025,Z1025⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7776 u99 99) u101 101),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4245,(R Z5499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5535 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R Z6374 u99 99),Z1103,Z1103⟩,⟨(R u63 Z2404 63),(R (R (R Z7852 u111 111) u116 116) u119 119),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u65 Z424 65),(R Z5656 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z6646 u99 99) u116 116),Z1372,Z1372⟩,Z2738,Z4989⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5823,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z6999 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z3195 126),Z5296⟩,⟨⟨(R Z887 u20 20),Z6056,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2115 121),(R Z7627 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3500,(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5569 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z6444 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2521 57),(R Z4539 u117 117)⟩,⟨⟨Z476,(R Z5688 u100 100),Z476,Z476⟩,⟨(R u76 Z1426 76),Z6716,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2838,Z5037⟩,⟨⟨(R Z699 u94 94),Z5845,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,(R Z7097 u28 28),Z1746,Z1746⟩,(R u126 Z3303 126),(R (R Z5328 u93 93) u100 100)⟩,⟨⟨Z917,Z6138,Z917,Z917⟩,⟨Z2186,(R (R Z7690 u28 28) u99 99),Z2186,Z2186⟩,Z3649,(R Z5448 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5593 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1226 84),Z6500,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2607 u116 116),Z4683⟩,⟨⟨(R u76 Z574 76),Z5715,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z6847 u28 28) u119 119),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2950 121),(R Z5218 u117 117)⟩,⟨⟨Z761,Z5960,Z761,Z761⟩,⟨Z1826,(R Z7297 u28 28),Z1826,Z1826⟩,Z3353,(R Z5358 u100 100)⟩,⟨⟨(R u84 Z1004 84),Z6236,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u43 Z2250 43),(R (R (R Z7753 u28 28) u99 99) u119 119),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z4083,(R Z5484 u117 117)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5630,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1296,(R (R Z6560 u28 28) u111 111),Z1296,Z1296⟩,(R (R Z2663 u99 99) u116 116),Z4950⟩,⟨⟨(R u76 Z592 76),(R Z5770 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1606,(R Z6894 u99 99),Z1606,Z1606⟩,(R u126 (R u121 Z2998 121) 126),(R Z5252 u100 100)⟩,⟨⟨(R u1 Z825 1),(R Z6004 u99 99),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1946 u40 40) u46 46) u166 166),Z7531,(R (R (R Z1946 u40 40) u46 46) u166 166),(R (R (R Z1946 u40 40) u46 46) u166 166)⟩,Z3422,(R Z5404 u117 117)⟩,⟨⟨Z1044,Z6308,Z1044,Z1044⟩,⟨(R (R Z2321 u61 61) u173 173),(R (R Z7781 u99 99) u119 119),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,(R Z4299 u117 117),Z5506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23727 ok23727)
