import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27659 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495645195) (lf 90117) (lf 90117)) (node (lf 3422904355) (lf 1117018059967381604) (lf 3422904355) (lf 3422904355)) (node (lf 125907840311491) (lf 6494019602851450667020) (lf 125907840311491) (lf 125907840311491)) (lf 62129856929895)) (node (node (lf 1269899) (lf 7379508363183486566428) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 1130496974890811412) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 7010528450110397169700) (lf 114912724082829) (lf 114912724082829)) (lf 16577781943)) (node (node (lf 12013707411) (lf 8265096207105371308084) (lf 12013707411) (lf 12013707411)) (node (lf 1974449) (lf 1130507971215212582) (lf 1974449) (lf 1974449)) (lf 1745107) (lf 3277079)) (node (node (lf 12416393365) (lf 9150666026733141884986) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 138002265997386) (lf 1531963) (lf 1531963)) (lf 6778806339) (lf 1116976279800709144))) (node (node (node (lf 1204363) (lf 1117024657037197323) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1103475376321282056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167501956) (lf 7010438369321756573716) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7584202800)) (node (node (lf 6346382602072256233604) (lf 9150593952646429409308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1130493676490096662) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 936839987864404006) (lf 7449731147) (lf 7449731147)) (lf 7986733119)) (node (node (lf 46732801122309) (lf 9150666023434607001652) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824099) (lf 1130514568553513002) (lf 12550824099) (lf 12550824099)) (lf 134154714382484) (lf 3195179)) (node (node (lf 837755303000948874) (lf 8412724213885960978504) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638576148511) (lf 828743704423596040) (lf 34638576148511) (lf 34638576148511)) (lf 15369789637) (lf 94567328858156))) (node (node (node (lf 4630814725) (lf 837753099614896152) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 1103512759717183496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712329) (lf 936849887495585812) (lf 1712329) (lf 1712329)) (lf 811091)) (node (node (lf 1302667) (lf 8265042159511796252716) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 134702523695130) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 936853188446388286) (lf 62128917192781) (lf 62128917192781)) (lf 3227907)) (node (node (lf 117108525670533) (lf 1116992771199811638) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 1103503966308384816) (lf 34638307581975) (lf 34638307581975)) (lf 66526426767385) (lf 3162443)) (node (node (lf 6375596059) (lf 1117004865827848268) (lf 6375596059) (lf 6375596059)) (node (lf 1564849) (lf 936849886690279432) (lf 1564849) (lf 1564849)) (lf 1892519) (lf 918834388870463542))) (node (node (node (lf 79791760533807327459983364) (lf 8412670144302153367576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 1103486371706159116) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 6272631660065350516762) (lf 113813212455107) (lf 113813212455107)) (lf 1728691)) (node (node (lf 11879456909) (lf 7527091336166825705524) (lf 11879456909) (lf 11879456909)) (node (lf 1369121227842879504) (lf 138001058660388) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 123709085556881) (lf 3293453)) (node (node (lf 10268893331) (lf 954865381624414266) (lf 10268893331) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 1130514569895690302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12913153249393756454942) (lf 3285391)) (node (node (lf 15100797081) (lf 1117015860944044122) (lf 15100797081) (lf 15100797081)) (node (lf 1859779) (lf 7231790286609372577804) (lf 1859779) (lf 1859779)) (lf 1117024664420122824) (lf 112159514902604)))) (node (node (node (node (lf 286727) (lf 1117015860944044043) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 1117024657037197418) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342661) (lf 7010555458514021908492) (lf 112713432342661) (lf 112713432342661)) (lf 7449960527)) (node (node (lf 24740152582149) (lf 837755298638151708) (lf 24740152582149) (lf 24740152582149)) (node (lf 783720904639398026) (lf 138001058529300) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 7453250308979743342630) (lf 130306155323533) (lf 130306155323533)) (lf 8121139288)) (node (node (lf 14161207443) (lf 98963160776756) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1103496269055787046) (lf 3959857203) (lf 3959857203)) (lf 1728659) (lf 3195163)) (node (node (lf 1269787) (lf 9150503904843137646664) (lf 1269787) (lf 1269787)) (node (lf 34088820293674) (lf 138002668650576) (lf 34088820293674) (lf 34088820293674)) (lf 7181459491) (lf 837755301926486044))) (node (node (node (lf 1597587) (lf 8486204919017992585240) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 134702523547656) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695939) (lf 6272631656766815633428) (lf 1695939) (lf 1695939)) (lf 16175194321)) (node (node (lf 7527046286980775231620) (lf 9150666010240467468316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 138001058545686) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 101166478983210) (lf 14966989007) (lf 14966989007)) (lf 7919616062)) (node (node (lf 83418980840616371656237060) (lf 7822320307239519846454) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3557179428) (lf 1130525563669954602) (lf 3557179428) (lf 3557179428)) (lf 1826967) (lf 3178801)) (node (node (lf 15944663597068) (lf 9150593976835685220424) (lf 15944663597068) (lf 15944663597068)) (node (lf 4228309023) (lf 828747002958528520) (lf 4228309023) (lf 4228309023)) (lf 130307497435301) (lf 1116987274916986924))) (node (node (node (lf 13221568645) (lf 7527172385566955733016) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 1103464381473275916) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 7674755343157132083220) (lf 114912455598217) (lf 114912455598217)) (lf 2023669)) (node (node (lf 1695903) (lf 954857686116761644) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1130514567479771162) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 107764488273988) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3318163)) (node (node (lf 7822122132367603810436) (lf 9150611981338590085174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 138001461477438) (lf 105015777091751) (lf 105015777091751)) (lf 52232909840411) (lf 3342667)) (node (node (lf 1302683) (lf 8412724220483030745172) (lf 1302683) (lf 1302683)) (node (lf 2105521) (lf 8191237149027105013768) (lf 2105521) (lf 2105521)) (lf 16175128805) (lf 100062672109579))) (node (node (node (lf 9731907717) (lf 9150539907251877609496) (lf 9731907717) (lf 9731907717)) (node (lf 1351817) (lf 1103496267310956556) (lf 1351817) (lf 1351817)) (node (lf 113263322349706) (lf 6494019610548032061466) (lf 113263322349706) (lf 113263322349706)) (lf 2007253)) (node (node (lf 14026940553) (lf 819754095341912116) (lf 14026940553) (lf 14026940553)) (node (lf 1369155862660497424) (lf 1103496268921569316) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 132506252353681) (lf 3244303)) (node (node (lf 819742003801809042) (lf 102261695660090) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416639157) (lf 138001460691006) (lf 12416639157) (lf 12416639157)) (lf 53332690018385) (lf 3187075)) (node (node (lf 1286289) (lf 1080990361923141722) (lf 1286289) (lf 1286289)) (node (lf 55530505150531) (lf 8191020978444014092300) (lf 55530505150531) (lf 55530505150531)) (lf 60480320979018) (lf 1080976070084001868)))) (node (node (node (node (lf 286739) (lf 126453166194790) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1130484879457419272) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 909828289194442764) (lf 117111747289221) (lf 117111747289221)) (lf 131957436235950)) (node (node (lf 80999653353768227677749252) (lf 8412616103305648078876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1103496267847827476) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 882806693175001126) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2105595)) (node (node (lf 1220629) (lf 1008905279691817012) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 1130525563401519142) (lf 3959840787) (lf 3959840787)) (lf 48384216547396) (lf 3195173)) (node (node (lf 85231410240267290920763402) (lf 954873079279550536) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 138003608223832) (lf 105015911276699) (lf 105015911276699)) (lf 15504007363) (lf 85771235967004))) (node (node (node (lf 872488965) (lf 8264916047727113371672) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 1103489669972656136) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 6494019607249497178132) (lf 1646665) (lf 1646665)) (lf 132507057660081)) (node (node (lf 253963) (lf 9150404810258172526636) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 134700241453078) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 882806693846089776) (lf 16040714443) (lf 16040714443)) (lf 2105593)) (node (node (lf 117108525670547) (lf 9150485880549023481910) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 1130507971886301232) (lf 99517816152213) (lf 99517816152213)) (lf 66526963769429) (lf 3326257)) (node (node (lf 10537361557) (lf 1117002666804592712) (lf 10537361557) (lf 10537361557)) (node (lf 12819325087) (lf 7674593206973476683784) (lf 12819325087) (lf 12819325087)) (lf 65428391780391) (lf 954862086377865268))) (node (node (node (lf 11074183301) (lf 8412616101106624823320) (lf 11074183301) (lf 11074183301)) (node (lf 1368229) (lf 1130493675819008012) (lf 1368229) (lf 1368229)) (node (lf 50032947060803) (lf 6272631657866327261206) (lf 50032947060803) (lf 50032947060803)) (lf 2056439)) (node (node (lf 1140957193) (lf 1008900881645305900) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 1130525562596212762) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 1071971072872398928) (lf 132505178595533) (lf 132505178595533)) (lf 3227913)) (node (node (lf 7822230220957885309060) (lf 7822320309438543102010) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642841255) (lf 134704134553680) (lf 105015642841255) (lf 105015642841255)) (lf 51683154018330) (lf 3178841)) (node (node (lf 10671579287) (lf 9150593983432754987092) (lf 10671579287) (lf 10671579287)) (node (lf 5570650179) (lf 5534689831825006821388) (lf 5570650179) (lf 5570650179)) (lf 2040039) (lf 102263910252602))) (node (node (node (lf 13490135177) (lf 8855446045267516456984) (lf 13490135177) (lf 13490135177)) (node (lf 1515657) (lf 1130525561656688652) (lf 1515657) (lf 1515657)) (node (lf 42336231399437) (lf 855785094605422618) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495)) (node (node (lf 1204243) (lf 9150422829054728552500) (lf 1204243) (lf 1204243)) (node (lf 1450159) (lf 1130525563267301412) (lf 1450159) (lf 1450159)) (lf 8855446076609906966672) (lf 3178773)) (node (node (lf 48929945346057) (lf 8486511182484352008250) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622839) (lf 1103496271069052996) (lf 16711622839) (lf 16711622839)) (lf 6510280784) (lf 810731505138958360)) (node (node (lf 1843353) (lf 1117024657037197402) (lf 1843353) (lf 1843353)) (node (lf 55531042054213) (lf 6051225687487578062860) (lf 55531042054213) (lf 55531042054213)) (lf 16175177957) (lf 1008922874092453972)))) (node (node (node (node (lf 1138821) (lf 131950724382826) (lf 1138821) (lf 1138821)) (node (lf 29140078338083) (lf 1103472077786349576) (lf 29140078338083) (lf 29140078338083)) (node (lf 7822338331541218279556) (lf 855760900920426508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407076245678)) (node (node (lf 112711552868493) (lf 9150539909450900865052) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 1130525562193559572) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 999900283486847014) (lf 5436465227) (lf 5436465227)) (lf 2007277)) (node (node (lf 46731190542357) (lf 1035926877456089140) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 134702523826218) (lf 12148170899) (lf 12148170899)) (lf 117112149942421) (lf 3260711)) (node (node (lf 102814874558611) (lf 1026930672914874440) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004372998013082) (lf 5460866824533992112136) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 6778798148) (lf 837764092583575559))) (node (node (node (lf 1409392645) (lf 8264952076524132401176) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 1103496267042521096) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 7010555462912068419604) (lf 48933703852041) (lf 48933703852041)) (lf 9445818464107209818288)) (node (node (lf 1187979) (lf 8264979109117012951084) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1130493676758532122) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 7674728336952530599984) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 99516071190661) (lf 954863183674900534) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098977826827436180) (lf 1103496269726875696) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 66526426865689) (lf 3195205)) (node (node (lf 86321998758028) (lf 8412724216084984234060) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911309471) (lf 828759097586614280) (lf 105015911309471) (lf 105015911309471)) (lf 15504007335) (lf 1116991672963498036))) (node (node (node (lf 188423) (lf 9150485864056349065240) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 1103478675124649996) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 7453250300183650320406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056403)) (node (node (lf 5435957257) (lf 1080958476085968940) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1130496975964553252) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 8781587038866296668234) (lf 123709085556937) (lf 123709085556937)) (lf 3178765)) (node (node (lf 10256524826167014998022) (lf 9150485882748046737466) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505322647) (lf 138003608961118) (lf 135802505322647) (lf 135802505322647)) (lf 6510338127) (lf 3277151)) (node (node (lf 14966841503) (lf 9150621005030519259220) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (lf 1876169) (lf 102263910383674))) (node (node (node (lf 221195) (lf 9150620972045170425880) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1103472078591655956) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336164282380) (lf 855768597501820954) (lf 42336164282380) (lf 42336164282380)) (lf 7986798647)) (node (node (lf 3422773267) (lf 8855337974269622157364) (lf 3422773267) (lf 3422773267)) (node (lf 16174686381) (lf 1103478676869480486) (lf 16174686381) (lf 16174686381)) (lf 6107603027) (lf 3293461)) (node (node (lf 101715094462613) (lf 9150611983537613340730) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 1103512763743715396) (lf 12416622745) (lf 12416622745)) (lf 140752589668560) (lf 83572212580376)) (node (node (lf 2617548835) (lf 1117015860944126048) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 828747003226963980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676909) (lf 7114276871))))) (node (node (node (node (node (lf 155653) (lf 136348770959450) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 9150666049822886068324) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182403) (lf 828755799320117260) (lf 125908377182403) (lf 125908377182403)) (lf 7584211051)) (node (node (lf 1400971) (lf 8486313007608072929308) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 1103478675661520916) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 101166076330020) (lf 112713566560397) (lf 112713566560397)) (lf 2023607)) (node (node (lf 14161191059) (lf 8486457135990288580660) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 1103489671985922086) (lf 16174686353) (lf 16174686353)) (lf 14295916739) (lf 3293463)) (node (node (lf 101715094446217) (lf 7822338331533634011208) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115755) (lf 1130525565817438282) (lf 34638576115755) (lf 34638576115755)) (lf 7181492323) (lf 774704907143184412))) (node (node (node (lf 1335435) (lf 1117024658312331376) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 1130496974085505032) (lf 11611185315) (lf 11611185315)) (node (lf 1646787) (lf 6051225691885624573972) (lf 1646787) (lf 1646787)) (lf 16175194349)) (node (node (lf 7526974222789667537028) (lf 9150611967044938924060) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 1130494776001740822) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 7010555475006696325162) (lf 7449862223) (lf 7449862223)) (lf 7449862207)) (node (node (lf 83417800140907063963435012) (lf 837769592289312822) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 1130517867088445482) (lf 12550824083) (lf 12550824083)) (lf 1827027) (lf 3244331)) (node (node (lf 837756402512576650) (lf 8486511190180933402696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341815) (lf 666607517547266056) (lf 4228341815) (lf 4228341815)) (lf 125909316706469) (lf 1008900883859898412))) (node (node (node (lf 9463472261) (lf 8264979098121896673304) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1130534357481406472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399305) (lf 101165002588180) (lf 14027399305) (lf 14027399305)) (lf 811059)) (node (node (lf 1433739) (lf 9150485875051465343020) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 138001058578458) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 104465953390654) (lf 62128917192777) (lf 62128917192777)) (lf 3252619)) (node (node (lf 117110136348821) (lf 1008906379203444790) (lf 117110136348821) (lf 117110136348821)) (node (lf 65425170161703) (lf 1130525564072607792) (lf 65425170161703) (lf 65425170161703)) (lf 12691792317210304249880) (lf 3195211)) (node (node (lf 4228112407) (lf 9150666036628746534988) (lf 4228112407) (lf 4228112407)) (node (lf 2105535) (lf 101164197281800) (lf 2105535) (lf 2105535)) (lf 16040911075) (lf 954863185889493046))) (node (node (node (lf 9740205138888510980100) (lf 8486457120597125791768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450149) (lf 1130507969470382092) (lf 1450149) (lf 1450149)) (node (lf 927853687049044106) (lf 6493992588950267789338) (lf 927853687049044106) (lf 927853687049044106)) (lf 9224480056518695862450)) (node (node (lf 14026940557) (lf 7822239241346715402292) (lf 14026940557) (lf 14026940557)) (node (lf 1369155862660497452) (lf 1130507971080994852) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 132505178579089) (lf 3326221)) (node (node (lf 10671562903) (lf 9150539925943575281722) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651826838) (lf 1103496270666399806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321423) (lf 3309935)) (node (node (lf 1843359) (lf 125351439925338) (lf 1843359) (lf 1843359)) (node (lf 14161633475) (lf 7453151215494289850380) (lf 14161633475) (lf 14161633475)) (lf 61030076801099) (lf 1008918476045942860)))) (node (node (node (node (lf 548871) (lf 1117018059967332363) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 1103458883646619656) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 7674638245168773726220) (lf 125908377215173) (lf 125908377215173)) (lf 7449960495)) (node (node (lf 24740957921293) (lf 9150422815860589019164) (lf 24740957921293) (lf 24740957921293)) (node (lf 837765199746654346) (lf 1130507970007253012) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 8781415882289246978086) (lf 130305886822541) (lf 130305886822541)) (lf 991320)) (node (node (lf 12013756563) (lf 1116991671688183860) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 1130517866820010022) (lf 3557187603) (lf 3557187603)) (lf 1744981) (lf 3244315)) (node (node (lf 50029725442067) (lf 954873078205808712) (lf 50029725442067) (lf 50029725442067)) (node (lf 34088820293658) (lf 1130525566220091472) (lf 34088820293658) (lf 34088820293658)) (lf 15504023779) (lf 954848892238331932))) (node (node (node (lf 1597603) (lf 9150287705672744402968) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 138001058430984) (lf 125905692565667) (lf 125905692565667)) (node (lf 1892547) (lf 7453223277486374420500) (lf 1892547) (lf 1892547)) (lf 16175194289)) (node (node (lf 139275) (lf 8264952087519248678956) (lf 139275) (lf 139275)) (node (lf 1062946280693907596) (lf 1130507970141470742) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 1071957877793341482) (lf 16040730831) (lf 16040730831)) (lf 7382745150)) (node (node (lf 99516071190675) (lf 8265042165009354391606) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557179412) (lf 1130534359763107882) (lf 3557179412) (lf 3557179412)) (lf 2023575) (lf 3211569)) (node (node (lf 1946370068) (lf 9150611991234194735176) (lf 1946370068) (lf 1946370068)) (node (lf 11732412989545260630046) (lf 693629115311538184) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9003074083391570215076) (lf 819754097556504628))) (node (node (node (lf 10000375941) (lf 7822320290746845429784) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652258) (lf 1130485979237498892) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490495625) (lf 1071938082557329428) (lf 13490495625) (lf 13490495625)) (lf 2056437)) (node (node (lf 1695919) (lf 9150539918246993887276) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1103496268250480666) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298454544) (lf 1071964475802632260) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3350935)) (node (node (lf 7822230220957885309074) (lf 9150620988537844842550) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091735) (lf 134703329247300) (lf 105015777091735) (lf 105015777091735)) (lf 50033349713947) (lf 3178833)) (node (node (lf 1302679) (lf 8486511196778003169364) (lf 1302679) (lf 1302679)) (node (lf 140750240546992) (lf 909801897425715208) (lf 140750240546992) (lf 140750240546992)) (lf 1892581) (lf 100064887128118))) (node (node (node (lf 10268778629) (lf 1116976278525394968) (lf 10268778629) (lf 10268778629)) (node (lf 12416589961) (lf 1130517865075179532) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 828755800259641370) (lf 1679437) (lf 1679437)) (lf 2007221)) (node (node (lf 1450129) (lf 9150404814656219037748) (lf 1450129) (lf 1450129)) (node (lf 1369155862660481040) (lf 1130517866685792292) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 8855446076609906966728) (lf 3260687)) (node (node (lf 1253401) (lf 1080966172667232314) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 1130525565012131902) (lf 101717107974297) (lf 101717107974297)) (lf 53332622901328) (lf 3219847)) (node (node (lf 15100780689) (lf 1117019159478976602) (lf 15100780689) (lf 15100780689)) (node (lf 55531042021443) (lf 8781316788803793485836) (lf 55531042021443) (lf 55531042021443)) (lf 60480320978986) (lf 1117004865827602439)))) (node (node (node (node (lf 548883) (lf 1080990363735162982) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1103464381204840456) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 936849886958714892) (lf 125907840311429) (lf 125907840311429)) (lf 1080995317645164718)) (node (node (lf 81000833945388945089052676) (lf 9150485866255372320796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1130517865612050452) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 909828290939273254) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056429)) (node (node (lf 29139004465171) (lf 8855446060660679245876) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 1103512761730449446) (lf 12282405043) (lf 12282405043)) (lf 48384216547348) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 8855392028460266979400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 134706147213400) (lf 105015911211163) (lf 105015911211163)) (lf 15504007331) (lf 1116978478823964700))) (node (node (node (lf 1409359877) (lf 9150359763266782461976) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 1130511267736879112) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852101) (lf 7010528441314304147476) (lf 48933703852101) (lf 48933703852101)) (lf 17248952529)) (node (node (lf 385055) (lf 7379535393577343860780) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 137998776336406) (lf 3288719403) (lf 3288719403)) (node (lf 1827023) (lf 936849889374634032) (lf 1827023) (lf 1827023)) (lf 17248952545)) (node (node (lf 117110136283283) (lf 8265060179407863906358) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 1103489672657010736) (lf 101716973625493) (lf 101716973625493)) (lf 53332287332377) (lf 3211583)) (node (node (lf 10537361549) (lf 9150666034429723279432) (lf 10537361549) (lf 10537361549)) (node (lf 12819292335) (lf 747672310840082440) (lf 12819292335) (lf 12819292335)) (lf 64878568857698) (lf 98965375369268))) (node (node (node (lf 13221666949) (lf 8486403077401597247512) (lf 13221666949) (lf 13221666949)) (node (lf 12416589991) (lf 1103473177566429196) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 828753600967917590) (lf 58829979623499) (lf 58829979623499)) (lf 2023651)) (node (node (lf 3288473613) (lf 9150593961442522431532) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 1130534358689366042) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 130854232637528) (lf 123709085573321) (lf 123709085573321)) (lf 3260681)) (node (node (lf 1237015) (lf 8265042167208377647162) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 138002669437008) (lf 105015642841239) (lf 105015642841239)) (lf 50033282596890) (lf 3277145)) (node (node (lf 12819095707) (lf 1026937270387376212) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 5682263784414951669772) (lf 6644392003) (lf 6644392003)) (lf 1892553) (lf 1008908580441292858))) (node (node (node (lf 900803498022609028) (lf 9150593950447406153752) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 828759099600830600) (lf 1130534357749841932) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388872717) (lf 909828290133966874) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447)) (node (node (lf 1543675923) (lf 7822320306140008218676) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 1103512761596231716) (lf 16174686383) (lf 16174686383)) (lf 8855446076609906933904) (lf 3195157)) (node (node (lf 48929945329673) (lf 1008908578226700346) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 134703328460868) (lf 12416639129) (lf 12416639129)) (lf 15101321425) (lf 819738704393715736)) (node (node (lf 1843345) (lf 9150612004428334268512) (lf 1843345) (lf 1843345)) (node (lf 55531042086981) (lf 6125012663782550487052) (lf 55531042086981) (lf 55531042086981)) (lf 16175177933) (lf 116557561544788)))) (node (node (node (node (lf 1204357) (lf 136347495776263) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 1130493675550572552) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 5682272796012252938260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1974385)) (node (node (lf 95118293049477) (lf 1116978477548650524) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299309604) (lf 1103512760522489876) (lf 26391299309604) (lf 26391299309604)) (node (lf 6376005711) (lf 1071957877524906022) (lf 6376005711) (lf 6376005711)) (lf 140754267570412)) (node (node (lf 46732801155093) (lf 9150620987438333214772) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 138001058709546) (lf 12550856883) (lf 12550856883)) (lf 134154714497220) (lf 3309863)) (node (node (lf 6862900449933387776138) (lf 109958277054536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126002723126591642) (lf 7231754255613330292744) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6778798116) (lf 900814492802809900))) (node (node (node (lf 2483134469) (lf 8486313005409049673752) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1130517864806744072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 7453277320681902964756) (lf 14027399365) (lf 14027399365)) (lf 974947)) (node (node (lf 1302673) (lf 837764095804915756) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1130494776270176282) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 882802289893998640) (lf 44535523156041) (lf 44535523156041)) (lf 3187075)) (node (node (lf 117108257235077) (lf 9150539923744552026166) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296204436) (lf 1130517867491098672) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 66526963769417) (lf 3260741)) (node (node (lf 1302559) (lf 9150593979034708475980) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 7231916385199915925512) (lf 860289795624386718) (lf 860289795624386718)) (lf 1958119) (lf 837769590141796359))) (node (node (node (lf 319495) (lf 8855355973274968883224) (lf 319495) (lf 319495)) (node (lf 1515687) (lf 1130500272888872972) (lf 1515687) (lf 1515687)) (node (lf 99740291179273090748661770) (lf 882806692101259286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056371)) (node (node (lf 5436219409) (lf 1116987273641803820) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 1103478676735262756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579145) (lf 1071971067906162768) (lf 132505178579145) (lf 132505178579145)) (lf 3195149)) (node (node (lf 10256632912558071889926) (lf 8265060181606887161914) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7010591510958326464662) (lf 134706147819630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510338079) (lf 3318163)) (node (node (lf 1302685) (lf 1117009263874359380) (lf 1302685) (lf 1302685)) (node (lf 15235326147) (lf 6493920523659648335884) (lf 15235326147) (lf 15235326147)) (lf 2040049) (lf 1116994971498381370))) (node (node (node (lf 352267) (lf 1116976278525526040) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 1103473178103300116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43985633050636) (lf 8781587012478017601562) (lf 43985633050636) (lf 43985633050636)) (lf 2040055)) (node (node (lf 5570256915) (lf 9150485879449511854132) (lf 5570256915) (lf 5570256915)) (node (lf 16174686381) (lf 1130500274633703462) (lf 16174686381) (lf 16174686381)) (lf 5704933443) (lf 3162391)) (node (node (lf 10268893321) (lf 9150620990736868098106) (lf 10268893321) (lf 10268893321)) (node (lf 1515673) (lf 1130534361507938372) (lf 1515673) (lf 1515673)) (lf 1859683) (lf 1008889888743620632)) (node (node (lf 2885984291) (lf 9150666047623862812768) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943859833552900) (lf 7010456379322219577356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906480301) (lf 9329000538))))) (node (node (node (node (node (lf 286725) (lf 123154631311456) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 1117019159479009382) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 7010528436916257636364) (lf 117111747322053) (lf 117111747322053)) (lf 7584211047)) (node (node (lf 1663115) (lf 9150395794262824747036) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 1130500273425743892) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323589) (lf 6494019617145101828134) (lf 130306155323589) (lf 130306155323589)) (lf 8121139288)) (node (node (lf 10403111059) (lf 954862084163272756) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1130511269750145062) (lf 1466419) (lf 1466419)) (lf 14295916691) (lf 3326231)) (node (node (lf 12416393353) (lf 8265060189303468556360) (lf 12416393353) (lf 12416393353)) (node (lf 34638576050203) (lf 1130534361910591562) (lf 34638576050203) (lf 34638576050203)) (lf 6913024067) (lf 810733704162213916))) (node (node (node (lf 1597579) (lf 7379400274593406222360) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 1103478674856214536) (lf 12148056227) (lf 12148056227)) (node (lf 1695945) (lf 6493947549655459119124) (lf 1695945) (lf 1695945)) (lf 132507192107217)) (node (node (lf 7527046280383705464964) (lf 9150620974244193681436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1130496975025029142) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 909828291207708714) (lf 14027448523) (lf 14027448523)) (lf 7919747166)) (node (node (lf 83418980732527781374738436) (lf 837769593363054646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6863008549520194945170) (lf 134701583630378) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1728663) (lf 3260715)) (node (node (lf 1286173) (lf 1008916274808094792) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 828744803935240200) (lf 4228341791) (lf 4228341791)) (lf 15906676933) (lf 1035922481624170540))) (node (node (node (lf 10000343173) (lf 837753100688637976) (lf 10000343173) (lf 10000343173)) (node (lf 12282290339) (lf 1103463281961631756) (lf 12282290339) (lf 12282290339)) (node (lf 1646729) (lf 1071957876316946452) (lf 1646729) (lf 1646729)) (lf 679987)) (node (node (lf 1695883) (lf 9150503889449974857772) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1130507970409906202) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 909834889216999492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3260675)) (node (node (lf 117110136283269) (lf 9150593966940080570422) (lf 117110136283269) (lf 117110136283269)) (node (lf 531458844581576726) (lf 1103512762401538096) (lf 531458844581576726) (lf 531458844581576726)) (lf 12691900407449987383320) (lf 3244363)) (node (node (lf 6375596055) (lf 116555346821204) (lf 6375596055) (lf 6375596055)) (node (lf 1515697) (lf 1071957875511640072) (lf 1515697) (lf 1515697)) (lf 16577847527) (lf 100064886997046))) (node (node (node (lf 9740205143286557491204) (lf 954846691000483864) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 1103489670241091596) (lf 12416491657) (lf 12416491657)) (node (lf 927853687049044106) (lf 6272640667264605274138) (lf 927853687049044106) (lf 927853687049044106)) (lf 2040053)) (node (node (lf 1187977) (lf 819754094268170292) (lf 1187977) (lf 1187977)) (node (lf 11216124826914795126800) (lf 1103489671851704356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 132506252353737) (lf 3162383)) (node (node (lf 12282175639) (lf 1008908577555562554) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 1130517868430622782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123160269275294) (lf 3342703)) (node (node (lf 1286297) (lf 1117018059967332442) (lf 1286297) (lf 1286297)) (node (lf 15235375299) (lf 7674512144379207122956) (lf 15235375299) (lf 15235375299)) (lf 61030076604459) (lf 1026932874555457612)))) (node (node (node (node (lf 155659) (lf 1117018061242564708) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 1130480481410842632) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 855785093665898508) (lf 117111478853765) (lf 117111478853765)) (lf 110620845065368920025317422)) (node (node (lf 42334217707533) (lf 7822320292945868685340) (lf 42334217707533) (lf 42334217707533)) (node (lf 837764100167843978) (lf 1103489670777962516) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062963875027697860) (lf 828759099599880230) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1153058410315284664)) (node (node (lf 14161240211) (lf 8412724202890844700724) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 134701315194918) (lf 3959873587) (lf 3959873587)) (lf 46734814781461) (lf 3277083)) (node (node (lf 50031738724379) (lf 8265096218100487585864) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820228122) (lf 1130534362313244752) (lf 34088820228122) (lf 34088820228122)) (lf 15369789635) (lf 85771235835932))) (node (node (node (lf 873787397950750852) (lf 7379472332187444281368) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12148121765) (lf 1103486371437723656) (lf 12148121765) (lf 12148121765)) (node (lf 1892559) (lf 6272640663966070390804) (lf 1892559) (lf 1892559)) (lf 132507191877809)) (node (node (lf 253969) (lf 9150395803058917769260) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 1130514567211335702) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695947) (lf 7453340383171314171946) (lf 1695947) (lf 1695947)) (lf 17249018097)) (node (node (lf 117108257235091) (lf 8412616117599299239990) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140413874196) (lf 134702523875376) (lf 29140413874196) (lf 29140413874196)) (lf 135254830104726) (lf 3244337)) (node (node (lf 1946370060) (lf 9150620998433449492552) (lf 1946370060) (lf 1946370060)) (node (lf 12819325111) (lf 828753600028393480) (lf 12819325111) (lf 12819325111)) (lf 1892455) (lf 837768496066019380))) (node (node (node (lf 11074117765) (lf 900803494398197784) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 1130488178260787212) (lf 11879637157) (lf 11879637157)) (node (lf 14027399305) (lf 6272586621870053474326) (lf 14027399305) (lf 14027399305)) (lf 2007251)) (node (node (lf 927837191354318986) (lf 94565114265644) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040468655) (lf 1130517866014703642) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 936859785516154954) (lf 114912858317001) (lf 114912858317001)) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 1116992771199942710) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 134703731900490) (lf 101717107859607) (lf 101717107859607)) (lf 51683154083914) (lf 3244369)) (node (node (lf 1564831) (lf 1008922871877861460) (lf 1564831) (lf 1564831)) (node (lf 1597507) (lf 936823495189987336) (lf 1597507) (lf 1597507)) (lf 16175128777) (lf 1116992772475125814))) (node (node (node (lf 13490004101) (lf 8412724187497681911832) (lf 13490004101) (lf 13490004101)) (node (lf 1515697) (lf 134699570364428) (lf 1515697) (lf 1515697)) (node (lf 44535388921925) (lf 7010528444612839030810) (lf 44535388921925) (lf 44535388921925)) (lf 2023543)) (node (node (lf 1712273) (lf 837768492777685044) (lf 1712273) (lf 1712273)) (node (lf 11879702701) (lf 134701180977188) (lf 11879702701) (lf 11879702701)) (lf 8265082710607389065360) (lf 3293455)) (node (node (lf 13745439023113) (lf 1116994970223067194) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515703) (lf 1130534361105285182) (lf 1515703) (lf 1515703)) (lf 6510329944) (lf 702645114081869848)) (node (node (lf 1843357) (lf 131948912394330) (lf 1843357) (lf 1843357)) (node (lf 46734412161093) (lf 5682272791614206427148) (lf 46734412161093) (lf 46734412161093)) (lf 60480320782378) (lf 1117004867103031372)))) (node (node (node (node (lf 548899) (lf 1117019160754192486) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 1130485978969063432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 101164465717260) (lf 125908377182341) (lf 125908377182341)) (lf 131957436039342)) (node (node (lf 81000834017446539126980612) (lf 9150503880653881835548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 134700107235348) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027648652) (lf 936849888703545382) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2105589)) (node (node (lf 46732801122323) (lf 9150593965840568942644) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 1130534359494672422) (lf 12550840499) (lf 12550840499)) (lf 46734747664404) (lf 3211559)) (node (node (lf 85232590957989897477251082) (lf 9150539933640156676168) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004372998078634) (lf 138004682096728) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1035953273856082082) (lf 810742500255236140))) (node (node (node (lf 2483101701) (lf 7379508360984463310872) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 1103492968507588616) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 7453250299084138692628) (lf 44535120437257) (lf 44535120437257)) (lf 16174948529)) (node (node (lf 647199) (lf 7527109346167288709164) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1130525562327777302) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 101166881636400) (lf 1958095) (lf 1958095)) (lf 2105585)) (node (node (lf 99516339658901) (lf 9150503894947532996662) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098979476296319140) (lf 1130511270421233712) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 66526426865737) (lf 3350935)) (node (node (lf 86322065875085) (lf 9150539935839179931724) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292319) (lf 7231889363602151653384) (lf 12819292319) (lf 12819292319)) (lf 531485236082262054) (lf 1008905281906409524))) (node (node (node (lf 13221798021) (lf 900803495471939608) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 1130494775330652172) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 6494019608349008805910) (lf 58829979639883) (lf 58829979639883)) (lf 2023603)) (node (node (lf 5435957261) (lf 8855473077860397006892) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 1103473179177041956) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595529) (lf 936856480538820676) (lf 132505178595529) (lf 132505178595529)) (lf 3293449)) (node (node (lf 30238650343447) (lf 8412616119798322495546) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 16443179096) (lf 105015642742935) (lf 105015642742935)) (lf 1826911) (lf 3342681)) (node (node (lf 14966579355) (lf 8855464092651374805076) (lf 14966579355) (lf 14966579355)) (node (lf 1614019) (lf 6051198665889813790732) (lf 1614019) (lf 1614019)) (lf 1974501) (lf 102261695397895))) (node (node (node (lf 1138699) (lf 1026904285038542872) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1103464382010146836) (lf 1400875) (lf 1400875)) (node (lf 43985633099844) (lf 936849887898239002) (lf 43985633099844) (lf 43985633099844)) (lf 974951)) (node (node (lf 1812111379) (lf 8265042163909842763828) (lf 1812111379) (lf 1812111379)) (node (lf 1450157) (lf 1130534359360454692) (lf 1450157) (lf 1450157)) (lf 8855446076609772716176) (lf 3227925)) (node (node (lf 10268893333) (lf 8855446063959214129210) (lf 10268893333) (lf 10268893333)) (node (lf 1515701) (lf 1103503967650562116) (lf 1515701) (lf 1515701)) (lf 17248821471) (lf 837753102903230488)) (node (node (lf 1008893188419813520) (lf 9150621011627589025888) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 55531042021381) (lf 6272586616372495335436) (lf 55531042021381) (lf 55531042021381)) (lf 16175177901) (lf 1117009265149542484)))) (node (node (node (node (lf 1335429) (lf 136347495776267) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 1103473177297993736) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 6272568606372032331796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856716849)) (node (node (lf 112710479093893) (lf 8486511165991677591580) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741830492172) (lf 1130534358286712852) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449747535) (lf 7674728331454972461094) (lf 7449747535) (lf 7449747535)) (lf 7986864223)) (node (node (lf 29139004465157) (lf 1080962874132480052) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388643) (lf 1130507971483648042) (lf 12282388643) (lf 12282388643)) (lf 134154714497172) (lf 3326247)) (node (node (lf 711654513434574986) (lf 1080973869248626760) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 7674476113383164837896) (lf 1564735) (lf 1564735)) (lf 55531914428452) (lf 918828891312324652))) (node (node (node (lf 4630618117) (lf 9150395792063801491480) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 134699301928968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646789) (lf 855785094202769428) (lf 1646789) (lf 1646789)) (lf 974931)) (node (node (lf 1433745) (lf 9150422824656682041388) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 1130496975293464602) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 936845485422542896) (lf 53331750395977) (lf 53331750395977)) (lf 3195139)) (node (node (lf 117110136316053) (lf 1008906378532306998) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 134701986283568) (lf 1499191) (lf 1499191)) (lf 53332287234073) (lf 3293509)) (node (node (lf 2080595991) (lf 9150611993433217990732) (lf 2080595991) (lf 2080595991)) (node (lf 12819308721) (lf 7674638242969750470664) (lf 12819308721) (lf 12819308721)) (lf 16040911015) (lf 837769595577647158))) (node (node (node (lf 1122313) (lf 9150503878454858579992) (lf 1122313) (lf 1122313)) (node (lf 1368201) (lf 134702523580428) (lf 1368201) (lf 1368201)) (node (lf 99740291233317385855918090) (lf 936849887629803542) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1859795)) (node (node (lf 9731940489) (lf 9150666019036560490540) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1130500274499485732) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 8781650092559614853200) (lf 114912724066449) (lf 114912724066449)) (lf 3244301)) (node (node (lf 10256632915856673923078) (lf 918836585679126586) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651925158) (lf 138004682702958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376087631) (lf 3342687)) (node (node (lf 15100797085) (lf 9150666041026793046100) (lf 15100797085) (lf 15100797085)) (node (lf 1663171) (lf 828743704692031500) (lf 1663171) (lf 1663171)) (lf 1974473) (lf 109960491647048))) (node (node (node (lf 614411) (lf 9150666008041444212760) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1130494775867523092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 6272640672762163413028) (lf 114912724082885) (lf 114912724082885)) (lf 16712130743)) (node (node (lf 10134659219) (lf 8265060178308352278580) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 134702523793446) (lf 132503030833297) (lf 132503030833297)) (lf 5704933395) (lf 3211543)) (node (node (lf 12416393367) (lf 1080966172667363386) (lf 12416393367) (lf 12416393367)) (node (lf 2039993) (lf 1130517869235929162) (lf 2039993) (lf 2039993)) (lf 6913040483) (lf 83572212711448)) (node (node (lf 3422855203) (lf 8855473108646722584676) (lf 3422855203) (lf 3422855203)) (node (lf 117111478853827) (lf 6272640659568023879692) (lf 117111478853827) (lf 117111478853827)) (lf 1080994217999302828) (lf 131950724382810))))) (node (node (node (node (node (lf 548869) (lf 1117015860944044039) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 9150666050922397696102) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 828759097855049740) (lf 125907840344261) (lf 125907840344261)) (lf 7449960551)) (node (node (lf 1155085) (lf 9150404801462079504412) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 134702523645972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 828755801064947750) (lf 114912724033677) (lf 114912724033677)) (lf 991350)) (node (node (lf 12013723795) (lf 9150539922645040398388) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1130514568285077542) (lf 3691421747) (lf 3691421747)) (lf 1728707) (lf 3162395)) (node (node (lf 828746454143238280) (lf 8412634141893413404744) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 32439015923739) (lf 134704133767248) (lf 32439015923739) (lf 32439015923739)) (lf 7181459523) (lf 819740903416971292))) (node (node (node (lf 1335443) (lf 7822122132363240767512) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 1130500272620437512) (lf 15369281699) (lf 15369281699)) (node (lf 1892553) (lf 828747003763834900) (lf 1892553) (lf 1892553)) (lf 17248952559)) (node (node (lf 7527046286980976582794) (lf 1116978477548781596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 1130500273559961622) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712335) (lf 936849888971980842) (lf 1712335) (lf 1712335)) (lf 7919747134)) (node (node (lf 83418980840614172431630340) (lf 9150422830154240180278) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 138000118513706) (lf 1482805) (lf 1482805)) (lf 2023647) (lf 3309867)) (node (node (lf 15944730714125) (lf 8855446071655795523656) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 7231799291609604079624) (lf 4228309039) (lf 4228309039)) (lf 15369543845) (lf 94567328989228))) (node (node (node (lf 11074084997) (lf 9150422813661565763608) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 1130484879725854732) (lf 12282355879) (lf 12282355879)) (node (lf 14027399365) (lf 855765298966937620) (lf 14027399365) (lf 14027399365)) (lf 64877763379250)) (node (node (lf 1433759) (lf 8265096202707324796972) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1130511268944838682) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 936856486981271620) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293443)) (node (node (lf 6641530511650192507012) (lf 8486529194683838267446) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 1130534360165761072) (lf 101717107957911) (lf 101717107957911)) (lf 52232909905947) (lf 3293515)) (node (node (lf 6375858207) (lf 1117009263874228308) (lf 6375858207) (lf 6375858207)) (node (lf 2105529) (lf 882780299661443080) (lf 2105529) (lf 2105529)) (lf 16040911015) (lf 1008906381418037302))) (node (node (node (lf 9740205143287027277830) (lf 8855392002071987912728) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515685) (lf 1130514566540247052) (lf 1515685) (lf 1515685)) (node (lf 113263389532298) (lf 828753601236353050) (lf 113263389532298) (lf 113263389532298)) (lf 2007269)) (node (node (lf 11879456905) (lf 8264961099116549947444) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 1130514568150859812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 123709085524113) (lf 3211535)) (node (node (lf 12282159251) (lf 1035930175722438714) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 134702925807678) (lf 12416639157) (lf 12416639157)) (lf 1843297) (lf 3252619)) (node (node (lf 15100780697) (lf 126450951569498) (lf 15100780697) (lf 15100780697)) (node (lf 1613893) (lf 666609716570521612) (lf 1613893) (lf 1613893)) (lf 58830516477995) (lf 112159515033676)))) (node (node (node (node (lf 286731) (lf 126450951569415) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 1103463281693196296) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 882806691430170636) (lf 125908377247941) (lf 125908377247941)) (lf 131957436235982)) (node (node (lf 42334217805837) (lf 8265042150715703230492) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199679471754) (lf 1130514567077117972) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 936861435992506508) (lf 855785095410728998) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056379)) (node (node (lf 7748434236364146507923) (lf 8486511179185817124916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 137999850078246) (lf 3959840803) (lf 3959840803)) (lf 48933972254741) (lf 3293467)) (node (node (lf 50031738740763) (lf 8412670170690432434248) (lf 50031738740763) (lf 50031738740763)) (node (lf 32438948806682) (lf 134705073340504) (lf 32438948806682) (lf 32438948806682)) (lf 15369789603) (lf 1008892087766876188))) (node (node (node (lf 1089541) (lf 7822194189957278826520) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 1130507969201946632) (lf 11611185285) (lf 11611185285)) (node (lf 126457663258818) (lf 828753600833699860) (lf 126457663258818) (lf 126457663258818)) (lf 16175177937)) (node (node (lf 647185) (lf 819749697295401004) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 1130517865746268182) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 936842186887659562) (lf 14966972619) (lf 14966972619)) (lf 17249018081)) (node (node (lf 99516339626131) (lf 8855337975369133785142) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557064724) (lf 138001058758704) (lf 3557064724) (lf 3557064724)) (lf 53332287332425) (lf 3309873)) (node (node (lf 1946320908) (lf 1080973869248757832) (lf 1946320908) (lf 1946320908)) (node (lf 12819325103) (lf 7231871349203642138632) (lf 12819325103) (lf 12819325103)) (lf 61029808365607) (lf 918833289358835764))) (node (node (node (lf 13221601413) (lf 8265042148516679974936) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 1103472078054785036) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 828747003898052630) (lf 1663051) (lf 1663051)) (lf 2007219)) (node (node (lf 1187857) (lf 1116987273641672748) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 137999044771866) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 114361558040656) (lf 123709085573325) (lf 123709085573325)) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 9150666024534118629430) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 138002266783818) (lf 135802102669463) (lf 135802102669463)) (lf 51683154083866) (lf 3342673)) (node (node (lf 1826975) (lf 8855446078252865290324) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 999873890375893000) (lf 5033730115) (lf 5033730115)) (lf 1974503) (lf 954865384912748602))) (node (node (node (lf 10268844169) (lf 8486511163792654336024) (lf 10268844169) (lf 10268844169)) (node (lf 1450121) (lf 1103503963892465676) (lf 1450121) (lf 1450121)) (node (lf 44535388921869) (lf 765696604954247194) (lf 44535388921869) (lf 44535388921869)) (lf 991351)) (node (node (lf 14027202705) (lf 8264979113515059462196) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 1103503965503078436) (lf 132503030849709) (lf 132503030849709)) (lf 8855378520966094717072) (lf 3326223)) (node (node (lf 48929945346069) (lf 8412724206189379584058) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639129) (lf 1130514570298343492) (lf 12416639129) (lf 12416639129)) (lf 6510329936) (lf 774702708119928856)) (node (node (lf 1253521) (lf 136347495776346) (lf 1253521) (lf 1253521)) (node (lf 55530505183301) (lf 6272568601973985820684) (lf 55530505183301) (lf 55530505183301)) (lf 58830449360938) (lf 116557561413716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912394247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1130488177992351752) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1071957875780075532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1080995317645164718)) (node (node (lf 112710479126669) (lf 8486457122796149047324) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 137998642118676) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 101166210547750) (lf 1695823) (lf 1695823)) (lf 2105581)) (node (node (lf 29139004497941) (lf 9150611980239078457396) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 1130500274902138922) (lf 12148170915) (lf 12148170915)) (lf 48384216432660) (lf 3227943)) (node (node (lf 85232590957989897410068490) (lf 1008916274136957000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126004372998078618) (lf 1130534363252768862) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1876069) (lf 819749699509993516))) (node (node (node (lf 4630585349) (lf 7822230218754297856024) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 1130514566271811592) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 828759098391920660) (lf 48933166948361) (lf 48933166948361)) (lf 141303419117745)) (node (node (lf 81605370723245044590002182) (lf 837764094731173932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1130534358420930582) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1071957878195994672) (lf 16040845519) (lf 16040845519)) (lf 2105569)) (node (node (lf 117108525703317) (lf 8265096208204882935862) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098979476296319124) (lf 1130514568956166192) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 48933972287513) (lf 3178821)) (node (node (lf 10537312397) (lf 1117004865827717196) (lf 10537312397) (lf 10537312397)) (node (lf 105015911309487) (lf 7674611221371986198536) (lf 105015911309487) (lf 105015911309487)) (lf 1892579) (lf 98965375500340))) (node (node (node (lf 73735) (lf 8855337958876459368472) (lf 73735) (lf 73735)) (node (lf 1450151) (lf 1130496974353940492) (lf 1450151) (lf 1450151)) (node (lf 58829979607107) (lf 828755799991205910) (lf 58829979607107) (lf 58829979607107)) (lf 2056419)) (node (node (lf 3288473609) (lf 9150620983040286703660) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1130494776941264932) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 936859779073704010) (lf 132506252353743) (lf 132506252353743)) (lf 3326217)) (node (node (lf 84022336846697872777953286) (lf 8855337977568157040698) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 134705074077790) (lf 135802505322663) (lf 135802505322663)) (lf 6510338139) (lf 3211615)) (node (node (lf 12819095703) (lf 9150611997831264501844) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (lf 2040037) (lf 102261695397899))) (node (node (node (lf 106507) (lf 9150611964845915668504) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 1130485979774369812) (lf 32438747504683) (lf 32438747504683)) (node (lf 43985633099788) (lf 101165405241370) (lf 43985633099788) (lf 43985633099788)) (lf 974903)) (node (node (lf 1812127763) (lf 8412616116499787612212) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1130496976098770982) (lf 11879686289) (lf 11879686289)) (lf 1728595) (lf 3277077)) (node (node (lf 84122774184073) (lf 9150593969139103825978) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1130525565414785092) (lf 12416622745) (lf 12416622745)) (lf 17248821457) (lf 954846693215076376)) (node (node (lf 1335331) (lf 1080987063388291168) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 6493947545257412608012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906676941) (lf 123154631229530)))) (node (node (node (node (lf 1597573) (lf 136348770959466) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 1130494775062216712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 828744804740546580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584202832)) (node (node (lf 112711552966797) (lf 8855446047466539712540) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1130488178931875862) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 882796792335859750) (lf 6375989323) (lf 6375989323)) (lf 7986864191)) (node (node (lf 46732801187861) (lf 1116991671688314932) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1130511270018580522) (lf 12282388627) (lf 12282388627)) (lf 1098995421161226388) (lf 3162411)) (node (node (lf 837756402579759242) (lf 1117002666804461640) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 34638576148527) (lf 630578720528236552) (lf 34638576148527) (lf 34638576148527)) (lf 6778552356) (lf 954857688331354156))) (node (node (node (lf 4630683653) (lf 9150404799263056248856) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 1130525561388253192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 882806691967041556) (lf 13490495625) (lf 13490495625)) (lf 974899)) (node (node (lf 1695889) (lf 7822320301741961707564) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1130500273828397082) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 1071953475720118320) (lf 62127843418185) (lf 62127843418185)) (lf 3219847)) (node (node (lf 99516339626117) (lf 100062672404534) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307680295) (lf 138000521166896) (lf 34638307680295) (lf 34638307680295)) (lf 66526963769369) (lf 3342661)) (node (node (lf 4228112411) (lf 9150621000632472748108) (lf 4228112411) (lf 4228112411)) (node (lf 1564857) (lf 792708307113869320) (lf 1564857) (lf 1564857)) (lf 2023655) (lf 900819990360948790))) (node (node (node (lf 9739988966106397196292) (lf 8265096191712208519192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 138001058463756) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385788735498) (lf 101165136805910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859763)) (node (node (lf 1187981) (lf 7379517383576880857140) (lf 1187981) (lf 1187981)) (node (lf 62125695672337) (lf 134702523777060) (lf 62125695672337) (lf 62125695672337)) (lf 132506252353741) (lf 3260685)) (node (node (lf 10256632915856606773254) (lf 9150503897146556252218) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 1130511271360757822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6376087583) (lf 3244399)) (node (node (lf 1302681) (lf 123152416637018) (lf 1302681) (lf 1302681)) (node (lf 1728707) (lf 7010429357724455305228) (lf 1728707) (lf 1728707)) (lf 2040009) (lf 109960491778120))) (node (node (node (lf 1155211) (lf 9150359765465805717532) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 1103475377126588436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 828753601907441700) (lf 130306155323595) (lf 130306155323595)) (lf 2023655)) (node (node (lf 10403094675) (lf 9150503893848021368884) (lf 10403094675) (lf 10403094675)) (node (lf 1450129) (lf 138001058676774) (lf 1450129) (lf 1450129)) (lf 6107586627) (lf 3227927)) (node (node (lf 10268876937) (lf 1116994970223198266) (lf 10268876937) (lf 10268876937)) (node (lf 16711622809) (lf 134703731114058) (lf 16711622809) (lf 16711622809)) (lf 7181475939) (lf 1116976278524854279)) (node (node (lf 2886000675) (lf 9150621013826612281444) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 828753600296828940) (lf 117111747289283) (lf 117111747289283)) (lf 1957999) (lf 136347495645191))))))
set_option maxRecDepth 524288 in
private def p27659 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dac39047f99b3e1cbc46c81d70ebe2b842f284a104ea01ec15c8693038215243fc88cd0552099c1348b77016e1ba43618aff0e2e37ea5bbc0d714552b8603d81d70a5234f43d28ac9160e2e0c0e084a31b96033c06d80d701a62df451b8a6713cf05ec407c0431b451d7e03d85291a7a1e9415c829105260a543af861b0c3a0b7c4078ac9160e2e0c0e0805b1bf6128c6c849df95c21c5a407c4a10bca203c4ef805b1c1e1fe24efc4a10bca203c03d8e0100fe277c36187171bf62c2c56b80e3094e013422089e709e5277e03f86e9016e07042ad855f15722b344ef804d01c6279e0f680a0901f01ec5388af116222e2c03f804d00b6038c0528dfb08d6121c38a8b770d7e0f3c6ee475f8a521e9415c8e0d09421794306875f0d861c5c4078b11102f016c6fd480f902e173c4078e1113cd205e40b89ed1c2337ec707c5491575383614a8293052201ec2948d3d0f4a0ae45338ac9160e2b9c5c1805b1bf6013425181c10e2a1c5c35f86c30e121ba43af80b70c1a036c13c8b7d00fe34f43d28ac901c6028429481a5170607040c880f51afa2a3a700c07b14aa29345388e011bf5382e37287690db10a8e347808305a20a2c1518dba9c0b03747024e0981a60a641724e0780fe010c0504e039c0638160bd80729c07010c02281b89b3712946cd4e018e2e07043618dff8dd202da151c07f03ae1a3c168828b07760a8c1a582729bfb07dc1474dfb83fe08fa6cdc07f1b3537e62ee842e9bef11140394df1804e0a3a6c4c1ed0ac923661df8b2e91ab34f459b47a581023622397cd9f0d1e0b543978dbb1bee37e40dd83bb06da0d541248b2f037602b415f807b14be0a543d282e10e521cac35d86bf0e3e1b6c46a8cfd01da378c0668db7036212940d28091000a00e413e85e5151d23560dd86930d2218e446a861d155e06f41288acd15d636dc0d28df091ab235430388d89bf3367c6fb872f1b76367416a868f039a0efc1dd835504922cbc52f82950012125c24e84a30f4a033407681f30aca2e2a3d2c7a70c0e1e92004c07b052a034c0044df78e5e36ec6ce8dd69beb34f45644df380be000c0ab42e781b612741734df181a600ec6f7c09105c237b636d8deb8ed61caa6f4c085094a03326f3c7670dfd379637f8ae18ece1ba2397c25115c10b9e05b861d0dda0b9c364c6c90e5d378e6f18ad1038a2a7a6f1c1bd03822ad2004c2b905c2361c394800900b21aec552871f1a7a09f42f28aac9bc301e403d8abc9bbf036c06b8a3a95c30b5403f8dd11b3e1a3c0e683bb06920d5406f80cd1b862b8458d8aa9165e2b0c15f81bd00f2125c02c8d8701b6129c5a94ae1965e377c5704d7d80fe06dc6be4ddf85262c6a6eec74308b5376e3b486fa9b6301646d84dd980be360605b8d810d99375e12d8b1a9bab1d843864dd3839a0eea6e8c68f04160a3a6e7c43b0835373619e8dc09b970ad46e4c05b1b0d369e6d387129b8f06f40ab4dc585aa0d826e1c1b31b6d37061708d37047936fe3b487129b7b1dac3844dbb8d261a3c15582af01060b44102828e9b7302dc384876b0dcd36de3478db58102067a6d9c6bb0d9a017a6d8c0f71b5f02dc37486c30dfe05626d6c0fd02d136ae38087610e3136a60ab805f0df6369e3b486cc9b4b1dac3794da3888601ca6d0c46b08b1367e1df8b5c9b3b1a3c6c7c0831b1d366e24084669b3333f45c64d1f810a347a6cbc70303fe08f46cac6c90e35364e2bf85e89b231c6c05b86c90dd936263478d889b1f0b441454d8d99fa2e5a6c5c1ff0479362608281a29b0f0b846c2c0b71b071ca46c0c7690dc935fe06d82e10e521aec37280b7093235e26bec04b014135ee24f8d799a7a2e126bbc68f017635d605e83ba9ae719d43534d71846a34ea6b7c68f1adb02040d14d6b8cb219446b4c42f096614b26b3c53b0d09359633484050a35083e334868c841b083410786629ac705941b04d61812e12526afc18d0355357633786a89ab719ac18983369ab319f433286b106e21a326abcd250059355627c854e9aa719dc3544d518cd2140409b851c9a9f04441954d4d8d6219941be868c9a971a3c1cb839906420a226a4c6230d35351e01380290b29351616882869a870b3c14444f58bee103c24644eb89d602fc27a4d41872e0e6c041820505a20a22087c5290a46043a69fc3dd08c534f604284ad07ba11a269dc66b06ea0cd269cc17501fa051a69bc7131a6b1da4394439b8d1e0e6a699c0bf019207d2698c67f085d34be072817f00e534b63b087009a5710bc2dbc5b70b7f16fc3314d29862a0cd2693c0c50059349610382090cc5348e33f84ad085d34860428a3f1a3f12bc2344d1d896e033268dc499099134662ab856e9a2f03940e5817b03e934560ba8d1381fa0522688c5731a1f12a42794463810a12b42314d0d8aee1a6a685c4a909e602ec2b24d09946e152451f4d0783ea341635b869a9a0714b433f8d0099ef02141eb8cf69a03129c21d8cff87aa10ba67ac4a719e933f60e785730952159267dc4a7088610ba67cc0e9089201ca67bc47d094a118a67ac44309e51a26339853f0d1133ce32c864d0d3533c6229854c99df082c1434ced88a617b2675c6590c9a33a62fd869a8aa7114c2a944e789a6139c0664ce78cde1a1a672c6730d11338e28185050059338610582cf0495337e25f84c31375) (q (ReplayFast.packedGroup 6 0x6d41e083828c97095c1b0438385ea1f64562864b0cb619441d188af06da0e0a46cc3a3115d1f6613686f30c96196c328835f05ea22bc1d18b488c971a3c17a88ba836b192c0da831104da1a3c3ec89690d260bc418082ff039225f40cf8dc3019a07b44b9855716b212a4257849116a613044ae464b836a236432587d70d1e1f641b6837d06f624944bf88450392067c0f6868912e51f5e34883ca8c972b0c55f81b511b22b1434787d905222b1c05e80c70196192c55c829305322af4526828d05a6007456980a10d46362456847d589be18e2325c1b511b22afc563868f0fb20a441278265142e035c3258abb01962b1455f82b70d1e1f5c3ea8abd05b607fc391c27f0e461c843b3876b0e2e1cac6fd8e378b5a35be174861b0c1d2b1e34781b50fb20a441458abd0526099c55c48d991b20efc56148d98522367471b88d88f4b2d842508b6c861f0204347830e8c970814146438d8d1e38e41c5c1d307750c3e146828b004e031c6b7427783ee0a320dac1b5073a09dc1c7830f061a0c241c58e3d0de60204325865b0ca21a3c1af88e9066e072407f81a287170a443478abd01060a34145801d0056081410580bd01960ac416382d308d22ae455d8abf15a62b2414c805b047a01f42508a4d0e3602943ad846b0dda1d1c22d83cf158e121c56680db074a02da1c1c25706b909de13b838304ce2b0a1c1cab905262afc188c26d158509de1d18383073a09dc10b8311065238f2188c69104c60f2a13bc6f30102192c32d86510d1e196413b835f127e07240d1819f01fe07b44a185570a9e13e428e893884ef196c69d86f304ee23a41948293052e09b452d81c91b8509de32d865104b60d920dac38b071a0c44186830904ee09d40da87a51c76285c561826b04ca2afc1498ab88f4b0a445628a2f0f4a298c06e81b31c0d1e9614b829515c6098459841b58d1e38fc56280810de62aac0e481a31b8603fc5318a8b01a205b40da46f383a21e920dace4100ae0a4402f86cd0d9e1da43b587130de6362c58081b514c60a5c14a8ae3049a2cc20dac0810d1e06d45458123034a067c0d080bb003602820dac0810d1e06d2720c0810d1e00c40198a63151606d607f81b5034138fe13a8e3b158638f61b6837511d138ee71b83bf07822cba71cc2d90596002271bc1d30f4a196c328868f05ba002416c83bf07760d846e1825114a138d61d1838a9afb037c6be4e3385b238c625586290c2938be379876b0d9d38b655e85e5159138ae27c86469a13342450b455f892e12c425584b70abe361c06d8b8b16fa1524566455f831e157c5684e2985ba0024713c2d91c4b12d470c4e2389560332710c2dd00120b6434781cd0776092470fc4b50c311fe624f87f89c3b03747034e1b8192386630c85cf0c290d2e0eb834a9c2f0b74004434b869605a270ac309065138063b4871e94a338045288a569c2734f45904dcb81060b44347828b0522372a708c7670e2d383e5528a81144638360b681569c0b035c0698a0c9c030a6414a8ad88da31d9c36849c580b627126cdc5e5160d361625087f88d8701643614d2f81b602da582c17117012b861eb849494bf035c0698ddf1b3628324f1cd3d1559266e06483ba801300241df8d3d169d00261df80088d8702dc37486c30dfe057a35dc26705510a8e3908deb05c900261518aa90e5e0a8c17180cb039a00240de81c51586266c5ac40098e5e0a8c17182d10ca207346cf84a111b2196458d800914be370c56186bb19fa14b235dcd9f0e5e0a8c17182d1163617944f184a100fa236415c86930d2218e45a980db0c3a1aea528c29314a127de0228d2e93c71cbc1df8afe938b00cc02f499b9b1236da171c68f0cb619440e683bf06c20eea151c72f05460b8a3fccd3d160d1d263b586da8d97361417242e39b3e1cbc17187f911b234f4570829315ce099c5a746bb83fe016c4f68e050d761ca417446bf867a362a171c7f903ae1e946f086bf0b5a23643978d9f0d261a4425085e513362aec02d852915a20b8c1488293052a2ae45268269009a285c06b86050d9618e44f685570af227da365c07f0882038c2538d01085e029456383cd08d600dc567845b086e1d2403186cb0dad0b8e0ff82e29337367c3fc86bf0e5e38042f2899b0a522c424cdc5ad0d261a4432c864b0a9218144f686390baa17744f1899b1a022c141f889c49c03367c35f839d0b6238043544e058dca1c7c05b818f04fd380e2948b8a85c70ae413e871f0d761ca430282e29c031afc6cf85b10ff217942a4860513da176c34389ee938b146c4e247f983ae1e946f086bf1b3e236415c872f15ee2af402d8d3d0a521fe45908b290942070405b86e50d761ca46eec60505d1279e071875f809a028235fc1d70f4a367c46c82b90e5e34f4294875f05462bdc5948abd1642128c03e87f900b614a459481c10d7e361a3fcc0cf01b6035c0698b231446279c52b46bf83ae14a45948549038201f402d87a505221afc05b80cf01b6035c0698b231446295c70384431c051afe148807d00b61a3c37386e90d7e1b0c38487430e2e090411f833d002200546bb83bb0326116406181a508d6023c0538a5685471a3c04182d105160a8c2228dbb008638123afc1d70a521e946cf88d905721cbc3af8ae10bca2ddc55d87f916212dde03d805b03fe37ec13e8715119b) (ReplayFast.packedGroup 6 0x35ec0e080791d12151c69b4e8981ae034459b82a114cd397e71c8b608e470afc734868f160e1a8c5b083bb067a1c8a69bc0570d1e020c38f828f160e00ac0fb820505862b9c05b80350dca36443b485ad1cbd1c8e02b8d8a8c5b1a8c5c24547818a0d0c2a48b851af6070403c8e6900ae1a3c38f828f160e009c0fb820505862b9c05b80350dca1ba43b487670d9a1c5c02f823d02d60cf40b483bb1d220d045b043439a7a151c316807900ae2e0c1a184ab1a6e0ac416682d705b20b4c5a18b1116d62ca406b81ff037e3a2422a87229d1312ac712c0571d12364269bce310687151c5c1854b0c5a01e402b8b8b01b2126471282b105ae0b641698b1116d62ca40ff81bf016e1b9c374876b0ece1c8438b827f1b16179c1a14b5985d234dc6c54af1877a2d6234fc0570d1e1c7c1478b11040a0b0434f8af09d1316b4314860e8a8f151c7128549038201e469e8e889d3f035c0688a5a9d130b4c16b82cd0562032c02b8b21166e2c1c06b862903fe183c2d6855d1b21151e71282d91d12389416b82b10a8e15240e0862d00f23a7c69e805716fa2c1c06c849b03fe02dc6c886e70dd21dac3b387210e2e09fc11e858306853a7e71282d30a92384a743c3c1166d387e349868f01060a2c14780cd040a3a82316c18f1c3e18b45b583bf16b1387e7438e1f05b23a2270fce1f0962386270fce870a922d841df8b4e8c5b01e473486930d1e0e1459480830e3e0b4c1458e9f051e2c445c181f7040a0b0470f862d1715387e02b80d9093236442d68e1e9d3b037c0664e878a92063c03c8e690d261a3c1c28e8701061c7c169828b051e07dc1028e9f1d3a18b62538615019a18b4750c0e3055d3a7e347808305a60a3c01584b108d13a7602b8b7d160e12d406c849b0582186474dc5ad1b211a7e05b80350d3d3a6655b8b6d01ee0e140cb4e9795562ab474ac20308bd39363518e4c8ddf1bbc05b4e93870a08062f2854b040209fa748cab50a922ab2747cab709422ab2745cdfd1be63a2a746ce8d057a0afc6f98b6c9d1b37f458e8df31c953a2e70984a116553a167258e849d132dac69e854916c13a1e709854916513a1658e82bf16d93a0e05b869f8dca1da4366806284031a7c1004e81833e38b4569445f8bca117a725c2bd1c951a76368874c84070af41c28013002a065c22b827e8403080c1008646870f1a741c386469cff1b9405b4e7d9c9e0adc58e4e7b9b0602da734c1cb1cd137d624f8df49b07360c1744e79893e39de69e8b609ceb39d416182c5160139d658a82c116d939ce69e8b829cbf1b3472f4e718d462c72737c5e512d2117c733c3870d3a399a1a1c3431cdb0cfc3234e6b8bca25a2734c1cf1ca936466c8823e9ccf0f441e986469ccb0324063862a9cc7179458e4e618bfe002272fc42f0862018a72ec71b0eb61c0c0af4e5b84da2d6272ac6510cb214b26c0c0571ca90eae1c283aa8e5b1b4439640679b02019a72cc43716d1395e02b80669cab00d402f4e539656374457a4e5180ae3762727c2bd05662cc26d9c0571b6539362f28b829c970b145954df38b7a18626d4c0571be61d6c38d823d002200146d44df380ae1b543818df29af7128c6bd49df93be09026d9cdb30dc9278e24f89e29c932cc41a08aa687171a3c165838a9c8f1bb413d87278eb61c9a722ce4515a537461028dd09c8b0e145954e43840a0aaa150c07f0d1e0a841454e3f859a18ae31586149c7b382c05b4e3b8dce02da710cb17070a2cc26fec0830e3d37463478083053e0a326c4c05701a202440308d678da21b7269ac38504f5257603d827a91b305cc0b88a768fb30b1c147471f8d1e1c7a3e4c74f0e6a1b8a3d3c7270eb61b823afc66f1acd0a9603f80e1054a1d7a395c3c1157d1c7e10582cf051d157e3168614874b1104277438d8dda02da1c1cac50de62aaa123c6f3158506d6184832a833f06d41c1838d033e091a173c271145d067e3d382e70de62aac02c8b310d1e07240d1819f1b86009c01480ff034a298c545807701a600e404886db0db21dac3b486e70e561c7c1d2828f01960ac4169846905ca2db45b0861d09422d9405b8cfd038a2daa1d2ca6300ee2cc458e82b304fa07fc0fd8b0115c6093c5a442e78de61a4434982e70fb20f2c0e48dc304ce0aba173c65b0ca20db41af4247836a0e3456282470fb20e0c55f82b70d221a4c1e582e7157a378446c82a9157609940ff8a1704fa035c38f8d3505c10b9e1c1838d158a091c2af8abf036a0b3c1698abb15a6016c4ae82b707460e9435187c915a20b9c597ccfd1599091e2af838d0cb61944123897d86da0d724aecad3157e1a44349868f0d462b4467e8acd0c721aee30e897c8abf0e345628383036a1a444ae8abb0abe0f2c1b686ba92bb1e9c3488dd111b20db41e548d9958a1a4c3ec82a9049e2b0a3ecc68f11b222ea2afc1b507061e9c1c6869107960db41bd855e8f4f1a4c041807f05561e9a35dc1cb039e078c54f8ad1068224fc2ab89428abf016c1c18abf071a2b1415b81b50d7625743e4893f0fb21c4c3b4872905c2033c06d80cd159a157c67e8ad3158f1a8c568495d8d760e341d18ac48d770e0c1c68ac5036a1a4c34788bb124a0d0454f8169004e0a3c35d47d980b61a3c6c5823d1bfa2af21c6c383071a38a455f438d8cb61944379838d077e0d847108b2e8707))) (q (q (ReplayFast.packedGroup 6 0x3a5c2d780eb1d53020c16380cc9d370214233438789660806033807900ae0e1c761820116d62c040e08d3d16c238fc73a8723016e1b9437387690ed61b343a18ec7079a005475484311d353b0e24d84991ce508061c38e3f1cea3acc69e8079037e015c05b86e70ed61d0c033820108723b2c7618ec517293b2e2188079037e015c1e680151d373a6c21742019a7a1b9c3b5874300ce01e41008ecb16ba3b1622f8ec49d9734f4761c6e70ed61d0c03380791d86394a764c057016e1b943b486cd00c600146c8469f8d1e020c14583d385fa03321e8c0eb03e90e1e033807900ae031406584970d3e2dac0e08d3d096a2d8473a8723016e1b9437387690ed61b6438487431d8e001c00983d107a6065c764838716393b2634782a10516298c148846f01293b1e22f8459163a11bc1508a629d8b1a8c5c14ec38d462e0c5948459054211bc538469f80ae12d424b8079037e39d405b8e610d3e10e43518b909cc31b9c3b587210e1206fc03c8d791ca6080c7304eb396221a8c58a469f9a7a1b9c3b587430402398435181bf092e032c062806700f21a7a730c6e70ed61d0c38481bf092e02fc062806700f235e47298459070a11ac236846f032a2dec53981a5009e028a34fc69f1706117c59442018dca1da43668ea88317298c1508b1c80cf062c100806701ae036475f83c11d55019e7598e6100ce3b0c16a8df30e5d39867638ec51cc2019e033818b04023aea762cec70bfe080476287a59a7a1e92763ceb304021c8c7608ec38316080475f80679d6608040338e910e461274763872f16620ae47614ec780ce0b241e082011d66019c7488723093a3a3476140678402019c391849d1d8a0f040044ec59cea3b0e0c5820100f2015c5b4c52915562da407b81bd02e236ba033ceb300ce0ac470c406784023acc76080671a7a12645b04ec185b23862033c18b040201e402b852915562da40de81710872019a75fccfd16c93af61aa83ba9d7733f41e08b649d6f02142344eb38966062a100c18b1cd2080406780d701a203647558e87070a3acc03f84b31d6a34f467e8eb69d730d042f289249d6f12cc1ce85550cb619443478b7d1c063abc5858365068238fc49285e517193ad616480cc9d6733f45354eab99fa2cea743ccfd1a6f29ac1508b2297132cac1508a72840334f41004b05893a2a867488d78908b10d4262474b810a11a41eb84670d260b245b68d370199080655081bf0316080424b874b0a522ab45c08171108a3a445c2849d1d0d211655682bd15e22c1a3a5c18b154208041c2849908aa39a424b85650aaa1a3c0f88cfd108a3abc0b88b8884032a8415e81bf031601e402b80b70dce1ba43b587670e421bfc3a582010a522ab407b8b0502b11d2e55082bd00f206fc02b80b70dd21d9c37f818b0966346c7488b0f0e960d0c2948aac9a37015c75580f702b205c45ca474b831639a425985650ace2a8415e8079037e015c05b86e90ece1bfc373876b0e421b943b4874b070a155458781ff04fe114c1a18eab1d5a183c30d8d1b1d6333f4757ce03155d3ab602b8e9a9d5714a455b4343837e01e41a14ea980ae001c0314201870a0af403c82009d4b12dc7484e93895212dc5c64aa19a7a062c7498aa1093a1284743ccfd16f92a8674982c5037e062c03c8057016e1ba43b386ff154237f4593c529154a03dc0ac8171164d2a86749818b0b5e3a940c581bf058a01e402b80b70dd21d9c37f8aa1161f015c2948aa301ee05640b88b0e9543020c1628057016e1ba43b386ff0dca1da4394839d0d1e14a47538aa11ad70a3414882e095431ba43b387170dca1da43668057005607dc102823f047a16b41a08d6b154210c47434ea780ae392459f8aa702e20572752c083031639a41638ea389663a8607580cc8b5f0b1403c81bf15ee14a42d74e9383163a245c28e9309323662749cb2b01061c7c58a839d1cea06fc03c852906862ada729c6e90ece1c5c37287690d9a2cac041871f162a0e7473a8e6900ae1a3c72982c703f23604147823d02d6009c19e834102d22ada744c4b71d123a4616b8df29d1312dc0df84510b6214a42a38af7164e2a9472dc17115e30d046d445b1856e0b0457d45af86862a922a3c2d31c31114625b8e3e868703dc1a086c2831734f42a3818b01ae396c5a142a1858e0a820c5c5471706062c5b583430a8e2bc4004418b8686151c5cb84a100f2015c0df82c5016e1b9c3b58721031637f47498b2883170d0c2a38b97094201e40df8057058a02dc373876b0e422c440c58b290bca0e140ff827e8317151c5888343172e128403c81bf00ae0b1405b854b03162d0c228861b0c3a2e2c2d780bd01961104277846b0b6139b62f186468b63128405b86e70ed61d0c301860508b600546c845af9cd2129c70f445181060b1405b86e90ece1c5c34786cb05220a340fb8d91047a16c42d78e6c8317020c373876b0d7a1b943b486d90a8e01e402b868f058e0a84145828f14e20a440fb80310c5a0244228818b002d3a1e01a806296db02145b64e5f87ae34de070849496db129407780cc96bb09b45ae47239b3e2db22a3cd3d0a8d18b601880948a8f15242a38e5f0a920d0c3164547868615245c28d7b038201e402b854716420afc3518b611d0e02dc37487670e2e34dc3914e8781ae3a1a69bc3c10e5d151e1a18549170a) (ReplayFast.packedGroup 6 0x179c72789ed11aa2c040ff8e2491ab01e402b80b70dce1dac3908709096a16cc033868f070a1f440cb81950022069413d8291052a0a4c46a89e780ae02dc37287690e52279a4f6c20312d601e402b80fb0bce393c05b86e50ed21ca425a85b3161607fc4f3cead1add179e25a85e70a8e2c722f3c5e7040625ac25a85b3056e151c7098af71c6e10c4314807900ae02dc373876b0e8612d403386150c1e02f475684ef002a36824b5c1bf1d7e277a46aca5513ce2b5a2f3c5b304061a3c5858b2316ca0b0404182d3051606fc1488b1e8b6703ec2d980090b66080c07d8e33167516ce07d806700f2015c59881bf0bce2d1c16280b70dce1ba43b587670e121c843a186ff11aa16cc6fe8e95162d16ce5988b47037e2aac57d420380ce196c328868f0406125c24e84991d8635e45828ec11a7a14a45b08b071d120d945568277870a0d04491420381f616cc00484b901f61a4434985b30c72019c03c80570d1e2a8413b8dfd1d0a27b40df80b70dd21d9c37f82030c3a1a8c4b58b97070a2c9a101c5b304ee37f4742807900ae019c25c80fb0d221a4c31c8aa113da06fc05b86e70ed61d0c39087090dca1da436681890d1e080a13bc9670b6639d455084b901f61a44349863900ce01e402b868f15c61c8c58089ed0c3a398404185ad0d963644148827695c716cc73a807900ae02dc37287690e522a845718d998c3a0ba2571cae3010616cc73a807900ae02dc37287690d9a2a846bc8d1b00c610e45ca4d1b80f2015c05b86e70ed61d0c3848067005e001c001803108b2064c58f8a7308d6069414880a895c716cc73a807900ae02dc37487670dfe1b9c3b587430e421c240338d3d15c62c3c68d85af0a520d0c74b49ed8e462c7430e8d3d13d92c7e03c80571b0d2b8e03c8057016e1b9c3b587430e421c2437287690d9a12e407d86910d2616cc31c806703121a3c5cb86a3040735e45958e45040636644b584bf08b12a8625c80fb0d221a4c2d9863900ce01e402b8b31168e2a840df82c501061c7c05b8afb0dd21d9c37f8aab9c9a14a475345b39c4e16cc25a8e908b6716cc4b3c1bf037a2aaa2d9c5e7096a019c03c80570b662c0469e8547056a2d8458e80b703fe1b9c756876b0c32183c3848743018602f430d86cb05220a541498a6315c6013405280a108d6069422e8279032916ce2ff80670d1e2c7c1c289690b76259c2c185b2963f179c15b84b50a8e38dc2dd8431086a10bc1ea8b1e8bcf17fc07d806700f21a3c59881bf1a7a12d42a38b371d222c5c7108afb0b6207fc4b48ead0bce259c2d9c6750b65398630e874a9ca72cc45a38e4d8d462d0a71bc07900ae02dc37287690e522bdc71b8ec893db2d842f289ec9b33019c03c80571b312a863478e21168e25a44f4c60312d51d2e4f6860713d118ae06580c50d1e0a3c14581f70522370207dc0671cd203ec6fe82c90c56125c5508e8b1be6393439184a10e9603bc06686090ff539366bd80671cd21a3c7298b968e971d2c5be4aa1892e127424c8aa08c5718ac72681bf07823aec4ef4e4d878218ac07d82c91bfa019c03c8e6900ae399c6f98e8d016e1ba43b386ff1cc639847268e6e9cc72d9439180ef16da398c0664e4d8d1e3932737ce711655399e25984b51cce0e1c735c6a3172d399e25a84a7171939361c287d10d4603340778b8c971712dc2558b8a8c5718ac0df81bd07822aae4ef8529155518ae1e08e4d01f60b2403380791cd2015c74680b70dd21d9c37f862b1d2239843918b6b1a7a3a8c731cb6916c139861648dfd00ce39a43478b97164e394e1c287d11d452c9e02b8b26972f1a3c5948b971a7a0e147358b828c5701e402b8e4d01f60b2474680b70dce1dac3a18dfd00ce1a3c3158e61163a1c8c69e8e5316c1398672680fb059237f403381891cd21a3c07580cd0fa21a8c722462b81f60b243158e4d8782393425989de9c9b03ec6fe84b51d0a019c03c80570d1e02dc373876b0e86393458e87231a7a12cc5b08b6b1ca717947638e6712d1393607d8dfd096a3a1403c8057016e019c3478e610d4639341c289690c0e17044b34e4d89662ca26ccc1970006018a4efc1bf03822daa07dc3c101f524fe4ef80b684030aec6c540fb840203ec5b2893f092e157c3d2493f840203ec49f8d859d7e2daa49fc20101f62d94077806700f239a402b868f038224fc2af8e750e4602dc373876b0e8634f45b08b69019a0b1c7378b1c96d3020c73187fa8abf0b342af493f840203ec1c3c4a716c903ee10080670cb6194407d8497070e38fc69e852906ca3a3c6cc8d850682182449f4387870e35ec5cb84a11ce50e1e24b8e3e81f706fc03c805701f612cc71f8e75016e1ba43b386ff161e03ec10084b31c7e39d42aa83431d6103ee07d8e3f1d66080407d8e3f1cea019c3478d3d070e2da41c28e4d12d12da673486a18d462e2c59480ef1d510e1e0df807900ae02dc373876b0e861c8438480670d1e2e347298d7901de0e140ff820308b21f440ca827b08d6023c0d28291014e29ca07dc201096a129c5c586a3171903e60cb85e70d4203ec07c864684033b141c3820100f2015c2598e3f1cea2da2765c76b0e850e1e1c38ec5892e127424c8e3f1af10e1e0df820100ce01e47348057070e38fc73a80b70dce1ba43b587670e121c843a186ff1a362c3c69e85290686)) (q (ReplayFast.packedGroup 6 0x67c73480570d1e1d0c04086f31b6e068c2af81a5005203c407f82c704061e942f28b07155a2a3c0ff8341006605b45c0815b0df61c043b487610de21c6409282430a1e16b45b787f9887a10ba3d2c6f316422a940e1874a8407015c55b8b2b162a070c1a08d9704051d2e34780811cd2068c07f80f10de6019c0cf805700fa12842f28af715022a940b6834102ae1c043b086eb016e03446e18a568e8739a4347871f01060b1c14582f701991c7e0338e8080bb095c02e471380ce067c7348acd15a62db4716405d80ce1c4c38f80fb019603142f38e690d1e39d43a186f30346009c07880ff051e34f402e84a703291d0e2538acc8e3f032c0628067033e39a434784a91d2612bc5668b7d03461794013828f16451c4e12b8067096603ec2f38e7501b2032c0628e690d1e1c4c37981a3004e03c407f828f1a7a017624b8067033e015c02e807b016e1ba43b386ff040617945838aad0c562a3a101c057156e2a743158b1480bb125c06580c500ae01741018af7154a01f41a080b71bca383a389c0d9092e032c0628067033e015c3478ad31a7a38b45648dd105420a2c03e8ab9149a0a4405b803508de382c04a46ed83862adc55686a18bca2a92315c3411c19179e25a8e3e8b670b0457b455f81023a821c3c03302da017a0c5c0671cd21a3c5628b1d0102062a101c0671cd21a3c5648b21031737c40d140fb8386071c55a86f315a1019e73480fb019e035c06c806703163a7c59d807f00120b64711418b8782019e07d80d901ae080c2af8e6900ce03ec06b80d101b2080c1c380cf0316298c03f85b2831739a407d80cf0d1e019c0c583850fa2036410180d701a20e1c2d9c4a70b5f0bc4066418b81f6035c06c82030316157e7558e52831703ec068818b01f6034406c8e8704062e2473486a100ce03ec06b80d101b2080c25383878d1e2cec5b28b8d1a6e0e144b485e50b65080e07d80d901ae033c0338e690d221a3c10184ab0abe0e1c74f8b3100fe0e1406682d715f616bc49183cb1c920dec420816901fa2cfc0b98a848b5f39a410184ab0abe03ec0678e9f00fe033416b86ec840703ec0cac0d901ae2cec1368b5281f703ec10181950011156602b8b58832b065410184971d81080e0ca80670d1e16bc1018d7b0bce15641c289690c1236322acc1950f4a080e315820305ae38c2101c1950406156473c8d848ab318ac67e85590d1e019c2d7838501f639a43488b110dda248c1a083cb156a0dec420816901fa2e440b98a988ab334f42d783850d1e019c0ca855912ca127c3fc80fb1cd21a44376892306820f2c0f681f106ea278c444884111da05a408b80fd151d1bb632d865112f91b2e14a88b68c5716bc0ca84970406019c32d86510d1e2d947488385161634f45be849f1d5e380c1a08365124516be0ca85af1af6179c6c684a119fa39ca2f3c19504062e3425085b39a7a2df22d7c1950b5e2c74709849f1d122ca22d7c4970a8d0e1e59d8b1705a6387a0cac0fb032a0e1c004445f80ae18aa1c3c1950b66080c734868f05b20eec1c382b308be16bc25586190492065416c82031cd21a3c1dd85b3070e0acc22f85af0956185430d807900ae33f458881c11cf516be19e807916160d5455780f7037a1b0a22fc5b3070e0acc73481950d1e0b641dd833d040601e402b8d8b0e361c4c3ad87690dda1ca405b82e90382186c5c58614870f065416c85b3040638cc734868f07760cf402b8b2301061c7c6ce828f16160a440fb82b51b8106562d9820301f6019c03c805712d60e1c6fe8e7d016e1b9c3b587090e421d0c2d785e7032a2d943918d3d16c22da42f2845f08ba004c00a846b032609f40d28291052a298c07180a6832b39f44b580790d1e0e143e88197032a1b2c00880f501ee069413d8291052a0a4c69e874b1d2e1a8c2948b968e972a745398af500a22952365c68f12d21a44349863913d22e322f3c5af040625ac03c80570b6603ec1c38dfd1cfa02dc37487670dfe2c745958067164e39aa2d7c20312d601e402b85b301f60e1c6fe8e7d016e1b9c3b587210e120b5c2f386cb0b5e2d92365c2d70406019c03c868f070a1f440cb8195002203d40d2827b05220a541498e31152629ac5758e9100a202fc05045e785ae37f459185af895637ca1c3c20312d616cc033807900ae179c73a80b70dca1b9c37487690ed61d9c36687290e121d0c38b83870b5e2d9458087231a7a2d846fd845f0b5a0f3c6808b5e8b5f019c73a868f070a25a469e85af1b362c522d7c20312d601e40338385032e000c0788e6900ae362c6fd805f067a37740b581691d310e1e101896b00f2015c2f38e75016e1b943b486cd0b6603ec0338e690b5e2d941c38b01163a34f470f8b61017a1b2c6808b5f006e396403146cb810602dc373876b0e861a3c2d68d91088207dc00a828d08b20a4423586cb0c3613ba2d7c20312d601e402b85e71cea02dc37487670dfe16bc58a8b0f11a916be101896b00f2015c2f38e75016e1b943b487290b6603ec033874b0b5e020c55085ad1bba16cc03c8057016e1b943b486cd1af2346c680806316f610dc5ca45af8bce019c59585af1cd51d2e3488693164618e45c68aa10b5a18143a54aa1810602dc37287690e521a3c6c881f71ad5295607180a093db0a3414886ca91ab1a8c58845e7840625ac07d8079096a) (ReplayFast.packedGroup 6 0x1c24390827b05220a541498a0d143601fc0268d7d01be284405080f5034a0642056c1cb0a5902260568089039e02cc13781a28167399404440ad80ba02b2044c31100ba02b403c80fb0d1e022404182c705160a441508dd1037e091c137805d016628da123c0ef0407129c06640b380ba290c2508a1f00b602ca0d1c05d1486062e3518a3e81f7022425a82c70d3e1852059c05d143e28ec50d8a0d058200ec23780d5016338f404a4089811202c44b38e80816302c4562845101f502c622889de8113378402e80b30bce3a040d180ad0cb619441b280b10d1e0e140448b07155a2e1402d81ff01ee0d0449286071cba090a044c65b0ca20d9405883850406039c044818b078a2bfa0c5c34104d62aa2044c3850d1e1eec3de8923124a11540c585e508ae03dc58a81ff0686057c38086ff0ec21d9c36287250e16005c13d8191005e022414881a5014229ca101c05d0d1e287c50a8eb91485068e2f38e81016602c402e8a23163a2bdc552805b01ee0d040af87010ec21c641308ad903f208f20cac65b0ca20d9402e868f143e28545178d0904ed02ce05985e71d0209bc02e868f145e28dc52183850bca25a42948d0881f31c84384854900ba287c51781ff070a03e413f40b380ba288c1358b1a816302c415e82bb160102c62d98b1c815b09bc517406784f600440ff8197160e1524588405d80ba0f04056806704060172056c05d1c52019c02e83830e5e39a4056808105aa36dc34783bb03d2033425b8355032a2a9c0e28b42815b01740338e690d1e0b541dd83551bfa06546f18ea50e3d019e02e8e690d1e091c04280670de6068c014846901960b8a033c247010a02c40ca80ad016601740338e690d1e2aec55f8467157a0b441dd828f067a00ac22f846888cf02c40338abf1576091c02e8009032a02b4059805d1cd21a3c16c84b10776185419e861b0ab1091e23380b100ba091c00445478ec21bda233c0b1032a02b4059805d00ce39a402b868f15762afc23380831b3a0b441478291077607dc6e6446780ce065405680b300ba39a4347871f157a0b641dd833d0ab2186c1c5c4b50c29080e101872e832b34f402e819507061cbc713805c87070f0402e419580ba196c328819507061bcc233838b077a0d821c1c0d700ba019c395419580ba065415883830de60b8a1c1c05d00ce2aec15a872a848f017437982d905c5065602e81951c721bcc171805c832b02c40338abf15922aec0ca849f09322cbc568419580ce2b2403e805d1cd2015c34780b71b961ba438f8abd0ece0b6438b86bf077502c602e80671cd2196c328868f05960eec1de824706c101760588e7700ce02c41c18ac50d1e020473481a301fe2a2c0b6805d08ce39040cf807d0a8e2c046fe8b1d032a1794391855f1ca207147528b6a8abf125c748454780fa019c0588383158a1a3c0408e69034603fc545816d1b6e069402e84671c822714367876b0db6151c0e28b6b1d7e370c531846f0125151e02e80b100ce0e0c562868f010239a40d180ff151605b423389c50d9a1da437d80f100ae0562058cd3d01610e1e30e84c6840712c474840b180ce067c05882031bfa1c7c37986ed0162080c6fe871f0d1e020473481a301fe017423386f300ce067c7258057070e35e45568a8f164200cc0b6807b1b66182405b43878162080c6fe871f0d1e020473481a301fe017423386f31c96015c03e83870c5602da1c3c067033e37f40c580570dca1da436685470bca0e1c54045478dca1da43668057070e2a72101c0b100ba019c73486910d261a3c73a854701021bcc6db81a301fe080c0e180fb154e2adc55684b30aca33f46e181e70c722abc2488a4b1566187423788d910b5080e02e80b11cea151c34780811cd2068c07f84670de61c4c0588e7500ba151c101855f0c57127c25084991b1a2e322afc30f00fa1a3c0408e69034603fc07884670de6015c05b86e90ece1bfc2af807d00ae0a446c3455f80ae2a9c542862b15f5080e34780811cd2068c07f80f10de61d2c101454780ce2b4c38f8abf15922aec03e84a10a8e070c07d8529153d151e06b808300ce067c02b868f016e1ba43b387170a8e2a7c1a0893f047a18040fb89ec8a8f019c2948ac683171a8455b40b1896a3a4425a805d00ce39a4347854701021bcc6db81a3034a03fc70c82d3031602c40e181c701f62a9c53b8aa50066370c67e8ab314963abc46c8295087236220c5c05d096a151c04086f31cd2119c34781a301fe386416980f10b62015c3a1855f15ee2a8c53e8b0700f605b40ac86fb0e021da43b086cd0dd6062c05b455f896a39a402e854701021a3c0d180290abe37e4307455f896a39a43a1805d0a8e020437984670d1e068c07f8e1905a603c42d880570b5a157c6fd807b03fe1c6c756875b0daa1c0c0c58aad0682057a0c5c49919fa062a3a1c05d096a151c3798e548abf2a042af8aa48a8f16c40338abf15922aec06b85470a522a7c56781c31cb5151e0338547157a07fc03e8abf01ae03ec5688df513cd1c4e5838aad151e157e1a0816d1b51119e7348dc31d3d06567278e7d162d062e0ca8b0b155e2a4c0b689c480bb019c0cf85e700ba1c8c0c585e51ced062e02e818b058e2c7202ec5e71cd21a4c02e87431bfa0b242af87130e3e12e4042846708d2397c75a47439a7a179c73a805d00ce)))) (q (q (q (ReplayFast.packedGroup 6 0x376c0ac4743856a1cae069803b05321caa3a0c0ed09d91cfe1f78739897e11d239ac4f907da1442399cde702bd1cbe38c8d2d02bd117e279845f09dd115602581b708a90d96341836486c71a0c1ae435b86b619541b1472b80ee37ba058c07701611c9602d8d908e47016c49f4559856a1562390cd230a591c7e03d8d348e370364422471780ee3622389c68f1a8118b603b862c8e230aec5bb406380ae018a02fc05700bd019602b806480c3015c030419180f2064211ec05b0479025603b809484fb01ec13e419380f2064a0cbc079032d024603b809088b701f422d424380b6090a120c05b0481057e02c815e82b301640ac415b80b2056a0aec05902b9055e02c815688b301f422c445d80fa1172049c077012509fe03d827e8d831d9c36046f58ece1bd2386c7691cfd1ae63b486b88e131da43a047078e6a1d92380c7350eb91bfe39a87548df71cd43a746f78e6a1cfa379c75b0ec51bb63b087528d7b1dac35e46eb8ed61ce2363c76b0e21005e36380168d8b1b1400b46c18d82005a35ec6bd002d1ae635c80168403016c10046e981ee01646e3420f8cf6083a373c0831a851b960418d448db703a467a46cb81da3442054c07f0151029603f80a4867319ac19c4465810a1192147c083051d0a1e04182868513020c144428b81060a2a35fc08319dd0a36041828c872f1a3c1cb451d8cd21472051c07f0145028603f80a0814f01fc05345ab8cce16aa290c6690a41146e334851a8a3f19a428f43378cd60cda19dc66b06750cd633583348d1b199434643998d1e0e621cac68f07290676040819c833702040cd41a1810206820cac08303291aee3358d288d43017451d469f80ba28da315c05d1465179e02e8a268b67017450f45b180ba28422afc05d142d157602e8a2e8a9717dc34d44bb839611a60be816888cf072c0ba8dac88bf12246864457878e1a6c2fb83750475115606f807f0146028418781f488a317ec15443439bd61c82187c6b719d10b9e2fd848c84b303b427742558db202de3b4870680cf019c34881a30795019e0d180670de6017405b8a3716c22cdc556825904ca16c402c8b0715ce0d040fc823d0e361d6c37081c91b8636dc53381a5047f01dc06982990076024205bc27100ba28bc03e81c91b6e06c40d28dc30de601745138a151c0a283450882b700b2070c01c823f01221b6c3b586e7068602dc51d849f19fa28fa11fc05d05220a541878a2283470f14137818a832b1a3c3ec418b80ba28aa033c05d00ce062c50b82591585062e033805d0346019c12e82e7070a09540338dfd00ba062c0ca823f049e28aa11fc05d144e1a4c3478a1b055208fa0cac05d1d4a34220c5c05d144e28dc34886931486062c67e863903290b9e0338dfd1bad0956033825505cd112e0e580cc875700ac20f42e780ba094c51541a3945e09645a4406780ce2b0c02e8271142d02260248cf880cf019c04441858cee191a044cb4900ba0b9a033c079011206fc2d88067034633f40c28b07166e2e145be805b093a036c30e80b70dca1da439482e9166d06160338089030a068a13dc4b30ac906163488cfd0b6206fc03c83cb030a128413d827100ba287c6ef8a3b00b60e0e05b861d1b050c462a58646832b01743478a2314760e142f286ba830b33f40e7805d14862d1c58a8b8d01ca099424c80db15ea0c440ca8a7305220a4c7038b2b03da06142b2418b80ba062a188caf501a60a640ca427b80ba09c451341a38d2202241e5806704e2068a11fc293116d06566e48b14830b016c041868f01963a4c14582911afd03ee02d823e80cf03ec03382d31c3503ee349808900ce020c169868f05160a3c10282af01be12d406640b382f6174c039406780ce03240638e1880cf02242d881bf00f2017434980b3146e2c1c590805b03fe0e1407d8067096e159467e8311055209945a7406780ba28dc0218385160e016c59b85b1037e01e45c180670ed61b9c0ca8b7d04ee06145a7427781ca368a0cac0db093602da033c05d146e039403c87090e42019c1488e071afa069413b8a8e81f72c8459b805d146e1a4c34782ab14ce0a5406988b704f61c843b586e7016e15745c18cfd16fa124445a84bb08e622cc21f8b6e81f319d435240b3811202cc67e80ed0706112c07d80f900861a441e581851b4503e667e80890b6206fc03c805d143e06546848a3f03fe1f5c07c817d0ed61ccc1c281bf00f201741d5833d02d203c40cb870d0ec21c9413d829304ce286a07dc385011216c40df80790d261a3c155845101f60a5406988b70f3222ec2a48455162202dc0ff8e4688a301743478d090d962832225c38501da33f402e86930d1e19645138b430a921f5c3e8818504ca0aa456e88b7052e296c02180a51afa01cc67c8d65150a2cd459f850f12c10e0e0768cfd0b6206fc02e8a23162e2bdc594805b093e15243eb8185101e0174511818519fa2ca4076807914ae034c05b86e50dce1bac3b4876b0ec21b643848759070607d42b385608707034c03c81a5032609940018a51012109ae37580b68167022413580b2868712646974311808601fc07286931c0e02940f3848d0543112c039427781ea0642135c2710fad03ee34982ab0d1e296c5388549116e294413287d6816716c40df807900ba287c51d8a23144e016c06d8499070a07fc05b86e70ed6) (ReplayFast.packedGroup 6 0x9e43e587b304be2d843c28b210cd2093c22b8b6b14ff023c3f347b3804200640a3807f031a0e143d98bdf052a30e23e5c2790f951e4e1df83c5004200640a3829100fe020c01187930f561dcc08b8a7f17b230c404782990f82115c6144793804200640a3807f010602045bb818d16d21ecc5ec82990f251ece3bc81170f651e4e3c98c3318520d041278c2c96ef2fd46268c6918da0d0414c8c65049e31823c8c787061a0e8c1c4879096df087470a425f80fe02045e98295052e309412f8c2296d72fb45f9834117f52da603f80831802069c6184b65852e0a4c6044b6180fe020414b829317ed2d6606180c1010a0eec0334b1d963a1e42402c08501061f1c3fb8b5910091dde3bb87c30d121fc25afcc8118a20d0463e4b4f8a662d0e27c85128f6301fc040811103711e4e3c983bf18411e163c287b10ee2047c3bb47b18232045c3d847858eda1e1408d878a8f2730741c28c1a88d31f6c2348b4f16861e4a5acc27908a62d646564b4f8f9a0c345a74b5998b20d046444b4f80fe02041ba87b91a9e06e25a3c57f04f2114c2f74b1789f214cc08d851288d32c5c23487a9078a01fc04180811642207c13c8bf5053231a2590c07f010602045f88c61052a318a58bc3750f72085c70a446980fe020c1e282a6868b030c0608b21068a11a41dd8021018205a40be8b1f0f26119c58b4b43831a200a234c34508d22d0c3588b46968711a4060802102d20d145a18b46969317d41554b4787461f325a1c37f15312cfe2c5866296771e1c593c6730d0d2c8e13c85ea963b06343fd4b1780fe020458e47ef8afe166a3c6c4f90aae33c21a2c0c1164211a40618467068a1e341dd80c100421f145338169074601fc58b81f10fde311c0d38c18962f020463c81f10fdd0d16060802102d207c4010846714ce2c84234815300fe020425d834516462c9c58b4b238042054c53384bb068a1e3e186818d1c690d163c3878f0f1614c41a2839d16450d16186867306892cde0ff86b8966b13cc2484b318aae153a597c03100c2359c31647ef8fde14c43fb47f38fe614c44024b298cd61a6a593c7c30a621f1a591c083010231dc654838519852c8603f808108ce06e2234c46708d21e2403f808103711f3e2988ce488d30304010816908d22c7c3ed807f010207c423387d3162e14c453387ce963f19ec358868c88d300840608468963b31c460681a718792c5e6218c77034e305258ac04f01492c463038d72871309e41c442138422084c3314b0f8cc6084c1cd4b0b80f60acc1c64b0780b607e435c47f987aa1fe2386c07d093e1c32582c2c1038e37fa580c37702720cea57dc0eb15ef07340664af581d6073c0664aeb999210d46674ae7988210d461f429f858e0a7c571c205050d2b86023807295bb108c0164a238a02288a56cc57f0b392b5e55e80cd01020e6a569c46f08da2f82568cbe702e22f42567c0ed01be2f9213ec5e504f92b36018846f01252b1e2a4845892bb0a544ae4ac58572322a561c0510299257604887a712b90afe2f2845a801712842f282bf01aa11bc04986d91c021c2422d845d0016005450f818f04fd2afe6b380908ed300fc3b44abd81060b440664abb81ae017a55cc0591b5d2ade02a802c956b1644340866286870acc170834312b92a762568a9c956717ac557c39d04ea0e52556c63b0d492aae1d6831b07292aa62be859a826b04d419b4aa7845a0cd2552c13d06ee0cda551c6b10d35054607f819a8297054400d814a9543180c3534a9f898615c254ec3dd085d1ab6356869a953319ec34644218a5e145a14ec21d0539105e20b801f08412a4e07180a4951f0c1c1944a8b8cbe16aa542c5570ad92a0618a839a94fb1a0c1af4a778a621a12539c235067529c635b857894d71acc34d4a678a021472531c40f0b55296e341816506bd295e30185ec94ab0f9c28d4a518d06059429645518aae15422a5c6670a95293635a869a949718ec2cc4a438b1e163401643d3897215aa0f5c2ef07a507760f581dd019928fe334869a94770c241c74a37840a0a22519c3750d7528be03e807b144d28ae17a83ca944f15fc2f74a238286147250fc07d09421c3250dc07f1d39285e02780a2942b3a6c5708eb69423036406880d71815283602180a293db0744082819a93d317ec24949e7817e02f430a49e382160c540cd49c581fe07240d8819a84fb0a4c0fd827c92d71b3403145c5806a018a2e1c5c30b8a198a4b4c5950cc5259e1f083df87be198a0abc34101e608046d5815692cb129c21749618a02146a49fc31306692496018843508e6248e03088ed9ace024a318c6370c621a6a46cc0d10062017a46ac385037e064245dc3b10199216e0ec885a916f05240a88101066922d62808d6491670f6420e4889896e1d9a42dc2d91a39211604881230dea1b72420ce570d3a13123d2c7a50245203e23980928fb3106420e85f709211f5e3668ddb01ed117e319845e8fa3129c276445f81be117a319c6330c5e1a6a3ddc02b08351e966ed86f08f33009c11d476b825e089401647698a1e04923b3c2d90c2d1d962928d2a8e971d2c72b47639a4a08ea3b0c6d100c51d7625a8cfe8547075c6d640f7837a03dc0ac427d85660a8c13e475b87aa10f420e475987aa106a3aac3d508391d4e07681f487b30f6c1ec86628e9f0704386474b8d9a)) (q (ReplayFast.packedGroup 6 0x13442588bfa954719945514c7d80a20aba63cc2050b5531de17a82ae8813102424a4c73823e144a11cc2390b5531c6321832a98df22a408f89dc98db18146b94c6b85f62fea634c217065d319667389f898c7047c1954c61823e0cba62dc1890355316629785311125315e297853113553156297853113613146673891e8417082c167828e85ef0bdc1574c4f8a263136322832a988f07240664c3d8a5e14c447d476181b21d82387c4a10e1d000e15b80028ed708cc3b54c3987de1e2a619c0db1b312c1602d8b0482af070c0ab455981ae156204ac03b01291e5e3018796832f07040cb47bd8cd21ef2407c0d5101d2bee1658afa924b035449240b381ca02ca38fc2bd0e3d1c5e01887168f8f075c3e34a7386ea29ca316c0d10c59017602e8d2098631a3c0d080291b6a032475b81d300cd30b618a8394821b07540864a998d5e2a621bfc37f163d1afe16786be96b31a3c5ac4c29809a08ea612c5cf1bf1308e00e801f0512032c2324c218d2e15e260ec31b06b9295e03e807b14ad306e18a8396983307642b2471183fe1c42606c3f315b1302e08f88350a6a20f2604c827104a14d44154abb80622aea0aecdab02b928360fc82c10479037606e8a0c980b011407e81770291300e0ea81509803198c1ec8bfd8b2600b25fdc6b50c712fe62dd87ca8dcf082c3734abb81a22afc02f410d821a35b23f8c213051d18460198aba87cb007c1eb83e506261fc2307c60f019618425fbc04f01412fce02482a097e319c43434bef8cfe17825f6c1b301452ea60888a66972f13e42884b9594d613ba5c8c23b04e52e360798158971706cc0ce4255807e0952380c65d0a3d025614c80948ddf1bbc3808560971307e411e4b859c2e179a5c1c1ff0e492e0610e832e902f0aec40b4b7d8c7e0caa5bdc5cb08392dde1608af096d7173c2794b698d6a1efa5b2c66f0d492d862fd809f09291c9e0fc872696bf08742cf4b3b860e1dca593c43502da316a590c5f90d352c7639682e48dd71bac1fb4a8b8cea1814352472f8e5e090a53fce2f00bd25762fc8237100b2a2c19a4727856a1c9210ac65d0cc2085212ac0d50382069c2a4880f04aa1c9a3f9c1f9058603ea3f8c51b02991d8626287610e991f7e02180dd00e51f4e00f802500561f3e671851e8f9b349c21747cb896a10ba3e3c2d51d791f1605f80bd0c311d1e1eb84648e4f03d40d381928e1f116c30686f30e8d000e1c282950e1e064400180110f891c3e3878dd50e4e1b7c38f80050121065e2a481968f8b0acc4ae47c380b207141c643e58a0e0f9433147118576090a0afc1c302bd0b7e03e85e503fe1c9407d87110e3a0b7c383860c89cf139c2bc47c1813e17ec24847bf8d1e1a6a3dec5010f6f1a0c33147b387e21eae2bf85988f431a0c296479f8c7a144a3cec59b0c761a1a3cdc1cd15791e5e3c286410bd11e566cf82d90c211436320850d0b391e2e2be85988f0f023c23d47858aae15323c1c5fb013e0aaa3bdc2dd0c411dde6438c930bca326a1d0c3a100e91dd603f80830bf208dc15643a180fe020c17a822d054d022e116833a80eb01d404587db164e1ef203ac07501161ea41d08771103d1dce33c85830c8d1dc618683a307111dbe358820e8edb12fc30f44498986187a1d0c0750f9a022e358825f153101d612f844900ea022c59387870f8a063404180810f9631aa045c08b03ca07b43f8877b0a7233943e3439f8be21a6a045c1ed00fe02040dc8111028606d43da407580ea022c1cf83a103ca01d459d43a187421a243b643a180fe02040dc811102861a240da8770873f022c1cf856703ca1f3c3bb439f81161f3c3c5408b8f0e022c3e1839f03ca1dca1cfc07f010206e40888b4f0f89022e03f80810372050c3c240758892020c040845700ea1f0c3e2818d0a02022c3e58c6e811714ec3df8d650f82023c0d64075868a097c22486730ace021403f80750106020434486850a761dbc1868279071231ac62b8c03194a0e841cf808b1b62126424f856e8edf069403f80810fe61f7c2808b1d1aca29fc5fc44698bfe1a9a22bc5310d1511263cb84490f3e11a422b878288d319cc0f68a770f4511263cb825f068a11a43d0808500fe02043b787750f0606345fc8c73189e140428d8c770a8205c43cd8ba91aca11243ce846f18e91dd60f686890f4511a603f808108ae1e0c09b81b888af1e3c3d0425f86fa11a412f84570f561e5c1ba879506f61dbc18687750f3e1ec608d832a8eeb0c3403f80810eea07b40dc87a302221ec23bac77514cd1ec6344832b0ede0ddc3ca47ab85ea01fc04182a7042e0dd434386731c2a1eaa22bc37d08ae11a23d6c07f01060bec5a44793860e1e423c4c30706551dd6010801906f60dd40a3425f86fa11a412f84578f7a0dec1ba87750f5a0c1c22b87890f23045c19544578eea07b434487d284bf0df42348b59068a0dd412f84570f0b1eac3d881b488af0dd41e283bf0f0a01fc04184570f22096c3c9829917de0d045fe479398aa0d04642479180fe020c65182991809115e1bd8375078a0efc3c2808308ae096c5af445788ae3854344877088af0a4400c80230476199c12781ed077e115c40287e28f0b01fc13c8791070a2d943c2479184f22d843c2ce150f6d097e1ba837b05222d641a2807f004200640118081028e0f141df87910f26) (ReplayFast.packedGroup 6 0x154e713855313161d7c4e345538ee6352a142c09719ce0a12224c11b10b10d964dd8e4d13c2154c4fc42858b16357418d86ad109a1b9c1b28df5003a00ac142841918f217c422484f9072604442898c550a5e262467689b2872706e406f80a486cb0c6c0c48393166226dc4cf84bd0fce21ac0b28364909b0c6c347839b072a06241ce8b31136e267c58883ed0a5e213427b85108d5b26ec4d489e113f2114c1f68dcb0b921ab26aec9c713a2352e4ed8739136933d655586e7167f0eb467a4b3b89f2154a426c667167d1dce345853b1306262c39c89908827213472440f98a6214d429c884e812f176407c8e2d044e025c20083c31c8d025e2fb866716d22cd411381e91c9e16ac38987e1012e34f46a54097875e0ec40668461012d03e607c82278bee007c04e84130fb903e633385f716d2162c7298d61044e0f9c20385cb1b5203e461e868b122a242c48f8da31cb223aa07ccce701f22cec22484f90a2239542978c55060e1dcc4d6444993de267c4f8860308912cee4a289f51c9a2cec4fc40f993b227444e380f913b5213629985371351089e04086670bee2da42d585d9044e21340d98e3f1ab9396633b85570d4939564a2852f12612c464f78b1113d535861e18e2c812f35842498097040535866b0848d08c20332729c0810b1e16344264e5188ce340a727c65f0b1e37d2723c3971c8e0c844264e4d93c213e44e84e4b8a2a274261ecc3d11f624542978906987b392c61e853b11e5392e47a8535120124de49b85351255392643988590a5e21a259ac07f010a02e40628b349c8f02044d74e458fc20e52720c081004637d271fc0ed1ac135766a58d5d0929352e249848d036613cc0658d4a8f6b1ed442648e599ca2392470cce511c138f62c186010bd538e63018e378cee1a926aec46109e526be1cb839901061f824cec08101060e62426c7e10ff700b43f1c1991be91ab635689e08fc30c84191802c8fbb3574249473988a61e12356c9fb137626a422987388c77114c3cb458b92c21f8c42686ad135e18ec3f0840b0ff6267c3ee858a8ff714f43fd8d510ef2162a3f0c7e1081615c426084bd13391f8620789b70fc2162a31dc5570f0a114c31d840f0fd2162c4e149af8cce17c45b447fb9aa221aa3f3c53d0ae11ab642689610816103c3f186ad0fce27bc3fd858a8fcf102c2ab87e70ade130425e89ae8fcf103c3f3858b13811ab634786ad138227bc4d88557097a15ba426c9610816103c3f18e371c721a2c29f853b1aa22132559c5830c0e2acc6b94e398f0a114c345853f0a7635444244e378cde1a14718c53f0a76354442a463b8c061a94355863b1c4318f41ce85eb0a9e370e13a8dc299eb1a0c60e4c6599ea153a3fbc4531b211ab62f886ac8fc71f8c3fb896119ce162c4f04aa38c1e33423f1c961081e38c46738c65154633b44dd87e30b17105420584030cce1a3c2808a670262162c33d802d0642198a2c5c58f0b161f32551c68f154627ea676c60308a633b471085e904ea0e7432083990312154a71ac6030c3d38c63478ce713f22584551c5a5154538be302861e98cb319434785f10d5a339c4f04c659a7a38bc632868f0be21ab471884531c67339c4dd4e318d1e17c43568ce70b92372a632c68f0be21ab46324e2f8cce1a3c31984f49c5b199c2fb87be9c4f339c4e84de399ce27c23c2c5570aa21e140c486410c7a17bc35482751bc5389632183289c43180c2f4863b0d4d36a61d68aab0d0636a223bc4c1011e11da70fc6050c413006347802d064230026d7caab075a36ba70dc3d708c538662ab8a8a9c2f012c0504943843a2a3c4a14e138aae1aa2707c21d17520cba706c5f50f7d37863478de09c1708746e84e07843a2b62702c9411c07366c4674e018f1225126fdc04b01c202826fcc6e7072937d61cd839705a20a226f9c6691be317cc5b44def8c8a1e126f5c6451ba1379e20789609bcb09d42f74de3873a0e626ebc57f0a02375a6f0c31b0f7937461968dd10b3929562bf821d14aa16726efc0530835377608887889baf29542cc4dd187ce044428f4dcd842e1fba6e5cd9113e931e663c828898d717d46354dc98b9e276263cc58f18f103e62ab80f89b8f015420e40f98c0e03e25cbc3ed0a5e2e5a6c5c2491b15143628686469b8706241cc4dc181be02826dbc08f023e06ba33ec67d06e20d726dac301079536ce3408360967f1a0c59f4825823620926d8c21d18c136be3738c1c9b531b9c6d44c5b98b636326d4c36d1839368e303891a9b4301340544d9f843a1fba0c2c3070309366e10e8a8e9b2f19fc59f4d918b06181c2f44d8d86360eb41cb4d8b8d0230726c4c08f035d361604784789b0701340514d7f894a12c431c4d7b894a1192626cc4d0a2935e611882a89adf19bc33a89fe9ad712942794d5d9d6e129424a4d4599ce27ca6a1c40f0a35350608881aa9a6f009c014828f01963ada69ac111036934be0c48a3a9a5300a400f814c89bb13740664d27873a1aa2691c5070059348635985789a3b0f9c3d54d1b823e06d24d2c5310a6a2692688c1d1020a0672684c0ed09e533e61ce86a699eb06241cb4cef8a12198a661c39d1ab932b64fc855713dd329632786329947047c3c44c8b89f21e12644c5571aa52bae5758bc28d5b19943564b3189f22cc2642c64f072d32060e4819c97f7))) (q (q (ReplayFast.packedGroup 6 0x20e6671802d02621472416c6831ac51f9e0b2835a8fc7395449d47b58202040c33147a3897a0fb42978cd48f1b0ebc45d478584c60cd23bec37d153111862488a1508c2347a3afc8370a8223ca39cc7390a6a14e44164739917e1504417447f88fe1a6a36cc3e712c11ab614c8aba8d1306c4533460b89ae13a456b460986ca0cd222bc3f308ad143646e821d124111960f6808c88b309441b0445787e2262214dc60111c104d627084cf0199023609a808d0536201c6a2429b826a201c046829b1402115c298853f13a6354443a4457811a04d414d88070d1628021fcc5830bd50a6e673808d026a201c14d83f9063625244f285570e7226f46f98e3914050fe609a8807011a0a6c4f285570e7226f46f987e7140609d430187fe867314746ee8948826b0ce409a831507f22444468831b12850fe619c813506460c84330850d07f2115c28e851b026e05041f384591c0e1e8c418802d0a820ff446044598a1a04d433084570a3a050409b851b07f20ce418a832110721ed42a083fd11e9115e22b850d0c1204d222bc135062a0ce41fc831b11bd0fe64038339026a0c5448a86610a1a234c1828458867304d419183210cc2201c19c83f908ae147428d813702821194718853f07fa1df43f04465903e21ec016853d07fa26c222bc1350672182c22b831b060a0ca410e846488af182c19c880711b60fe409a866108ad182e19c8135062a201c305891e87f30ce409a831b062a0a6c1fc8531120a24e46cd88c88c170c6c67288e88673339c19c4609860a19846a7851c88b315fc7054339853604d4182866106720cac0888d1d0a3d0ce609a829b1aa20c544038459121504d66738339026a201c4698e0f0a19162633f86630a9f16445fe4517873a3192286cce705350fe6345829a8673339c09a8807122a04d4403829b13f2050c19c82170afe14041fc446599ca22ba1fac36d1b5d0fae1b683118d6a36d209acce7026a201c14d83111b5219a4280855707ea11940c4850d043a0fac2a7450d91b622c42ab8e3911ba37cc49988c488cb0e5c2c4839d0c150fd62ab88eb0cee0fd413a8d2707290fd62ab83f488af087422b44598aae247c41e87390ada23fc29e88b511f5115e19783290222190c1fcc6ad0a3d0fd648f88eb0afe17bc71c8453124237cc47f43eb8c8237aa188c29b100e04d4280890b119e29544f7413586220a6c22b81348623050c19c87e3044a08cc18885030a390d961128233005904d614d8135109a0d94432868912710d966e68d3a85370234403829b13ae28044f989e509f20d9448b87850ebe178c5988185031236344a44365909a0fe44a4429b900e0a6c4698365122a08743f789f885370d94403878d053622b446d857f07d60c6c45888cf09f206121f5c807119e155c2328d8d072e239c458429b8f1a0d9414d831b060a145c403891f11d615fc33b8e2b12150a6e3c68365100e0a6c4f78557166206246c6839711ce253214dc807034a0fac555827507ea259c14d43f59b1a0624598890a87d715fc40381a5131608744b3829b04ea1f9c4a083070cee1434196429b843a2b641fa83eb07e215fc51385eb053a0a6c301860901a6024c36c86e30e121bec22c84c71a31262e40388eb121611942ab88e7072d259e39c8c0d043a242a08ac68302290d9618a866b100e262c51987130312259c4fd8df106c9259e40389f912ce234a4c5c8070f1a21344c588b107f2233a4c5c78d100e262c4f7894d07f3155c1fc8d5293171e3418a898b14661194389498b900e1e3451982170cd630344db8df113e2259e30188e0927b141c55a484d875a0d9c341884c9267114c2a848e7873a354a3c6c80713a21e3448388cb1b3e276a3c6c9db062a271c3c689dd15663722472c7090db1238e13a84dc91c31fbc310829309b9237e67288e6909b0c6c6fc8c1c8fc7009c3f145878d62161a403c37d163d1e6602887988fff2ab42f547e78aae0e541cd839d03121aa431ec63d0a9d1d7e2ab8aad0ebd1dae19a833712ce1daa3c6c5570afe180c3558e210d491dce299811b189d1d7e2ab86ab166217ac39ac39d1b851b9e2ab8e388d73046c19746ad87ce1672336c60309b9182e33686a88b172df435445898d1e2c3c6fa458786fa083a2adc21d0aa70ca4321859a89bb15fc2f544cd899a137228bc21d065113f608d878889f709ec29644af809605321bbc53d132904d61bb813488eb12bc74d408d8bae023418a8d7088cb062459843f9966206241ce8c1a87272e5c4e04311862a390401642858726086602781b8832313042b74121895e119208ac3731ac502362ec808c812f1ae439b83f8811b025c046858b187a045447f88fb120e1cd44854115811a025c2c58285187a045447288e10e6a339446f4115811a162c1428c3d19ca238a046c285012e162c2a9811508ae06444cf894113de1ffc40088cf136e14bc1f684bd060e144428b847b0ad611d432084fb09fa0484046849f0ab60ca410c82970d8217ac3058dfe83232cc40c88b970f1a26c20c8c9c1126a1e1433b8557060e0c442f186a4822b162c2a981a507021ab44a289bb135220244038e4d13c227e41b2830707da19dc678864708a611e472581c10b12161c01c81150322375436246ad8d5a14d44d28985132e114c6768d91134e17244d146ad99ca24cc49587351279) (ReplayFast.packedGroup 6 0x19ac056883799ce241a056c6650cd220dc05689a5163102b641b806b0cca19a44e88665106e19a40b9853d0a7e26544ee80ad088a28a2056c6650cce19a44eb8c0b106e159c056806b0d3209c41338a19043a36d4157809f136a0efc2608a2d0ade1a8c30f4c0b906e159c03586670cca19a458c853d0a7e26544eb85d313b22d3417a8db4969b08745544b1980d620dc332866913a32c6443449a58a7a14fc2ee8994906f20dc334806b0cca274442f85410826174c5f889ca906f07b405644ed99ce21a2056c06b09da02b45a644ed80d619a43358665134a302c2768836963314ec42585d31631302e03589a5023e2d366738e6696332fc443149a58cd219944158c090ba62fc441444ed98160b7e3358665107a174c5f8883a815b1994335853902360464442406f84ae0f2a035c06b08820dec0888071030e10c40b58c5914522d44287803f00ca1b4c37685430ad214a45ab406b86f602b433386950cca1a6416f806f00d639c40f886db0bc216ec134826f085a0f2c0ef81e5157a0aa470e84951a7e13b216fc37b022207940c381cb03e207bc4d2852902c2398c33286670d2a17842e085bb0b5a10b421584f3019a0bc41e58abd0f1a066c75b8b5715fa2d6c5968b1915822d346b081c105bd2dc621b843916e139fe0fc8e7d856a03ea73dcce7132939e61338a289abb121c50b4c59887a2d2a4c8c0d919d9151667385448ef711bc3b040ad83e202b2179c6490c9a14b2056c6490c9a177417980ad0a5913b63348adf16322d345ad8e770bca2642056c0ad04f50bce33486650d2a1a64335816505e6339c25384b50c720be473b8d5c85e7058c73c81ef019a39ec34c85cf153a1fe40f786951cf2058c06682f30c7213b42498529184a007c1bd81e5062202841688dc9042e2d5c3bd8ce70cca39f4656477b8cd619943348c3d023e31643bd4e7d8cce199433487ef13ad39ee16c8dc29143228408f89d09cf300940628c24840702b41014e778cd619943348c3d0cce22bc10e8c5793ae315c4f94e738a6a39ca4d2c373134939d64d08c57131d39ce29d89c89ce3199c33487549cdf1994335883d0a6e23ea056c6490c9a073c05644e78ac6139a735c9cb0a7e218a734c83d043a21da733c6650cd219ac4838869022e2262437c5310a7221ba732c89902362212438c5310a7221c24e6c3731399398e32789a70689398608d887c9cbf21e408d891a8707036c1c14e5d8cee0e8c3534e5b86ea0c4272cc37d1455395616e859a9ca70a0c1cd47bb803a1eea722c0d71b0132ee07281f4989f10d465d48d191a200b2528c4b7189d18560158023003a39122c0c50114a10fa653380530a35088630185ea802b12dc30a40078532005400387150e921b1c04a82210b020fa42cc4c6581060b4c6324e4f85820902726c0d100c5392e169828e8c7b155c31e86a49c9303b42bc4e47806a018230ac2d90c2939063348d049c7f009c0a34e31804a106a716c03101210a1e10982869c530a5415982e09c43084c3724e0f80620182703c08f106537e600d8df897eb01ec03c8bf487070ae41c1434383f60a4c1a14df98052106a192c02b00520c941ec4deb8dee1b8a090c3d70241377634b82a89b971f7c1394dc98bea0aa26e1c37b06212c7606b8b1d00c50eae02a83ab047536f602a823a906322ec016812b066d20be33086550a591d5e3ab88310a6220ba6dac8cb11a614cc41947578a7e14e446345618ac2064c6de8756913f227c5504cef99c6146a44fc39d19dd227611a8d908ef7370c44f8ce71142174444e86050ef636d26e1c5db1b5d36d66d785d106fa1ac444e83cb073a31b42ed889e9b5f339c4504da386ce356a6c8c367127d346606d849b1b0d166e2bf8d190b3535a602a898a9ac717d45b44d61893e126c2518cd89abb1f8c5478c3c870f036c1c34d4f80ae3a0a6a5c5c10ff11cc637d8730971b07145c64923886e11c44914d4587861a6a693c0d700c534761488090960f1b4c03046538cbe194c1b0496b806a2c1c4b54d1989ba085c13a82a899e3028c1574cef85ba0f2a619c2b91865298e04f89e887cb17dc531409581a602521f1c3e307c9302e08c8c0a99db10d401b80608e331c64369805f000a03ea672c04500e531e618c833698cb03b47114c5f89f204642894c4f859a2bd24e6c071134b05940c34991934a264429d89cc983b310c5e1816d18bd2ff615782ad05da0a3a588ccb5190630543a18c96961f01fc042849295b3059c6b44ad782ce0d82468c87511a123d632a84fa8007034c00147e391ea1f8a556c1c91ad92956029814c946700b40cc89ae87bf1a0c1ef4a1584f228ea4e9ce290bcd26ee20187d2934f0204041839a931702144c5480f807a203a4d1c2050519265e18a8336931b0744082816893170f5c016496788c616341eb85aa92870bec157493985a20a3a46fc8df115924de75b806691eb24dc29d88f492670b6430c492b896610ba494c31306c51ede18987b6920b35fc74d48f5925224ac298893091d31a0443a866291cf0f5445d48df91e209e448f48d18d0633ba464c12f005923164608531117d22ee18b8319005921d618e8874915f230c469852f119521d618f802c90cb12a427644138826212c29f898c882714e4298884e85bf0b0c16f4377882639241bb89d0909b1a0c284831f0cc5)) (q (ReplayFast.packedGroup 6 0xcf425d8bd106821d9c5ef4197941a31920afc3d506ed056e6b68bd2821300040118019004a16ec22087cc815f16f430b40018002065c057810917a20d0414740b597be2af45ec40018052057c217800108822f92000c02902be10bc218810917a2008425c8ea700022fa40ad8b9915a207ac05a81c317be2bec5ed843d17c233b436b86fb047a131c2358d3f189108f630d861d11122faa0f5c02902be04240ad8b9915a23a9c217843117a203c43a5415b8052057c25840019d4e00a40af842f02122f440e2849b000211145cc40018052057c217843102122f440f580f102b6056455c8d2d00022c1a0adc10902b5057e0848bd103d603c424b84b3095a129c5f48be317ca071403e8ea71572056e42f8ad1173102be0848bd103d603c40578497096612b42538be917c62f940e2807d1d4e1b0a057cea502be2f6c7558029015e10bc2d6810903d62b440ad8d2d0e32065e2e08bd682bf065c5f28021141a057c0778e231d45065e01480af085e16b408481eb1d4e2f9c42f8b99047a056c568843917b61c0c69681971b2a1b4c5eb8061000a090a11ecbe70212056c6968ad108721b4c11e40af821210c41278d2d0da6217c5cc80af17ae065c5ed8ad1047b3aac72b4197804228340af82c91d6a2db40cb40af90be2e641278d2d0da61c0c6ca843103d6099411e8bdb015e057a11ec43103d608f403142659a4e08f6002823c849f217c5cc815b82122f440788ad102b5057e0848bd100b207ac0788029049e0b2416582c717ae2f7c5ec81c300f61ccc6ff8ea717ca110421785ad02be36ac388424f80422834750419797d6171c15d410f868208f2084c1eb01e200a40828bd300f209ac181810917d60b3416c82d305ae2f6c5ef8bd917ae3aac1c2805b0a522fa47588be3032e127c6dc410984d604245ed82c705922f645eb824f0e2a043c2d68816821f09ac0848bdb05922f5c02d8303020a2f4c03c81eb049e043c71d8ea717ca032c0148441085d093e0828bd304d604245ed82cb17be0b1c5ec838505922f5c0ff80cb03d600a4466827f0bca184a084c10917ae04145e9826b05aa2f7c1678bd9070a3aac1a1824e82133aac181826b019604145e98079005214a45f484a302122e6413285ad0963111421742659d561c9c1324109860604145e9807903d609ac0658109020e00a45238a45069210c469543499d92353c2d680371d3d0c0e0828bd303823a42135c26b051f3abc5ef426b820a2f4c08380f1004e0e741a4826b1baa0c0c25b84b1051e2fa2181c3490212041c5238a450b860c0a309ceb717c50c0e30c8348851f2f8c0cb8385051d09ae1a48613020a2f4c0df830317ae016c03c81eb004228341358497019a3a4424d8ace8c27008450680cf1d4e03342558be4851f0a3c5ec434988262faa087c107020a128c0878be8851f0e5c1474303869a042408380270496291452382538cfe16e433141eb85620c0c5f5802703d6094c2de824a84a707ac1298bdb056e0d22181c1eb05722c2a15dc3030c2507ae1588021004e28345eb82c3056a0aec5f58bdb17b23acc066828903d6279a759cbd7058612d45f54eb189623ada757c3bf17b93ab6218856909363a9c37d84c51c9f11ac69f4b6d893a12845f28b6d17c50b1624e82c51bfd388e1668e2282bb0d040ae8e4e9d4f03647524e9f8ff22f82506cea5141a07345ef4a0d941a072c5e84a0d9d3e3a345eb83411d4e1c0c6ca8e8d17ae0d040dd8b77141a035c5ea826317b53aae06b8ea49d4f072c0e48bd10dd22f4a1a4c34917bd3a9642f8b989d3f072c568425384a62f72585c25717b51cbe5ed86f384da2f72008c2d917f212d401280cc801f2fac30e849d01b616b4158841317a201640e1800d17ae0b3c5ec8b0b0de618342f28e9e801b070c02c8341001a37fc3618e110022090a006c00d001e1cba751cbeb09423a7e69e8be29b4f369c0314e9d82d22f4274cc61d05c9093e5ee824f17a909961328bd48483369c1204e97847a369c72b4ab787b22ada74ac0d900c50d361a68bdc86930d245ee4b8380f62e0a132c26517b93a4e5e88e918a522fa2578cbd115a22bc2747cbd71d1b096c5ee485f84e22f72209c5290d462fa21bbc43d17f103e61bb841301f2150429d885e9d170cd46ad8051029136d629c853f13911d5e3ab8db494fb21d453e416382c6061a624ce8b189211c45f24e8b88e611b45f14e8995da3a1e0358a78965f03445974e858096053a741c053029d39c606c843909961a74030489780d6283a3e4c7c9098d220e0278e70905320a444b811b11053a06085819a81d303a46724e6f8a0216fa12fc019004608ec12f8b489ccf17dc2078b0e84bf00640118e668183030c06083bb04bd399e17c823a87432a041d04b4980fe020c5a4425f84be01fc041899d00ea0bd451586970555097e041808106da0e6412f4a81810602045404e63953a25942484701881e1c041f242398bf2105411c4e618b1e08ac1f241138616044c1954d6790e6130442e4d619ace18b262cc6650cd219ac4908e6113b9302e0728ae09633036406b8b3885bf1cb417440ad95d218d456d406b815a01ac28782df0236339c332866713a321dc3d5887a8903120407184a509dd0b7e33386650cd60b7c73789170ba626963c5891a85bf19ac29a853905be20d2056c6650cd2) (ReplayFast.packedGroup 6 0x1cbc533896103020f5443a88cc8ddf01542d3875a893f01e42a4849f0ddd23363418dc514f902c62378499016122ce0c6886f822e06aa431c8631cca046408b890690c721a4415811f107905760e1815c8f630c243d8485f93f614cc4ee42bd85820af4643483b8746354a414c12d027600b2255c0ed0955043e160810e902f19a473747cb81a638a21c3c49d070d000e0df80028f6f0344707476785f637223acc0311c991d2e0b78b8c8e8b17d44a14343836e0d0a1a3c1b1068d1cce03b8bf48e5f14041f4472b81c635721f1c68307c51ca633587b68e4f17cc5fd472581be285a391cd5103391c7606f8bec894b01446ab438d80b2070c1c6426b894a09aa38cc2d3146d1c460a081310a9d1bce1ea8dce8c831bcc62845998bea28fa288c5110c821662383c6c701191bce2ed891d0e0e2444484855715161bca1cfc667073d054e0a9852c8e1b103428f470799ce247c1be8ce71532247a381c5fb147d1bce2e889188d8f17ec3df46c38cce2c82255c4ab015d183653385010c1a146a33ec66914d5189e2fc82f51af107ae35a81ea8c3339242778578847f0c243c8421f9956305c14a8cb68227044c50386071411044e30186051409001e0fc805b053200ec03b8715000e1d2436386bd047e044c10f461786c605a2309c6b71651183672885788b8f09cc2e1c2d5049516f6280852594ce146c02987588a2b0eb418d8a5a897700f41fb8deb012512de30383f8896b1e840b38adc801f128400744b1827e04bc2a744a386662b0a22ec82908ba046408f883a88bb218c08b890288271adc3df41298a1e04a21c2c4410fa10e0e24f8ac686ef0914416436b84f238f21a7c3f30a290d360818d22869303fc0ce434781fe32021a1c0df0147012c051430f8c9219441874303977232cc21a8cb085af130430f42cf8be629aa166c4110a3d0b266c880511b450afe189836b10590a3e2fd82ae84ff00a400f8146849f21bc73542438d2e0f2a11ecc5d188205b45e0420d983a083460f8173174908360b8816f1741080615c872a83d70bec1e5406f8d6201bc33e41978bea17ec277418f8612087450a8279053a069c196415b880a14820aac6b51651042637a812481d70f9c2278a62819f1a5c246849301c6028205ac68f147d02be16c8af680f7120c70d400f879e0afa002c0f9188500067578e8f00022f445ef81c3000a033c42f8b9916ee217c5cc8ad1000300140758be710be2e64002800108722b3a000c52917d22f9c42f8b9917b600045eb8005019e090c3a6800f17ca126c2b484c5099608f4569861d17c22f8c5f5802f0b7607aa007c0ed000900060008a0d001e0d340b4400f800a02f45238a4502ca1494295820d0b82092a002c28f059200145f281090e5e3a345eb82b510be2e647558a0d00f62f64041800f17c200dc21a802f1a9e1b5403e86c917c612b406682d318662faa007c07b17b2020c0028be502121cbc7468bd7056a217c5cc8eab00ae28341ea80af1bfe01f45f184ad157a03345ef82d3001e01f45f184ad0ff102be03d8bd9010600145f2872f141a02bc05a842f157a03345ef82d3001d02d642f8b9900ae1cbc7558e8d17ae0ad42568be309662fa43868729000a2f9425a8d9917d501ee0028be502121cbc7468bd7056a217c5cc8eab00ae01ec5c18dff0b5a1b440178be107aa02bc3e5838317d502be42f8b990e5e3a345eb8431048500be01b84351d29001601784a710be2e643978e8d17ae3aac5068005059a2af45ec80af0b5a34045f08037016a1d143688e1100be055410040b58882129c05785ad085e0f340cb8be317d6283400282cd157a2f642f28109148e291422d846b09de1f443178d0c815f065c5f18beb094e28342208005059a2af45ec85e51d1a2f5c0ff81090e5e0ad400088170e2a1c744668ecb0e0e09fc30683810c3613bc235845d031e056a002c19717c601f425381090e5e3a345eb82b51d5628340578b83000a02d2057c72f1d1a2f5c15a8eab032e2f8c03e885f1732042425383490b5a02bc5f3400582121cbc7468bd7056a217c5cc8eab00ae000450687250e46001419e83411bb2093c5e842cd97be0b260e181c71d25065e16485ad17d6065c5ef81090e5e3aac7468bd7056a00342098bd0832f129c42f8b990e5e3a345eb8a0d157a2f642208a9d0b5a33dc40b8be11b7e00dc3668d27086e2f9a084c19702122f92164c4411539065e1668be90e5e3a345eb82b51d56217c5cc82c9032e2f7c24e849917d62f8c042885a82133a8c1668be90e5e3a345eb82b51d56217c5cc82c9032e2f7c084885a859b1cbc7468bd7056a3aac42f8b990592065c5ef8a0d0936128c24f8be517d62f8c16c8de8859314a45f4849b09460b245f24155867a0004506816b02aa3a72164c02f17d50aee3138d4884d711f42774265806a369a127c16b02d1090e15a8eab000228343688e111cae09940b58ad1067a05a211ec3d51d56132c30e837717d507ae36b86d50d920ad47558a9d1d5a2fa4294819717be08f4174419797a2070c57840af886e34045f0402f8de62f6c5ee8be71d5618a42558197005e2f6436681eb17ae0b5c057402f90be2e642558001148e29141218e5700c62b440178037006a12ec5f08bd5069e0d1c22385a714ce22ca121c43717c216ec3fc41eb800236fc40b82010b5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x290a4c5cb6113161f02491c5cb046217e42ec89229103108c45d4825898626e208cc119104a2202491c2a9055e33846e543b981a2248a166c661059907561dc81d482572a0409546b38d1e2a92130c6b304c10b4e06d82d296ef14645bb4be78d6239620cac693055e0654156406f86e201ba1f1c02907c52f961898e8a924700f4491456183821582006c2c1001922be6ce8e20840703b4101410b821622ba462c6b31c19042e462810b0a76231a17bc5fb01320bda5f1c42b11752f861ec8bdf80a6107a49ec40d0a350da6189868106d209241b0866b02ce24f41b24bdd8466014c19d4bdb828a0d9419d42cd862e051416688ba913f180c44f862086f30de445d8bda8a070dd433085050a061822206c40d07fa0514671851c97b720c40138608960308cc5804b6d87fa25824a3c2b5163919ce3398671128d14c600e822319e1074e2fa8b6d0ecd06866da853082a306840e98151066d29362f8866714992f5e5ec8233044a2f5a5ecc335067604fc45d4bd785fa22ec19b4bd5818e0a241d88c2c97a70f9c6c24bd196da0aa25dcc0df05550e3e0c6838e974b100c18b814494fb19a453e4ba19052299a5ccc14b00012e360f7878c8f6b1ed40a44b838a122b62438c31b1565219e2fc8d048a7f21c44e7853f10cd2dde0818a5495b31a0c56c4b6d9b060aaa436c4e309a20332430c965091d14c6436853110c12cde1fe883887d70eb41f54b299a02258257dc0450a3d0ede1db83b9019905160a28afa96432c8428e851b07fe20a2590c50319c620a42088520906b14e429a883496171cbc20d8960960f07cc0664afb826600b22dfc3ad06da362a258c3b5019904ae1ba8997062a34ec1128233154e19ac347834d0b7e1624258813302561c4a2dfc34d0b7d141e28385888e270c5469d837504661c4c4cb80ff02910d061a08cce95e30f9c2608786954f0c541ba8aa695bb339c4988add15e2256257bcd4114cd2bc6449878f133d2b76673893112b207b456e89a895c70e8c6444add874632244cf4ad3839a35d40fa47218e4210ac54e4ad185ea372c63b4acf8c061842563c57f1361075618d81d5072d2ab670a8958954b16640464a7f86f628aa53ec5010b1129ae1a8827294c7298c535846f08da303a535ccc508e63042531cc13199a11c46634a5b955a06e2412c119104916be17f85ae948f098c31c4119823e046441a4a4588a6364a50fc6c708c9278e2278d9291932914050801f1a3d1e9e3358ce88e3f17ec04f82ac8c233954310445786fe21420fdc99508ae26aa048c343036e051c0a581031ac900ee01d829703f602443d3871e85fb04fc46442ef813e1d3c17782fd0372184426888d59a7a1f02468c6b5118317cc51f41558be605521cfc6b3073d21166df86cd1a4d1e962fc8a3e8e9f027c147470b8fae1eda374c5f516511b1635984e50c7108660298218827b04f455286610a3904a6094861e8d83037435fc2e71c3918460408c468997132c60980db180d132e06980d519650f7e4f2855713e50f36047800087230fcc23d434587be23421a0ccd30c3a32d2169c49d0c3a132a14fc1cf0af109862748638847b1afc6c7835c83ff01e43a741a183a60e44740415781760324279412988da17a2085c5350a622302055c8dd18da235a045cc410156265c08589ed18ea0c9c6ad833b066e0d1418c808b19660a9414f824d1826329c64a8039034e07fc02d8129079a0d92094c0f500f21b04362870b0a8e23540918cc102d6075c0b4408b867608b46ad83370632042c0458cc103ae05a40b586550cc20cec62080ab132e27b463a80f5064e2d445a981291c42304c6538039034e034c14a884481170cdc18c833b1ab631040558997021627b463a80f5064e0adc0df808b0252304c01c81a701a6000c65386bf15c6325406382d300b605a4668816b02461bc437a8a1f0dba333472780928217042c19d822d0251042e19d822d188231744cb810b19660a7c1268ca7192a06841e0815719810686130823c82173104609803918ba02ac4cb832705ba042c10286bf15c61b9464a80bd018e33041a081a118ea069c308816b03ea1adc1e5461181e61e9437441a18156278c19b410b982631040558997064e329c30881a718ea068408583368c230a540698c410072317407980910dba1bd4091816f199d04a6055804d1b8102ae19d8269066e0c6419d81a5132e31041938bc100ae00cc0948c5d047a03cc09186f10a8e1b4c02f8611015603446598c13053e093403f8ca7192a29ac1b24129988200cc19b833b1ab606944cb8327068a291c4c681b302d6304c6678a5b0f6e1b3c6d28129198e01544734a47866e0c646ad8a6302d6291a531cd5b132e0d146208c7501ea01e40198057066e0c6419d8207034a0c9c09186f114c6034406b8c1319660134126829f005a32546538a6b879a2cda531cc41064e00cc0d28c7501ea29fc0914a5b886e296c02a8cc694b710dc4738cc6948f072c0b440ef81de13ca086c10d18061472522c49117ee123250bc09f0bf61f7250ac505028d28366a1865d07c9279e2998c5e923f140428d891f0b01250e04a8ded1c11247e1ea892a923b1404533882912330f5428d4911887a2582484c0191c6102c606a80b0920f14e42a0888c920701fc15348cd9a6a299a3adc14b0e5e051a061c0c302ca) (ReplayFast.packedGroup 6 0x314012868304a21d941b0412b81160b24189807506ea368c0978b1f0255022e03a81ed06ea022c32d833501df1a4413188e8811701d41ba808b027203bc11b895d0eea0f545ec41398d6a1ba2077c3a1011601d41ba8bd7045a0bd401580ee811701d41ba808b03b607945538d7104f620ba045c08b00ea02342ed837500ea022c0f28bf50cd62b7409c8337144603e40a8863315d504e61ba807503ca19ac0a180f902aa18cc5f4412b8cd617842838bd681172fd403a837501162f5a077cbb104e617042f0408b963e0a1a03ac37501de1adc03a88e900ea0dd432d878480eb01d46c8868306ea0c4c077845903e2364410b868306262a6433581670fba14044b087bd1a4a0f9c55b85a3041d01d61ba80ef049607c435b81f3025601d41e58247046a08b4119808b066e04e412a878d0ac61834389425581de0dd435b83cb0fe21fe4077837503e21adc4b08149133600a4698408b86ea03bc1258247046608b435b81f30cd604ac1678d8303e2078c55380750796186c54c86610caa0c5419888bb17ee22bc1dd8add14ce0f5416c862f041a1f0c161873901162e6a095c12b045a04ac077837517ea095419b831906ea2a6411a8365050f10ac2f0425581de092c5fa812b06ea2a6411a81390bc1092e131812b81de0dd4095824787420cec35b813916c104ae178837506760cd407781f30742119c0f180cd085a10a4495882e81df0dd40c58375163e03bc18982c91b4636440958375048e1ad44608d151749091e12380ef113a1782123c5cf01de04ac44e8d91042e0da403f808501720314279848f07ce083e673859f101903be0778155025501d65408b4900e903be077824a827319ac12a81d281df04e4095837513a6091c077833b066e0a9418c8151091e0f741b240ef825604e44e9824701de083a123c01900fe02145408075091e1dd43aa420f953a0bc417a8dfb041e08d41198755091e055c123420f953a0dd419a820f02a22182077c42d01de0dd417a8dfb0f0a04ac1ba81511a7a123a107c375147e17820a2c48d091e17ec6be413982560dd41d082cc82570dd40958d9106261a0c09c86b106fe083c09ec7dd08b104e6095813d113a178444e8d91042e0da4673881f0fde2032095c375163e0c0c17882ff0256051413183a106ea0cec19a86610caa0c5c1438139106210a40ef80cc850f22dc00f892b085e303c2964145825604f41ba83a10e021782095c303027a0dd41d0842b028a0bc4095867f05ea13ac33582630b960e2c19d8335082e2b745f1866102720a1c07c8ce71a7e1e8c66d8cd5195e335c2f28a42828b051440b8319062e2f6a181c13d0497092c1818a730bc10c0e18182350bc10c0e1d08375066a09cc18b85e10b86031c121813906f20f54402424b87420dd4125833b066e08cc5f1424b874219ac125825580a20cc4112834d0b6d092e1ba81d38b8209ca063c0c7049504f62ed8301027905465ee88e6827b0dd41a4813d1b220c4c0b28ba4827b1ad41ba8349027a0f2c0e6830307761fc416c87410c7217c420b837506920c0c35a83cb03de1fc43a081cd07760b6456e82d103a6029c16a82b102a204f430d873302d62e740c385291a7e09544dd872c84ab0f845cf8bcd179e2f2c5e38bab04aa2e8a3e1cbaf15491cce3a08add03de074c053873302d6186c2338b9d0aca0b0c1f08a110f850f865cd810a86071ad41e58a81171a265c09c842906f1022e4dd808b06062b9c15a8b270e590ba63ac86d50d920ba43e58ac486931ad41ba83cb039a07d405c866b069236446d182c906261a0c5d28d1502ce14043de83e109492e96341845886931ad41ba83cb039a031c1a483ba954f119c63c816886930dd435d8997154e08941a447c3975e0ad417486c90f8610dc21c8cc68f872f042198ba71792126c3e14b9d973a2e9421b843919712e965de843317752e765d28bbe97372e742198bb517760a545cd4b9d977a2e7414a8bb68e731ce446585371065303e0648dac980f00a420e4bd59366262426089a886930c546fa8bd5069103ee3f980fb056a32fa5fdcdd304852fde72d82250b9e170a398c73109912fd6540807497db325c0b88c5297d7339c42c4be9882e2baa5d8c6b10ba2171a5d7cbaf176210dc64e4baf887210cc5d747a399be270c4ee87a313f52ece4fb833a8ea7014c20e462f8c5e34343a94ba5989e32f25b0c335062e171a161c3010c360b0a552cbb3193e10d46504a4b98fe2ffc14b8c868e5b035c174872d00bd290e4ed83ed1381031e05e80c703e928fe2fb84011009274e25380ee937700cc01880008b8f171c1e5499b8cd6052445b83190206351c131866311d3274c1e5460995a60f2a166c5030a3614741ff8133059a1822380c50314e61c0428d4593881e13aa003c1f9000e39f22c8c5f7147d051632f85910b26051419b42df897a270a161ccd3178632d464b8c150586035c16f88d88fe3032c4cd44f181da13c23eec335066e014468947cf82263972380c5a7174a0cd227ac3f10a21028652188750f7901363808e67081e17dc4dd87dd009a1f3c73080a1017e038c75b84f48a9f2ad42a788e8858f1d3c38f82c70fe128ce3a7878316c21f04102808300aa0f5c6b48a331a6d232652586868277399c38083e5025a04ec52142ad810601fc1564461919211824dcc1410262)) (q (ReplayFast.packedGroup 6 0x1b448d435d87ea0c6c6c683ad06da0d7451586970e1a094463b470d8312021c0d981ad11491c0633385ab0d26198a374c887023e24ea372c06d0c811aee1e784710706239404946b3803a38fa357cce7129d158607a85490ac11a36673886282830504671468783b22af2339c67319ce26ca339c37f10ae01d447c868712ae01bc339892e8d0f0dfc42b807511f206d408d8587132519ce27e87891752264a1b8c3710edd093e00c824e8cc30e8c423465d935a181c4d84505856a2e22052c51d0a421414052465580fe0214248464b811a268a11dc20500da08ea1ffc3ff082220e2300c6010c2118be10e862e8a971adc2a5462f80da23aa30ac83304f2211a309c2750cd9149e29385231a49182624c846d0e3517f60b988d88be3006c60345e985ea08c43a745c39cd220ca2dac027003608ea2cfc07317e62bea057c0af103d08ae115859f0a35168e6b3887c845717e42c7822b0b55167e32e823919c509fe13f87d28afb2ee45e84513884620a2214c6830851141e13a8e3c849b09342608986879b0f3441945038226183c62543cd90ba052c43180a7079a20aa27dc6070d4913de2ab899889cf229c08f89da893f276408f88a4891b232c08f887e88b31f042278c8a81d71eac07585e8817702ec275444b90da1c9c2474449889223ea214c31f15ad01be18d83ad00dd10561f38414876b10a41da42198282086428f442982821c321b0c25d06c1103618f80fd081910962618e2e85bf24e43f340ab815627ec16f89b2882b10543c588d6882b2d7c4d2440d849236ca204c05104750dde18e837687db18c424842ab810601fc1554283850618521f0c93904160d721eec25104161d9a1edc019004a107458743bd8106240a1dacb3719dd056e6b28a1502b50e8634e8e56813b0274204438b889a1f7a1bcc18d16610dd635b8ceb0a350da63dd8dbc86cb20d43af435f80522e0a165cd3d00ce076434782cb077a196c29486510c960eea1a7c06d0ec507060e0849e8693109c594409180960242094c60302510d16302876c86831ad4359433b80da0cde48f8316866b19744dc851e8663105420180a086331404341816509f50c5e533872f0a0209fc56c8146862b079407c430385ea079449142fd85ea0022073c0e7055d0b6e5e98960859f358446c42cd87b20a92161c023004a165212aca1b04a90afe435845310b90a966928968850f0444026428589b235ea052ca5b014a0a1212ac1350921093e05c8072849b12fc41241fb818e07ea097c12f1385092e4eb853313e5091e3dd83d90b2908de016834d01fa14b211ac2db089508ce1ed8594845b15f42da42258ce61a1a052c04f0149087e2ee80f8841f1f1413041a193622624229899e82a309d41fc414994ce105a0a2c603138104fe43d860310f904f61a7885c817735ac24940a594b6029405d8d6c82671e2c3d58a04825739d47398c56819f180c4ee40c7818e275c1f683f11379031e1f783f1136902be3d482790fb502ae66f8bd481171abc346406d80da022c6c88251057d022e03a806d16020e84211837880db01d42ee837500ea01b46d1833b066e0e84119888080db022c0f68075015601b41988375011607cc35b80c717ca1f7401080cf076a0ecc05780cc818f022c0368225046a08b403a80c70256021409986130bfa101426c81448267055403340cf879609341ad40ab811607b403682250742031c1168713015502be35b84e68157022c0368225074201d41ba80cf0d6e0f2c11686e50bbe174c0f987f1015e0e746be81330aaa02ac66183ca826701d42208a71011502ae09f80aa819f098c03640c780ea1034281851a80db022c35b807506ea19ac69d8d910d76198432d86550cbe0c5c060893d03da1ed403680c71b2201d41ba85d316c1031e04583750d76364406082f103e601d421281e30199022e1ba80cf066e031c1168da317ea08cc04540cf82a201d406382250ba608d406784230b29033e063813d00ea089411980cf0266174c0aa839d0286177c198866b068a068410781390292207c33a8aa0841f14fc636824e834301d411282330ba605540a185df066204443358729068a13dc34585130fe905563078263001104f60678683018e0cc41ba825106b904ce06780c706620dd4341813d019e031c1128155076a04ca0aac375018e0cc4341822506be072c099c133017207d2067c0cf02a3177403a40cf818e08b45fa8225019e0bf421180748257174c03a40cf818e08b4067812b0e25052643c89d90a6627d209cc85f10f904be1f989dc8257031c1d082250265033e0638233044a0e840978375026601d41168235084e1824699814900521ac421e844102563adc067412b842e36844d1860f02561d5c09c813f8226087a09cc1a11552093a095c341025504ce1ba807502662db45ed412f84c6031a095c68b115227744f8887d13ce27ea063c07506ea0cd46c883a1018e01b444040c780ea0dd419a8d9107420c5c19d812b04e6174c09780c682570dd46c8807506760cd41d0812b025f04fc440412b86ea0cd41788d9107420cec699846715ea20ba077cce70225022e440807586ea01d41348bb300eb022c1ba8d9101de01d40458da3025604bc1648139004600942e787cc827301d4045837506261a0c335876a8257022c44e808b06ea0c4c6c8866b0256) (ReplayFast.packedGroup 6 0x2bfc1d983531a8a37a46498cfd19320d2435d8c91090a29545f085a9127d041621880d10c36135435a869b0796189455e82e88077002c64a8afd15fe18c40448bad17da072c0058c95017200ec26c84d31d520f040058c950ae632642b38089175a2fb464b8173185e03f40e5804317fe034402b816b191e185c15e80e9824234fc63381c1192500ee0448bad17da325c0b98c2f08ce03f40e5804317fe03440058c9502d602e40fa83c1034a06c4647892918ce129c75484f1190e22d401d8ac318fd02260058c9502d60224648810501d230bc29081a301722b8463f8c9700e62a64253801f0a1e15dc0218bff15fa2bfc612826f04b2323467482990e7222fa0d1c00b089a3252074c00b192a05ac0744105801632540b58105185e03a622680e882df052c0a381030a3504160b58111192e05bc6298d17008606e4082898d167e296a0adc63309d5010e02181b7185e002c64a816b192e05cc1c58bac8087002c64a816b0172010c5d681a303ea325c5f68173185e0d0c26c82c48087002c64a816b0fbe010c06e806d09b2325c0ad814b1a2e30bc0b78c52834705ac0d187df01ba177c45a806d0d1a052c61741a383960a82005c00b02d6068c22287de858b012c0db80751a71068e00581a3185e35f402581b706862eb4162816b01720a840e58d1506ea07d2162c00b01722bf457f82c508f630ba162c16b068606dc2458d0703962fb2150cbed1759006605c8bf28017002c00c8c9102d602e45f68bf31759002e0e58019192205ac05c800b02d236b400d8c2f192e05cc1508bac80170064648800b185e05ac05c8bf3034711ec5d6400b8852072c162801919222ffc0b580b900a62fcc1ea81a30102020c0428c67190e324c00581a5028e0f04189861680172eb4018800b08d1068e02983c103450b1600c8c9102d602e45f982c4827314fc09c43d181aa1f2404942c580323244162806d17fe03540b58afd15fe2eb413980311d2a01542d386cf0e92325c5f68173185e119c69c8b770d06069468e834e858b05ac05c8bf300ef2eb4023c439192d00665ff80d502d602e42398019086210d45d6826900e609bc63f801f191a0a6404a8bf90dc2326c36482b91d3100665ff8473007a0f9c25c804707ea127c03b80851926123c1e783f700da142c010801902d61ebc0a6811b185d01de16e8bad00ae11cc01e80d500ee05ac380802f0ec21b3c36b86d10ace1d2437d880f098e06941e883c10376323c1628620893f011c5d68bff0dee127a1fac047175a32345ff850308e61b743a6862d012a0e1c148829518fe0fd464d404797fe1c6400f804718fe11cc222826f191a025437186fb070e2fe464d471982d602e46fb4701893a126c64d8a51193112ee23984ba8dcf01b40a5465980da053224fc6d70eb111ee0b98c968243325c0908bec88d3057c64d414f80da053a090c16b02e62634617831b138902e624f80e5175a11ec32c8121017202fc23d80bd15ea32340728bad08d22cbc1488299052a31fc51b8c868db3126464946598a522fb2090c47b01da3254235846f08e6324c0908c9088f703b464a8c9908f615a464b447b9932037c5ff80e50cb211ec649465981ca2eb401880ed192a126c234876101da325405f846b08e61d1c64845038da21d6224fc0df17fd11ee5d6803101da325424d877b08d303b464a8c97087203945d6423b8476321a20acb2f012a0a4414a8c7f07eb1c6464340eb8afe03aa1b1c28b019624da1aec1b904ea34ba08cc1191096223408b88f285db03e40a588630a0509860b682ce834721d41b1407b8bf2196432886570cb6172c2ea82310c1e1c0417e806700f6068c157420f902a0fd4107897b05da0bec2fa847b08d231ac1ae89f504c2135c3c6435d88f60d744a58677073a1052234c47b06ba252c33b839d08d111ee1fa82ed0bea1ad4107897b0d1e07ac133874508f622940d98c850d3511ee036835d08f621e448d8793129511ee6e182ed86ba252c17689f5022619dc352855713d50bb617688a500da1ccc48d42ed940e0fd423d82ed03da27d4107897b05021e0c4df89eb0c76281223dc1db08f502762fd84cd013a262a23dca0508f607b450389f50f2e27aa23dca0707ea0d744a58815089e28144f58453137e1f0409a86e713e9083e23d8a070baa083a23dc61b08f5083e23d8a05041e27642ee89ff0f6626b2107c20f08f70d743e7894a841f0d741c083f50d6a0bec2fa820f120a127c23d89f4893f19a468280670fe224cc004420f87ea17d417d86b506ba252c3818659074611ec4fa85dd03e2083c2cf818b077e157223dc35d093e252a20ace1313d50fd61fa841508f626fc6f9897b06ba252c3af89f5093f2b8c4f5447b882a1c6c3af89f508f612f424f447b88f60fbc24fc9ad0bba105223dc8d70e521e1c45244158e521d7c4fa83f5140e10544df84c111ae22944df808f0db211ea20ac3f5093e27fc036841512c1127e6f383f587ea1ca424f835d0f12252a3afc06d12361ca4452873386ba252c3c981f110f11ca60f688d706ba252c502808d0ee225ea1aec72903ca0fd4399835d036a25ea399c1111b46397c53389d88e531ca41ae897b00da06d448d472980da246c0888a67093d1c9e3078caa8e3717544ff471386260d9c6c882050d060f82386cc710bd50d76341835c87eb))) (q (q (ReplayFast.packedGroup 6 0x5da078cc9501aa00f461780390006324c23780930dba1bd40928013000600f46178039192a325c649846f01e22eb4024850b010e0f5421f87d881e310e412c4013992a32440098433192d004e64a8c91000600f46178c97101e1b7437a80d50a1e1da400984ba81a3325406a803d185e00e40018c9701a23244219850f101e12ec36e80130211034664b861b192a035401e8c2f00720f540688c9308de126404983d10dc610c437d84c90b9e15a44958c9881a301c40688bad087e03a62e78a9c81a300f461780390006393c12c401982f60062051cbad18fe000c3568c8c80e310c41eb8a9d007a02e403880a3192a09ac2e48148814712e4218803d00ee299c024841880e310c454e83d7007a11f403b8a6700922dea032c46b08de10640278bfe8087264434e8608807b0344021896100ca314c07e80d11922325c01e8c05175a10dc090404380ca314c0688c91192e00f4021856700061b4c3768961180a2eb421b854480cb0344648800301e203fc63380f700e22eb401b87d700c901c607880d10206146c01e86e7020201c405c80d1007a00a40e08bff014634f4074410181e2040c080802915fa2bfc25384431a5503de0818101005203446488c9715fa2bfc2188433036103c60688c91192e00f40788437020a2eb2078c34718ce325c01e80430ace000c07b87051a5a1bfc36985430a1603c4090c0d1192200f4021800301722bfc4c887b7192a2ffc2bb8e1701461e9c7424105808a25840a740f1975a05fc37340d181a204845d640d1820a2ffc07883d500a600f40018afd15fe034464a8d010cfe056c28c815908d6350c1678291069e292c2db8083042200b20acc43b1a02129c02980b90de6172427740d1820a2ffc068846b08de0a82068c003192e10e43db86d70df61b3c3a480d10086159c262849d0932326c6498085082a1c046464105992e00f4001872b192a04845d680d908720e840824121887e27da078c03d0086159c00180b901e203f407f8c5318ce06f40e58bff01461cac64a812102b21c1437d819b020b00f43958c950172028c64b80430ace036421c81048243000c218843f175a036409041cb81fa314c07f8c6707aa000c0e08431087e1c2c5d641c181fa314c07f8c67037a040c08080f1192e000c57e8aff02b234b436989f7175a1edc21c81b1992a129c69541a3886e325a01ec03d039505de2e58754820b11ac24186d9098900f60bb8bad006200f464881a50086000c0d88c67034632541ea807704b211ac237810480ef01dc64a41a383ce034402b8567000615cc67b8c99192607042a482b10ef2129c0ee4177807a324402180b903ce2fca01ec043007a03540688c95175a01140f38276807b325c1f381a50346314c01e8177175900f601e8003086e09641dc846b054105de4b08176834700f40d281a30dbe024c2358471054334fc64941a3800634b407b81a284b31edc06888ec8353186c31a8629191a326c15c8e088087010c22081a880cb2eb40018064839706dc5ff40438086324421e81a8824311ac2418c9309322102021c121192a010c62981a9000603dc69686d3132211145d64043808602e40ba81cb02ee07d412c8bac82ef03f402281770cb1096600181a5036e24945ff41a98222010c58f8c9700da30f407c832b0f120c1441687e2834706c4633415b80da3a0a09bc77710a9010e08880030a16010c64a8c971222068c6298259050a2eb40ad884f026e223c2a187510dda376c36980f70f6e06a20adc15b07aa14640218c95050a2eb406c8c971222068c6298259000602e457e8aff0ad2326425981cf125634c41508c6701ee34b436987b71c8e2ffc63f807f036e149c5d081f48543014c04081b101fe3004601415b850a2eb40218c950346314c0018c9113221b346ed815a850b24444fb42598872066a0d1c911192e010c64a80b9034610cc21c8c91175a14640bb859e8347325c0218c951222000c2948c990ad205d4427419b93ee2eb20adc0f702430d1c633410588c6324a074c6bf091d02264c8846d079e1bac367404392c2111c0218afd15fe056a021c0b9094e25842028b6b1a0100ee63f8003175a18d4646800b85320b3a001caff02d6002c64a8089175a325c5f68173185e119c001803b1ab203e4253874111a2342201dc06d15fe002c64a8089175a2fb464b8173185e119c001816b039603f40748afd1a1a04140d2803b0ae632642bb8c6700862ffc01880d11a52295464886bb192611fc6bd41058aee15cc4b08501090a129c30c839f0a4903a603a875a807706c459f819a800702245d68bed192e05cc617846701fa072c0058c950172000c26980e9007602040d883b7033500ee01d8c8d01122eb45f681cb0016325400184d3017203a455e8c87056615cc64c8567192e05cc617846700862ffc068805702d62bf457f8c670382324c1f1828481d3002c64a80030ae6326426c8567007632340448bad17da325c0b98c2f01fa072c0218bff01a2015c0b58c8f0c2e0adc074400395fe2bf405c816b001632540218bff01122eb45f681cb192e05cc617803b191a041423380fd03ea06940d88c670242323c4948003094e321c2788c65116a326c561820118fd04860448bad192e05cc61780b902d62fb40e581f50362319c0d284670d0603f40218bff006203440058c9515fa) (ReplayFast.packedGroup 6 0x35607980eb01aa175c0804103934e1fea080c31b0b96339c4d88ab3041d03de01a88450a0903562eb80d519ce25644668959132a0c24193832b03e2112206ac5d50ce6339c4ac89b10612180c07b889318c60cac4ca828701a903de2ea867319ce26c430189590c3e02ac2f485cb11860dac10740f381d6175c673893081d703ac2ed807511ee03cc4968ce7135601bc4aa8309065601d447b8ce7135603dc4c7811b08ad03de07b80ea81ff1404533872f03da34e429640f781e60dc449640f3867a339c4d586b101e6155407b84f70c1a268207bc07511ee263c67389ab06fe13f442840f381e601d447b889119ce26ac3c9845681e703cc0f689a081e703cc41d895481e7159c67389ab0d6219943398707049a15ac07985bd131d03ce299845681e30db451540eb99ce26aa06fc0df01e6190407580f1121a15fc30186110f5617ec09488fc81e7176c48940eb81d603cc4898641121e03c4486829b115503ce67385d1122903c667385d7122903ae67385db1229037e673891481b714041da40d586da172c27580ab1545034617a8d8d075a0db412183cb18ee1adc0d980df039214540fa401999ce25dc2ef8ce712ee175c00c8ce712ed0066068806d11de25bc1bf8843003222e410e85d1155225c200cc5fb02d6035410b8c7717ce0bdc04f801881ab1fbc4b940d181aa25dc4a9895b0bb625d425f8e2f01a103564a9895b12de0fbc46440d18ba225c205cca870575016602c88b081470c946ef4039807219ec6a68038811302244838c08813b0afc43d408b90d6271c29b899e811320ac4498537113101c603688fa80cb1ba4475406190ba381c415405f8cce365a02cc62f129100163468004808f0a0404e40438c0603aa01fc863173100f6333886680770a041d783988073339c41e4019839a07d200bc09f06ba1c7a009ce270bb617442eb89c91396273c00b88c70026389a00bc06d169a2402009c9cb0c0a19d467c8be68007004c001843d1921000e01e8c2f192e143c0018017175a34f46498013006610c404484411929004e00b8bad002632440d180131922005c69e8c93007a30bc00180b9192e1484287884b030e14ac00c846b007211b43e88c948073022c73d4019800600f40098521185e324464b850f1096005c0c3816102c634f4649801919320f3c5d6803307ee1cdc37b87090dae0e0c3db8c6717162ffa00cc0131922005c5d6803d185e000c2948523030e325c28f850f086e212a009c0390026006464a8d3d1926057c64d84a107aa005c5d68003192e10e401d8c990ad2261442780431aa2019201dc019192a005c5d68c97087200e41ea8d3d192600f400185290a46061c424851d00c900e600b8bad0032325406c8d3d1926057c64d84a1007a30bc0198003017211ac64b843900c21b5c37d8387098a32342b48c99039e14a425981871d5204da009c039003234f401e8c2f14ce00ec5ff8491002616940d281a70be23204633403b807a00e42b38019192a34f4649815f193612846178afd15fe122c01d81a50d3606cc2ba8c670ac2326201dc567002e2eb402380428073159c00b8bad0032325469e8c9302be326c250803d185e00cc00180390c3639c464b40398072057c64d8a99085a03ba01cc019192a057c64d83d51a7a324c01e87f914ce2a64032841719ce17240a289c28033005c05c84a700721f4400c84ee80732bfc57e80b9007e2ffc253803d08d6121453386ef0072005c01d403f890e013c02f4017807e10fc05c804900e605ec629803d185e03cc69e8c93002e325424c807d0006057c134826f193631fc64682b901b6187455c827d038a070c6438c99191e12cc3cd403f888a00f46178c91007e34f464983cf002e32542368c970a1e10cc1fb873b0a8e000c02c884b130605ec2478c5301e601c43b44059807a148200bc443007a005c680804901ed005e64b8443007a30bc0018c910a1e028c00b8c5302f61f7c2908bff104e34440d38c66802f325c6488443094e2bf457f826918fe005c22f8bfe802f00f461780f300b234f464983cf007e01f406a80170d7a1b2437e80d081ab34f464983cf08e200f4617850f007e03c41fd80f30006086c09386f101aa1be2078c03d185e1cf439b80d58d92376c068c74b193206a436540a39a7a110c25380b915fa2bfc05181e70fa21b6c2f9845f0925028e01e8521185e325c648850f0886000c05c8073003e25942e884ec808734f4649803d185e000c01980d90086018464886d70df61314235846f0e4a2ffa03bc57310c901c60d286c080bf129c02f8b950fa1017e2448197152500e668684f280332eb400c8c7f000602e430d863509be18a46468c9b01ae0ae472286d50d9238241728bff05222c5200cc5a7007a111c0a48afd15fe1214686401380be323400c8bad002600e402a80030b4e01dc38b8291052a08ea02fc263007300e400cc03d185e01c40798c530032004a01cc039175a000c55d403981462eb401e8c2f00e203cc62980f518ce074464a80d50072021c00180b914963aa402f86cf0e922b342568c9280e3004c0688c95007a30bc01c8087000603c41eb807101fe2eb412c87b70e2e11ac36782911b4a0494091850b064e040452581031846107a081cce70bae176405581f110b104062d383aa81ff004c078803d009210fc54e80f794ce)) (q (ReplayFast.packedGroup 6 0x11cc39840278cfa18e40a5868d017100160a5800480370c0430d816b0bb617542ee85cf008a009c00d833d009207b41888069062a083465a8bc306a60d541ac800304e61564654820507c101a6188818b06021ad406288c10a420da453580a0809301242ee85cf066e006a024c16b0bb6177402280270baa01240348c43011208344f6808b184e06344bc895912c61ecc4bf4069988605ac2a083650a7206d44a840498b9e17742ed816b10c6117408c86710a821a1200dc16b0bb60114013801b009219a43468a868093176c2ea816b008a009c2e7804903c608340c581691a8e1424083852b0cc501260b5801b15a60c4200dc16b0bb60114013818b0bba07b4039820d062207b42e785dd0baa0c0435a801b0bea0f746748ad10fe224cc3a08a46804f062c2e785dd0baa009c188804903da01a4039c66901f22d52034c5d50bba2b7418881cd03160c046a286330be617d4034827305aa0eea034c36902022baa024c3010d6a1acc0a585c7127223040428408804f1774024802706210126334814b03da0c545aa4027831617540248d450bea10240138209040e1ef45614049839a062c22a830104e60d441ab818b0b9e17742ea82bb0092052c0d281ed062a30546418cb50402334a024c2450316140433182330a35006e0eb8169004e006c3e38b90808b01142ee816b01ca01cc00f8c24808b05ac2ed804504d217743ef8745049e097418080cb017e0a2c5f98049034a07b40a080f91621012606580c90fbe093c180844b0d6a32ec26b80491afe298c08a404986022fea022c5dd0b9e036c00d801f00920114034824f0602032c06487df08961f7c67d8a9d14c6296c08a406984d217743ef87450602036c00e828d00d2093c12e8131026605561d984b0826708d41ad41318b9e24cc188411599ce05da06dc0e500e503562f987d48147035447d402d9c02037a011c5010a3a008c08a85010a3601fc06d8143100e0084334802d064a100c5f7402d8042008c06086890a02146c06d81430262086403f8669005a04cc2528213058e189c051413381b601fc099803d061e2c2a099c02108ce140434482190262008401180c1005a146c03f80db02aa340c390813282ab04542808689043204c40108023018200b40f4851b00fe036c68f8d0f02671f043dd87a5078e0c0a011c50102621a2410c8d510042069c4d7802305460ec40f688f5134d045606280db9aa201fc010850116b2194469e80671aee0a8c672852d0596216c5c240c39a7a019a042c5f505f615f203fc5d300fd020e72182ae80ff339c03f85df12c20f9c099407f8bbe2584205806d004214041128339122d00964a489f313ca2b8c4bc4023805a1f8472940218a020214010802300fe22d44b0805507fa009428e846300ce174c03682230106036c12f8154804b00843348025010a01fc4b086830a02174c166407f80460084042880700fe030c2f080c58d6a1662061c36d1816062a03fc021045e008403f8249018501fe03f80c50e0617ec012866914fa195415586310aee2cd2062c0850a020094334807f0189030e133842880ff008402ec26904ce062a011c085004a16042598023123e10ac02e8693059624dc60c8eb70556076458580c304a90176280866904a60452011c5810966008404280250d06140433488b5084e108c15282cb126e14741a18dba8043021401286830a0219a402e89610042109c53380230246144a010c02100ba02143dd89091239008602e8165004a1a0c28088b50bf6258428e84110042060c1b04023804601fc16181950cc50176488805d14cd02863418669048e1ef202ec0a1010a01742fd8501004a1a4c33480c5956a2c2a050c08500ba201c2fa85e080bb017400e801f010a012c5fe8de10b2a0abc05085b904da194a02ec0a101ce2584010c2ad010a009428087a107aa1554259892b08360084165893700ba0aa41688c1903b20952010c5010cd21ef42a78711004102861568085004a1a0c280866902ce258402980e701420f6420d802d04261c7c0368082814334f40c5834b00cd02162ec872f004a140403d805f0f7a16342fc8231055a0d7c05040838042051a012c72f063e0c7401281a70059009604186270cb606a43818161018a1eb42788371004a244420d808500fe0bd41b683bd14c6085c3f6879d0fc90586012865b03521c0c3348a6712c20f9c34d86c30bea377c0e085550bbe174c0de81b102c107061a48c20837b20643f487fd0fee204a0d8cb651516180c40841a98d2e069c43a83c90555069e280891881cf1f7c073807282ef05dc44a4021887a0084036814b062e0db4206402186e610a4014801b004e008434182370966352a0d1c863065d066e141808c832f174c07c41418a42146c10a8140830f2a1c544869a82ff38540ad417b84ea0e3a027c417083a013c147414f829e37e20bbc85d11fe26dc459895e82df01b40844163823631320b0c20f0f1626f44f287f71401053e0138021164217c2026c40f009a2834028814e82b7201c0accce7108d053e0b78520828b051442a41498aae1aaa0a2cbeb0d620df42e885db10a619cc33a889e826f01ec2c841298a7a14dc0094127894e0e92092c40b045501de076807682470dcc1bb412186de1452084cce7124103ee0fc80fa820b36d4125410192c203e2079c4310e71) (ReplayFast.packedGroup 6 0x181433a86a70c3e1a940e3822d0c420b0406e4017900e339c03a88fb002e224c06888c300e2265403c8597023e1e24051893080e301c433980d1118601d447d80171126054407580a312621e4c547801d042e04ec0f889891352068423b40a380ea0cf4051415180ea23ec068855b11850346038867302a226a435b815b12b21a3c0ac80eb01a2265438189b10c0606846c940d1802e056c4ac807511f6224c08f8c610f12085c068893082b701d447d83090702005c4498c63132a008456e415982a200f44d441519362005c44980710ce601d447d815112b2346c4ca86031cba00844984151802e01d447d80710ce6180c0a289311c72155c4cf414595560084090827510c61c3200bc0710ce607b400b895902a203ac4d8808d008607b40a289b082a326c400b895903da02342f481ed028b26a44c480710ce618ec4cf401780e219cc03a88fb002e230c0a289b1028f0dac062414582a2230a00bc9b100ea23ec184838100e219cc0f6832b1c2a044410b8017016a2b741b68023013902d62e586270a0e083a038c14507d601c40a389310cee267c18380b51c5626520a3c5d5158e03aa05ac6b5028a051c2fa80b4828f24c42ea80eb118601b46cd88fa828b051c461806d028a23ea0a3c06d028e23ea0a8cb6f01d5051e2ea80eb043a2ab20a2c9b112b217d470a821705f2173c154820f0cba0542069c0d305320b8209ecca3129904de273832a81c314d4070413183e20072092ce1512fd04664bc821d11e1045614f8b06809f371c027410797a214c4725407b8a7614bc4e3403d80f600f2070c53b002501a6034838c81bb01a468c40bf80d225aa05ec069160902e60348dfe815301a46c3403f807e2d5204ec4eb082e02ac0fd8cc6812f14bc27a40618062251a026cc63138d01062e9820e807f01ac543403989460ccc3cc4027952a283c0b88a74803b007401c887d004e168c71a887a807304c4013c02710f600fc35a8df3007221dc2e4820f0b06181c09b86150bd500e60368039004e00fc6f9815b061217cc35a887b0afe01046798e0b1ba220cc10b82fb0e9d010643d806d0072009c01f8df302b60c24415818f1066385417d821710d605ec228403f90f601b401c887d027e00fc43b8d9f0c3e1eac6c988330972058201fc13f003a009c43d806d00721e04207803f0bd20cd4419808d07ca056c30a864b06120e24330883f0b960db4393403f804e01b40264027807e01b401c802710c60074434832f0b86176407c8b4310d500fe0368039004e218c63480610bf621ec01f887705ea0aa413a84dd027e181c08c403f80c211ac036802710c620ac01f801d10d221cc01c877f0b2e01a4626832f18c60f3c020864503fa0c2c639852f012d009e054887d00da00e400e809d011a056c184887b106600fc2278389073a019c52685c3004d02a60368039003a21ec04e808d02b618544398a3b007e21ac2a48e3d041e065c2b6409d807e02a42f4809c8153018404f803f089e27a41f389d080c3027401fc03f04ea21ec030887d0baa02e2030c03f04ea21ec5138e3d018a21da01fc03f10d2007403082170ece02a443b82f508a20a9c42e85a3010e0e42054c627007d018601f8627007e21dc17a887b10d201b401c8c0d10ba0cbc3c18862807f007443d806d007220cc01f80a90c2a0a5c03040a990f601b405485c30bde160c06240a980da00e4054817e8173289c43b40a980da00e400e8061811a068a01fc01d10f600fc046861500c204fc2f6406180da00e443d8833003a023430a829d017100fe0368863003a051c2e185d50b961764176401d80da041c08a81ed013a03744198061024a218c0a583cd007e02f405f80a901c23a6c00e8c3b18560a241498c34824b03744198115013a07b441582db10b9037608a809d10d621740f6882b020e1e0409e812510ee03742fa887d00fe1cfc0a240dd8cd21adc72087bf1862056c0c6855f15920374231802b17f904962fc8125007a259c32b869f0472039a09ec1ed105601b401c886910c604f443b81b502b2328c044883e827b21ac43484f903da01b4431813d022b07b4083806d007204540b2815902ce03443c4883e82cf05940ac868f0a96045403680390b860cba0b2c11500da06d401c4161889e0f9c1734107842e01b401c832f00da04440f68106828f01b4197803882830fcc099ce250b3904c62ea887710ba173c10785dd1872051208cc5cf041d04560368111020f299c43141018c7e0c1432180e584422abc55040db8222005a065c5fb159d032613a85ea818b172c10740b98baa21da050c3d308b1022e47f8885011e22b2034cce700d1022611880d080f336c4075406980d21df403c407d8d1e152a03cc81d145e202c2ea8a57104101a60348807100201e403e855080d3201c404404995222a0c30e8a9a804f0cbc70a88470236258a002c5cf0bba176c0b5801b004e175418883b107d61a3c18086b5009234cc65d8005118201a43dd8df90b8e05a402a8147041901a613f8c24809317742ed80730baa1ad41a08707082e03e4664804599ce07ea013c01b06220ec41d7868f0bb6009c652860a804f05ac00d868f07d607cc0f685d50ace0c0435a861b0bba173c01385f30bea188c053804514ce1acc67284090b8d0116265814b0d1a105c61b8c41188a000461f8c33093a)))) (q (q (q (ReplayFast.packedGroup 6 0xdec0018093000e00bc034800f0cd219ac0188b0900662a440a58035034a06dc574874314d100ce017800f00d200c458482b50006028c0498b19000e1994334866b0066018c36686d504ce02dc3648ae9019a03dc33c868d077e06940698b6314d20cfc0d98acb01ea06fc05f81930b0a13fc323403581462c6433386690cd6052c01c81a5036e0a4405c8a688063001c00b85d3005e00d430e80030146003c0498b19000e005c03482670062018c36686d51b7e1b243078b1315e60ad40fc80f7067a0efc0698051009201ac5c94003806a028c00780931632001c00b802f00d2199c334866b04e6174c00180570d9e1d2406881a5007e2b0c0db85b514ba0a447164057801e01a40178007012600d40518273002e174c0018b190d2a1a64335875900c629740198091030d000e0518b1900ae199c34a866b02d6395c36686d50d920f2c0f281df16a2000c30e82b516b60b84444829116ae16d424d819d03fe2b02030cce7041d0146334866b0296119c0db8a49021e298201ac0510146003c0498b19000e005c017806901c6174c030803100c61b5436482ea806319ac0198031006a29e40678a4e80c3199c332866b052203ac6738a030a1a0182075c6650cd604243338ad5043a280c5f889fc81c7099c02840b980622afc3ac40618cca19ac08486671406018405c8d9b022502e60198b8080c3199c3328aa914050146332866b0212028c00780931632001c01780690cce09cc00182b500a205ac72b86d50d920b941488ce7140602e40fb8d9b1d2d014634a869900a2061c6738c5880a3199c334866b00a205340a585b5036e0a440308a5c8127055c5078093030228a204acce713f5024e0498157141e19a4335814b0cca28f40f681388127001c00b802f001e28e42e9861d0c1e2902003c02f00d2199c33284310126287404a8a3101c628642f085ad000e220c50540e3812639e204ac00f012628e42198a3c8127003c049809516e22e1a04ac0930862199c3348417001e01a4584802f0d320f544418dc71cc629a457485ad000d024e218802f00d2199c334843501262c0c20b88830dde057c2358a5315aa2c4c15c861d1285024e21a809304ce04ea049c02f087210c433386650bc22bb42d68439086a10c473f87150e922dcc3338669082e11ac04a888314d900be00780a31672289458c8665005e024c596818101b1024e0518a8300d62cf2017c02f0d9e1d240518093150605cc59e409382d6028c33386690cd634a40a581a501c62964018880f01262ccc2358bde81c705ac334866b036e052a017c0a30cce19a4335802f1666038c2e2875900c6395c56d8a59006605ac5418b2d007234a40a5809f17bd038e051843916790336034800f014628e45848b3915d22c641328e7e80d3003c034825b16a101a612d8251014604fc2e086670cca17842188b2d15be01a43078b5a817319943338a030cd21a643358dbd18522d2c24a812e80d300d4332866b0c3a042415c86670cd22c74693821d0dae280c4ea86fb0cde29dc169400f888201a407580a30cce19942f085ad0172289450c80cd1462129c2dd85c11482287473f80070e2a282c76580e3090213bc51a846b001e1e6c51040cd943228f40518a25002e199c33286690d32105c243846b07b60abc50580e10532025426784e101e61b740f08e11019a39fc16a8a1c817303ac00b80b915da10dc572815100a63a1a05cc6670cca028c2f085ad0b8216ec03480b901f60544441805300d6000454140fb802e01a433386650bc216b42dd85c1017210dc0ae8b031cfe36fc366815a8173129c02b80a3167a2e4c58680d7057203ec00387151c2229b476580e30902220c2778b7f16e611ac00784a1164a02e40dd8abc827f096c51440cf83020242034c0eb0cce19a4220801700d22864576843715ca0f543a98e8680d305643338441002e17042dd84a70b5a19a403480cf09de105c071813f02bb028c51284371665033e00b81590b5a028c3338669019e28945a28af9086e1fcc5998dbf090e0f543a986cd14b217f454140cf88d6056400b85ad0cce19a4067842b00d600043a9813f827e10dc50e80071415000653d8007000104fe581800714c9033e05180eb03a6005c2408883019e2c0c21b8a1c819f16b40fc8e7d0e2a36fc76586cd02b628c45168a41146a0f3c250845b19ce199433480cf0a1e14dc507813f02ba05e4509415b8cca19a421b8e4516f2150429b80bd819e276a034c0a302b211042dd85c10b5a28f459e8b6717262c3406b82b70fe6001c7088d9514da12045bf84a1017a01a45c785291561038600b866901c239da0acc6650cce11042f0415780d628f2075c26701d50546333866908761d52075c0eb02772d2c33486ee82270ad41208d2681d728a42208017086e2d52060c9810c0625fa051c6490c9e028c06083c112f90366673801c8183028c12480ea8147095c075842d0c9e028c06085ae814703ac2e9826f0146044c0b5837b03e2055c06c8b50822703ac2e981e30225034634a86650cd21a64335814b01a1036613185ad1452000c56f80d91b021b342dd8dbf0fe62d6a089c66504da01ca075cce70cca028c136860f02262d6a060c9a701810376088803e814709bc05140d18d1a061a051c26d145218d42ee8b51002e10e45aa40a18a6601e62ab80a080e3) (ReplayFast.packedGroup 6 0x24404980a48003000423240938222050c0da89168123275c0368773122d01ee0da897880ef280c4de84c10ace0f7c2b5405393ae279c05088a280830f7c02980170082109c6b740418d4a177450186050081014e2188077129219dc347850107be203403d896116420fa40a7832100a6083c27d8a0080f727cc4de84bd07be15ba03bc31903aa1602039c4f9140235542a681891b1a252433b8c890d4a0e742f18c1b030a245a035c06d122d011e0ed868f00d20e540cd804680d317ec01f40639c2a06d410b80da80030004462405780021c1a02ac0010825014e000858880a30004674404f8002358a025c001109901260008df0808700045b4403f8002341201bc0010d3500d60c68af68063008c009400f900e003a014c6030c81007e29e8016801f339c018801f136e00a44f2800f006e0fcc01a4037805227943d589ee806b008c4e3403180da242c00f89b700522794467821d06520cbc32181110b3a0f9c1f98521138d00ae1f78006805317544f8801f006226da00fc03513e200dc00f896d005225041d1803513e2003c4f7802b0ee2233a015c0010d6a17cc34d809f0e8a0bec6dd82690ab900a6000803513e217cc00786b50d3600a4467809f05f636ec0784029800200d44f889ef0d6a17cc34d801f12da09e46cf890b0e260d9c58d401f801e00d44f885d513ca00fc40189ef008611942ea801f142e00a402a805305dd00a6000809f0be61a3c0248d3d07da020a00fc465005600a400f898b0c6e37343a74049942e20e420e404388ca136c46a40358002003c01a89e50bd2012420085f7081e101c02589ef0c06233c30d896d04f2010c2e5860f0f2a0d8c5954043802e00046828042809b18fc353404993de180c007803513ca089c2f488cf009215ec32f858d0b1e040c591896c8093000401a89e50bee003c2f4804900971a3c682808c809325b401a89e50bee16ac10b80488087278403d8a9e806b003c0218034809301b470a890a8087010c4f7403f8002287c007403987e2001a019c3f1002d009e00086c6801f201c6738027001e01b4485889b006625b41848021009900ce013800f13de01b448583eb13e2180c0a24027801e009c4f883eb004e27c44b68033006f17544f24033919e01b45b7890a804f233c036890b001e009c4f289ef0b96083c1b5887112d9009e10e8aa91c2a083c2df896c801f01b44038ce71216250401989e51c06003c00b807f004d003e0078ce7100e00cc4f2803713de180c3b680cb136d00de4038ce70066279401ac06d1216156c467402799ce201c0368027121500ce2ec80170002339c40385cb041e00cc4db85f7001e250401a89e10d6e1efc4b686051cb900d6212800e8067339c403800f0063176400b8345018900be2ec8016801f201c0078de2804f226c4a08ca3138d003e6738027001e201c4f2802f05f617d440389ef0b9e166c303820e805f201c7024027900e339c2ea89f0801f01b44038ce71215003635b811480170fcc2ce400380861192000c001088a000c00089f7007d000e1388001800217740014001801a005c00780010006009c2b9800a804f028c34a8699004d00060068017001e000c05186950d320004013c02f0c7100060058077001a005c0078669001612a403584370146009c5468a83090e33fc3778d4b0b5a00047444027801a005c00784370cd219940358667025619ac61e80f91702042c013815103022d2a007c00f001615cc006806b141e28a43328669030203e2013c0a30d32012c63e400f801a005c00180a30d2a1a6431c8a390866057c518400d947a002c05186670cd2003459e8b73082e220c1ea852908d629b43a98dc715622a5401a8aec801b028c59e800301d2002c00b8435170e000c0078529156218a45c982b909c611ac06b80370c3619a43358b7f079e0034495872d02d605b46948026801b128400584b30006186c2d685c10e1e2c342f2800d164a1a1c5b3400f802e199c33286690d16031a005c00b0072005c0198031001e000c3338669094e012426f8417009e10dc32486690cd61934296806b02fa2a346948c24809f18a45c983bf00ad0126001800f006200e402486290066013c5c9800b094e014401486490c9a14b40be834b00af1a8c5b3404f802e192433286690c9a10dc07c806b009e14b2028c5cf085d013e0bc8a8c8093012401c800f0006186c05186670cd21a6420b848707aa11ac1ed87531b8e013c74480e114da250c1588202809300e400b800f0972000c05186670cd22cf40ae841707aa1bbc05684df009e0382005cb8f01462d0401c80170062003c00186670cd210dc5ba8417090e1bbc23584df14de002c57740398882003a019c003001e00c401982f2801704a400540338066136c27280ed070900ce33386650cd2005c01c807309be105c0198b5480731a5434c817501ba061a01ac29904c100ce21b8b4a80631924326852d001e00c451e80a3144a000c33286690d3219ac0358a0f01fa12bc5618a0b055e286414c875701e6139400b4031945205e444b8a3c801f00c40078a3c8063003c5c38003000e028c00186950d3218e4007843502be2dca007c6490c9a054c007800314721a5405186990c72177400b802f82be2dc2007c6950af2003c5098a2902fa000c3328669043d003e0018439000f177400b40038006)) (q (ReplayFast.packedGroup 6 0x3a042c0290109041600381090c8200a44704017886a005a081c537002d03e6261801681db14bc00b40b58bae02d2002c06d0009026604c80110211032e2e980608133007404c800f000e180c6c984530196034a06ace39017d02662ea8109016a007204bc68301fd0216076801d010a007407685cb0089021601483f900c1016e3c480d680a71e24069404f8842005a01cc0390f15011626e8006806f0c24183809680371e2403f40118d6a0bec3d68011003601a426f80d5006e36ec04c885b1a4100de008801b00d207b408185dd00ea07ac0f8868d0296014a00dc011020617742ea85f5008a105c00d81eb007e09c4315401b802207cc17d86b50bea006c31c85ff0baa00440f6800717a209d426e801c803700440f682fb0bea135c274879b17a1004635a85f50022006c01b40118bba01d4008810301f21ad42fa868d02962a5c01b401185f61ad42fa8a7f039a004402d863905b2013c1dd405b8d6a29fc3d685f509560412008c5f50d6a17743d68a7f03de05540e682fb00b61344008863880b70fac0f2805b0109041617e80368207175407ec01d1bae001a07dc5cb00c103de67388a0806b339c01a40bd99ce02f2003cce7000d030667380c081eb339c08c40f399ce051a05acce70169022e673808a813b339c04e406599ce0192016cce7005901666738058815f339c05740ed99ce237a075cce70a1903a6673848c81cf339c63740ab99ce02aa071cce7025d038667387b881bb339c41140db99ce26d206bcce71269034e67388fe81a3339c4e140cf99ce1faa066cce71129031e67388a8818b339c43f40c399ce23c205fcce711d502e6673893a816f339c46540b399ce2372058cce711a502a66738944814b339c4af40a199ce22f204dcce71301025e67389268127339c4b1409199ce1f6a03fcce7116101ee673888a80d7339c456405199ce2212017cce7110d009667389dc803b339c007801d12fe0144453802513b601ac3c7894c804b00bc03f802480d7339c017801d12fe003c02888a7031a009440f8d550aaa346c3208d910592368c114834d096901463728ce7005e07b44fc8cad00a2282400e897f00c606444e0405199ce00bc35a85d5000e01ec453801b0b3201444ed89c107e601b4320816300d501ee673802f0bea0bec012801d12fe003c0d2818d00f627e436285cd0f8a041c0cf806880f71b94673800f003a25fc571894d0ace069403d8d5f03be0c64273402599ce00744bf800f004a229c0498d5e804b339c04889f9004a1ad400b800f005e006c2cc80510726276a049cce7001e02444fc802f00ea190400e897f034a2b8c27380211299024667380750c8200744bf800f03da229c6af811702610096673801d12fe01d432083090122229c09b8ce7003a00944bf409199ce282400b802f03da27e465684c30ad6315404b401d99ce003c017809303da27e403686410136024400e409b83ca024a04bc02313b5024e673806d0c82229c0498793003a025c0f889f8812f339c0368641114e024c0178793003a025c0c48677001e207c2ab8e130d4a0e742ff83970642026c273856f09722c8463589c10322282204bc06d0c82024c18380970655026e03686410f12024a04bcce7114e01b43208117003a07c4673806d0c82229c017811d0126003c148881b13f232b433b81ad1c2615442b783a9074e02c2049cce700da19044a68d8d0312048400e809310de229a049cce7129a048400e806d0c82003c01781ed13f202460118b1713b501de28b8d52805f339c036864111b600bc003821d01260492017c02f03da01da017c5d519ce27e450485cb041e109401740778baa339c048809312fe07c42ec80768123339c453809312fe01b432083090121024e0368ce70126229c6d4894d0c82079400e84fd0f122ea44ed409399ce024c4fc8da9129a190467387930261024e6d486e519ce159c04688a70126276c673813c8127339c4a683070cee159c04688a711b614043c8801d012628245338111065a08740038de713822bc428d409399ce370c1ce8cad0d5102463c8801c80f7339c459801c80ef339c4fc800f1412005c2618381114e0634571894d00da19041bc88b313b600742c0810d1a160dcc63a407399ce2534301894e80d7079400e405d96be042a014c0290211016e105837302460b7a029c2710b61010604b8016806b253c4a6863b1269006e0f2805d0d260bd41548dfd055e026c348801b01ce00d41e585dd05a20b8c17e80b30c1d006e02e869305ea0aa46fe82af01361d3c14885e7031616cc02d82b5077e1c74033855f1d3611d452f89df003500d61df80c28037125c0544007800e07b4035801b00e5009601a800e803707c4003c00712f201ac020801d00a6006c0358041003a27cc050800e803701ac1938041003a27cc0038979012201dc04983df116a005c012853d0ad60db4261801b140501de035804100e70074003807a80a708fc45140418082014c0ef831880a7003c4f9800712f2275c1bc81e5114501060128007808200740368917000e0294451400783da02344f98041003a003c011805313ae04144de8077172e001a020c1f1001e27cc02083df00e6275a056c54d1cda1a9203dc8a3022e01ea050cb170141029608b878918b62522051c5f30d6a00da050c02313ad024e1c081e510ee) (ReplayFast.packedGroup 6 0x85c071806101de00541fc806d05ea0e7413a81091bba29fc01b4035803a014c01a862680a703ec027c0b3096e09e4005809a809700cc288403b8baa00ea024c0b915c6004a022c30d07120072021cd1b018d00e62df806f00222aac077801d04ea0224022402b8ba603b200dc0090017119401c802b001617cc02a400b807200ac6d4801b064e041c02185d5003e002c06280b7194601fa005c007003e08740248643060e002c05c4049800e0874083832c805700e46d4801b0d1e007c02b80490baa001c025804f016e0874015404f87e6050410e80e901621774027404b864e012c0294049809200e202bc02f0172015c05180d680af36dc03f4039807236a4357801f0036039c3c440399b5200e2023c37b000100e60238039003901362e585d9015600f2023c0470039012e06d811f0199011e00d801f020e03dc19380651c7200fe2ab800e80730404195801b80da006c2e7801f106e01842ea8039000d006e08480510036041c07f81ab0aaa06246c680d50039006e00d800e807b38bc030401b81be007c084883700362a12016c553000d008605980f90161007e4b0858707ce00fc53385d51bce00f42c3801f01b2008441784b303e2077c2b240218b0e244401e801f01b207c405584eb0a020a1435081df00be09ec4b0812d1222161c28087210eba003c39180ef19b231ec2a48cdc803f05ac0008587122201d40558111004200b400f85708087016c06940358b9609d401a403d88ce008602185d7008600842c084b312c2102c2e58cfe8043010c4b0840f08160364341802100020db401e8cf5008e04340558ca716a602bc19885a10095011e11e82110519010e40380fc807f00743d58006807b0db4002403b96de001a01ac03500c100de0b180d8806b007407783f88063079406c402b805604ca011c1ed002d006e0768e190195005e001808c802b01840778d72800707b40078011002e001c00e857f002a008c001809501a2114c00d86af063637941cd401b81a2114c00b80070afe19dc6f7803a802b008c001801501ba006a011c003004617ec02b83c90556006a011c003002e001c00e8603004629147194023803a180c00b800711c6155c30d839907360e7418d86a90cee00d2001c1890006008c71980310039008e00182f5007a025400b80070f06184c00e4003802e001c0c4803d006e01b404c801d0afe00fc01180030aae3554012403f803a155c01a8677060e38e401dc64709f2008c01240378076062401b403b80460c6c01e81990312020400b8007007600741d68047007e000c012403f81da01e201dc557007500f60c48015006e38cc2ab80230077355406d4037803a114c2a88031967600c2013c06d0131006e04f81db002a01b402b85fb037200ec0f483c903ca0f0c5198083072e133405d832307fe295200bc0fb0baa16b4077801d0b06032431340158d6a009a000c1070efa00240f680150036000401b8017035d00de0838da9007d00a61b6809080031df40f6800100da03fa00dc77d03da000403680ff0efa00240148113003500a63be81ed00da002400080d9020e0db4002802901de183c6228097029500a66d4806d020e0cbc0da80a10b9603d200dc107006d005e3c4807f011e035a00ac77d00da01440048107001a01ec6d48014801b041c0da40098efa1adc00480f1075a0e7403680990022041c0da832b01820132004c77d00da026400881070f120cac04886af0c860c1431f80e5003900063be806d000202643be8001001a0db408980110aaa041c0398b7d0d4900063be800d06da005c00085d5000e041c5c0801a80031df400b85d5000e002403680d300d600740078453005200045a380c28053034c085808b08f1005e036877d002e00341b680bf0cee155405340178efa07b4006836d0012044c01780d700fe023c08381ae801307b4006836d00da1df400780090be6010c00b805101c202fa00bc107012100263be800d06da005c014806d017e041c0048037865e0cac02c807d006d0026034803d0012019c003801d00e6278a070c78f018500a6036877d0aaa044c0148e36814f00a4352400d802e1adc0f680a7001a28ac12181f30ae6118200ac789005d0036036877d01b20014053839d0aaa041c08b80e1020a20dc35486770f3e158c05f810307661364006400980d2005400440a783e6005c0f6877d01b2001403681150232038442d806d0132029c0458029182d04663be8017022a045e1ce8555020e162a08ac1ed00da041c35b8a2b0486015408a803f836a02840528d8900f5005e036877d020e0bd401f801703da0456028808b035d005e3be82f5002e041c3c48107036a0cbc2e5800700b22e042df80a08227041c3c4403f83c60f04178806d0efa00fc089813514e1044e036877d007e044a048c037065500fe08380e1133a06d40484017822a1df4180860f01de00fc08b83c519a2176413785a5178a005c665411785fe0c042fb8126807f2d7401f41158efa0bd418082dd00da018408a8007169a387c05941159c3e0422083c77d00da2ea40f681068227158c2d7410f86da02fa086c40b0b25042e06985d50056001a082c09900d6021402a8df30bee041207fc09900a203fc04581af0222299c083c1f10d1903fe53881f10d6e1364083860d06761a0407f410781b220dc34681031686))) (q (q (ReplayFast.packedGroup 4 0x85c0f286b901b10056004806303da0794002861b01b21ec400980bd05ae036a004c009000307c400040098012006c00e8017002a001430d800901e6008200dc5cb007a001200bc015000a005c049801901da03e42b840158bb20022008c01909820292004c02d0046001c10e80a1016e1ec401840058012004400a801b002e001401280b70076024a012c005004a006c08d8030800b0014036810f002a006c00b806d01860024008802900d50096004806d002a006c00b80050022009403580c3005e0dbc01480be805f01b400a802501be20dc06c8b4f001d006e0368005003601b400480110016009406180511abe003a014c3a3008900960048011001600a4002401b86f61a3200ac047000b002400280d90bba175400d801503e2001c019806d0012004402e8c3c80370024008806d000e20dc2ad80b6802b00242ee85d50096001a006c02f018a1dc403d4009804a003404a8009001600e43578677001e155c27c8077060a02b400e400982de026c01280430136002400a806302dd005600a8007013601b408480eb1c29005600485e90b960184027801c801b006c04d806d001a0422004c0d1004a007401a8007181a002403680ea801301b400a8025006a001c071810902c6002406c85d306f6027200ac0d1003a009401a8007181a) (ReplayFast.packedGroup 3 0x400c8005064e03d42ec801480130c24004832b0006041c07b400980060c9c004868d036900262b3800d001201240074009800a002400b80b6801b002400280031a3603140068017836a3854088821d139a001c00ac0f90035003600180091a360e04006801c8013001400485fb002a001c00b85d300c2180400e4017800e001430d80f9008202f430f4015800a172c2ec806101f238ba004c0050ace186c02680070522001400480db019e010403880ca8013001400384c10c3e001430d80ef017a174c02040038012000c00a809303da00640028017002238bc030802b007e15aa00bc0090006005404982f50e9e)) (q (ReplayFast.packedGroup 2 0x7c0368001000a186c001800b0109000e0138001801a002400180a100020014049801d05ea02d400380150cda085c13a82a708a2021c05280110721000e00580390002000c00780131b5e328c054400f801e155c00e80050c06052431e87350ffd0036148800b001a005600480930006318403d400d8012) (ReplayFast.packedGroup 0 0x100e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27659 : (runProg 6 (evenMask 217) (s27659,get4 s27659 0) p27659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h96 h99 h107 h108 h109 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27659 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4643 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z5858 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1744,Z6971,Z1744,Z1744⟩,Z2826⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4940,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z6124,Z1051,Z1051⟩,⟨Z1954,Z7503,Z1954,Z1954⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z421 65),Z5375,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z6416,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,(R u121 (R u107 Z2112 107) 121),Z3427⟩,⟨⟨(R u80 Z584 80),Z5584,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1447,(R Z6660 u108 108),Z1447,Z1447⟩,(R u57 Z2515 57),Z4044⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4723,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z5982,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1764,Z7044,Z1764,Z1764⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z294,Z5040,Z294,Z294⟩,⟨Z1105,Z6180,Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z7623 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z3230 63)⟩,⟨⟨Z460,Z5415,Z460,Z460⟩,⟨(R u121 Z1279 121),Z6472,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2188 u108 108) u110 110),Z3519⟩,⟨⟨(R Z650 u109 109),Z5687,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1565,(R Z6738 u28 28),Z1565,Z1565⟩,(R u116 Z2589 116),(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4818 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),Z6026,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z7132 u28 28),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z324 71),Z5251,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z6254 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,(R Z7736 u28 28),Z2044,Z2044⟩,Z3321⟩,⟨⟨Z484,(R Z5486 u109 109),Z484,Z484⟩,⟨Z1358,Z6522,Z1358,Z1358⟩,Z2262,Z3661⟩,⟨⟨(R u7 Z720 7),(R Z5748 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z6843 u28 28),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R u116 (R u99 Z2649 99) 116),Z4328⟩⟩,⟨⟨⟨Z163,Z4862,Z163,Z163⟩,⟨(R u84 Z1008 84),Z6066,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,Z7308,Z1898,Z1898⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z363 71),Z5316,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6364 u28 28),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2071,Z3378⟩,⟨⟨(R u107 Z523 107),(R Z5543 u109 109),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1391,Z6580,Z1391,Z1391⟩,(R Z2423 u43 43),Z3823⟩,⟨⟨(R u80 Z791 80),(R Z5821 u109 109),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6893,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u116 Z2713 116),(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4667,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z847 65),(R Z5869 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1751,Z6983,Z1751,Z1751⟩,(R u63 Z2839 63)⟩,⟨⟨Z259,(R Z4971 u109 109),Z259,Z259⟩,⟨(R Z1072 u117 117),(R Z6132 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,Z7572,Z1966,Z1966⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z428 65),(R (R Z5393 u109 109) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z6430,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 (R u107 Z2125 107) 121),Z3443⟩,⟨⟨Z599,Z5661,Z599,Z599⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6676 u108 108),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u57 Z2525 57),Z4068⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z5990 u28 28),Z895,Z895⟩,⟨(R u107 (R u99 Z1802 99) 107),Z7083,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,(R u116 Z2910 116)⟩,⟨⟨Z298,Z5054,Z298,Z298⟩,⟨(R Z1124 u94 94),(R Z6196 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),(R (R Z7648 u28 28) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z466,Z5444,Z466,Z466⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6484,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 (R u99 Z2233 99) 107),Z3545⟩,⟨⟨(R (R (R Z673 u16 16) u30 30) u142 142),Z5691,(R (R (R Z673 u16 16) u30 30) u142 142),(R (R (R Z673 u16 16) u30 30) u142 142)⟩,⟨(R u63 Z1572 63),(R Z6769 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2605,Z4248⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4838,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),Z6034,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1857,Z7158,Z1857,Z1857⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z331 71),(R Z5273 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z6272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,(R (R Z7744 u28 28) u108 108),Z2054,Z2054⟩,Z3326⟩,⟨⟨Z488,Z5497,Z488,Z488⟩,⟨Z1372,(R Z6536 u28 28),Z1372,Z1372⟩,Z2310,Z3670⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5768,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6860,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,(R u116 Z2693 116),(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4866,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6082,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1923 u109 109) u117 117),Z7332,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z367 71),(R Z5323 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6382,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2076,Z3385⟩,⟨⟨(R Z540 u67 67),(R (R Z5562 u109 109) u117 117),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u84 Z1422 84),(R Z6588 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2459,Z3866⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5829 u109 109),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1718,Z6898,Z1718,Z1718⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4696 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R Z6995 u28 28),Z1756,Z1756⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨Z268,Z4996,Z268,Z268⟩,⟨Z1076,Z6150,Z1076,Z1076⟩,⟨(R Z1974 u110 110),(R Z7589 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3195 126)⟩,⟨⟨Z440,(R Z5399 u117 117),Z440,Z440⟩,⟨(R u57 Z1254 57),Z6440,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3489⟩,⟨⟨Z620,(R Z5668 u117 117),Z620,Z620⟩,⟨Z1485,(R Z6692 u108 108),Z1485,Z1485⟩,(R u121 Z2547 121),(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4777,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z5998,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,Z7107,Z1818,Z1818⟩,Z2920⟩,⟨⟨(R u7 Z308 7),Z5220,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z6218 u108 108),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z7689 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z473,Z5452,Z473,Z473⟩,⟨Z1322,Z6500,Z1322,Z1322⟩,Z2254,Z3551⟩,⟨⟨(R u80 Z679 80),(R Z5703 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u96 Z1582 96),Z6813,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2631,Z4276⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6048,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1876,Z7203,Z1876,Z1876⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z335 7),(R Z5294 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z6284,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,(R Z7762 u28 28),Z2059,Z2059⟩,Z3353⟩,⟨⟨Z492,Z5522,Z492,Z492⟩,⟨Z1378,(R Z6550 u28 28),Z1378,Z1378⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3725⟩,⟨⟨(R u71 Z742 71),Z5772,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1677 1),Z6884,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u116 (R u84 Z2701 84) 116),(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4886,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6092,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1931,(R Z7353 u28 28),Z1931,Z1931⟩,(R u57 Z3020 57)⟩,⟨⟨Z387,Z5338,Z387,Z387⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6392,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,Z2080,Z3412⟩,⟨⟨Z555,Z5567,Z555,Z555⟩,⟨(R u96 Z1427 96),Z6610,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z3988⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z5835 u109 109),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1726,Z6918,Z1726,Z1726⟩,(R u126 Z2809 126),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4712 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z869,Z5974,Z869,Z869⟩,⟨Z1760,(R Z7005 u108 108),Z1760,Z1760⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z289,Z5019,Z289,Z289⟩,⟨Z1088,Z6160,Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z7594 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3204 126)⟩,⟨⟨Z453,(R Z5408 u117 117),Z453,Z453⟩,⟨(R u121 Z1271 121),(R Z6454 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2171,Z3503⟩,⟨⟨Z631,(R Z5681 u109 109),Z631,Z631⟩,⟨(R Z1497 u94 94),Z6713,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4197⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4792,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,Z6010,Z909,Z909⟩,⟨Z1836,Z7119,Z1836,Z1836⟩,Z2928⟩,⟨⟨(R u71 Z318 71),Z5228,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),Z6240,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z7707,Z2030,Z2030⟩,Z3317⟩,⟨⟨Z480,(R Z5469 u117 117),Z480,Z480⟩,⟨(R Z1339 u94 94),Z6514,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2258,Z3633⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5732,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1591,(R Z6829 u28 28),Z1591,Z1591⟩,(R u116 Z2643 116),Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4847,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),Z6058,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z7232,Z1893,Z1893⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z341 7),(R Z5307 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z6356,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,Z7836,Z2067,Z2067⟩,Z3372⟩,⟨⟨(R Z515 u43 43),Z5530,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1386,(R Z6560 u28 28),Z1386,Z1386⟩,(R u63 Z2409 63),Z3754⟩,⟨⟨(R u71 Z751 71),Z5781,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R u84 Z2708 84) 116),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4896,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z6114,Z1032,Z1032⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7366 u108 108),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z404 1),Z5360,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1221 84),Z6406,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u57 Z2089 57),Z3418⟩,⟨⟨Z575,Z5575,Z575,Z575⟩,⟨(R u84 Z1434 84),Z6626,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2501 u108 108) u110 110),(R Z4020 u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z5848 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z6922 u28 28),Z1735,Z1735⟩,(R u126 Z2816 126),(R (R Z4633 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4644 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),Z5860,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1746,(R Z6972 u28 28),Z1746,Z1746⟩,(R u63 Z2827 63)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4947,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z6126,Z1054,Z1054⟩,⟨Z1957,(R (R Z7527 u28 28) u108 108),Z1957,Z1957⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u65 Z422 65),Z5377,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),Z6418,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 Z2117 121),Z3428⟩,⟨⟨Z586,Z5653,Z586,Z586⟩,⟨Z1458,Z6664,Z1458,Z1458⟩,(R u57 Z2518 57),Z4056⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5984,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z7054,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,(R u116 Z2905 116)⟩,⟨⟨Z295,Z5045,Z295,Z295⟩,⟨Z1108,Z6184,Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z7634,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z3231 63)⟩,⟨⟨Z461,(R Z5423 u109 109),Z461,Z461⟩,⟨(R u121 Z1280 121),Z6476,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 (R u99 Z2226 99) 107),Z3521⟩,⟨⟨(R Z651 u109 109),Z5688,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u63 Z1566 63),(R Z6744 u108 108),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2596,Z4228⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4819,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,Z6028,Z943,Z943⟩,⟨(R u99 Z1851 99),(R (R Z7133 u28 28) u108 108),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z325 71),Z5256,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z6256 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,(R (R Z7737 u28 28) u108 108),Z2047,Z2047⟩,Z3322⟩,⟨⟨Z485,(R Z5490 u117 117),Z485,Z485⟩,⟨Z1359,Z6524,Z1359,Z1359⟩,(R Z2264 u43 43),Z3663⟩,⟨⟨(R u7 Z722 7),Z5750,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z6844 u28 28) u108 108),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,(R u99 Z2651 99),Z4332⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4863,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6068,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1919 u109 109),Z7309,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 Z364 71),Z5317,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z6368,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,Z2072,Z3380⟩,⟨⟨(R u107 Z526 107),Z5549,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1392,Z6582,Z1392,Z1392⟩,(R u107 Z2432 107),Z3824⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R (R Z5824 u109 109) u117 117),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u65 Z1703 65),Z6895,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2731,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4687,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z5954,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,Z6987,Z1752,Z1752⟩,(R u63 Z2840 63)⟩,⟨⟨Z261,Z4977,Z261,Z261⟩,⟨(R Z1073 u117 117),Z6136,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,Z7577,Z1969,Z1969⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z430 65),(R Z5395 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),Z6432,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2136,Z3445⟩,⟨⟨Z606,(R Z5664 u109 109),Z606,Z606⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6680,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2535 121),Z4084⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z5992 u28 28),Z897,Z897⟩,⟨(R u107 (R u99 Z1805 99) 107),Z7089,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z302 7),Z5201,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),Z6200,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),(R Z7651 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z469,Z5447,Z469,Z469⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6492,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 (R u99 Z2235 99) 107),Z3546⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5696,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1574 u32 32),(R Z6775 u108 108),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2611,Z4256⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4839,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u67 67),Z6036,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u116 Z1860 116),(R Z7169 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z332 71),Z5275,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z6274,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2055,(R Z7747 u28 28),Z2055,Z2055⟩,Z3328⟩,⟨⟨Z489,Z5501,Z489,Z489⟩,⟨Z1373,(R Z6538 u28 28),Z1373,Z1373⟩,Z2313,Z3689⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5769,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6870 u108 108),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4881 u109 109),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1013 84),Z6084,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,(R Z7333 u28 28),Z1924,Z1924⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5325,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1208 u20 20) u32 32),Z6384,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,Z2077,Z3386⟩,⟨⟨Z546,(R Z5563 u109 109),Z546,Z546⟩,⟨Z1423,Z6592,Z1423,Z1423⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3868⟩,⟨⟨(R u80 Z799 80),(R Z5830 u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1720,Z6900,Z1720,Z1720⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4700,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5962,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R Z6996 u28 28),Z1757,Z1757⟩,(R Z2874 u117 117)⟩,⟨⟨Z269,Z5000,Z269,Z269⟩,⟨Z1077,Z6152,Z1077,Z1077⟩,⟨(R Z1975 u110 110),(R Z7591 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3197 126)⟩,⟨⟨Z446,Z5400,Z446,Z446⟩,⟨(R u121 Z1265 121),Z6446,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3498⟩,⟨⟨Z621,Z5669,Z621,Z621⟩,⟨Z1487,(R Z6698 u108 108),Z1487,Z1487⟩,(R u121 Z2548 121),Z4116⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z6000,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1829,Z7109,Z1829,Z1829⟩,(R u116 Z2921 116)⟩,⟨⟨(R u7 Z314 7),Z5223,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z6220 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7692 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3304 126)⟩,⟨⟨Z476,Z5457,Z476,Z476⟩,⟨Z1328,Z6502,Z1328,Z1328⟩,Z2255,Z3608⟩,⟨⟨(R u80 Z680 80),Z5705,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u96 Z1584 96),(R Z6814 u108 108),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R (R Z2634 u35 35) u52 52) u179 179),(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4844,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),Z6050,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,(R Z7217 u28 28),Z1879,Z1879⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z337 7),Z5296,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z6292,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,(R (R Z7765 u28 28) u108 108),Z2061,Z2061⟩,Z3355⟩,⟨⟨Z493,Z5525,Z493,Z493⟩,⟨Z1379,(R Z6552 u28 28),Z1379,Z1379⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3729⟩,⟨⟨(R u71 Z745 71),(R Z5775 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),Z6885,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u116 (R u84 Z2702 84) 116),Z4396⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4887,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1017 84),Z6100,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1937,(R Z7356 u28 28),Z1937,Z1937⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z389 1),Z5353,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),Z6398,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2081,Z3413⟩,⟨⟨Z561,(R Z5568 u117 117),Z561,Z561⟩,⟨(R u84 Z1428 84),(R Z6614 u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u80 Z2489 80),Z3992⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z5841,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1729,Z6919,Z1729,Z1729⟩,(R u126 Z2812 126),(R Z4576 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4713 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z5976,Z873,Z873⟩,⟨Z1761,Z7037,Z1761,Z1761⟩,Z2878⟩,⟨⟨Z290,(R Z5034 u109 109),Z290,Z290⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6166,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),(R Z7596 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z456,Z5410,Z456,Z456⟩,⟨(R u121 Z1274 121),(R Z6456 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2183 u108 108) u110 110),Z3505⟩,⟨⟨Z646,(R (R Z5683 u109 109) u117 117),Z646,Z646⟩,⟨(R Z1498 u94 94),Z6723,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4208⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,Z6012,Z915,Z915⟩,⟨(R u99 Z1845 99),Z7122,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z320 71),(R Z5231 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z6244,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,(R Z7708 u108 108),Z2031,Z2031⟩,Z3318⟩,⟨⟨Z481,Z5471,Z481,Z481⟩,⟨(R Z1340 u94 94),Z6516,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2259,Z3637⟩,⟨⟨Z705,Z5736,Z705,Z705⟩,⟨(R Z1605 u127 127),Z6831,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u116 (R u99 Z2645 99) 116),Z4313⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4856,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6060,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1894,(R Z7249 u28 28),Z1894,Z1894⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z344 7),(R Z5308 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,Z6358,Z1177,Z1177⟩,⟨Z2068,(R Z7845 u108 108),Z2068,Z2068⟩,Z3373⟩,⟨⟨(R Z517 u43 43),Z5535,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1388,(R Z6566 u28 28),Z1388,Z1388⟩,(R u63 Z2411 63),Z3756⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z5784 u117 117),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u65 Z1695 65),Z6890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 (R u84 Z2710 84) 116),Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4899 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z6118,Z1044,Z1044⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7391,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u1 Z405 1),Z5361,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1223 96),Z6408,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u57 Z2091 57),Z3422⟩,⟨⟨(R u80 Z577 80),Z5579,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6628,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,Z2507,Z4024⟩,⟨⟨(R u1 Z817 1),Z5850,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1737,Z6923,Z1737,Z1737⟩,(R u126 Z2818 126),(R (R Z4636 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4660 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5864 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,Z6973,Z1749,Z1749⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4950,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z6128,Z1060,Z1060⟩,⟨Z1962,Z7567,Z1962,Z1962⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z424 65),(R Z5378 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z6420,Z1235,Z1235⟩,(R u121 Z2119 121),Z3430⟩,⟨⟨(R u80 Z589 80),Z5656,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1461,Z6672,Z1461,Z1461⟩,(R u57 Z2521 57),Z4060⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5986,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z7057,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,Z2907⟩,⟨⟨Z296,Z5049,Z296,Z296⟩,⟨Z1114,Z6188,Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z7646 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z462,(R Z5427 u117 117),Z462,Z462⟩,⟨Z1282,(R Z6478 u108 108),Z1282,Z1282⟩,(R u107 (R u99 Z2230 99) 107),Z3522⟩,⟨⟨Z652,(R Z5689 u117 117),Z652,Z652⟩,⟨(R u63 Z1569 63),(R Z6754 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u116 Z2598 116),Z4236⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4822 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),Z6030,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z7136 u28 28),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z326 71),Z5266,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z6260,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,(R Z7742 u28 28),Z2052,Z2052⟩,Z3323⟩,⟨⟨Z486,Z5492,Z486,Z486⟩,⟨(R (R Z1364 u28 28) u155 155),Z6530,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R Z2267 u43 43),Z3665⟩,⟨⟨(R u7 Z723 7),(R (R Z5764 u109 109) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z6847 u28 28),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R u99 Z2656 99),(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4864 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),Z6070,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1920 u117 117),Z7320,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5319 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1205 u20 20),Z6370,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2073,Z3382⟩,⟨⟨(R u107 Z529 107),(R Z5559 u109 109),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1393,Z6584,Z1393,Z1393⟩,(R (R Z2451 u109 109) u127 127),Z3825⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z5826 u109 109),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u65 Z1704 65),Z6896,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2735,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z5956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,(R Z6992 u28 28),Z1753,Z1753⟩,Z2848⟩,⟨⟨Z263,Z4992,Z263,Z263⟩,⟨(R Z1074 u117 117),Z6138,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1971 u110 110),(R Z7578 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z431 65),Z5397,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z6434 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2145,Z3446⟩,⟨⟨Z609,Z5665,Z609,Z609⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6688,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u121 Z2541 121),(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4772,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z901 84),Z5994,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z7095,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,Z2914⟩,⟨⟨(R u7 Z304 7),Z5206,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z6212,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7654,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3301 126)⟩,⟨⟨Z470,Z5448,Z470,Z470⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6494 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R u107 Z2238 107) u108 108),Z3547⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5700,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u96 Z1580 96),(R Z6808 u28 28),(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2613,Z4260⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4841 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z6040,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1863 116),Z7176,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5288 u109 109) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1165 71),Z6276,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,(R Z7754 u28 28),Z2057,Z2057⟩,Z3351⟩,⟨⟨Z490,(R Z5504 u117 117),Z490,Z490⟩,⟨Z1375,(R Z6546 u28 28),Z1375,Z1375⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3691⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5770 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1659,(R Z6874 u108 108),Z1659,Z1659⟩,(R u116 Z2698 116),Z4364⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4883,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z6086 u108 108),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1925,Z7334,Z1925,Z1925⟩,Z3018⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5332 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u96 Z1210 96),(R Z6386 u108 108),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2078,Z3388⟩,⟨⟨Z548,(R Z5564 u109 109),Z548,Z548⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6600,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z3976⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R Z5832 u109 109) u117 117),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1723,Z6901,Z1723,Z1723⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4704,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5964,Z859,Z859⟩,⟨Z1758,(R (R Z6997 u28 28) u108 108),Z1758,Z1758⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z270,Z5010,Z270,Z270⟩,⟨Z1079,(R Z6154 u108 108),Z1079,Z1079⟩,⟨(R Z1976 u110 110),(R Z7592 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 Z3200 126)⟩,⟨⟨Z450,Z5401,Z450,Z450⟩,⟨(R u121 Z1268 121),Z6448,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3500⟩,⟨⟨Z623,Z5670,Z623,Z623⟩,⟨(R Z1495 u94 94),(R Z6700 u108 108),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R Z2556 u117 117),Z4192⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z6006,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,Z7112,Z1831,Z1831⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z315 7),Z5224,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z6224,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z7693 u28 28) u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z478,Z5462,Z478,Z478⟩,⟨(R Z1336 u94 94),Z6504,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2256,Z3613⟩,⟨⟨Z683,Z5715,Z683,Z683⟩,⟨(R u96 Z1585 96),Z6821,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2635 u52 52) u179 179),Z4288⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4845 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),Z6052,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z7227,Z1885,Z1885⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z338 7),Z5304,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z6350,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2062,(R Z7808 u108 108),Z2062,Z2062⟩,Z3357⟩,⟨⟨Z499,Z5526,Z499,Z499⟩,⟨Z1384,(R (R Z6554 u28 28) u108 108),Z1384,Z1384⟩,Z2401,Z3732⟩,⟨⟨(R u71 Z746 71),Z5776,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6887,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u116 (R u84 Z2705 84) 116),(R Z4405 u117 117)⟩⟩,⟨⟨⟨Z194,(R Z4890 u117 117),Z194,Z194⟩,⟨Z1023,Z6102,Z1023,Z1023⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7357 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u1 Z392 1),Z5356,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6400,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,Z2082,Z3415⟩,⟨⟨(R u80 Z573 80),Z5569,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6618,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R u80 Z2490 80),Z3996⟩,⟨⟨(R u80 Z806 80),Z5845,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1732,Z6920,Z1732,Z1732⟩,(R u126 Z2813 126),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4715 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z5978,Z882,Z882⟩,⟨Z1762,Z7041,Z1762,Z1762⟩,Z2888⟩,⟨⟨Z291,Z5037,Z291,Z291⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6168,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z7607,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z3228 63)⟩,⟨⟨Z457,(R Z5412 u117 117),Z457,Z457⟩,⟨(R u121 Z1276 121),Z6460,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2185 u108 108) u110 110),Z3506⟩,⟨⟨(R Z647 u109 109),(R Z5684 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1553,Z6726,Z1553,Z1553⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4212⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z6014 u108 108),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z7128 u28 28),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z321 71),Z5233,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z6248,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R Z7723 u108 108),Z2041,Z2041⟩,Z3319⟩,⟨⟨Z482,(R Z5481 u109 109),Z482,Z482⟩,⟨Z1341,(R Z6518 u108 108),Z1341,Z1341⟩,Z2260,Z3639⟩,⟨⟨(R u7 Z716 7),Z5741,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1637 96),Z6834,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u116 Z2646 116),Z4316⟩⟩,⟨⟨⟨Z141,Z4857,Z141,Z141⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z6062 u28 28),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1895,(R Z7252 u28 28),Z1895,Z1895⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z361 71),Z5310,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z6360,Z1182,Z1182⟩,⟨Z2069,Z7847,Z2069,Z2069⟩,Z3375⟩,⟨⟨(R Z518 u43 43),(R Z5538 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1389,(R Z6568 u28 28),Z1389,Z1389⟩,(R u63 Z2415 63),Z3757⟩,⟨⟨(R u80 Z788 80),Z5786,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6891 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u116 (R u84 Z2711 84) 116),(R Z4484 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4901,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z6120,Z1046,Z1046⟩,⟨Z1951,Z7489,Z1951,Z1951⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z415 65),Z5366,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R Z6410 u28 28),Z1224,Z1224⟩,(R u57 Z2093 57),Z3424⟩,⟨⟨(R u80 Z578 80),(R Z5581 u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6656,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,(R u57 Z2509 57),(R Z4036 u117 117)⟩,⟨⟨(R u1 Z819 1),Z5854,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1740,Z6959,Z1740,Z1740⟩,(R Z2821 u117 117),(R Z4640 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z5866,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R Z6982 u28 28),Z1750,Z1750⟩,(R u63 Z2836 63)⟩,⟨⟨Z247,Z4964,Z247,Z247⟩,⟨Z1070,(R Z6130 u28 28),Z1070,Z1070⟩,⟨Z1963,(R Z7568 u28 28),Z1963,Z1963⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z427 65),Z5380,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z6428,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 (R u107 Z2123 107) 121),Z3441⟩,⟨⟨(R Z596 u108 108),Z5657,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1464,(R Z6674 u108 108),Z1464,Z1464⟩,(R u57 Z2524 57),Z4064⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z5988,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z7058 u28 28),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,(R u116 Z2909 116)⟩,⟨⟨Z297,(R Z5052 u117 117),Z297,Z297⟩,⟨(R Z1123 u94 94),Z6192,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7647 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z464,Z5429,Z464,Z464⟩,⟨Z1288,(R Z6480 u108 108),Z1288,Z1288⟩,(R u107 (R u99 Z2232 99) 107),Z3524⟩,⟨⟨Z657,Z5690,Z657,Z657⟩,⟨(R u63 Z1571 63),Z6756,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u116 Z2602 116),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),Z6032,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1856 116),(R Z7141 u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z330 71),Z5270,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z6264,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,(R Z7743 u28 28),Z2053,Z2053⟩,Z3325⟩,⟨⟨Z487,Z5494,Z487,Z487⟩,⟨Z1370,Z6532,Z1370,Z1370⟩,Z2308,Z3668⟩,⟨⟨(R u7 Z725 7),(R Z5766 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 (R u80 Z1651 80) 96),(R Z6859 u108 108),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,(R u99 Z2658 99),Z4344⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4865,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6080,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7322 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z366 71),Z5320,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u32 32),Z6380,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2074,Z3384⟩,⟨⟨(R u107 Z535 107),(R Z5561 u109 109),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u96 Z1421 96),(R Z6586 u108 108),(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2454,Z3854⟩,⟨⟨(R u80 Z797 80),(R (R Z5828 u109 109) u117 117),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1712,(R Z6897 u108 108),Z1712,Z1712⟩,Z2738,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4693 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5958,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z6993 u28 28),Z1755,Z1755⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨Z267,Z4995,Z267,Z267⟩,⟨(R Z1075 u117 117),Z6148,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1972 u110 110),(R Z7588 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z436,Z5398,Z436,Z436⟩,⟨(R u57 Z1253 57),(R Z6436 u108 108),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2151,Z3447⟩,⟨⟨Z615,Z5666,Z615,Z615⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6690 u108 108),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2542 121),Z4096⟩⟩,⟨⟨⟨Z35,Z4774,Z35,Z35⟩,⟨(R u84 Z902 84),Z5996,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z7097 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u7 Z306 7),(R Z5218 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),Z6216,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),(R Z7678 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3302 126)⟩,⟨⟨Z472,Z5451,Z472,Z472⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6496 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2253,Z3550⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5702 u117 117),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u96 Z1581 96),Z6810,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2626,Z4272⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),Z6046,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R Z7178 u28 28),Z1871,Z1871⟩,(R u121 Z2953 121)⟩,⟨⟨Z334,(R Z5290 u109 109),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z6280 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R (R Z7759 u28 28) u108 108),Z2058,Z2058⟩,Z3352⟩,⟨⟨Z491,Z5506,Z491,Z491⟩,⟨Z1377,(R Z6548 u28 28),Z1377,Z1377⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3696⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5771,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),(R Z6878 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 (R u84 Z2699 84) 116),Z4384⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4884,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6090,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1928,(R Z7339 u108 108),Z1928,Z1928⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z370 71),Z5333,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z6390,Z1212,Z1212⟩,Z2079,Z3390⟩,⟨⟨Z550,Z5566,Z550,Z550⟩,⟨(R u96 Z1426 96),Z6608,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z3984⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R (R Z5833 u109 109) u117 117),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1724,Z6905,Z1724,Z1724⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4560 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4709 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5968,Z864,Z864⟩,⟨Z1759,(R Z7000 u28 28),Z1759,Z1759⟩,(R Z2876 u127 127)⟩,⟨⟨Z288,Z5016,Z288,Z288⟩,⟨Z1082,(R Z6156 u108 108),Z1082,Z1082⟩,⟨Z1977,(R (R Z7593 u28 28) u108 108),Z1977,Z1977⟩,(R u126 Z3201 126)⟩,⟨⟨Z452,Z5406,Z452,Z452⟩,⟨(R u121 Z1270 121),Z6452,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3501⟩,⟨⟨Z625,(R Z5680 u109 109),Z625,Z625⟩,⟨(R Z1496 u94 94),Z6708,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2560,Z4196⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,Z6008,Z908,Z908⟩,⟨Z1833,(R Z7118 u28 28),Z1833,Z1833⟩,Z2924⟩,⟨⟨(R u7 Z317 7),(R Z5227 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z6232,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z7696 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z479,Z5466,Z479,Z479⟩,⟨(R Z1337 u94 94),Z6512,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2257,Z3632⟩,⟨⟨(R u80 Z689 80),(R Z5730 u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1590,Z6824,Z1590,Z1590⟩,(R u116 (R u99 Z2642 99) 116),(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4846,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6056,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1888,(R Z7228 u28 28),Z1888,Z1888⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z340 7),Z5305,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z6352,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,(R Z7833 u108 108),Z2064,Z2064⟩,Z3359⟩,⟨⟨Z514,Z5529,Z514,Z514⟩,⟨Z1385,(R Z6558 u28 28),Z1385,Z1385⟩,(R u63 Z2404 63),Z3752⟩,⟨⟨(R u71 Z748 71),Z5777,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6888,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4892,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z6104,Z1025,Z1025⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z7358 u28 28) u108 108),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u1 Z398 1),Z5357,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z6404,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2083,Z3417⟩,⟨⟨Z574,Z5570,Z574,Z574⟩,⟨(R u96 Z1432 96),Z6620,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u80 Z2500 80),Z4012⟩,⟨⟨Z811,(R Z5847 u117 117),Z811,Z811⟩,⟨Z1734,Z6921,Z1734,Z1734⟩,(R u126 Z2815 126),(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4716 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),Z5980,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1763,(R Z7043 u28 28),Z1763,Z1763⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z293,Z5039,Z293,Z293⟩,⟨Z1103,Z6172,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z7608 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z3229 63)⟩,⟨⟨Z459,(R Z5413 u117 117),Z459,Z459⟩,⟨(R u121 Z1277 121),Z6464,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2187 u110 110),Z3517⟩,⟨⟨(R Z649 u109 109),(R Z5685 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1564,(R Z6727 u108 108),Z1564,Z1564⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4216⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z6020,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1848 99),(R Z7129 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z322 71),Z5248,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z6252,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,(R Z7729 u108 108),Z2042,Z2042⟩,Z3320⟩,⟨⟨Z483,(R (R Z5484 u109 109) u117 117),Z483,Z483⟩,⟨Z1352,(R Z6520 u108 108),Z1352,Z1352⟩,Z2261,Z3641⟩,⟨⟨(R u7 Z719 7),Z5745,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z6835 u108 108),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u116 (R u99 Z2647 99) 116),Z4324⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4861,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R Z6064 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1897,(R (R Z7253 u28 28) u108 108),Z1897,Z1897⟩,(R u121 Z2962 121)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5315,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1198,(R Z6362 u28 28),Z1198,Z1198⟩,Z2070,Z3376⟩,⟨⟨(R Z519 u43 43),Z5540,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1390,Z6572,Z1390,Z1390⟩,(R u63 Z2417 63),Z3821⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R (R Z5819 u109 109) u117 117),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6892,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u116 (R u84 Z2712 84) 116),(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4935,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z6122,Z1049,Z1049⟩,⟨Z1953,(R Z7491 u28 28),Z1953,Z1953⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z418 65),Z5371,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z6412 u28 28),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,(R u57 Z2100 57),Z3425⟩,⟨⟨(R u80 Z583 80),(R Z5582 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u96 Z1439 96),(R Z6658 u108 108),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u57 Z2512 57),Z4041⟩,⟨⟨(R u1 Z823 1),Z5855,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z6961 u28 28),Z1743,Z1743⟩,Z2825,(R Z4641 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27659 ok27659)
