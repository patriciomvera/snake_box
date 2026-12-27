import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s21402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035944469373550616) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 134703328296968) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 972878684917268506) (lf 48933972254741) (lf 48933972254741)) (lf 3260685)) (node (node (lf 385055) (lf 1026915281496997932) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 134702523875376) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 828759099868315690) (lf 6241869909) (lf 6241869909)) (lf 3162443)) (node (node (lf 84023517546408279781031942) (lf 8412616117599299239990) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115557171377) (lf 792721498568917000) (lf 106115557171377) (lf 106115557171377)) (lf 56631493189671) (lf 3441023)) (node (node (lf 10625756950164884619280) (lf 1026930674659786824) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166948361) (lf 7969669061156398088212) (lf 48933166948361) (lf 48933166948361)) (lf 679987) (lf 954873081225707592))) (node (node (node (lf 1204363) (lf 126451891093528) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 1103509461450686476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 7305793446681575456800) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 1695919) (lf 1035933474257109044) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 1103500669115629636) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269373598) (lf 1044939579503476798) (lf 123160269373598) (lf 123160269373598)) (lf 3408215)) (node (node (lf 10330573015638421438472) (lf 8265042170506912530496) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13624729795) (lf 999889283538255880) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394278) (lf 125353386082328)) (node (node (lf 11208532131) (lf 1008922873220038740) (lf 11208532131) (lf 11208532131)) (node (lf 127557845983428) (lf 792714903646765076) (lf 127557845983428) (lf 127557845983428)) (lf 958517) (lf 8456421387))) (node (node (node (lf 13221601413) (lf 7822284272944942678060) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 1103503964563554326) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882073) (lf 101166076264484) (lf 66526426882073) (lf 66526426882073)) (lf 3309873)) (node (node (lf 1204243) (lf 116556688949300) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 101164465094664) (lf 12886417590) (lf 12886417590)) (node (lf 123709958062240) (lf 891817185193279550) (lf 123709958062240) (lf 123709958062240)) (lf 3457381)) (node (node (lf 12684894357) (lf 8412697187890150195264) (lf 12684894357) (lf 12684894357)) (node (lf 13490495621) (lf 104465953177608) (lf 13490495621) (lf 13490495621)) (lf 128108608659657) (lf 105562444922932)) (node (node (lf 6778429477) (lf 126452293746774) (lf 6778429477) (lf 6778429477)) (node (lf 6376005711) (lf 8781541973183208931348) (lf 6376005711) (lf 6376005711)) (lf 1693419988264583272) (lf 8456699915))) (node (node (node (lf 221195) (lf 954857687056285740) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1103490771363348516) (lf 16040452267) (lf 16040452267)) (node (lf 14564360392) (lf 891813892429758502) (lf 14564360392) (lf 14564360392)) (lf 3375425)) (node (node (lf 29138736029715) (lf 1035953265466703924) (lf 29138736029715) (lf 29138736029715)) (node (lf 8523341879) (lf 1044916484389896200) (lf 8523341879) (lf 8523341879)) (lf 59930162274341) (lf 3449251)) (node (node (lf 4228112407) (lf 954873080219074632) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 122052099571720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958119) (lf 900819990092513334)) (node (node (lf 819750800901554310) (lf 1035953266674679908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513262256791076880) (lf 855785094336987158) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3252619) (lf 126450682724376)))) (node (node (node (node (lf 548875) (lf 123151745466392) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 134705073340424) (lf 11611234467) (lf 11611234467)) (node (lf 102762974708232082422267924) (lf 7305649331493499338784) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3211535)) (node (node (lf 1187975) (lf 900819985864507444) (lf 1187975) (lf 1187975)) (node (lf 417827) (lf 1103503966308384816) (lf 417827) (lf 417827)) (node (lf 69825498701915) (lf 972878686393663536) (lf 69825498701915) (lf 69825498701915)) (lf 3178833)) (node (node (lf 100065692762246) (lf 8265096208204882935862) (lf 100065692762246) (lf 100065692762246)) (node (lf 869299194305118368) (lf 909815090625380360) (lf 869299194305118368) (lf 869299194305118368)) (lf 108203214782563847118798886) (lf 94567060045835)) (node (node (lf 15100813471) (lf 981901273039814740) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874249) (lf 7305631310497920057364) (lf 57729796874249) (lf 57729796874249)) (lf 2007251) (lf 109960223457352))) (node (node (node (lf 1597603) (lf 954857684640104492) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 1103472078591655956) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 8560181050895361425440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178785)) (node (node (lf 2214731789) (lf 109956934729780) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 1103500669249847366) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 108863999836230) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 10671579283) (lf 954868679890862144) (lf 10671579283) (lf 10671579283)) (node (lf 55531042021443) (lf 891803990382395400) (lf 55531042021443) (lf 55531042021443)) (lf 9076870067985174806694) (lf 9060728856)) (node (node (lf 11476983971) (lf 1035944470581657684) (lf 11476983971) (lf 11476983971)) (node (lf 14698537163) (lf 101165002522644) (lf 14698537163) (lf 14698537163)) (lf 8523817079) (lf 1035951068658057312))) (node (node (node (lf 1105927) (lf 8412580083304722071596) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 134702523744288) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865737) (lf 7305766427282834440228) (lf 66526426865737) (lf 66526426865737)) (lf 3473717)) (node (node (lf 3422740499) (lf 126450683002932) (lf 3422740499) (lf 3422740499)) (node (lf 172627486720026) (lf 675621309442588680) (lf 172627486720026) (lf 172627486720026)) (node (lf 6913024067) (lf 8191246189211708604484) (lf 6913024067) (lf 6913024067)) (lf 3342701)) (node (node (lf 103364831690900) (lf 8486511185782886891584) (lf 103364831690900) (lf 103364831690900)) (node (lf 15369543813) (lf 12348686344) (lf 15369543813) (lf 15369543813)) (lf 16040681643) (lf 119855827861556)) (node (node (lf 94569074278532) (lf 1008926171754922074) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 8191327227616722354196) (lf 7449731147) (lf 7449731147)) (lf 208914994790492) (lf 94563771711512))) (node (node (node (lf 1269899) (lf 1026915279752052780) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1103509463061299236) (lf 1450033) (lf 1450033)) (node (lf 52233044189211) (lf 999900283486847014) (lf 52233044189211) (lf 52233044189211)) (lf 3547567)) (node (node (lf 46732801122309) (lf 126452293746740) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565935485086) (lf 792716001010696200) (lf 105565935485086) (lf 105565935485086)) (lf 107598678076771388835266596) (lf 3187075)) (node (node (lf 10805829783) (lf 1026930672914841672) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 1044957166320730120) (lf 1646665) (lf 1646665)) (lf 16040911055) (lf 100064618807350)) (node (node (lf 2617548809) (lf 134699569741832) (lf 2617548809) (lf 2617548809)) (node (lf 5839167571) (lf 972878684648833046) (lf 5839167571) (lf 5839167571)) (lf 3449251) (lf 105558888153112)))) (node (node (node (node (lf 1106053) (lf 8456421400) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 1103473177566429196) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 7305658338692754096160) (lf 117112149942421) (lf 117112149942421)) (lf 3326223)) (node (node (lf 1302667) (lf 100063611633716) (lf 1302667) (lf 1302667)) (node (lf 29140480991253) (lf 134703463465030) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364451407) (lf 891809488611885104) (lf 69825364451407) (lf 69825364451407)) (lf 3342673)) (node (node (lf 48929945346069) (lf 8412697182392592056374) (lf 48929945346069) (lf 48929945346069)) (node (lf 4765294659) (lf 1044923081459761160) (lf 4765294659) (lf 4765294659)) (lf 131407277777095) (lf 3489857547)) (node (node (lf 15101075617) (lf 116556286312532) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485861384) (lf 738671708118220820) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2023603) (lf 1008922873824018516))) (node (node (node (lf 2483101701) (lf 1026915279751774252) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 1103473178237517846) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603593) (lf 7305658340891777351716) (lf 48934106603593) (lf 48934106603593)) (lf 3326241)) (node (node (lf 3288473609) (lf 1035937872303685684) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 134705744511056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 972888582535184458) (lf 53332689952801) (lf 53332689952801)) (lf 3277151)) (node (node (lf 981871590588432522) (lf 954868682172563520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940559313576148996) (lf 101166478606344) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 66527500755017) (lf 1026915279751708679)) (node (node (lf 15235113123) (lf 119854821228630) (lf 15235113123) (lf 15235113123)) (node (lf 13624713357) (lf 1071957876316946452) (lf 13624713357) (lf 13624713357)) (lf 8523800679) (lf 1035953267681312868))) (node (node (node (lf 581639) (lf 900814489246040108) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 1103500666699710496) (lf 7449468967) (lf 7449468967)) (node (lf 53332287234073) (lf 999889283538616356) (lf 53332287234073) (lf 53332287234073)) (lf 3424567)) (node (node (lf 12013707411) (lf 1026940568519524404) (lf 12013707411) (lf 12013707411)) (node (lf 1581245) (lf 792714901499052040) (lf 1581245) (lf 1581245)) (node (lf 15369789635) (lf 972886377069412422) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 1302559) (lf 1026926276613275712) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 891817184522125320) (lf 47834058006599) (lf 47834058006599)) (lf 15168258218) (lf 123151745187851)) (node (node (lf 1026915284114751620) (lf 1035947769519194202) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 8191075027137100775446) (lf 13893198023) (lf 13893198023)) (lf 1720444884563640414) (lf 94566456066072))) (node (node (node (lf 9887652990688889487364) (lf 8412697176895033917484) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477585) (lf 1103490771497566246) (lf 4362477585) (lf 4362477585)) (node (lf 12765570287955624935450) (lf 882796791798988838) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3342661)) (node (node (lf 14295408773) (lf 8043645207327418089526) (lf 14295408773) (lf 14295408773)) (node (lf 35738356162593) (lf 82468740972552) (lf 35738356162593) (lf 35738356162593)) (lf 1099005867797004484) (lf 3416479)) (node (node (lf 12819095707) (lf 8265123239698251857992) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 7305631306099873546252) (lf 48933703852103) (lf 48933703852103)) (lf 1949872) (lf 105562445103168)) (node (node (lf 7046750217) (lf 134700509380616) (lf 7046750217) (lf 7046750217)) (node (lf 14698586323) (lf 7305793441184017317910) (lf 14698586323) (lf 14698586323)) (lf 3178761) (lf 109956934729752)))) (node (node (node (node (lf 1597573) (lf 123153356161048) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1103490769752735756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098995421161226388) (lf 7305703374689027883040) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211543)) (node (node (lf 1433735) (lf 105558888153140) (lf 1433735) (lf 1433735)) (node (lf 1387172460461588500) (lf 134705745166440) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025195727) (lf 8191327243009885143088) (lf 123710025195727) (lf 123710025195727)) (lf 3473749)) (node (node (lf 18143619751945) (lf 1035927978309894198) (lf 18143619751945) (lf 18143619751945)) (node (lf 6644359235) (lf 101166075904008) (lf 6644359235) (lf 6644359235)) (lf 131407143526599) (lf 109960223064088)) (node (node (lf 2886000675) (lf 981901275053113428) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906181) (lf 8191102047635353419796) (lf 128107668906181) (lf 128107668906181)) (lf 1108019663920054450) (lf 123154362794070))) (node (node (node (lf 2483200005) (lf 7379517379178834346028) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580123788) (lf 1103489670912180246) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 66526963769431) (lf 7305703376888051138596) (lf 66526963769431) (lf 66526963769431)) (lf 3457321)) (node (node (lf 5436219409) (lf 981901273039798324) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 738667307118723080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738332016672) (lf 999917876880851032) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3514795)) (node (node (lf 10403094669) (lf 1035933474257289280) (lf 10403094669) (lf 10403094669)) (node (lf 15369543875) (lf 891809487940616200) (lf 15369543875) (lf 15369543875)) (lf 8121032805) (lf 94567060717612)) (node (node (lf 55528894275619) (lf 123153758814294) (lf 55528894275619) (lf 55528894275619)) (node (lf 1605772) (lf 891794095449096212) (lf 1605772) (lf 1605772)) (lf 7986798647) (lf 125352782102539))) (node (node (node (lf 4899151881) (lf 954857684774584364) (lf 4899151881) (lf 4899151881)) (node (lf 12819243183) (lf 1103478676735262756) (lf 12819243183) (lf 12819243183)) (node (lf 123709622493385) (lf 7969786164642314584102) (lf 123709622493385) (lf 123709622493385)) (lf 3440955)) (node (node (lf 14161207443) (lf 1026943867054456884) (lf 14161207443) (lf 14161207443)) (node (lf 8523358271) (lf 909808493555515400) (lf 8523358271) (lf 8523358271)) (node (lf 1859779) (lf 8560262136579375169606) (lf 1859779) (lf 1859779)) (lf 3252619)) (node (node (lf 6375612447) (lf 954873077937373256) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 972886377069330440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438291535) (lf 8053489675)) (node (node (lf 6912663591) (lf 1026943868799320160) (lf 6912663591) (lf 6912663591)) (node (lf 16040714439) (lf 8191102048734865047574) (lf 16040714439) (lf 16040714439)) (lf 3162371) (lf 5771788312))) (node (node (node (lf 11611021453) (lf 8486511174787770613804) (lf 11611021453) (lf 11611021453)) (node (lf 12953460909) (lf 1103512761730449446) (lf 12953460909) (lf 12953460909)) (node (lf 122060489244826) (lf 8560181054193896308774) (lf 122060489244826) (lf 122060489244826)) (lf 3260743)) (node (node (lf 47830836387863) (lf 864791192066850870) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691421881) (lf 972862187813158920) (lf 106115691421881) (lf 106115691421881)) (lf 1892455) (lf 3539325)) (node (node (lf 14966841503) (lf 1008916275747618888) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 6493929535256949604372) (lf 48933166964745) (lf 48933166964745)) (lf 974931) (lf 105562176946240)) (node (node (lf 1333122667527847972) (lf 134701583253512) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 981901281160872082) (lf 8191246163922941165590) (lf 981901281160872082) (lf 981901281160872082)) (lf 3326217) (lf 109959619084312))))) (node (node (node (node (node (lf 90117) (lf 116556286296088) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 134703462531080) (lf 3154485291) (lf 3154485291)) (node (lf 51132995510293) (lf 6125057710773940551712) (lf 51132995510293) (lf 51132995510293)) (lf 3293453)) (node (node (lf 647199) (lf 1035922480349102124) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 1103490772168654896) (lf 3691421747) (lf 3691421747)) (node (lf 6510321749) (lf 7010555475006696325162) (lf 6510321749) (lf 6510321749)) (lf 3195211)) (node (node (lf 100615985488019) (lf 900819989085880374) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115557171361) (lf 101165807435784) (lf 106115557171361) (lf 106115557171361)) (lf 61029808136231) (lf 3506559)) (node (node (lf 10625756967207516225552) (lf 1035937873511891016) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259970569) (lf 8191029990041315360788) (lf 57729259970569) (lf 57729259970569)) (lf 13651122103079349665842) (lf 109960223178824))) (node (node (node (lf 1335435) (lf 8456699928) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786243596) (lf 1103512759985618956) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 47834326425623) (lf 882793493264105504) (lf 47834326425623) (lf 47834326425623)) (lf 3277083)) (node (node (lf 7600842271574581133446) (lf 105561169854516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 1103509465208782916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 891820490707484740) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490135)) (node (node (lf 1269787) (lf 8412616123096857378880) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 765703198936973320) (lf 14161600707) (lf 14161600707)) (lf 8781695141208057757862) (lf 126452897726488)) (node (node (lf 11476967587) (lf 8486529211176512684116) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 882806691967041556) (lf 1663051) (lf 1663051)) (lf 2007269) (lf 119854821228555))) (node (node (node (lf 11074183301) (lf 864785692227010604) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 1103509462121775126) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332425) (lf 972878685588357156) (lf 53332287332425) (lf 53332287332425)) (lf 3375413)) (node (node (lf 1543675923) (lf 119852807929908) (lf 1543675923) (lf 1543675923)) (node (lf 1573049) (lf 891789696731021320) (lf 1573049) (lf 1573049)) (node (lf 15101264032) (lf 8560181067388035842110) (lf 15101264032) (lf 15101264032)) (lf 3408231)) (node (node (lf 12684894349) (lf 981890279936835648) (lf 12684894349) (lf 12684894349)) (node (lf 125908377215173) (lf 107764488110088) (lf 125908377215173) (lf 125908377215173)) (lf 15638257865) (lf 109960223064116)) (node (node (lf 55528894341157) (lf 8456699990) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 972858889278717972) (lf 7449747535) (lf 7449747535)) (lf 1693419988264583256) (lf 94561490010136))) (node (node (node (lf 352267) (lf 954857687458938924) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 134701180911652) (lf 12819226791) (lf 12819226791)) (node (lf 15034163400) (lf 909828290939273254) (lf 15034163400) (lf 15034163400)) (lf 3408193)) (node (node (lf 46732801122323) (lf 125352379449396) (lf 46732801122323) (lf 46732801122323)) (node (lf 864796144030826654) (lf 1071938082556772360) (lf 864796144030826654) (lf 864796144030826654)) (lf 107598678076773038304280644) (lf 3473785)) (node (node (lf 6375596055) (lf 954873080621727816) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 127550328799240) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1958095) (lf 954863185621057590)) (node (node (lf 1035923583015338118) (lf 1035953267077333092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 882806692101259286) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3318163) (lf 8053489688)))) (node (node (node (node (lf 286739) (lf 125351037157400) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 134705744510984) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726246480931749908) (lf 738678305187987488) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244303)) (node (node (lf 1302673) (lf 954863182198259764) (lf 1302673) (lf 1302673)) (node (lf 417811) (lf 1103509463866605616) (lf 417811) (lf 417811)) (node (lf 69825498701911) (lf 1044936280431722544) (lf 69825498701911) (lf 69825498701911)) (lf 3211601)) (node (node (lf 100066162565254) (lf 954863185017077814) (lf 100066162565254) (lf 100066162565254)) (node (lf 869299194305052832) (lf 87966299193352) (lf 869299194305052832) (lf 869299194305052832)) (lf 108203214755541699262988326) (lf 9060401163)) (node (node (lf 123708011454623) (lf 1008922871206690900) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745161) (lf 7969714097152671875092) (lf 57730333745161) (lf 57730333745161)) (lf 2007219) (lf 109960491892808))) (node (node (node (lf 7158066364012550996100) (lf 94563771777068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 134702523645972) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1044923081460154400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211553)) (node (node (lf 3288473613) (lf 981894675969933364) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1103509465343000646) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690051161) (lf 972886383511928902) (lf 53332690051161) (lf 53332690051161)) (lf 3440987)) (node (node (lf 14698143899) (lf 8043735284817523802176) (lf 14698143899) (lf 14698143899)) (node (lf 55531042054213) (lf 91264834125832) (lf 55531042054213) (lf 55531042054213)) (lf 1908841) (lf 94567060111404)) (node (node (lf 12013854883) (lf 1035944470984310868) (lf 12013854883) (lf 12013854883)) (node (lf 1695947) (lf 972878684514615316) (lf 1695947) (lf 1695947)) (lf 8121147495) (lf 123154362990688))) (node (node (node (lf 73735) (lf 864785694508711980) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1103489671583268896) (lf 4228243499) (lf 4228243499)) (node (lf 48933972287513) (lf 891802891542118436) (lf 48933972287513) (lf 48933972287513)) (lf 3506485)) (node (node (lf 5570224147) (lf 8053768244) (lf 5570224147) (lf 5570224147)) (node (lf 172627486654490) (lf 720657306387382280) (lf 172627486654490) (lf 172627486654490)) (node (lf 6913024035) (lf 972885277557784644) (lf 6913024035) (lf 6913024035)) (lf 3162479)) (node (node (lf 103364831690892) (lf 1008911877701107776) (lf 103364831690892) (lf 103364831690892)) (node (lf 125908377182341) (lf 118759604551688) (lf 125908377182341) (lf 125908377182341)) (lf 15973761226) (lf 119852807651339)) (node (node (lf 125355869642914) (lf 8486529214475047567450) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 828750302432985110) (lf 6375989319) (lf 6375989319)) (lf 2007229) (lf 1008900880973791256))) (node (node (node (lf 1400971) (lf 94566053756972) (lf 1400971) (lf 1400971)) (node (lf 3288719405) (lf 1103478676869480486) (lf 3288719405) (lf 3288719405)) (node (lf 52232909840411) (lf 1044936279760633894) (lf 52232909840411) (lf 52232909840411)) (lf 3178821)) (node (node (lf 10182836929063844724740) (lf 8456699956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 864796144030826654) (lf 101165136265224) (lf 864796144030826654) (lf 864796144030826654)) (lf 107598678076773038304034852) (lf 3219847)) (node (node (lf 12819112095) (lf 1035937872303800392) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 1071978764487606280) (lf 44535120453701) (lf 44535120453701)) (lf 16040927409) (lf 100064618856502)) (node (node (lf 7046750245) (lf 81371712356360) (lf 7046750245) (lf 7046750245)) (node (lf 6107603027) (lf 999900282413105174) (lf 6107603027) (lf 6107603027)) (lf 3514795) (lf 981890277923356696)))) (node (node (node (node (lf 1138821) (lf 119854821228568) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 1103475376589717516) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307415701) (lf 747685504442744864) (lf 119311307415701) (lf 119311307415701)) (lf 3195157)) (node (node (lf 1433739) (lf 100064014286900) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 16443179088) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825364418639) (lf 7969885249331675054128) (lf 69825364418639) (lf 69825364418639)) (lf 3375445)) (node (node (lf 18143619768329) (lf 981884782781349942) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 747687700647411720) (lf 5033730115) (lf 5033730115)) (lf 131407277777063) (lf 9328558104)) (node (node (lf 123708011454609) (lf 116556688965716) (lf 123708011454609) (lf 123708011454609)) (node (lf 119310502125765) (lf 828753600833699860) (lf 119310502125765) (lf 119310502125765)) (lf 1859795) (lf 116557293224020))) (node (node (node (lf 4630585349) (lf 94566053478444) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 1103478675795738646) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426882133) (lf 7969741127546529169444) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 5435957257) (lf 109959216431156) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 666609712007053320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287299617) (lf 1071967774337515594) (lf 53332287299617) (lf 53332287299617)) (lf 3318163)) (node (node (lf 10805797013) (lf 954868682575216704) (lf 10805797013) (lf 10805797013)) (node (lf 11953940565910847266820) (lf 891806189405683720) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8121032807) (lf 1026915282100977708)) (node (node (lf 8338730055520019054755) (lf 119855223881814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1654980) (lf 7305793440084505690132) (lf 1654980) (lf 1654980)) (lf 8523800663) (lf 125353386246244))) (node (node (node (lf 1237127) (lf 8412616112101741101100) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1103509462792863776) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 828755801064947750) (lf 66526963769369) (lf 66526963769369)) (lf 3522871)) (node (node (lf 14161191059) (lf 1035947767908483124) (lf 14161191059) (lf 14161191059)) (node (lf 1548461) (lf 101165002031112) (lf 1548461) (lf 1548461)) (node (lf 15369789603) (lf 999907975236288582) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 2214846491) (lf 1035933475465379904) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 972881979022753800) (lf 56630687899719) (lf 56630687899719)) (lf 7315693613) (lf 123154631229492)) (node (node (lf 125355869642884) (lf 119855224127578) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 828753600967917590) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640382) (lf 105557411659800))) (node (node (node (lf 1206973497100812292) (lf 981879284820557868) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11215908654132681342992) (lf 1103500667102363686) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765561280206010400794) (lf 891803991053746214) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162439)) (node (node (lf 116558232961156) (lf 8265006136212335362102) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 972859988789870600) (lf 175926223028272) (lf 175926223028272)) (lf 1099005867797004452) (lf 3441021)) (node (node (lf 14966579355) (lf 981894677983346760) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 7010501415318493364236) (lf 57729796874311) (lf 57729796874311)) (lf 15973810352) (lf 1026926277217255488)) (node (node (lf 3288637449) (lf 134700912082952) (lf 3288637449) (lf 3288637449)) (node (lf 14295916739) (lf 882787995705966614) (lf 14295916739) (lf 14295916739)) (lf 3211529) (lf 1008916274136809496)))) (node (node (node (node (lf 1204359) (lf 123153758814232) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 134699570298892) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098997070629994644) (lf 891813892027105312) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3227927)) (node (node (lf 1695879) (lf 981890277923356724) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 134706147819630) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 891817192172601406) (lf 123710025195679) (lf 123710025195679)) (lf 3490133)) (node (node (lf 48930482233365) (lf 100064014827574) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 891802890870751240) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 116557292929048)) (node (node (lf 3422871587) (lf 981901275455766612) (lf 3422871587) (lf 3422871587)) (node (lf 1044953874296258756) (lf 828755799856988180) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 991349) (lf 126452897726550))) (node (node (node (lf 4630683653) (lf 8264961094718503436332) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 1103490770423824406) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287348761) (lf 792723699739787300) (lf 53332287348761) (lf 53332287348761)) (lf 3195179)) (node (node (lf 10805715085) (lf 1008922871206674484) (lf 10805715085) (lf 10805715085)) (node (lf 12886417590) (lf 747674506507681800) (lf 12886417590) (lf 12886417590)) (node (lf 123710025179297) (lf 1071975470918910040) (lf 123710025179297) (lf 123710025179297)) (lf 3375461)) (node (node (lf 12684845205) (lf 105561170034752) (lf 12684845205) (lf 12684845205)) (node (lf 125908377182403) (lf 96762392346632) (lf 125908377182403) (lf 125908377182403)) (lf 7047258185) (lf 100064618266676)) (node (node (lf 3557138469) (lf 1035953265466703958) (lf 3557138469) (lf 3557138469)) (node (lf 1695823) (lf 7969885233938512265236) (lf 1695823) (lf 1695823)) (lf 7986667575) (lf 126452897874022))) (node (node (node (lf 79791760533807327459983364) (lf 8043735273822407524396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 134702523777060) (lf 16040468655) (lf 16040468655)) (node (lf 123159866671304) (lf 8191147093527231856678) (lf 123159866671304) (lf 123159866671304)) (lf 3473723)) (node (node (lf 12013756563) (lf 1035951066443415604) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211759) (lf 81369229328392) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859747) (lf 999917870841004112) (lf 1859747) (lf 1859747)) (lf 3375481)) (node (node (lf 2080595991) (lf 8265096218100487585864) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 999907975236206600) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1648378493358686254) (lf 9060728884)) (node (node (lf 88859811120685952352403462) (lf 1035951067651424352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 7305703369191469744150) (lf 16040845519) (lf 16040845519)) (lf 3187075) (lf 119852807651352))) (node (node (node (lf 11610988677) (lf 1008900882584829996) (lf 11610988677) (lf 11610988677)) (node (lf 11879686289) (lf 134702523826218) (lf 11879686289) (lf 11879686289)) (node (lf 122060489179290) (lf 972868784883367974) (lf 122060489179290) (lf 122060489179290)) (lf 3342663)) (node (node (lf 47832447000599) (lf 7822320307239519846454) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691389105) (lf 999883785980035080) (lf 106115691389105) (lf 106115691389105)) (lf 61029942616103) (lf 3359103)) (node (node (lf 1318945) (lf 1008916276150272072) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 828744804740546580) (lf 57729259986953) (lf 57729259986953)) (lf 974899) (lf 105561169854475)) (node (node (lf 1333122666856742920) (lf 134701985955848) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1744981) (lf 8191327228716233981974) (lf 1744981) (lf 1744981)) (lf 3178765) (lf 116554004594712))))) (node (node (node (node (node (lf 155653) (lf 116556688949272) (lf 155653) (lf 155653)) (node (lf 10994466657705893576714) (lf 16442327048) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 102762974726248130400632900) (lf 6493992592248802672672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326221)) (node (node (lf 81605370723245044590002182) (lf 1035922480751755308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 434227) (lf 134701986218032) (lf 434227) (lf 434227)) (node (lf 1826911) (lf 972878685991010346) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 819742003734659206) (lf 900819989488533558) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288670369) (lf 882793492458504200) (lf 106115288670369) (lf 106115288670369)) (lf 65427854647335) (lf 3539327)) (node (node (lf 87046201075363972919787536) (lf 1035937873914544200) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333810761) (lf 828747003763834900) (lf 57730333810761) (lf 57730333810761)) (lf 2023669) (lf 981894678989979720))) (node (node (node (lf 1335443) (lf 864785690750517292) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1103464382010146836) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 891800692518862880) (lf 52232641372183) (lf 52232641372183)) (lf 3293467)) (node (node (lf 1187857) (lf 105561572507700) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1103512763743715396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269275294) (lf 107764488208452) (lf 123160269275294) (lf 123160269275294)) (lf 3277145)) (node (node (lf 6107127827) (lf 900825486644019264) (lf 6107127827) (lf 6107127827)) (node (lf 15235342531) (lf 792724797103849480) (lf 15235342531) (lf 15235342531)) (lf 9076843046387410583718) (lf 9060679704)) (node (node (lf 12013838499) (lf 1026937271326900308) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 891813891221798932) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007253) (lf 119855828156506))) (node (node (node (lf 13221666949) (lf 8043645201829859950636) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 134702523695130) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 1044936279626416164) (lf 66526963769429) (lf 66526963769429)) (lf 3391797)) (node (node (lf 1812111379) (lf 123151745466420) (lf 1812111379) (lf 1812111379)) (node (lf 4228210715) (lf 972854491231649800) (lf 4228210715) (lf 4228210715)) (node (lf 1859683) (lf 891820483728162884) (lf 1859683) (lf 1859683)) (lf 3424615)) (node (node (lf 12684796045) (lf 981890280339488832) (lf 12684796045) (lf 12684796045)) (node (lf 15369674949) (lf 108863999754248) (lf 15369674949) (lf 15369674949)) (lf 15638241481) (lf 116553870114827)) (node (node (lf 55528894275589) (lf 8412724223781565628506) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 1044916484390387732) (lf 5302214727) (lf 5302214727)) (lf 1693419988130267224) (lf 900814488306286616))) (node (node (node (lf 614411) (lf 981879282807259180) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1103500666968145956) (lf 16040452263) (lf 16040452263)) (node (lf 123159866671304) (lf 101166210482214) (lf 123159866671304) (lf 123159866671304)) (lf 3440961)) (node (node (lf 29138736029701) (lf 125352782102580) (lf 29138736029701) (lf 29138736029701)) (node (lf 105565935550638) (lf 738672804676943880) (lf 105565935550638) (lf 105565935550638)) (lf 107598678076773038304280612) (lf 3506553)) (node (node (lf 6375858207) (lf 981894675970048072) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278150) (lf 999917870841004040) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1958063) (lf 1008906381149601846)) (node (node (lf 1035927981531652230) (lf 125352782266468) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1513262256791027728) (lf 891813891356016662) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3326211) (lf 8456142872)))) (node (node (node (node (lf 548883) (lf 126450683002904) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 134706147213320) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 6494001599448057430048) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260687)) (node (node (lf 1433745) (lf 981884780365135924) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 134702926594110) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701855) (lf 7305793455477668479024) (lf 69825498701855) (lf 69825498701855)) (lf 3244369)) (node (node (lf 18143619768341) (lf 100064014549046) (lf 18143619768341) (lf 18143619768341)) (node (lf 869298094524989600) (lf 972865486348091400) (lf 869298094524989600) (lf 869298094524989600)) (lf 128108608643271) (lf 94567060045848)) (node (node (lf 12953329809) (lf 1026937269984608340) (lf 12953329809) (lf 12953329809)) (node (lf 99135754527527676485877828) (lf 8191075026037589147668) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2023651) (lf 109960223506504))) (node (node (node (lf 872488965) (lf 981879282806980652) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 134700107169812) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777753) (lf 8191327234213792120864) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 5435957261) (lf 1008916274136809524) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 1103512763877933126) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690051105) (lf 999907981276201030) (lf 53332690051105) (lf 53332690051105)) (lf 3539291)) (node (node (lf 14698111123) (lf 8265096213702441074752) (lf 14698111123) (lf 14698111123)) (node (lf 55531042021381) (lf 972868784883023880) (lf 55531042021381) (lf 55531042021381)) (lf 66527500755045) (lf 864785690750451723)) (node (node (lf 15235080355) (lf 116556689244244) (lf 15235080355) (lf 15235080355)) (node (lf 1663171) (lf 999900282278887444) (lf 1663171) (lf 1663171)) (lf 8121147479) (lf 123153356161035))) (node (node (node (lf 188423) (lf 864785694911365164) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 1103490771094913056) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865689) (lf 7969885242734605287460) (lf 66526426865689) (lf 66526426865689)) (lf 3522869)) (node (node (lf 10134659219) (lf 8456421428) (lf 10134659219) (lf 10134659219)) (node (lf 172626681348122) (lf 738671705165299720) (lf 172626681348122) (lf 172626681348122)) (node (lf 15504023779) (lf 999906875724660804) (lf 15504023779) (lf 15504023779)) (lf 3285391)) (node (node (lf 103364428988556) (lf 1008911878103760960) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412670170696942895236) (lf 122058139484168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15973761194) (lf 123151745187847)) (node (node (lf 1026915284114751620) (lf 1026940570264436826) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 7305631311597431685142) (lf 7449731143) (lf 7449731143)) (lf 1999036) (lf 1026915279751708696))) (node (node (node (lf 1663115) (lf 94566456410156) (lf 1663115) (lf 1663115)) (node (lf 4362477613) (lf 134702523793446) (lf 4362477613) (lf 4362477613)) (node (lf 12765570287955625001034) (lf 1071957877524906022) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195205)) (node (node (lf 10182981044251920580612) (lf 7379562420672666271798) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015575691422) (lf 882787994900283400) (lf 105015575691422) (lf 105015575691422)) (lf 128108474425541) (lf 3375485)) (node (node (lf 14966595743) (lf 109959216545864) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964805) (lf 7305577262904345001996) (lf 48933166964805) (lf 48933166964805)) (lf 1949928) (lf 900825487650652224)) (node (node (lf 3288653833) (lf 134700106678280) (lf 3288653833) (lf 3288653833)) (node (lf 6107619411) (lf 1044936278686892054) (lf 6107619411) (lf 6107619411)) (lf 3547567) (lf 105561169854488)))) (node (node (node (node (lf 1204357) (lf 119855223881752) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 134702523580428) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109380) (lf 8191102054232423186464) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227925)) (node (node (lf 1695883) (lf 900825483422728244) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 134704671424600) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825364418591) (lf 8560181059691454447664) (lf 69825364418591) (lf 69825364418591)) (lf 3391829)) (node (node (lf 48930482233367) (lf 1008906380545622070) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 765702099425329160) (lf 5033746499) (lf 5033746499)) (lf 135805324288199) (lf 100064618266648)) (node (node (lf 1008911880453079184) (lf 8265123246295321624660) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147973) (lf 7305658332095684329492) (lf 128106595147973) (lf 128106595147973)) (lf 1859763) (lf 116557293273172))) (node (node (node (lf 1409392645) (lf 94566456131628) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 134702523662358) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106603545) (lf 828759099465662500) (lf 48934106603545) (lf 48934106603545)) (lf 3260711)) (node (node (lf 3288604689) (lf 109959619084340) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 693631310173929480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738600517712) (lf 118759604551760) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440993)) (node (node (lf 10805797005) (lf 981890277923536960) (lf 10805797005) (lf 10805797005)) (node (lf 13490495683) (lf 972870983906312200) (lf 13490495683) (lf 13490495683)) (lf 7047274569) (lf 94566053412871)) (node (node (lf 1351717) (lf 1026943867054456918) (lf 1351717) (lf 1351717)) (node (lf 1654924) (lf 882786896194338836) (lf 1654924) (lf 1654924)) (lf 8523800631) (lf 125352379449355))) (node (node (node (lf 1368199) (lf 900814491527741484) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 1103473179177041956) (lf 11879702699) (lf 11879702699)) (node (lf 66526426767385) (lf 828759099599880230) (lf 66526426767385) (lf 66526426767385)) (lf 3359035)) (node (node (lf 10403111059) (lf 119854821228596) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 882786895388639240) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1044943972181082182) (lf 1892579) (lf 1892579)) (lf 3391859)) (node (node (lf 2214846487) (lf 1035933475868033088) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 972885277557686280) (lf 56630687883331) (lf 56630687883331)) (lf 200118431940652) (lf 125353386082356)) (node (node (lf 1368103) (lf 8486529217773582450784) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 7305658333195195957270) (lf 16040714443) (lf 16040714443)) (lf 1720444884563509310) (lf 109955995041816))) (node (node (node (lf 11611021453) (lf 981879285223211052) (lf 11611021453) (lf 11611021453)) (node (lf 11879702701) (lf 1103503965637296166) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 7969885243834116915238) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 1237015) (lf 8412580088802280210486) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 999881586956746760) (lf 175926223028256) (lf 175926223028256)) (lf 1099004218327990436) (lf 3473789)) (node (node (lf 12819095703) (lf 981894678385999944) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 828753600296828940) (lf 44535120453641) (lf 44535120453641)) (lf 1900720) (lf 1026926274868150283)) (node (node (lf 7046733833) (lf 134701180551176) (lf 7046733833) (lf 7046733833)) (node (lf 14295916691) (lf 891795194960723990) (lf 14295916691) (lf 14295916691)) (lf 3227913) (lf 1026930672914726936)))) (node (node (node (node (lf 1335431) (lf 1035953265466703896) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 1103500665357533196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232775721031) (lf 972878685319921696) (lf 52232775721031) (lf 52232775721031)) (lf 3277079)) (node (node (lf 1433759) (lf 1008911876090232884) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 1103490773510832196) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269373646) (lf 972881985465417790) (lf 123160269373646) (lf 123160269373646)) (lf 3539285)) (node (node (lf 48929945329673) (lf 7822320312737077985344) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 90165322481672) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 9060401176)) (node (node (lf 6644097059) (lf 8412724220483030745172) (lf 6644097059) (lf 6644097059)) (node (lf 118760746303684) (lf 828759098391920660) (lf 118760746303684) (lf 118760746303684)) (lf 958565) (lf 9060679766))) (node (node (node (lf 10000375941) (lf 819749698234925100) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580074636) (lf 134700241387542) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526426882121) (lf 7969786163542802956324) (lf 66526426882121) (lf 66526426882121)) (lf 3391789)) (node (node (lf 11879456909) (lf 1026937269984591924) (lf 11879456909) (lf 11879456909)) (node (lf 12886417590) (lf 765688905285599240) (lf 12886417590) (lf 12886417590)) (node (lf 15101313240) (lf 1071984267011932264) (lf 15101313240) (lf 15101313240)) (lf 3391845)) (node (node (lf 12684845197) (lf 105561572687936) (lf 12684845197) (lf 12684845197)) (node (lf 14295834821) (lf 972874282441244680) (lf 14295834821) (lf 14295834821)) (lf 8121032777) (lf 105562176487476)) (node (node (lf 6778363941) (lf 125352782102614) (lf 6778363941) (lf 6778363941)) (node (lf 5436465227) (lf 8191246162823429537812) (lf 5436465227) (lf 5436465227)) (lf 16577781943) (lf 126452897923174))) (node (node (node (lf 1138699) (lf 8265096202707324796972) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 1103486373316771876) (lf 11745452199) (lf 11745452199)) (node (lf 123159866671304) (lf 855785095410728998) (lf 123159866671304) (lf 123159866671304)) (lf 3522875)) (node (node (lf 7748434236364146507923) (lf 123153356161076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 972858889278226440) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 1044953867785797712) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 4228112411) (lf 8412670170690432434248) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1044943972181000200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1648386740299874350) (lf 8456142859)) (node (node (lf 100617059360931) (lf 1035951068054077536) (lf 100617059360931) (lf 100617059360931)) (node (lf 12396644407632502259728) (lf 792716003158392854) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195139) (lf 123151745187864))) (node (node (node (lf 1155205) (lf 1008900882987483180) (lf 1155205) (lf 1155205)) (node (lf 12953460881) (lf 1103490771766001706) (lf 12953460881) (lf 12953460881)) (node (lf 120410617757850) (lf 999890383050244134) (lf 120410617757850) (lf 120410617757850)) (lf 3457353)) (node (node (lf 84022336846697872777953286) (lf 900819986804178998) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691389089) (lf 738678302235164680) (lf 106115691389089) (lf 106115691389089)) (lf 57731273252903) (lf 3383707)) (node (node (lf 53330676293657) (lf 8486529204579442917448) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933703852101) (lf 7305586274501646270484) (lf 48933703852101) (lf 48933703852101)) (lf 811091) (lf 105562445381696)) (node (node (lf 1333122667527847944) (lf 16443179016) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 48933972369429) (lf 828753601236353050) (lf 48933972369429) (lf 48933972369429)) (lf 3195149) (lf 1008922871206674456))))) (node (node (node (node (node (lf 548869) (lf 119852807929880) (lf 548869) (lf 548869)) (node (lf 11745468587) (lf 134704670638088) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632852) (lf 828752502127362080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162383)) (node (node (lf 1187979) (lf 94566456688684) (lf 1187979) (lf 1187979)) (node (lf 450611) (lf 1103500667773452336) (lf 450611) (lf 450611)) (node (lf 53332690034775) (lf 855785096081817648) (lf 53332690034775) (lf 53332690034775)) (lf 3342667)) (node (node (lf 86871553228934) (lf 8043735279319965663286) (lf 86871553228934) (lf 86871553228934)) (node (lf 869299194305118384) (lf 891800691847462920) (lf 869299194305118384) (lf 869299194305118384)) (lf 108203214782563847118798918) (lf 9059893259)) (node (node (lf 12953329823) (lf 109959619477576) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852041) (lf 828750302298767380) (lf 48933703852041) (lf 48933703852041)) (lf 2007267) (lf 1008916276754251848))) (node (node (node (lf 1597587) (lf 900814488306352172) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 1103469879568367636) (lf 103915728511147) (lf 103915728511147)) (node (lf 65426780905495) (lf 7969885240535582031904) (lf 65426780905495) (lf 65426780905495)) (lf 3326235)) (node (node (lf 1140957193) (lf 954873077803057204) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 134703462613062) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610177917086) (lf 909835988728627270) (lf 122610177917086) (lf 122610177917086)) (lf 3359067)) (node (node (lf 10404368998033136959498) (lf 900825487046672448) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 101166210138120) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902) (lf 9329115160)) (node (node (lf 15235063971) (lf 1026937271729553492) (lf 15235063971) (lf 15235063971)) (node (lf 1486230763019452426) (lf 909828289731313684) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2023543) (lf 1026943869403299936))) (node (node (node (lf 13221798021) (lf 8265006130714777223212) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 1103472079396962336) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332377) (lf 1071957877390688292) (lf 53332287332377) (lf 53332287332377)) (lf 3424565)) (node (node (lf 1812127763) (lf 125351037157428) (lf 1812127763) (lf 1812127763)) (node (lf 172627486720042) (lf 1044912086343319560) (lf 172627486720042) (lf 172627486720042)) (node (lf 6913040483) (lf 7969885260326791331908) (lf 6913040483) (lf 6913040483)) (lf 3457383)) (node (node (lf 87971266199692) (lf 8412724209487914467392) (lf 87971266199692) (lf 87971266199692)) (node (lf 14295801989) (lf 111063023042568) (lf 14295801989) (lf 14295801989)) (lf 128108541542600) (lf 9060401204)) (node (node (lf 125905692565667) (lf 1008926171352268890) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 1071938082557263892) (lf 6375989323) (lf 6375989323)) (lf 893021) (lf 954857684640038936))) (node (node (node (lf 1155211) (lf 1008900880974135340) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 1103503965503078436) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 972878685722574886) (lf 1794139) (lf 1794139)) (lf 3522881)) (node (node (lf 46732801155093) (lf 126451891093556) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565935550622) (lf 747680004065902600) (lf 105565935550622) (lf 105565935550622)) (lf 107598678058756990325784612) (lf 3539321)) (node (node (lf 10805829787) (lf 1008916274136924232) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 1044953867785797640) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040911023) (lf 1035927978913873974)) (node (node (lf 3288653861) (lf 126452293894246) (lf 3288653861) (lf 3288653861)) (node (lf 1728595) (lf 101165136740374) (lf 1728595) (lf 1728595)) (lf 3350935) (lf 900825483422728216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053768216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1103469879031496716) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530389) (lf 828753601639006240) (lf 119311307530389) (lf 119311307530389)) (lf 3293455)) (node (node (lf 1695889) (lf 1008906378532012084) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 134703329247300) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451415) (lf 882802289357127728) (lf 69825364451415) (lf 69825364451415)) (lf 3293521)) (node (node (lf 13745439023113) (lf 8265123229802647207990) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 999887084514967560) (lf 1597507) (lf 1597507)) (lf 128108608643239) (lf 9060122648)) (node (node (lf 15100813457) (lf 1035944469373567060) (lf 15100813457) (lf 15100813457)) (node (lf 99135754527523827993837576) (lf 828752501322055700) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 2023635) (lf 116557292945492))) (node (node (node (lf 1409359877) (lf 1008900880973856812) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 1103472078725873686) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348821) (lf 828753601907441700) (lf 53332287348821) (lf 53332287348821)) (lf 3277089)) (node (node (lf 2214731785) (lf 1026930672914726964) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 134704670638160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018385) (lf 1044943977549987910) (lf 53332690018385) (lf 53332690018385)) (lf 3211615)) (node (node (lf 120407194820755) (lf 8412670166292385923136) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953868501719538221060) (lf 999890383049900040) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7047274597) (lf 981879282806915079)) (node (node (lf 12013887651) (lf 1026940568519524438) (lf 12013887651) (lf 12013887651)) (node (lf 1794251) (lf 1044936278552674324) (lf 1794251) (lf 1794251)) (lf 8121147447) (lf 123154363039840))) (node (node (node (lf 319495) (lf 7822320301741961707564) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 134700912476192) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 972867685371740196) (lf 66526963769417) (lf 66526963769417)) (lf 3359031)) (node (node (lf 10403094675) (lf 1008926169741606964) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 747678904554258440) (lf 12953559213) (lf 12953559213)) (node (lf 1876195) (lf 1044942872669454404) (lf 1876195) (lf 1876195)) (lf 3309935)) (node (node (lf 103364831641740) (lf 1026926276210622528) (lf 103364831641740) (lf 103364831641740)) (node (lf 47833655337027) (lf 127555697704968) (lf 47833655337027) (lf 47833655337027)) (lf 15973564586) (lf 123154362794036)) (node (node (lf 125355399856260) (lf 1035947769116541018) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 7969714098252183502870) (lf 7449862223) (lf 7449862223)) (lf 69826438225983) (lf 94566053412888))) (node (node (node (lf 1155085) (lf 8265123224305089069100) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 1103489671985922086) (lf 35737416605713) (lf 35737416605713)) (node (lf 12765570287955625000986) (lf 7305793449980110340134) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227973)) (node (node (lf 14295408787) (lf 7822284278442500816950) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 891795194289242120) (lf 1581121) (lf 1581121)) (lf 128108474179749) (lf 3391869)) (node (node (lf 10671579287) (lf 109959619199048) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 666609716033650700) (lf 40136939708425) (lf 40136939708425)) (lf 15973810352) (lf 105562176667712)) (node (node (lf 7046832167) (lf 134700240912392) (lf 7046832167) (lf 7046832167)) (node (lf 5839151123) (lf 7305766419586253045782) (lf 5839151123) (lf 5839151123)) (lf 3383707) (lf 954873077803057176)))) (node (node (node (node (lf 1335429) (lf 1026943867054456856) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 1103489670241091596) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098997070630109332) (lf 828759099197227040) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162391)) (node (node (lf 1302663) (lf 954868679756480564) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 134705074077790) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 105784551419033653416149022) (lf 972874282441506864) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424597)) (node (node (lf 48929945346057) (lf 1026920779055136822) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570617411) (lf 792723697592205320) (lf 5570617411) (lf 5570617411)) (lf 128108608413863) (lf 105562176487448)) (node (node (lf 2617548835) (lf 8412697198885266473044) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906183) (lf 747678907372978196) (lf 128107668906183) (lf 128107668906183)) (lf 1728691) (lf 119855827861590))) (node (node (node (lf 4630618117) (lf 7084369473998944649260) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580123812) (lf 1103486372377247766) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53332287348809) (lf 7010555471708161441828) (lf 53332287348809) (lf 53332287348809)) (lf 3309863)) (node (node (lf 5436088337) (lf 116554004594740) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 720652908340805640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600517664) (lf 127555697705040) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490145)) (node (node (lf 12684894363) (lf 1026926274868330560) (lf 12684894363) (lf 12684894363)) (node (lf 14295802051) (lf 101166881308680) (lf 14295802051) (lf 14295802051)) (lf 66527500738633) (lf 94566053412875)) (node (node (lf 3557072931) (lf 123153356161110) (lf 3557072931) (lf 3557072931)) (node (lf 13557596300) (lf 7453376399873705295892) (lf 13557596300) (lf 13557596300)) (lf 7986798679) (lf 125353386295396))) (node (node (node (lf 1630343) (lf 900814491930394668) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 1103475378200330276) (lf 11879702695) (lf 11879702695)) (node (lf 103971162662587912732344344) (lf 7305703377987562766374) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3391803)) (node (node (lf 12013723795) (lf 119855223881780) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 891794094777597960) (lf 4362592311) (lf 4362592311)) (node (lf 15504007331) (lf 8191327255104513048646) (lf 15504007331) (lf 15504007331)) (lf 3506547)) (node (node (lf 4228128799) (lf 105561572966464) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 108857020432392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1957999) (lf 9060679732)) (node (node (lf 3691372583) (lf 1026943868396666976) (lf 3691372583) (lf 3691372583)) (node (lf 14966972615) (lf 747680006884605974) (lf 14966972615) (lf 14966972615)) (lf 1720444884026638398) (lf 116553870114840))) (node (node (node (lf 1187981) (lf 8412724198492798189612) (lf 1187981) (lf 1187981)) (node (lf 12953460911) (lf 1103509463195516966) (lf 12953460911) (lf 12953460911)) (node (lf 122060489244874) (lf 8191246172719034187814) (lf 122060489244874) (lf 122060489244874)) (lf 3227975)) (node (node (lf 30238247673875) (lf 8486367065097252634678) (lf 30238247673875) (lf 30238247673875)) (node (lf 175926222913568) (lf 1044917583901540360) (lf 175926222913568) (lf 175926222913568)) (lf 1099005867796758692) (lf 3506557)) (node (node (lf 14966579351) (lf 8412724213885960978504) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 7010555458514021908492) (lf 57730333745223) (lf 57730333745223)) (lf 974947) (lf 1035933476472012864)) (node (node (lf 7046832137) (lf 134701314785288) (lf 7046832137) (lf 7046832137)) (node (lf 14698569875) (lf 7969885235038023893014) (lf 14698569875) (lf 14698569875)) (lf 3260681) (lf 109959216431128)))) (node (node (node (node (lf 1597575) (lf 125352379449368) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292772) (lf 1103503963892465676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232775720983) (lf 999900283084193824) (lf 52232775720983) (lf 52232775720983)) (lf 3522841)) (node (node (lf 1695903) (lf 1026926274868150324) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 134703328395332) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 999903583229689918) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359063)) (node (node (lf 48930482233353) (lf 900825484362317888) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 972867685371379720) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394310) (lf 123154362794008)) (node (node (lf 3422904355) (lf 1008922872817385556) (lf 3422904355) (lf 3422904355)) (node (lf 127556839325892) (lf 7305703368091958116372) (lf 127556839325892) (lf 127556839325892)) (lf 958549) (lf 9060728918))) (node (node (node (lf 11074117765) (lf 819749698637578284) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 1103500666028621846) (lf 1433647) (lf 1433647)) (node (lf 48934106505241) (lf 891813892295540772) (lf 48934106505241) (lf 48934106505241)) (lf 3457325)) (node (node (lf 11879587985) (lf 116556286296116) (lf 11879587985) (lf 11879587985)) (node (lf 1515702) (lf 792710503452475400) (lf 1515702) (lf 1515702)) (node (lf 15101313184) (lf 7305793463174249873470) (lf 15101313184) (lf 15101313184)) (lf 3424613)) (node (node (lf 10805747853) (lf 8265123235300205346880) (lf 10805747853) (lf 10805747853)) (node (lf 15369576645) (lf 999895880608120840) (lf 15369576645) (lf 15369576645)) (lf 15638257893) (lf 105557411659787)) (node (node (lf 3557072901) (lf 126451891093590) (lf 3557072901) (lf 3557072901)) (node (lf 5436465223) (lf 8560181044298291658772) (lf 5436465223) (lf 5436465223)) (lf 13872496543863466164312) (lf 9060728952))) (node (node (node (lf 106507) (lf 8412670155297269645356) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 1103489671851704356) (lf 12819226795) (lf 12819226795)) (node (lf 15034163412) (lf 882806693175001126) (lf 15034163412) (lf 15034163412)) (lf 3350935)) (node (node (lf 1220629) (lf 123153758814260) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 999880487445102600) (lf 4228309039) (lf 4228309039)) (node (lf 57731139018789) (lf 8560289168072744091736) (lf 57731139018789) (lf 57731139018789)) (lf 3424633)) (node (node (lf 6375596059) (lf 8486457146985404858440) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 118753162035208) (lf 927851487757353094) (lf 927851487757353094)) (lf 13503584176538181550126) (lf 864791193073483830)) (node (node (lf 127005875298467) (lf 123153759010912) (lf 127005875298467) (lf 127005875298467)) (node (lf 1513254010252492816) (lf 8191147084731138834454) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3219847) (lf 125351036878872))) (node (node (node (lf 1417357) (lf 1026915281094344748) (lf 1417357) (lf 1417357)) (node (lf 864788446912544912) (lf 134701583564842) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321755) (lf 8191327237512327004198) (lf 6510321755) (lf 6510321755)) (lf 3490121)) (node (node (lf 84023517438318590189256710) (lf 8265042165009354391606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691323553) (lf 747685501624123400) (lf 106115691323553) (lf 106115691323553)) (lf 61029808365639) (lf 3408255)) (node (node (lf 10625612834976808763408) (lf 1026930674257133640) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 44535120437257) (lf 675621313334919188) (lf 44535120437257) (lf 44535120437257)) (lf 811059) (lf 105562176995392)) (node (node (lf 1333122667527831560) (lf 134702925594632) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 51133264076821) (lf 828759098794573850) (lf 51133264076821) (lf 51133264076821)) (lf 3244301) (lf 1026937269984591896))))))
set_option maxRecDepth 524288 in
private def p21402 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155632f85548d23197c34846718cbe19c2359c6b30d9d1ac636686b08d4b1b34352462f8d9a18ba2eec6eb0bb919b6375866c8b931be42e446ef8dee172236bc6ef0b911b4e37a85c88d931bcc2e445838dae160a2f2c6d30b0515563648554801f179400745dd8bba003a2ecc5d9001d359e063804d1acd35e62d08d789a4701ac69144f38b4613ca0f0c05503c1078e02a81e283cb01540f2420b80d6082a67ec06b19f9105e2d2841686c3015c1b0410780a6041a27bc5a309ed13d62d184f48837169420d44158b4a105220cc5a508310d8e02b836286cb015c1b24d178642345a6ffc11f030137f626c802a8c7f1b4431f4dfb8d120f821b3c05706cd37e60b684a69bef12ec6fac16d0949219624588648d0f197c3434df38186043407e4df189660f726f7c16901451836045808f094d021630680849bdb145c2b64dd78ce617c22f3c04b00ca179c6eb4deb80ce01b41da4de98b3633d26f3c68907c51a0e37586829bcb01ac12a80a29bc709ec0514641810a190407f4de180de0ed26efc37f07b937761ed84a68c0f021430386e90d12376e1ba83de8c1f021430786b30d9e157a6ecc2570ae1375e1de804b062a0dd41ac4d49810a35243034dd58c2201c26e9c41308c93746025811301fd373e25884a09b9b17d43464dcb8c0e021236ac6f10daa160a6e4c2790615371e01680709b8b012c019838300b5370e25883e29acb003c0428d650bb937060668dbe8213014c0844dbf80a605dc0834db780a603346db466f8db219ba6dec017039e36ee0d182389b73014c6dbc169020d184630880849b6b00fc1158db383460722304c6090109128604283e30942181a6d8c25b0ad936be6c782f69b5b02f413f4dab8c5a05fa6d4c279047136660898d98820b014c0ba81049b4f012c053807100b636962fa85fe9b47121c4ec4d6380aa358a6d0c07f047507e60fc86390dc535fe2cd8d7e9b3f09b417b4d9d85b20bca6cdc6ff0caf1bc432b4d99809602bc0aa817f01fa186c3164d9787c6365602f80711b271a4432f86049b2302f4118827e9b1f1b7c3324d8d85b218ea6c5c03f02993626254849c9b0f17046c2c5c90dba1bc437746398da218e26c1c053019a04222e1c59b07d6113424085c28bd717ac34d4d6384ae358a6c0c6b5096d35fe2d485c08d531bc43544d7d84ce15c236fc6e10dbd1c0e30780848d471a8c35c87028d2b1bc434a46618b420a1414a46558cc219526bdc5b3091617526bcc285052535de0b882ec9aeb14b467d4d6d850e0b8416446fb8dfa1bec6a6463b8b420a146b64635809e183431a80850ab2076a102c205010a359431d4d738332140c0ed46338db218ca154c1750552042a6b8c62d0beb1b642fa410b80a6042a6b7c04d010a19040804d6d852606b41644d6b8dfa195267fc5a10526352c2e045fd8dd617f233dc5830b9233fc36945ef8bde1752186c1910619184630386e90bf5179e33d80850bce1842305c60b010919de36c86768bc7178c042461b8db2186a320c61b0db2182a2f1c60d1a3603f2139c2730bc6190230bc6e90c2d176e02685da8c471b343114d69838226d26b3c15b01f9188637586208ce71ba43394d658dd618222f0c6290301177e045827e8bb7031c04286070c12182c2ed85df0bc218a4310861b0302049c24380fe8c3b187436686348c6f185c37485f08c2718ac0e9c6eb0c25072e2f18636802f072c00b81d2826301a406a81309ac706840f04d61882603ca6afc485097d35762d485d31ab733c42df4d5980ae0c6c1b145ef8df617bc376c6ed0b91355e03481309a7b0f5c2534cf58b5233d2173c52b0ad90b96173809d05c9194e2d2833d082917b62f68652835b34f432a41ab835606b42cc45c3880e1a6c2e185eb8bd61b926aac2d11aa716942e64d5180ee0ee26a7c5ab0a6216fa6a6c5a90ba934c669886549a971b74322c6f10c8917a636f85e90cca0bca6a4c5db0d120f7a6a3c5b71a8b0d4c21441a7834e00aa330c5ef0cc1350e2da85d49a830bd415286610c9f1bf432746478c8e0bd42f486649a7f1bec69ec6fd0c8534662e48d190c8d34ee2cd85c29a7303ec15246978dc21a5a69bc35300b22d1269ac6930d4f1bf43534d338d4e34c637e86da9a5f02fc13f4d2d8322130a695c4290d261a7e37e869e9a531b843234d2784fa09dc0514d258b0e340a691c25f041534861d783b28d6b1b7c37086b489e3168c2784d1f8b3e10c41f484049a1b0f5c686437786ee2d7c1b98b5886ef0e145b1837716ad34761eb8177093d2d7616785cc870b0e141b88b5c86bf015c1af4001800e001400083bf06e210841ab80ff0cf2346e366861c8a1b143428a85989a331b8437941a7834a069c2cc4d1780ae0f441af4d0986e2342268ac56d0aea096c689c3db0145344606983f89a1f2f245c18421177934360b6849e9a170ef41f04d09877e001c000841d095e0d5c1ee867309431ba4344449d8942027c24e4d0785a61732682c5891a070b442e64d0188da17243538cff8dfa1bb267ec1a9041533ee2cd85c109ca33e636e86bd8de21af267bc47f08dd33d62e08cf38ba633c636d8cef8dfa1bea676c59b0b5a11042e14ceb8b3614f422785c499d3166c2d785c299cf0fcc1fa802a99cb166c2e1857b0525338e14382d7058d338623f848707da11b22dfc59b0b7d) (ReplayFast.packedGroup 6 0x14c5818f379e6e044c08c8b7a9e6f2e1c0878bca9e6b006c00880f297cf043c5f34f33969a2fac0898c1e9e63025c04482d103293cbe0298af5161e043456f4f2d812e022468181949e57199c3824f2385a601fc11e4ea385a63a8a3aac05700aa0dec0f88c728e673c8c390472b8eaa1cac0dd81c10e653ca677086609e4f1c8c38c83530e393c960f681e918693c8e02b8055099a1492790c011003a073a74ec0e71d393c7e2fb867906ea0d5c003805a9a83056c0ae8d409e3b05bc0834f1b87b20d8278cc15b018e040278bce6b0b891d560de81bb0ea9008e02a81e30046028a78ac6dd0d7a138a772c5790af63b92789c5a90b7d3c461d783b68a8313342a04f0f88fe1224236423985a601fc11c4f0d8aa606f4111c26d04453bc62d08ef09e172c9c62f836f18c13c260ec8c6a8a8315042784f07837a13aa782c2490d713c0e07d8bea9e03037c0a345838b061a6c2024eff8aae174a77ec6dd0c8a198277dc2951df319343738d3a9def197c3244da9859e36a2775c2d100ce01a47754ef58b360b8467a4b77842a083c5bb4ef386061732778cd191af13bbe2d185cc9ddb1b7461bc6451af12dce5b98211186d3bae0c8814a9dd3111c69cc3eb080d16ee2dd8d389dcf0fa421a84069dcb101c771c2951dc3193434e4edf8476004e0098023039d36a6033806b1b513b6e2d78eda9dbb17b41524ed58c9a3b5276dc2a51a7617b62f686e69b4b00b402d8da50d993b662d7828705ae350276bce9308093b5637385c09da709740d481e29b8b371431b80fc9da3095c766457d8aee15f42144ecf835e06c42cc4ecd8342078a2ecc04f032e1762721c31b1c853b2e05f830504fd3b26281835a8c83031c3204ec780ca0f1c35c4ec583ee31aa761c24f02ca182a61dc0b1016630ea760c5b10ba53afe05f816b01453af605f8ebb82da028a75cc3d906c93ade12a82251d6b068c1054355818e056c02686090c1635bc2ee863306aa076a37dc6fb0db5375e6eb83569d6711ac1d24eb1808603ca757c25904fd3ab66e683de9c0700ec7014641809a1902755c4ef039d3aa603c82389d2b0f4474a4ea79a521992752c2e119d233c42ea4ea380fe053a750c25905d93a7e26384e49d3b0fa421784069d370cf420d4e9987e2194a74bc3f108293a5619083609d271a6c3774e9188fe12da747c3f1082d3a361f884189d170b641654e898a8a13c268ac0bf097a05b468a4e8785060b741524e85875e11f2741c34509e93a0632c8d290cc139fe267854a9cfb06441844e7b875e11da238c48908e139e634d86e51a7539de2d48d3a9ceb1b7469d4e7381e21062268c4d309a200aa738c327077139be1f884769bc709d46f14e5989023962736ce69097d39ae6c782f49cd3063c0c480a29ccf05ec25f4e6585aa0bd2731c4cf09e539866c285be9cbf09e42b842cd850a0b3272ecd851a75396e36f8d3a9cb30fac2394d7784be35da1e4c06507921ae272bc0670176028a72ac0150391394e18d839306bd394602181ce9c9f168c0e74e4d89aa152a725c03306de0d646ebcdd700b539260b0829f01f938b6056803700e137f60ba81068a33136c6fe40d3804e034406983670a32146c2cc4325805a38b2191c32506461662723c2d304fd391612c80bf05fe09fa659c3eb08d9329e1e183bf1966329c2888e43872a0d82720c3c10d7138fe18085cc9c7b00b41bf8e309c770e1c71cc05b1c6f17e434883e29c6b00b40394e3384b609fa6f7c0531bdd38c637a805a9c5f131c2744e2d8bf601ca715c2330b99344e0bc8d129c530c441ab4e278ac6028a712c1811c4701cc2fe862a9c430f5c1b34d1384ce344a70fc3d706c9387626785509c37074c0764e199ae2060270bc31b1c2b0f5c1af4e138bfe01ca708c285058d383e0bd81469c1b0a4c322866305e5382e25981809c1314441b3461d8c3a076a703c47d094d08d611a85cc9c0b0c6c1af43e59b9a0f922f0c6b90bc1380e20080ec8abb1acc2ae4e0186360d9a6f9c01d0391377e14d82e29bb70f6418d83609bab02c41c38d729ba30c6c1ca834c9b9713bc1a64dc786360d326e1c5c90cce0bd26d3c15f0d7135ce1e183de8dfb193c32146f98282173237bc0cd020d1bd62f985fd00e51bce1b48462856f050c2e642af855e164415b45db82be176a378c05f1ba918d612886348dd702e46ed45e7878a179a374c0b31bbd1b861e08dc28db301446b946d780be369a1bbc52b06ed1b460aa8df28d9f05546e846cd80be371a365c04303910e161c3838480b7012c02d44e78b3a139a274c59d09d1049e030812686b301441ac407180be01c21d3c065074d0d5e028835686bb01441ae435b80a20d6a0edc04f03b50406026810081ff013407f40fd809a03f21d2c065074901ce02f8072852f168414b42958b420a5214cc5a1053110262cf8408881b167c206440b8b3e102a203c59f080d0a4e2d082928b83166c2e045c58b361712202c59f080913ae2ce84ea89c7167427144e58b3a1392362c6e10d89194637086508d7f1b8435f46c78de21b5a31ec6f10c79185636c86148d731ba46e545d98dd21762340c6e90d9519a637486808ccf19a4333465d8cd21972326c6690c99187e334861e8d6f1ae435b469b8d721a6a33fc6b90cfd1b0636886c68cfb1b4433e465f8da21b022f2c6fd0bc9)) (q (ReplayFast.packedGroup 6 0x332a1c0caa7053b0dfc54e414186f2050214bc05706ee2d9a0a0c37506f63372064cacd0702032414e8297157a05042614b159dee13aa55ec36906de0de42e68aa187062a821c0c0c9053a0a5c5668057003a067418b8abd07020e1c6628e5115c707a46254abd80ae2aa455e4adf84d207b462b4acd852e0a740648acd00ae280c55e4acd959a281c55e4acd86e22b32567c6fb1afd2b365028abd8df2130a4f5c057168a2d2c1b88b4886db015c5038a0306da2802385c0550486090459146bb81320074106820b0d762ae41078abc8d77084410c8b148707007c00885a50b460d3214bc0c9052e0e0c35d836b0e151ece35c8dfa8e173e342828b428e07006c00885a501e51aee14b8a051e7e2d221c5c4811a710e0e14b8057168a015c5018f3e852f10b414e805700aa014c1c5837f07060dbc6698c7317ea12ec61281130e4a1c742d685bf0dba1b6c322869f1efe07a414b870e8717032414e838b085a1c7439285ad0e1e15f677c86608a4f30841ba8c228a0b104c79a438b803600446b0805700a60e2c1ba8cc917e212ec7be438b999a2fcc25d811318450a76379829c86bb14fc1a6429d853a03241c5837506f60de41ae850519bd0e2e04d8097071612945b2435d86de0dd4665429d8a4e1eac02b829d06ba1e442248f6d16b2331c1bf8cd086bb1bcc14e809b012e015c1c58cd71ede105214ec5270f56032402b801d06ba104c1a283170f4e14dc1c58cd9053a2d621aec7ab00ae00743c884490afa0d7418b457d86d2374a282c055003a3e121c5c52707161eaa280c29f19810e2e21e879886bb2d640ce829d9ca207a414e431780ae015463a8f4918e50a766268387189506760ce8387071233620ceccd107163352064c19d0192015c56b852705390676064805715ae2ee41c4838706fe3d641b4805715ae014c5be8bbd177612ec5c4811300aa2e54392819d08c10a8636e8695081906761a2871d0e4216b42df86dd0db61af434f857d03d2139a064c0c906ea0dec5e280c906de0dd40ce8bb4853b016438f419d9f02309c5c840c995be149c1b480c91e86118c56e40c980aa2b3c0298ac915a601247c78acb02aa3e4c56d8f591eb60efc1b9836b016e03241a98423084e06740e5819b03b7017c0328ab307622b620e5c055159e09441218ae30ad62b420cdc155010a1c0c31781cb0335067602a8acf13d6065c0ce80cb159a1aec36d84ef09ce16fc3d9419b82aa076c14d80fb05820bbc0c240cb833a066c2f240c980aa2b3c0298ac913d60124385879d053a0a84127829f0c1635bc33b800d0192032c1ae85050a023e5a150c9eb19e90a7628182510c1619dc1ae800d06320c5c6b782a1053a3e5e2df8f958bca1b6a7c9c1151f23108438e4f8f89763e2656e837115b533d667a879e9eeb17ac2df45278952149c7ba8f890de62b727c4c4a91f123e3679a85a51e7d3e262938f89002200744fe8b190b9a0b4c0e447338e4a34ec6a785c50b4e1c8c29585370e653e262938f889c8f14c429b87b086030c0404c80891c8d19fe2e283910cfe1b927c4cbf7169228147c48b3b1f17173418082c29f1301540f38b2a9e7f173416882c28a4f1bcc2934ccf898e138a293cf3f06f20dbc667852717ee015400e8ccb1f0b3dcc728c4ef1ca13dce62781e918f5324e0f68c92999f149c5fb8f85199e337c79fcf751ee5337e1bc8f3f19bd333e7c283691ba63e241b78cce9f13015c66a4f8783da32527c2c36907160dec2318f738136025c02b84a519ad149e5fb8f730a4e0dec5e24f838c8a0a62293cf7300ae01545ca81f1177d148e293858d0a453dce5fb8f7300ae2ee27b9cbf706de2ed47b983451f023c845c84f8180aa07a45cb4f7386d20dbc5da8055172e372c0f48b909ea307b46444ca599520dbc6524dcb803e00446e54c2789de3c825fbcc271ee60dfc1c483871ea60da404d809700ae014c2318f5117ee2eec24f810f1d1e1c9438e871b0b8a120c2f58d1e984f3dcc1c38f5306d2015c6138f3108c62aa42e64f7f8b0215ec2144c2781be3dcc1c483871ea60da42318c270e4a1c742d685c50dba1b6c322869f0e1e0a542c084289efb044c6104f7b80ae014c5e6810f17113de62d485d09eef0ebc2a54f739ee63dd622784370f393d9e23a8f669ee7015c7a986f316b13dc603f83b89edf0fc424f4f6d86d2116a6a6c2d91a993dae02b805500a6163c2c985970a520ae43b34f69862a0e92320c15b0c813d9e04b801b1aad3d4e1b886f31ea53d9636e8f638c8a0a4a7b0c1c11af13bf677e85c49ebf070c2a984ea9ebb025c04481951e712d1e02f806515820ec45a34f5b80ae2b841b98ad695ef015c0298af706e62bba588c05716220dcc5834f078aa63c1a7acc0571eb20dd41bf8bb29eb3015c56b836b15a93ce60298f389eaf11fc2f74ca386ea0dfc6514f5586ea0dcc5b44f539e7e3d4602b8b6506ea335a613c05700a60dd45fb8113184d3d3e1f484049e9b120c2024e0d85063832725c3111c953d2e39e81c10ee5315e02b8055165230c661881f318ad3d2602b805506e20e1c5944f4783ce07a459e4f459dee0a4a7a1cf431e8a1e6422887829e8b10ec21f87869e871c7c38c84370e393d0602b805316ca2bd42108b5a9e7f026c04b84a49e7b2d2c08a8aea9e733cdc79c8ad300a63cee0868aea9e73) (q (ReplayFast.packedGroup 6 0x7c0eb80c900a61b2c575837517cd1b2e00f81d7021e2b2c36581d7003e043c4fe80df1e7203245a483bf0de23d7425d8b4d02c62d1c2e68055164e0264024801d02860b4c560820b015a01cc3918b308de31bc40eb801f01be064479c46f183ae007c06f8f391e62043c4fe85cc8d97075c00f810f13fa037c79c8035056e2b020ebc6cb00a62bac06486f103ae1b2c0648b4913d62d3425d8f5283af1b2c5a480c9077e007c0298aeb00922c0c3838155016e2b0c3aa861b0da2178402a81d7164d1d560298aeb02aa18b40c046cb81920dec1ba805700aa32946328cb703d2309c62045019a0e09fa1c0c1590301074e0b1842501fd032602b80c903a60e046518ca88703032402b81d300aa31841c081f1195d0e0602b81d3019201546308011003a07a47558c3e83a70e0406481d30a021d5461386ca8eab140402b80550eaa3e1c63c475587121d521c0c0c900ae074c1c08a4d856e0ee2280c36900ae14041c183808a0302642e682d31d95074e064801f00ae074c60d850118322b5c02b8a4d03b52b5e02b802f16e2029c709805700a62f3406180551822037c7bd802f06d218540f480ed03e230241fd8c291b9630841bf8c248a03074c064805500ae07b460841d38192015c02a805303a614040aa8bd503da2f6a280c0c900ae01542808b9118e51406064801f023202bc017836900ae0154029837f07122b0c0c0862d0c2a1b2c56b81ed17aa31bc2808c7895af015c0298c8d192a2f6c280cdcb01860fec07641d383a6015c2808a910b99140600f80df0132022428082fb15b52b0e2548ac28a030da400f80c90a020dfc1c481d315ae2b640618ae105de2b7a570c119015e00bc02b81551b3205fc14f862d03d232fc6618615189203b41fd8dca8a03032400f805700aa014c6548c7317ea030c56f82ef05f614046cc4adf81be02640448adb9d4609fa0e9c0c905a20b4c04c808904fe074c3654ad980a6015c51d85cc95af015c02a8a710b991b2e56f805718ae0be60f48c3883a700446f940c980ae007c5a281d30d962c1c0648b570952015c0298aef021a280c05b82f90b992b0e2588bf68de700d405480728d97015c5018f2d00ae1b2c5ac805315de12ec5ad816315ad1b2e02b805315de044438e41d3803e015c0298aef018601545948b4501921bcc5ac81110862130c3658ad916a2392430c81d300ae014c57780c3028603b401a8ac295b30c0c04c809705d11bce02b80c9003e014c57786f3021a03e45838ad780ae2d5c25d8b5b078201545948a030132012400e85cd02860b4c561820b00be00d4056807316661c8e78285fa8de7015c5ab80c909520154594805315de0264024801d0e0e1bcc25d8b5b02c60f04365814305a62b0c10580ad166609243d946f380ae2d5c06484a9168a007c58380b705f21b2e02b8a030b990be602b805315de055406180551652026404b8049030218b430d86d11c920a6c17c8b508603164c20c40c980ae0da47a1846316b1016602b8b0516160dac583401f86021bcc02c801f00ae03243658723160e1be456b4ad584861eca391c6cb0e462b5437c8b048e470dac36587230df22c2a565c057168a2d0c1b58b489593014c576836b15e1032630f80c88e473d6456d46cb803600442d280f313d9016602b805500b21c8c1bf86cb18e52ace68284188d971c8c1bf8059003e015c6548bb907022b8c00e82c316ba1b2a391c059003e0c04064805717662a74379861f0df2308230fc4851ccd14c629585310a6e1c8c39084cd09e1016602c80c9003e0dbc30f86f1884a1c7230fc05317c6014c51c8f3e8a0b0da429f80591e4d007e180801b0022358400f436d8cce0bca0e5c5c50f39007e00f80c90a0a0f2c1b68369070601540298adb06f62f145bf8b9702c6072c5b781db03da2e820edc099011238fc715827e83970da41c1802d014e072c5d08e3f00aa2e5c04c8089009209fc2b5820d178e094437841cb80aa07b45cb401f819214141e5836d06020da41ba837315c2007c1a281cb095211920e5c1db0396014c56481630132022402487b3016e02e45658ad1060a09fc090c2d31ddd007e282837506e60c040648053159210941e5801f15c2072c0298ac902c601240908acb016e0f843448ec70d722b6402f83b115650486216817b0e3a1e74090861f0dce171200fc01f00220da41a6850506ea032404b8089095212c45658d55032914161b483830192015c2828bb9164612a42588f2d17112c8e02b8ad707122efc5aa805316fa058c1e080b300922c8c3d94b6d8d220f825aac05500ae2e541218251173e15ac5e04b2380ae017c0328b6d07622eda282c50506012b360f48b8e86db0c041b6850517510db61b6830106ea1414569436d8602015c2828ba4862f16b469d43018192015400e830106da0c5c566829716462cf45af8b2d06d62d5472881e7163d2c8e2428369097a3d0a566c057090a014c5ab8b5915de12bc20f84bd0f310c5e02b8acd062e2c8c1c38b9183da3242591c05719260c5a566c05506f20dd463d81ed192d0be617c82e2957b281c2e6436d80ae0db455e8bbb070e2ee255ec37906ea2f0a1b6c0571f122b5a180c36d060227ae02b89eb157a0de41ba8cb4957b32ac1c38ca8852f015c0a08377052e0dc45b1436d86d2015c2e6838306da0e041ba836f06f2) (ReplayFast.packedGroup 6 0x2b8e1a083b895c339ac6744adf8a8a0cfc1cf4adb8dbe35fa56cc59b0b3e22fa56bc16701452b5636386dd1afd2b2e27e836e8e87007c3a14ac9888611144bf4ac797522e1c2588bac958b103477082988f03007c3c04ac388861114217896c958310e43fd4abf8346073a55ec4070b020a5255dc5a91cb92ae66c285c4912716a42d78892956f110c22288b2956b10e472e4aa1888a111c3f14a9f8b6a3a921c8c0b30721066e296819a8f3702cc78f475596ee2dca399c5331e111c860278ec28e3f02bc6ff40d387b2034a375c3c30dd5179e05985e68e1b120c74e470b89023ba2384c3cd1d911bc605680728dc3096475f447188fe11c236cc0ad1c791b5e05b86e08da3093436c46cd805a1b5a181c3bd060507fe0b981fe8d77035478e46b585ba350a33fc04d0da1143e05386cc8357143c0d5463784ba33f230cc06100c60b3229bc3d71ca508860e182208a63116425e4527832212fa28fc52f037a154c74f450584ae0792280c025002a073a25cc1e504ca376224fc5970569109e31b805a870b16dc2d685b313cd0dde2de84cd0a3d05060a08376833b05045b1838516cd05060a0819c87230e1c6f841cd834607321c1c3f108f10dbe2d48d5b0ba10c0e18983a485f3144478d422f986207b417c41ff87a611d425141db89b20eb42a541d7817e14020d5c58d0b0e164c0d5825703c5072e21a843b0882267a0cdc5ab098e3c542e0419983321e4421c878e8333111421987988203131c2968f950b8103260f68bde803f007c0cc805315e22bdc06481010336309c572419b80a6007c0cc836903ae032408083831f162ba402a81e715cd066600f80c900a60dd41b481010706075c0cc8f8b17b9066600f805301920dd402a81ed17ad04060298ac906de0dd45f9401f83ae032400f836f06ea04041b4822f00aa31c40f68f8b191d01660fd85c4803f04040cc801f033604341b484610b4a293402c419b8e4a04040cc842d0192007c06f836900ae0154298871d1e4e11842128427083216fc2c785930db614a46778557033504060cc842d003e0c9c08081db0a56072c08687250cfe072c00f819903ae076c08687250a5610b4064871d084e16fc36e86bd06d214ac1c183270a0a1c84783870d16ba0b0a0e5c19903b6007c08081cb03fe14ac193842d06060e4433e86e30e650c0e064849f039706640ed810106d210b4064801f184e072c017810f09720c0c35a87328973043c02a84bb0e3a109463e81e918a1072e1b481db033214ac0808327085a03241c8867d0dc612e425d8b61084a072a25cc3831e590d5624083eb08090c0e21680c30e3e119425c83fb0c32074a0ffc10f1615076e08083690332075c064801f00aa07fc0ed810f16c61184181835515fe13f43dd83451c8d0d561b4838300aa2cac27e8f2d09761e6c2128b6086070da41c1810f0b9a015c02a830309aa1492181c5bd16160c0c15e42978952118a0ffc01f021a076e1b481990e4a076c23041fb8dba12041f5829683b7066421680c906d2015c02a871d068a3c9c21284270e42148c29b85570b7e1b6c677819b8ba21ca20cbc5d119e234ea080c01f0202043456180b702aa065c01a8e24832f007c080810d0332075c392859b06d22b0c38380b702aa03241b983bf06ea0e0c21680c300921c741a9834f084e108c2df86e30db61b9c31c8667032e066c01c81db03f617643788629049e0bcc0c241fb80aa1d5455d41db86d204341c1809900aa00740f38abb0a4e1734385822d0415066e02a804916262ae40ed80cb162e090c0cd41978e0e01240da81ff15aa07ea080c3690332118c08080c906e60dd41b4838303ae007c54f8197056e2b1a0cbc383184e0efc02a85cd1f160c0c15b82d3026e2aec55c8abf057a1aec55a8039032e02e4121829b0e120d5254fc375156e0ec4584831506d20e0c1df81db160202e425483e10d971b2c34541019bc2066406481d713d60dd41b4838300aa04041a285cd1e622bfc7c58f211602079c57e4101803e03240eb8199015a00d41ba83690706030c54f8b1109763d542128100953f066400f80c903ae02b401a837506d20e0c0618055153e309c25d81011f16109459f8b2f03ce2c8254fc01f00de12fc7b38f0093d70da4230410189761734181813700e60af42ff829b0c363c64080816315f51d560ed8b248a4f055406180490a4e0602391c18116da18c2378c0b702aa0efc29385e3030a0a7c17946cb8d060e9a293c62d0c52186c35c835101fd127e1b7837506f6015c02a8527182630ac61381e918150a5e34a8404845f0e0c54f419986d20a5c064819906ea0de41b780551542075c04c84c3093e325c2e68ecb045e3dca24fc05503da31ea14bc0c903320dd41bc836f1996015463d8297003e037c1b4809b012e1b2c2128cdb093e3a3c6e581e9189d1b2e00f8199021e1c7230cce1b0c31066600f8199019204447c841998d9606645868b5f1586130c38f419983ae03245af801f01861b2c1df819900aa2cb4024830505fa2cf45a9824301720a7c0b087070bc51b2e00f81d7021a2c345038ef30192007c0868b0d16be066655e83bf00aa2cb404c8097003a050c09b82d3158a2be4105805f006a02b459a824903320b141aa8ddf16a5075e00f81d70d961bc4087811116951bc636580c900a62bac1bc8be88d97)))) (q (q (ReplayFast.packedGroup 6 0x3084647899e82bb32d46588c67193a32ac5a58cbb18020944281815d0bcd374e0f981e7164d36c63d787a5090e1e7a645cb4f191607b46354d4f87da123c6a34ceb92aa14d4493441799ce00ac077841692bf257c4c3853513cd257e4af8ce506aa14cc4e84ce58d3a1a6c32686e519ca237c67588b4854334ec150895e9883121440244438886353c62049db8bae3b044e7848913b5361603f83b48887261c4d6844313bd353e224844512f5251616c8d5c91e3361478986dd0d2a0d5477a88f083f7255c4aa8927126625140fd8d4e9b5f0b6416349959316123c4ca4b3798aa3c9459b4d99808a03ca6c2cef511dd10362e286dd0c8a1a5420686611181360616c82c71b36175a6bac9430912252a5ffcbff18aa07c459b41ad9af20b640d64d6f8a661ea26b1c7790a661dda6b0ceed1afd32fe65f8b169a9734fc2e84c879af2193437385c11afe16ac4aa4c8180ea052a60cc2c3183130a62e08d7f18512ffe0f781f7164d2b6e6408c87058a2ffa402cadb1ef1112e4028d4b089610c440848059326201421f89629a9725bc21a87f89a6b352c69a844b086a25b242cc44908aa1fea3e4c859086611343e4485990b211043e34d5b9ab6112421988509ab7216421e884e9253247421e89289a972644401843f12c134d63fb8431101d34ce430886b086a1f3a58acb1505252f5e0e18bd69a6316c44df46a39146232c44887e311aa23ac24783ed0d45347e44181c311cd30d658c8c2f03da30d21b6c26d06d933f62de8520926b0fac1f4893499f73b841aa4cf78d061a2a55ac59b1569243e240890e979b2f342724cf5867a0eca40dc44110351ad619b84188d4716cc07d86b50d4610aa662c45308721f22274c55309d115ee2ce857a968702dc6a44aed8b522bb2364cd7b16861c02274c59d03861b2414cc6bf1a520a6414980df0afe13a420c490988fe3314484892a99e70e8c1d9421f84d2087a66fc63d0cc53376244881299b7364c1ee4cd981720f7a2bdc1c30af517ee33485fa974316bc5d04c79824631e266ac44d08662022668c69f0db52c9617a8d8f19d91ac604286b1092d27264e489a085070a0c5924ccd890611fc4cd4ccb838220d2664c1c3198f09b410f44e9864e13a2662c483120d330e241885a90cb12244324cc18d6a32fe69f8b66932f120c23f89969173120c23f88b8994b3a9c14a4ca3804a03ca64bc52b09c932560a4814b192700f40794c9199e634ea647c45112c12aee2cd8aba8d570e8c19383b28d2f1aac34b83548e17039c771870a92d716c44b54c8d811e129263ec6c70dfe175a63cc0df029131c62d68f751a3d31be37186c10a112af62268abc98af039c3fb4c5187d633da2bdc5c90c9a0a4c2bd8e5c92bf14cc4af4c49989230824afc53d12bd3126223844b12f131064d0844f12c530e64d08453100930c62418481138d30ae0dd885c985316ac4744c2784da0bca55bcab71166237422188be956f309c55b844f114d309e45684491175309647987331291308e2418481127d308640c87f70886200a49ec93d124e351c4aa4b7f87520eca38cc01f0e311016240840495872dfc5618bf51006072c4c84b7f98462dfc610499988fe2662611c98b133e10f44ad4c2192f210c44db4c1b98ce3d445a54c19820e0aba608c4391151230e46188d7090e2332461c48b0912230a605cc0b0fba11044624c0b88a610e43ec4c0982d6052255cc59b15712fde3e7843b10d52fd62298439089e1fc25f9cbf3088211544b34bf38fe610f44044bf180d2019c0a640ed81da184c0c04be79a7e0a525f1c5a91df52f7e0dd829297bb123c7bc4bdb87b20d7a239c12308e52f5e6bf8bd599f61b742bf8f62979b15ec7a24b05960a17125e3c55303352d462448b50978b16f426b85989787123c24489b691a7236c23f88d29783166c7304bbf9b0234ea362c6c50a0d2eee266853f09e12ee668b852292130b746748b350db612b46778d42920f241c23f890890b7216c23f885c8bd317a42e04bb783860b747064b7784d22dda5dac5530d8d2ece0f085288ccb1afc3324b7d87d62df25d0c2830daa39d24dac48f13692e7e2408483119d2726240848313912e5e21989b8957b039c55e4b95898e16ac6ba45b9850616e42f24b718aae2dc25c8cdb10ae92e262de82b496ff10cc224896696fb167c76b4b5596aa33a25bbc17b05ed2dce28f88e896e309a42b94b6f8a8615b25b6c1c316cf0a0c1494b638a7e2d5c291857306ee358a5b0c0a1011e09fc5784abd9dca2af25afc43311892d662a1852296af133429f84f29227244c67489d296ab0a0c7b24b538b66123c2f74b51891626ba5a3c3471ce52d0e2d48e5a95c30b5c5704b3d803e1e323c4c01f0f111db600f876c966b0b745704ab58b5a2ad2599c17105d12cc60128d56964b039c14a4b239b5e34ea590c2c314b52c5e2da82dd0ba52c4e06f8123029906b60d68e1096230b646bf8d311c212c2e3308d4b1afd2b6e56d8700957b34ec36e86450d2a2af2584cf650b892c1e36e85c088173a4c20549898912122c4c44b059f061b7257dc3eb1e1d2bde44d8897113a228c452819d87d63c3c2d48af6828305040ce440587d6396469a840495f302e46a440198032073a57bcd330b812bc61ea857095df0b340d68d7895db1bec69d4ae7867e13d2572c0470771) (q (ReplayFast.packedGroup 6 0x6ec241826d076a0e8c1d78d7913a6190c325864507d61a9c34d86631cb2101c17b812301be383a0a3c13d076a051c27783b8828f133c27a8349028214fc1f3813d1d2a10140a385710a9211941618c5b195632d45a5837510a9051e10e856b1a5e15340a38ca3041510161d783a3099e13d419381230d4215ac2b2854916661e14202826d05b21d546414405926210144a1478590c2101443946a1875e133c2a6857104aa177c598820a8a0b01b449e42cd85b20b220fdc8410906211a0a0c1410aea04f41da83e70a56171437386670dba1a54322853f0b3604f41d7850513920b3473881fb1a6e198406f814702f6367c431835510e90b361d783a30d521a5432b864502462b6c1dc83271a6e35e416682170d8d14161d783e70a56050409e85710aae065c6ae83b9064e24fc4c482d9126910363c0801f06aa1e12150c4a508f506760508ac4828304f41f384cf043a0ee419383b5075e34bc2ef819d0282272415084f3036a271c4af8ce51aae34dc0a380df16090a8610e8d2f0bbe14ac2b5854d041600946ab8f01081905061f384cf043a34bc0a082691cee1b9c3338d9c843b095412d854c828306740a083af1cfe15ac436419d899e2d5c2b08eb70a9905061f38141114a33ac42685c503761b74322821c82830f9c0a082bb0a0a06741508c25090624220a0c4cf11e213cc43681b51d6e116c74a854d0282155c35048f187ce2b7426785df0ad6153431b82550416009460c42a187ce16a426785df027a067427984f1138e3adc1938d570a9a051c2ab80df054223c20cec52b0ad639fc1d18af7033a06ec64349db86da276a436c4cf09e621b402384f08bbf02742ef4add991e3aba56dc8631cb221d2562c08f04fd1bc601b86f0938f009472a493d863a00aa351c6a317162b740898b809227030c07f47d184f208f2351c6a315e604645e746a3821a043c586413d827a0f9e1688eee86df33ec6bc415d856a37f4158413d958a05742d18223083204f411ac59309e9088e0a285cc827b36d401f81b50b46271c15b8ac502ba2eec037841908360f9c2c785930b2e0fc41f983f506c610b42e6823509e20b0c09e81c90a56068425f84851b7e0ad42a8854d0746155c2b5836f0fa21a8c32486430c9a18fc353869f0dce24f4489846d0b8e088a351c2e515b50dbe1b783850d46352c6bc49c78b461734562815d028a118c20d49b1978626c424589c695b708746bc8ada8c8f191c1494ac5958a168c2e6814307f12b662d08ad8870b0e1469840dd825205240b480dc86db0db4382491b85ae246a56dcb6315b52b1603f815d099e13d456284f0833b2104423819d108934fe16c82f4958b00fc0e48db50a9a15ac5624cd19a7e35e2610cc211bd2276c37f87050c8a199c6bc8c91984e20ca610c4431842171444388eb190b309c7538d7898431b7437386450cce0bcc6bc8b6384da20d2562c1a108b60b0c5618c1a910b133c73f85510346221237ecb670dfa3a1a4cac12b08f1240e47d88ff088a240a42bc5a91dba39da0aec07f02ba14fc5ab8041039201dc42b827f0ae9215e01480a10ace0d7c5b146a1832e39dc7768c208c0f16f4147859889db0b644ca433991d62b144d6415d90ae08340ae8575172236b210ecd791149057642b820d0b46087405e856b04fe0ec41a283390142095c12c85cd027a050c0ae83f988c2130a0aec36108b62b0c161815c843b0ec430385710aae13b429585a30b9a050c25f84c3090a10b410e836f1c3a215c10684c3085a12fc1ed84850aae0c9c03385a319a2098400e802500520d1403b80a309360fe476785a70ba21bfc34a8c851921087630385711c3a2cf442b820d0b4617340a184c3085a12fc1ed848509da14ac033820119a209840128029068a01dc051849b07f23b3c2d3821d0d421b742df89ad1386261c4f383e91a89087631e8695167a0c9c033806f00ee028c24d81fb043a34de460835511ad181e1d88606928b06ec57748f1928a23c2668c8851cfd181e1a28606990b1c143338bf585b2309a5f9cbf517e508760dd826d0439181e42b820d0c0e18dc277845b15863212666c1bb1af130ae16c8930927f171436e86950c8a37a40cb8ccd18560d5416c893e985722ec6158d78999b12247a682d91255272666689c899770ad4658c0d90b31324649883551285323e046808b05d1181e42b833900ee13b41068606990b0b0c62d460780ce39fc2b18565110a3c6c00e86070145316e6448c43041e32121b9c37307122d1242bc07f10ae02f41d8827f04aa387242bc8570ae92cde42a8535110522162a88565041521b626785511b6613ca42bc3b1166d1f4642b88850fa234dc4364c35827a1732147c28d051d2cbe5978c34966f13bc276852b00fe019c2d18e7f0aa2158c2b28e430416007474180770b9a028c0a18029004a3b4c10085570c0e12fc2618485093610b41fc8ecf0b4e2cdc443886310ae21b444285bf07d233446a3460782a2116c56182c3169632c46448cab18ce32d402580b100ca0f1412186068bcf356c2f34b37900a2cda59fc87d10ea121c4364b37909620cc1428d80965f374c59b428f851e00aa0f7c1ef18b607dc59741ef83de07c459f41e384ca078a624c5a91921308646188ac980317442eb85b105b2254a0cbc5a9032d265617088f8931326244ca45e79892) (ReplayFast.packedGroup 6 0x35ea065c2bd0136025c252833900ae015402984790b4e166c2d4870d1cee1b6c677876f091635ec7a08cd718fe2fec6878b0d049e108c4ed80c302c2043c07e80cb0c391dbe2d384790e1a16a415e809b012e12943a3876f127e3a3c3c7871d0f4b039c2be476f803e015c02a805319ae31fc5fd8b651792065c57689db079a0d6c0618161021e19e468d80fe8e1b1dbc2d3c3390e1a169c3ce470d88f20af404d8097094a1e7419c805700a6122c7a08bfb1a1e043c3924479857a1d6c3cf833900a61ca421d86a302f61efc18b86dd0dca1a5435b870d0f2a3a3c49f8e910f490af606f82bd0eb61e7c23c87bf0f3e1eae2d6857c88f30ce421d8728857b006c00880f306720af43a384790f391d264e38c6888f316a406f8ae90af90af615e893f0136025c25284790136025c2528f410672022402a80530e921c9421d8c7f17f6044c6168195060a07b464c474980ae014c5f58cb9084232b223cc4790b661ebc19c44799e8216cc19c80530eae1d2421c847f17f61c3c0898bbe857b0ce404d8097094a0fc423c82bd0f563d044c487570872014c5fd8133161e1c3a4c4c3f1067226245794b0f822630b2579c6530f1126262d987af8872037c2be47ab81be1d1c3ce876f0e730a145f142bd86720fc400f86530f5d066619c82bd03321ce23b7caf306711ce615e879d0672169e21d8724857b1eac15e85a70136025c252877906720224392819502fa0b0c60f45a7857a1e9c19c42bd8f560af4587876e857b0af449f82bd1312163c242847902460ce42d38d3b0dba195c3228b3309161ce2599cadd05b21e7a587c339057a262424585a71a761b74322873893130af419c89890e8d1ce62c28ccd1a0e1ce238bc0c307de10aa15ec7ab0e2e022404b81950136014c2528b0f057a3cca587cb0f012e1eac02a801b15da0b5460c4717961e1eac38b8b3185b22bb2587c7ab0112025c0ca83390b4e026c02a877f094a1ca40be8c15161e07b45914b0d80aa014c63f829f17f52c1e32b8adc95f7015c5ad850316d52bde15f8308833310e400f87830b1e0662579c43915d3114c38e4add850a0b2256dc439062e1b7434a86450e1a1e543308acb81be2b1619e8418833310b4329819885470a1c15149db8a062b2a4e3c053053e2faa4c4c48b0eb505fe057817f12bf35c402d493d86721e9c04d8097094a1e7449e87930036004439280f308be039c5e4493f867236c424584890f2d1ebe3c1848b0f191eae2c28d028f530d0c74447a78f7e122c3ce4799890611145df478780ae0154630842518d11d3e14285e4873f0e6420c43398f56007c3c3839f0a8a1e9c19c8d6f0f5216ac2e086dd0c8a3d843a7439f86721ea42d58d6f073e2c1a3c8c2790ae91d9613c856e873f007c3c3839f0eca1e9a1cfc799003e1e1c19c87a9073e1e4419e893c873f007c3c38057073d1e4634a801f0f0e0c9c0cd85c71e9e0cf43c8476580ae2b7a19cc057003e0ce43c3853915be1e9a291c6dd0d2a3d3a19cc05700aa007c3c385430a46155c3d78de905aa0ce477a87648673015c02a80530b7a0ce42ca82b886030c0427a45418686150249ec1990f2610bc3d549358a3a078a1dbc07f076d04062ce81008bc701342f1492982a6350248dc3bd194d176e03085da8f370dfc019805a8d9f044c3cd83751a361b3c00680051bad19060308640921316745da48f188c22a52452c2591af9211e12d8ebc9083329469f478597562d2c0878be88df71bec789469d8a9a18dc294469780ce155603683b68a4b0f1c2358f688997159c2b9444b82320434574440d8c4217ca1c2c44d08921fc21b6c5a907090ce62de8524801f0484007416782ce355a136c14f0296033c75841d79236255a09ec8bb06aa233a011c69715f5003e136813d0672008c69a800e8047003c09e802307720d1422540238b460db4007842d07ce04f46f583b9076a130c25e834516c205ec0c78189090a0b0c0118b910a5635fc40286e70aae199c2b8826905ee1032011c02303ae028c2ba8dcb165d13262b2821d0ae1103649484330892247a1b6c13d06720db21b7cbf710f50db6561800f84da003a0dfcf3716063cec569414186da175202cc2850599003e09e833907ce003c59e8141027a37ac1dc83b5064e0ebc1d581bf0a5601644d6888711d6274c0dd836e837f15d45c885df1081016602c85c50dba191434a8ccd1a6d0166431805910e904961a989c2801f04f419c813d077205041f3813d09ba0c9c1da83a3075e10340078125117e2354451835505b21a743338c90824b04940a3c2d90d410496498814706de250a007cad910c220cc44188730e6a1cdc3c285b1050a12045be83eb06aa04942aa85830d3a132c264864d001e06fc6bc440d876a0eac1d78deb0b5234ec36e8695081a22944238570914b155c2b281971cd2357a423c3b507560ebc6f584cf0bbe0874420ce690eab129c25f46a1837632122ebc20f05e513ce2b0854c880b083c70843498aae12142eb4141828204f419cc345077109b62678b570a7e1584442854d0c6e2ee20a3c1bb114505060a083e7099e051c43684f309e20ebc0da8327008e36cc2a6856104da23ac4d689c90672039c411426d8aae09b41a482d913b60d264518d7519a23002136c84b166e0b64610414782820f9c09e814712ae23ac44389ad13be))) (q (ReplayFast.packedGroup 6 0x1ef613d827504f21ef206ec0dd01451ef6216801b00421ef426184bd1d7a0f4c6c247fb816638ea3dec58b0b9616243de80dd032902ae3fd80aa8f7b168c28087bd0ff62c82513c27907f91fee2d287fb144e10bc21c88be944f1fec57980e48ff7168c3fd80e5086607044eb47fb8b46169421784390ff51ef62d180ab0f7a28a45168a27096635a2579c43311b92ba66c983de95b73b4c768823a91ef010447b431d8b461694023831c88f3158423c4ad1801a0d5a0f5c1eb188a31ac0f48b4e83d72b440f881eb16312b4661781f5164d2b2e5ff8c8a8947128c04880a292d7198445644078b6625aa18ec34d063a0ed20e8c34d00520742022c045019a03ca150c3e90866101a04ac4590985024604a809100da01a41504841850a2102035c06d00d61542562c2dd16810c061a283008f1b171c24cc5390f190ea61d4849908ed06ae76981ab0a99180e2d18602938f282c4e38ab0950b099c2a64a3b86ea298251cc3ab0a95276e2d28460938f0dd4555498986ea2aa24aaca3d147628e40598e4a8f7b16943de88b6908f02cc0588a8490170efc1ef47fb838226923e4c5af1daa2d9a3decaa111891ec646c81bd105d1e5e0e081bb10ed180e118801689cf15fc14943858376168c2d281c110bd04060de882881cb168c2d2899d038222ea055c10101561134229811d023616944fe82c3070a262a055c11d023616942738847117e03941fe80ab13e509ce0e781a3047102ae17785a5117e168c4d281c113fa27d417e830513fe02ac09a8db513e20b144fc40ab93f609142d185a5117e26940e089f5002e08344f480ab00e209cc30144e7870a0ff616189fc870b06444f94101901e1f642d287fb09ce1f243d8842d08020ff42228809070a1c743cb810110191e5e2a187bc89cf168c40542918aa61e5a080c4c70b56170408086dd05221af4273466b8ce619aa49fc0b30f3524f64bb8ac912b923de2d185a51b8d211e22380e711b920863f181c3103d1f2606f85cb17e11f1e2f6856c8f7b15d468a84c28f631ef42d287b113211ef62d187bd1196039c40747bd8a721eee226880a8f6f208407388e68f63168c2d2853913191ebe0e08d608f4f169468342b585620ad40ba8cbb020d1e5e0e185a68f1f2c741bc8c4a8f1b07042d345ed87b6211a151c2e10b5e14cc15185ed1afd0a8e0ec82a2830712c40c1476f8b52154c5eb476789123de2076c0c302aa03b23adcf4f07d234aa3a4c2e1050e0b1a279c4d509e51cf62b08e4c8293172c0a44435937e208421a89a88e73255417088f68e1b06ec0de88e28e0700c402d46fd9e7a047c0898be88d930b440a5444b805a016a164c287059107be0f7844b15a11b16630829f193519c633886048d5f02dc705425d835209740f0461d87a20c841b345e586e237c22e8c26503c9169e2d385771799169e5ea85c08afb16845d04559877a0f7a0e8c04703a1150621c86c889f713ec3e584450f8d13fe430887b088e1f3a27dc453089a217225bc7c91a65125e24b81270c421aba23cc4d50a41108e57885630a951036362870087df0b3c6e4439f8b6a1bf219cc50309f632ba113c2270b990af601780c5015e049c206805a8503058c20f8912846b0f1418a83568363082c0d8854a83df04640898b7883332c1c33140cb8e06340a064cc67053e327204dc339019610b406481ef062e1b6c677809b0eb635ec22f85a505b2340c39e409b8136108c0cc80cb019207bc15e842d06720c5c36d8cef0dba19142d6805700aa014c22f8463057e08d42458d7b032e0b542ab82b91ed61654294857d1af2037c0e087b10686106211ac7bd1af207042a087b68137108c0cc80cb019207bc15e842d06720c5c36e86450b5a026c04b84a508be118c15f82810afa35e406f81b503821edc1a1823515890a0621683170db61a7c67786dd0c8a16b42cd805700aa014c2458d7b032e0b542ab82530ab20ae4140839f0a062bec5fc842902c20fbc66980b308f2043c14a44798e0e178a213c0af0cfe00bc21344238332032c06481ef08f20af21cfc05700aa014c63b8bd909fe108c2f242bd885a0ce418b86db19de007c04d8097094a014c1cf82bd0f1a117c39480fb17d624fc1f88ada873f10b419c801f0b5a026c04b84a500aa014c1cf876b0f1a117c15a8597159615f21cfc3170db633bc00f805700aa014c2458d7b032e32b463482d50aae276c157876716b21d8215ec05509161d246bd41ef8192032c216874703de037c39c879e83df032c064801f0f061e7c04d8097094a0af419c842d0e3a117c3868e7702f61b9435b84b708fe07bc3cb42bd803e1e0c49f845f03df0fc456240c98f3a1d5c39280c901f6026c04b84a50672014c3d3847917d503262e887250196026c04b84a503320ce402a80530f4e24f423187690c3a1c3415e81ef15ea2f645f58305019107be386805500a6043c5a682fd060a0ae40f78597073e2da215ec70d0f7e16cc02b805500a62ef45cc82bd05fa169c15c470d80a63cbc3868b8d02262e0a386c10f02322f4230ec339012e022402981950ef23cbc0be8b8d021e2f422e8c70301be0ce43df87570cc2190c6778d7b05b2340c3bc45a780ae01542ca86610c8633bc2e885570a0614a43dd447985360afa15ec053057a3c0c3b442bd8eae1efc02a8053055e0ad416a828117ce) (q (ReplayFast.packedGroup 6 0x34ec3cc86dd0db61b9434a869f0d6e0a847a7842b0e2e12d401d8155021a03ac05b86151b5516ee14385ba963b16cc16c8d9d1e561752237c3eb1a7231e42374ad58b362b5258ac3991ee12c3e6c78d3e89ef151400744d38a8a216427b833f09a6072401f83b88dfb0b3c37e44e58d7a1a5427285c71dcd0d361a6804107692c360ac81570df52c1e267800f10b30cfc74447ef8fde10f442c47ef8fde110422689588fdf1fbc21987f08f8f1f1c2ba420580c6081257cc3c315f12c060a283b895ff303c5e98113164d2bf62cd8d8695f72b3c25584ad1e2d2bd601b832f0ce201ca273c55303861af432284e709c9131626285771dfe1532576c9890b263a1256dc2d9157639dc57686e7095a2b6a579c4531ced2b6e3338d3e95833bb473b458d8b1a1482552c439062d2a7616c8d7a874b349c1d24a918a32154253dc4410f051b3e1df86ce94f305540c042bd82320af2537c285162913de19f84f686470c8c1af461385ae0b84493411b82361abc3098e02949f0f1c7594a4b8086362a522c2cf1aa528ee4d889de84c3126c4ca41db8052082c13081da944f136c4c44a239446289c58081e91819289e0f981e715fd288e6028afd03da300a3cdc79b09e5287e0e0828519fd262e2b28e26888f15845b741cb8396111c22684531315264603683d31d75111e0e589b70396111c4c847fd8ffa2064401842f101d1e163c28a1f16f604745754a1f822e044456947fd943e33543fe4a1f888a2b02159c58f0b2e0aca50bc1e30a99284e1688e7c8dfb09e418341d78dfa075a508c369001d0a96152841f1a851d962a1876490af0b8414380fb0882215a507c2dd184d27ae1938f70933305e42524989875e154248bc02b19ce1ad2343cc311332267a2c6c5950563163415846278782059435c427f9a0609fa300c0b5122d0e96168830a800f0f04056846b024e189c31186870c020e94003807292ab02dc7204505808214124a8c3ab1c9924d603a8d2292330da468b4917848e182a27ac4cf09e90be618d82f89227056476346d182b21b4247ac5131d9923c62818358909b02bc08f805a8f7b0dac714479b89aa15242904739817e37ba1d3c3bd06260e9a381c0d719611b461e08dce8d9705e42a48e068c67055c12286b88bcb018c125860a8abf0354083451d81720f8a28bce8115b90be61ca82f880eb0b4c03a814e89ff309c7538bde89f71134229899c89db0b644a743678e720b5c48c431d922e0b5c4a8429d85b20b8447a423b85b21ce20f0c1e1106e0b8442641e185b20b5c41f41d7983a2c0c08b8bca835313b40eb40fd89f613fa033c27900ce0ff206ec5470ad9033e1ec89350a3a00a41b340ab877e1792033c279058603f4114806701ba033c2d2827504f206a409f8a2d14f636e451a81e1015608c622f8a9483c308c4254810f00622a4c05981e1152a12f43fd8ebd077e015c54842318952043c01883bb152602cc3fd81e1152907d64c48aae83c3012c25484bb152e0f046fd8a9702c6030c03186170d72244c0e9824b049209343c38a91151a2a6c1ec86e0835306a426185a5019e03f46498279149228b406e81a909522a4c4f58119015e0f9438141a981fa037406785a504f2324c51680ab152a169422f40fd84f2078418e80b301fa157c18e80b301fa172c06e81b5047600c42d28279041a0b0c0f080710bfe19dc0fa81e9153229b42b58adb03520a7454d84f90a862a441e18aa506b6110447840fd84f208c41b485a504f20e1c16188f081bb145c3cd80fd0a2e09e40f0831d0a2e1e6c2d1801301ba033c13d827504f208341dc80b30b4a36942878605058636645168691021e0f7c51a83bb1bdd157e1068da4863b09e4118c2c3152507861618a1482971b2c1ef40dd84ea09e406e80af014e291c6c88a0e81bb157c06e8369029608c452f8a6311ee28ea0a5c36901fa298c1ba83b51a2e298207ec369063a0ee206ec0cf04ea09e410680dd14c6293c6c881e11b4a286a06ec55f019e09e41068517164203745258a1703c21b3206ec27901fa168c02381cf0342007411280cf04f207842d185a50b9609e4106814b0d9a284c50880dd0d1a18cc0f88a21142a15ac6e882bb1446286414d86d081bb1b5c1ef8a1f077605cc06e479b84f22c82340c3bd1d59157e738851784f208c459041e18b4a04647588a2c81fb0b0c52440dd8b46172c13d8de31bca019c76f40cf84f20b0c06780dd019a289c2d1850114b6009413a827905d203f2067c09f01ba033406785a30a02296c513801b0042009413a80fd0dc2172c0a4c07f029503f62c2858b056607840f48a6c81bb006c010858b0b96162413d827501ba05243408a2704f20b0c2d1850114b61ef454980b30182009c00a80250b4a09d4579834d01fa145a0a4c0d5029205a413c82c3148a172c13a855e8d03289c13c82c3145a172c13a810f023228d452480d502d229142afc14d045229ec17482c51519145e0fa8a98853b24d46f640fd8776168c2b5854712aa03f42f8870303d21e6c1ba8a6f0a2e2a7207ec5a30a8e14ac1dd86170d0207a453c80fd07a20eca07ec4f90b0e16145d9829b01fa02040b181610abe1bec552837505392a962d1897f038222ca53cc4f9154a29e472585171559255627c89550a2e07a45184af3944e00c41dd83691d5a016a516c2c31455) (ReplayFast.packedGroup 6 0x3a451881ed13dd03a6089810d13d9038e3928acf0e51032600482cf0022007472785cc81630fa42c140579a060026161800880930b5c2eb8ce2803f0b4c11b4009803e015c00480490e36026c22c839d0012007c024833d0e35012602480090e1d020e240846e8093002400f83390192026c07180e906d2015402984a901f610b4392871d0b5a0c5c1f486e70cce012424281d70162020c3c38bd28107016c2fb862f0e0e015c029826301060f2c0c08be5037e0bd2058c0af01622c8a131c05b0bee17d4317872107020bd20ebc05700a62bac2128b44809310b418b86e70cce1b6c34f85ad0e0e12a402a84290856012417a82f302aa02d40c0862d0c5217d430d805b0cfe2c9c5aa857d06321762024c70709520154029804905aa05840df82af164e1e1c38a84bb05b6303c63280af077e178207dc4a906d21c9407d871c837f015402982d5053e0abc38a40fb80a616b42198be9169603ec0aa80af12be060207dc055164609a460d40c987f6002400d8011019203ec38e80f308662eaa07dc0090e49032621687250f561c72004c01f0672015c029801b002203241fd80f30f0a06fc7ae84bb00121d5c3ce80e716f62e942128bac8013014c008801b07f603cc3c281bf0976015407d81d701ce00245c941d780a6004400d83fb01e606fc0bd805503ad03ee029801100360fec0798785037e05ec2168ce90dba1914141874701f63b620ebc73b0e8e0abc67682d51cd5032600f80c90f261efc2c082630ed2075c3ce426380aa014c13141d78672026404b829b05ba0bac28140c9803e0ce402985350192075c2c0c4590135032600f8099012e022402a8053032a11642c0829b05d61b140648be88d8b026404b858105360bac19c844100a61e7c56282dd022e2f822c0c0970112014c00f819508b21e1406f817b0672160439d88410ed5160604b808900a6007c0ca845900aa098e13186528a6b0154029801b002203cc3ca8785037e16a4216817b1a762cd437387630cce3994157401f8e8616043c487190a6a037c00f805303ae10b43d587828b031e2400f833902f61c642c087610e8629ec67486e70cce2d5417b81b504d20d6a2c0c05300aa0abc16a801f164a1e0a2afc4131b3114d602981bf0e31140e029850317c2108464e450380ae015402986c517dd0d6e02a8b2e86731db419c87770a860d6c02b8011003a2b7c0e7435b858601540f543398586015c02a853506b60ce461f8c2f0a06311a19cc76d067215147a5435b802200743b6835b067313e46b182c30a6a015c02a83388a6b1de402982c300aa14d416a82af0ebe155c2d584f90eda358c2af85450ee607645ad84c718dd157e02982c300aa14d416a82af0ebe1ccc3bc45358aae14d43bc8de90efd14d627c8d628a4b3ddc2c98e7a89fb07cc59644db831a3202205c40b13c214ec4c1440b8a6a14bc4bf42958fde0a542c0840a88231e5c3d8406980d22b5a1eac8c316f2233a1e4cd9507c10d6e2a281ce84930ef46cb424399ce10620e5c1cb0ff908d61e183e28413130c0b684bc81ab1044688404f89b608242a6400980122eb45d4804f01a907c60308da6809f2b4c027839703e22eba027c235173a2b4c05983c106d22eac25783dd0d1a1a242fa8243017e2b4c0598057009e07c45d7839511ea2e8c5d8893f04a20f243c286b9174e05a403183d11bca2e6a121c15102c6057c5bd855f170908d60f68ad281ab2ea41b48ba515a608d406a81ed1739035605983c106d20f7c027868d0d161a2433b8683048610945bd8db9004203545c2806102be1ae411f82510e722ec41ea8525174d090e1b48e2906b62e8c27e8399175d08d656980b307822eac20e84af1a120f7434681ed0cee17d45ce8709046a016c5d88ba70f0a096c03683d50e7100260048243173a09245cd8ad31d6e2b32004cba9158e2eb41e08369170e02dc1ee86890d1a17d433b8159009e244c35c8ba7000600245be8bb111e22e945c08baf03e22b4a5c0c369072e2b4c4268baa96fb018c2a48b9a92270ef405b89131bcd23d62b58b9d15a623d40f68b9291eb09940fb81f3175e23d45c74b7991be123c46249b5936a27625b7c489090e25ba5b5ceed0b7d2c5e6748cf1162d2da60de8cca867332f419c8c6a950b097c542430982ea05a418485de8c17018c120860a88772fcc4bc843b0fed2d9e5f9880f12da11444db4b65864614a25b1c12303312d8610082ca966f2cdc36e4b5b8b5614cc2e04b5985b22d025a6c489166106660cc82f4914b22941744b4185ea363c6bf4b3d808e13bc6e84b378d2a0e2a587cf2907150b2616b82c8849f2c3c73b424b849e092c629431d836a363214ec29d0639041606b810496670fb4247842895e70b846bd497185c2350a4b2c9b113a502a60a980a88c2b05f430a42bd82a60af2055c0b701551ebe29c87ae92370f0c66c47bd83da3b12225c3bf0f790a06053844a82230444140413182de04c22c1c59f0b051fbe2cf8d188fa30eec48d42218aa6088238bc2cf0fa11b963f78d348d6f12a4661460f851a2f122e7c96512ea122c4b8449f9a2e0ed20d3c043034d02a6054818086070f1c258830319ee1ba2131c58f093d05960b285cf0c1d079613181e48c2b34fc6c78af288db33cc23644d385ae16ea25ac5450ae90a86269800e81d70fa42d684450906))))) (q (q (q (ReplayFast.packedGroup 6 0x13f662c84fd1865173e58f8c4f06ea31320e8c4ef03a1145628a8b2b06e22ca228ac379070e31ca228cb2d18ea0dd463d43238a2a0c8a127c24f0b9e2dbc4bd4185815e06121b9c3730dc110de3728451086e203a372c819087e26da370cb4f196e0dd465745318a620e741048d3c8d9f16ac2d68938871716b421c8bc081c70e2c1aa80df01c50ffe1ff899c8bb317644cb8481138910ce2198449087a22da219c8a90866229a365c0b300b516e64148483105d0fb61f685b88baf175c45b843911750a7e07880ef053d1b160e081bd104903b605b80ec822b095c08a44db8b421d3a02bc2d300ad10a616784da881710a42054235817208d226bc5b31665060e05b8182863f02bc367405389ae014a06ac31f01a9041615681048d6b0fcc35a446d88fe11b2152c5b305491afe29c8a1e8d6f0f6c36546a3848e2be2319c0b50c6511360ac8954800f057c0034435889a10d22dcc5a10b71060e0ac81828d3b154c664467f867a3dc2121c58f0485186e6508615853a154c0f0409b813610f422489928c27269c24189d88c0f21dc241885e8bdb10b426181ca8bc3241c241890e8bb3265c4ce45bb85c216ea071c32701c5175e2228b5e8b870cf41dc458196a216022c6cc39088a2e5a1b3c0670b9908ee11d836689f7251c241892e88a713ec229437b929a120c499418d811a022c047818d05da0c320b2c3cf02c90dce1b98b4906f632a22bec5a90ba5140e35b885b090221ba266c07907690d2e04e801c86770cec266834b0a0903de07b85030a83133c42c45339da6285a252cb7f0949140e00780f6892f39dc37386670dba195c16c8ac1080a367212cc2590f762632226c44d131e1104400444d889a10cc4064453902e11143ff40f7892e10a407b85390b8614cc22984591376268c2d6850311c10b9e7698ecd046d03de24b82e70aae14e42be858d01ee15022e1c5331039163629989ba8b0326d44e2457d8a66278a2a0c53313a910a629c853d085106c60d8854e8a6b022c646439b867a0e6a282c5a502ce0aba268c5610ad9125e2b082e688e71274252817308f911be03385de88a737ac29584bd069a130a21dc45512dd105620a87d7088222da20ac433089a1f6212dc25b1372114c408425b8872206a075c48b01d5096622084330ffd04562de825904b61632086cd791d4e367207bc48b0872065a076c10d01d9004615f80108137026c4b14011832200445098ea102f212fa074c0e91aaa03dc08a8415087624f43d78ab6887703dc08a8415087639dc36d8cef092e2bcc221c7af115110ee73b86db19de25dc5798968882b260422188b503822d5208ac0f701d2241448088fb120623fc73b84830dba045416a890910720fbc0bd85a911fe23ec3cc848b11f90456268890481ef03a40c8846f01ee04540c8853481ef16bc4c0819101ee045621684c281ef14e445a81c116d503a621d846f01ee03a42a080970229093e2e78489091e259a08ac28719d2093c2398edb0dba043430a864512d503a6237843b01d203dc08a87e710ae247a08ac5050afa1e9c20a81150f8a1fc40e1839f083e330208ac28710ae21440e181148a0b1fd442b896881ef249c3fc80f7088225ba07bc2870b5e3b6c570810d1df622d2074c46f087614142c080e901ee15064908541123d03de07b895b0a82256207bc0f7088a125e3d788ac81ef0a1c2d78ce9153e2c5c1278edb08e61b741e78159021a185442b80f70cae170c24b82cc81d32574491897701d21854239458188de14142d78581123a225428187e6822b0e7c08a864688e70a1c6748a9f162e093c76d86dd0dce0f3c32b86670e920b346ce824108e51606372857d953e187c12745359abe2a7a282c50512c5146616981488a0b22d42d787f90a0711343d2446f920211bc48244d191fe150447e44a389123d5a239c0b50bb511be3d78888887710ec30988ec88770b5c16c8904829f053c72644298a6625f220bc1bb037a22ba04ac0950299105645987d5088222a21dbc0df074b3a8c5bb8f2287030b4c6d0435b972a22c2121c5930b2e2d920b8c17118110026004824280d3002403441a78012069a1a6c0090f8d0ce60048a90866f00244c84319801239b2186c00907490bd6004898a85d7002428242db8012245a157c0090c0d0a7e00484d0851f00242514283801217b213fc009082d09ee004828e84eb00246f2426380123af20f7c0090dc107ae0048e5683bf002473441d78012344a0dfc0091a4d028e00480a28057002401541678012339a0a7cd170a5103ee179820104d208e2079c6bf0a3d03a6564897681c70b4c03f83b7029a0e8c23940cb89aa1a72064c34d1a41026e219896e8133002428c409788762d9a04ac167029d022619b841480af002403f8f2304ea09ec751814d00d20eac6c2405383be33f200ec703020d006e188832e80230b441864009803a1e2402b801d0022355400440118f02113400484610022064404d401180a6006c00880f30d45015e00e871880ab079c4fb401d8136002402a8053003a09e43c8852b0192032c5ae835b0b16161415f82b90322149c16a8a23090a03a4071401d8132022402a8011003a015c15f81c903d60d6c2a2872b14b609fa02bc009012e0154029801b003a0b440c88095192a015c2c585850b0e0ae469189891aad03a602a805303de) (q (ReplayFast.packedGroup 6 0x110e4b68969088625ba282c5cf0f1e0e1c1b88b1a80d717046bf806a855f261c16c892480d716ac4c2405385b22252027c41102fa1b1444f81bb1091005602484d500d6158439e84f31eee0eb402980150c6e013c2a18580809f16945a382ae802b1354027801480a71cf41d684d50ac23ddc03582f700a6005616980150a0916062c7814e889f113c2c089bc8acb070c717454b88b23a6a299c4d50a9a089400b44f18a223ae223cc3bd0dd10f2e1b5880a83a7185c339842507962b440e9446d8066016c49f80af1825113e2c0870688730dc459d42b3814637bc0b582b2879b0f3c1e68cac873b20843e740f18b1e03c206ac40f01aa0e7220dcc61079631a21eac0f71bd10d0e2168d2d03950a7e1a1829f09e10ea60ce84a686e70c9c2364361834214ca0aec5bd02b90d1e17a856c86830c9c78842f78b7a13cc31b847885db07040de88268203070408042bb837a07043e142b598ae22ca0d8c0a305ea2bc40d8428f8902273a13fc9df090626b203ec34100fa3c42078c5930b2e0ad2044c08904fe0d1c078841a84bf237424188be84b724c4241894a849f237455088be824b04944f3412b9eee3a1473d85630aca04ac29a828e84770eac0d8421d90fa120c431415d971203340ae41e198460dca0c6c8df09062302074c4d90191032e065873c812b19ac00d407b836a037c02b401580f60052024c04909ba025403f82d31e46152c6de409580ce341a024c5390022012415d8deb09ba02540748361031a13542b0873d099215c41d5821c831b136426e825e812b004402487471bd6111c04a842d098608242e0817b031e1b7437382f50cce15c413482f70eaa0ea441240958092004422384dd0e8e0aec6f585bf0dba1af40c6809503c215b42ba8b910ac608762ef84a7063107862238017057607842e8856b165d07862b8819d0bbe1d5c2538399149a12fa04ac2e509ba005c5908a8d037a0782024c01105820bb426e804901d20d8404a821d0e7a118c68b824e843b13742a383d48093004416082ed0dba1af410e825b031a012210ec011058213542b08543047615cc10e85c280930124176436189b20ebc39e825f8a8e097a11dc2ed0dba13542b085431eee0d820c6c2e509ba3484193818d194208ec30a8cce831b137400b87190e39012600882e50db612740c68049193d025622a844f012a1f743b787ca87ab00441728049194106361ea8291031a2cfa024c01109ba18540f0843915720a44024436180221374172861b06c1152e03e8ae48a4301f457140c9875e032221ccab9172a169c4694373925611fc49640498dce199c36e865706e611fc446804911350dce37386670dba195c44e8049111d0d8639d850305220c365cf88b911750c1e19e8ab285ff14a41cb852084bf0d841b9401185a2004412f830705fe08e47918d071aee068c5258e4e860f1ce400842ed9afe17142e085af0871097e12f801084ef281c3668a1c84bf01fc364827907de35dc11c4077875e01dc1da418d90ca097a014c0cd19290046692806b031a0bb4014830704ee004419b82830a9500460088d2505da00a4035818d1a0a0c340b98e8509390bb6692806b031a1374008801705a2173437d81db05da061c15f8a971492296c20884b115250c36692806b05ea28e418646fb9a4a01ac0c683070df6061c17a8a39037d1bee1688af6805305e454282ec803300a400c4439922a10e448644a5859e1332119cd5d0e1e1bea116ce9908b21292113c56109e615c40338226825f37ac1d784cd1a420ed40208079046608b42b88aed067204bc17a43a9875220da3abc5df033a129c25e47558d7a139c28f88a08e8f16a42d7874711251d3e2b084d50e7a15c42648f770756177c6978754899b0ebc2e685890b0e11dc23e8f7702e6133417a425f90f220ec433825f10dd1d1e148883e8e87070c5b5473b8b3a1b1a39cc2bf0df912961d783f1067a39bc742817309491c861f885999eee39ec2ab8c40887b15843b24193865616620c5c18b03250fce22c843c87db2cdc78942af89aa0aba12fc4c707d9076e04e825f03b502261f9808882cb094c0b246d1816e1b421d4c1c10f91098677583a904c114c65038a8703e629921c5c38b1199110607b8d7f12121b72065cd17019510f674b8530860f0b4415f8306887711246384249815a09221b7c36f088210f43fc436f88762042117c22f0e422c6a12dc36f18161ce412d429f8b260a7c20c4095889e1cea00ac01501e2025239dc43d1371093e24e8cb9195632d45a58375049d1ce60dd8d608e670e64261472b873212f2394c571098608240c9c19305e91c96392844f18210f2605683c88e4b231421e88ac843b08746d6471d9696310c0f481f318ce32242b581aa8b3311241aa41b38a56398a0b3c5990366059a1b7c71d06dd1c861178b2903ce2ce20a7c4d5029d1c7666287cb0882219a092c125130d076e17a854c805702640ed802a8a13131c284471b85921c5467147198732348238ac20102462bb2387c4850e13155c292426184c2028a381ce951bb6152a19ac335075a0eca26cc4d903b7076c381436186c23c6c74a80a103611c1e6d189cc8e070eb42a846e1936228ec4b284871385032e2b080ca886f1b845934097812e2fcc21b46e598ce045c5e946e198c20dd463244fd89fa3d1c58f81ed1879) (ReplayFast.packedGroup 6 0x97c60780bf01e6092463140f3964e02fc62a80f318ca0f0412d80a507ba1a2c2fe850f0422080a150cdb717a5097e5938c650782096c05281e10d1a0f720f0c17b04b6022c0f040f398da03cc62a8b27017e303c12d8c6501161b5c34681e18bea0782079c05f00a231941e0825b014a091c11a86890d7207c40b180f2825702046308c690256318c5938c6518d20a8412f8c5e854311e43458683074d097e63180650176303c05e8c5500a2319412d825f086a314a12fc041017a2cbc11581cd09de21b2095cc650782096c05283e30176303c593805118ca0f0412d80a50d120a84164408198d2097c0958c6301022dd4150c0bd18aa091c120826b840631b2040cc6918ca0f0412d80810bfe18142fa86910542315405f8c0f164e0a0416b811917250206634825f164e020412d80a504d6315405f8c0f05e62e4c08c8e19050109ae135850e85e731941e0825b014a38dc16bc25b01160c04140412b98ca0f0412d808b05ae1a3434585f50d0617f41798c55017a02fc5ba8c0f164e1bcc095828086031bdc57f42f3848e09a45658c6d18ca0be41d38c5e85af096c63280a507b9097e6328c690782097c5ba80bd017631541508b270096303c63283c104b6029434482c9859207c41378afe8593012c34686890bea1134001805a8543096c28e8c6484bf319463483c104b6029402f825f17a601340b184a084bf319463483c1014a2c9c025825f04ff07c4137c6bb17f90926593802d18aa319412d808d049208341088b2f1d6a314a12fc25b18ca02946f3425b98ca023c1b4825b18ce0df41b88c5f1c0a318212dc437011e096c7298c5e84b7319410ec37f164d080e2a48c5283f72bfc08c8dc11725078614081ad95fe0464086418d805a0536052807282572bfc086c6f7172503ce5fe86bb17a50246344839080fb01f4048821d021a2c1c3094091825601f414d814d041a137404881e113920b5c2da828701e61d241648063040624a4186830116da070c323826f0c8633041cf8cbf095a193c1e78469009a176c26986b081e704ac0f0807d029a195c3318a0e812301f4095814d075e1cf4086837b01221c6c0798658821b0ebc17083810aae14942a784850402350c6cd874880fb01f40a68409021a0b643508340821b01f409584b48123277424189aa80fb08740a6820d012203dc13f807d0542174429782f7021902460a6820d0542024403e818d029a04ac0fd825b08a6097c0e1863b0e2a06b20fdc14d1afe0a4436d86e7063a33bc33382d90afa2dc46ce418d8256053427d85d105e60b645858afb07fe125a048c14d04fe184c148818c80fb13dc048814d041a0ebc096873d0a8e1c6403e8339013207ec31b8f770ad6072c27e445382560b6412d43f78cca147a1b3c2010d390c76095831c8683223c241888a825708746828d25025508760a6820d043a2c1c00b421d8d0e0c340a681bb06ce17640d98d61139105360a68687043a04841b385d8829b053410e809109490bce46c8483117908761fb814d0b721e341f3860683f700ac0d18a26829b053410e81fa829b05340fd845300fe140c169849906820bca1b3c5c706cd0bce2e385a705e622e224cc2d30682171c2d385d685e7171467c82f2829b07ec10e81fb08a601fc2e3814d03c20ebc788873d064e066c4a4436789320c321a0c1b506ce3c8a0a6c14d03f50bce2e3834109d5053628181490b1a053446f414985a635fc5ac82d90dba1b9c0bd86570cce05242ef82f288a7048428184fb0ba2131422988d88bbf09a40918b610471114e0908453029b0a142e28efd1612053437344c5890613122e8c9a50906275a281c0f7043b096c169825f0b9e09fa0fdc3f70a0607ec10e82d90ba2121438483d48ba30fdc0fd82d90b3f03dc56743f790c2120c43d412d825a0fdc74244c582420b4c27d86130b9e22f225ac8ef090623ca204c90b090624521dbc2d901f50e062da82e10ba61bfc32b87490e2a35b218ec89709062272180c5030bb2078418685e1176e2722147c07f0e2d085e16180f0829b06d433383b681f7053406f86610c8619146b5866301f638420a6c07f05a63a8c0a6817b16c5084e4f3810d91ce10244a982d9021a09a410b8d79035a192432186450402197c6778663042613145838575192e278210bc10d04d2167c68f89e1096a003a086c40912a60b6417986670b4210244a982d905e6043433181b50c8a195c3308e1115ba037c1008123051e172410b838111050a3e10081b50702347c4f0830115da0a3c4d442138812254c6ce821311060b4c18e45cf85b201fc18e86630c8a195c3308b1315b90c7669f8d9d02f609a40a48f2302460c722cfc5cf0812254c16c89e6852b167c14a45cf8f4e341c473806713521edc33086431ad6384410082388a8b003c14fc545053d10d612086d08813239c2e786610c961a6c6aa89a90ba2273c4df843507d210241938d208ba3173c6aa89a9086a2c3a2e7c7b71aaa26a214ec5a10d8d06a60d480490539099628982651d9916fe01787fa8a2b0c4c52785fb00e5114628a8450818f18ac31080c7024e16be233849c8b030f6c25f4407880e1c340e088328887337441144078e1a21fa202c4050bd10976454825d001e25a212ec25d12de101c35f896c86ef03dc3b7425d8ac21cf42798d17088614fc5dc837704b9))) (q (ReplayFast.packedGroup 6 0x345c631401d8dc20124227400798ca001c00e8081981e050c013ca6d0b9900860f78572800f0074607800717a62c9c0878b9314da1be2003c081000e10dc00e8c0f1b6e2e4c5ba8169020e0084021803500e5001e00e8c0f1b6e2e4c5ba86bb17fa05a408380c1004e317c0038393010e319a003ce171a2e31a40038c62810f04745934081965e009c62f8b2718aa1ef402384ef04e6005a03cc3bf00e702b45748072804f08745ba8327004e155400e8c0f008602b457486f0804f2c9c5ba8c5500f219bc5938c5516ea009c03cc5ff0d0a1a34287891b042231b40e68c52804f3154593804b006e017c00e8c0f0cee1ef40fb8b2f03e6009c5c9807918c236dc0258bd30dca0e5c04086a309e231b2040c0f904b901e65c9801d181e0c441df83590036112c19885b7098e36dc272813317a61b0c5fe815b0d461422013c01d181e29b408e810f18ce2f4c03c8c61072e02f46dc802701b214341b1407986220cc426e85011b7101c66dc8bd280870f0c1e08c6d050631a200ecb2702f6046457f8b93019a04ac6348071003a042408386bb02ba027c5fe8e010c3a317c631846b0606319200ec17b023e319c08c8b9315fe01e404080cd0abe317c785801d19260ee200ecc6106222ff405783fb003a2bd45ba401d82ea317404e8145008600740d18b2f04520c22040c17b035901e60bd86bb15fd01c60bd811f18ce04ac634811917262bfc06680af14da16442ca807916ea00b404082ad051a31742af8c5f010e106c1a5826f005a31a40ac80af0a2a318c62e802d0096010c02f820b0a920834636807104a61842043c6bb17fa1454631861d1a2e0bfc2a48042810305ec08c8b931b062bfa03cc17b02322e4c57f80ab1b0605bc5fe817518ba0274146801d00870b14629401d841608a41158b2e8007000c03c8b74800700746348003181e319425883c104b602941ee868b0bfa01cc0168b268007000c047808b011a07ac05f8b7518aa020402185ff0116023404781eb16ea2c9c01680a500e1010e0218b930116023404781eb16ea2c9c001825b0bea0a0408780bd17a5010e045808d011e07ac5ba8b27005a02fc00185910b2e096c632808714da034402180d7034a069c1878acb039e072426e84ef041a317c71686710661035e05f8b2e808702fc0218b2e817b035c6dc40bb99b61bc2055caff01ae041a03ccc65003a31a41e08003014a02f405d8b2718aa303c0258079020a31741788245030609fc314407998ca007463480bb181e12c405e8c55164e096c052808f17a62bfc53c862d0c5218c42fa81d30d2211b403c8c61046a317c721851118d900766a8801d164d02460558c60803b02446078c65011e00740798bd302aa036c63384b3021a318418d835f072a01e42fb862f0e3d0436210831e81b7024460780f317a6055400e804b00063194052853718c20efc0e880bd008231540a585f50c16314c0d7810d00ca01846318bfd01b60baa086c0030122303c29b8c6103a202f462a804b01e62f4c0aa8c65077e029400e8041029617d43058c53035e165c0868c5d0c0231b435b81391269052e0018b2f00f20694755410d8122303c29b8c6103a202f462a8c65077e03cc5e98155003a012c17886330c520614254853481e7000c06b8dbe803b024400185950b22022c536801d15fd024600185950b22023c0458a6d164e024400e8df70dc90246047808d011607ac5ba8b2704b60a042f985fd031902061068219042230bc62981a5041501e6593825b0502052a001cc65021a31841df80f316ea01e46338b270176303c05e8c550102096c047814d109a000c0488c5d09862662048c04b0c6602420a6cc65021a31841df80f316ea01e46338b270176303c2fc8691072104360868c5f01e62dd405e808f06360d7c1ca8aca821b01e46338b2701e62dd405d8c0f023e319425980bd18aa020412d832703f611b42fc8691046a11e46368c630642345c7108511074103ce593807918ce022c086814d18be021c0478081011a03cc607826318aa2c9c03c8c6704b6319414086cd0be217e410886690d22314c6ea8c6d039b15241d38c62829b021c0478081011a03cc607826318aa2c9c12d814d0d9a083410c8211185e314c02381cd09de1ef2086c6e5023a04320a6cb2700f2319c372811d1726022c37b40f3964e00b403c8c6704b621342f985fd029901e603c8b7501e631845938c65077e096c0528ae9031907465ba8b27005a07842ff814c80f303cc040825b014a02f405d8b2718aa04ac0fd8c5f008207fc597805b03ee00bc6358b930732104c03c81d083ff31940798c61077e096c0528eac83f72c9c630825b014a00cc02d85f90bea1a4463280bb181e02f462a83bf00a2096c052855907c6318c25481ff17fa01840a986010c1609aa095cc0f03f62c9a079c081011e29b4079812b02972dd405e8aca8257020429b806f077103ce1cb83231c3d0206632808f14da31a404084b1095e303c63380bf164e31540798c610f7a0e5c278836504861432079cc6901e6318c045808d011e31942588c0f03d62dd402f8b27009602fc62a83c104b604ac1088c530a9231b412386a30dd612342ae868e8257022c046808f18ca12c460781eb16ea2c9c1e0825b014a2ba428740f398ca0f0418a8c6504b602940a5408198d20204630812b16ea) (q (ReplayFast.packedGroup 6 0x6e634801b086e31a4632801b18c2001c0008b93164e00bc057805b0bf21a440018c63078a0f7a00dc00318c6001c29b8c5f18ca02dc00d8369164e1a0449f401b87ae0d7c00086b500361172001c03b0042303c0018c6902b2319401b8003800631840108c0f18ca02dc0008b931a2e00cc1b48bfd164e0af42338d89004d00de0108c0f016e001c6348037008500ce0b9803280070084607807117fa054c030804500d231940208c5f00da000c039823f014605e462e825304961524636407386d60efc0288b4280e329b461a404598ca008460780b7000e0112034cc650042303c05b800707a60116634803702b2010e2588180806f010462f80070c5a17d449f8b268043010462f803700da001c0018c65164e012c059893f0be201c40398c6107a2187468b839718d601145e9802101460cdc034815102d631a45fe8dc518ba0f0416f81f08043000c003806d006e31940398c6107a2187468b8397008a2f4c0208c5f164e24fc2fa809d18ca2c9c059804b0006008462e81610996010c13a85e518a500861338020808b05a408580451bdd01ce003804118be2c9c49f85f90d2202cc02083cb18bd01c60008b930182030c0384041876200ee01a8b74806f00d45ba83b118be02040008b9318ce00dc5fe80c502a6046c632403798ca319c01a8b750762317c0008b93080200ec01b8bd3026a303c25980ec806f00dc0208c68806f319401a8b7518ce001c2578135181e056405b81810c621a4401b86d6808311d4098402787ae345c1b484a7004e05cc0bc863117fa317434882c518ca314c2a483dd078631b201bc3711232318201ac03718ce31940008b93006a010463183bd012a01ca020c04112322c9c0008b93006a001c0024041806e319c6328001172600d4630837100f100de0008b93006a001c593800518ca001c59386d918be02b41b484370712246418d8c6b0fa238d43028691052e0f8200dc01b063612a463280011726001c593802f016600dc1af83bb008231ac1c48e388083319400d831b006e345c631835f07ae31a40328bdb18da0eec6ac84f9164e02cc0008b93005e012c2548b3d02ca342c62e868b0bfa2cbc0438b7500820d72043c00117260f24379820d1c8a303a01bcc65164e02cc0008b93005e12a4003800306d20e4c02d85f10bee17e46f586170c5e1a4401b83e307760f0c70080a30ace31b201bcc67095200045c9802718d21304088816917a5009e003817702da2f4c53c8c0e803712a4632800718be009c00d8151164e24fc05985f70c5e00dc1e08c69097606046074037800e3194593893f0bf21a4425486e88037009c62f84a918ca00dc25d8c690782006c5934037804e317c2548c65000e000c60780b7164e24fc01b85f718c618bc03683d11a2e18740518397008a042c53c8bd2808b04545654037927e373423c403387ae11d4253402798be31942548007164e24fc04385f907421a4423c8c630a86187200dc007015500060008b75028a009a000c00117fa04ec01340018036303c593802d014e000425480071c4602a200dc01b18be0004099818903222ff41508b27014e012c02f8c65006631ac0228037077e0ef46308c63072a345a022cb27014e0c9201bc15b000e185c35c8d67047e0b7c14d82e318b900ce01680070712001200dc007164e1b64632400d8bae093a002c281014e1bd2000c03718be3194019801b000a01145e98001077e0ef46308c63072a01b40218aca800302946348005013e319c000842118c20f5c6fa4001800a0034630800102b6023a006c0a518d205b4632800700060f5c5938deb0166028c11f8641011d000604f8c6718ca00cc1b48007000200342f886cb164d0036339861706ae003407f4005964e319460780a518d2027c633803306d2001c0468b7502722ff40a986af000a031c5e9408d816e001c0464005964e0294634809f18ce31940198369000e04e45fe81530d5e18b431586310bea1884348884d000a049c2338d1d0121029600d80a517a6033401b8d9918bd029604f8c67083e029463240ab927e17e434886e8814b12bc0038808806f0294607803718c902965938c65013e319c25980b700660da400383e5127d027e00d845e811b00b47184037964e001c09f86d916e900ce019801b1586319a019c45d0037001c632801b18ce00dc04a87f3011a3184019831b18ca006c6338037095e38546344033964e319400d8c67006e02346308c5f1d2e00cc043c007127e17e43488479010d02561c38b26811f04cc5fe408d8036319c6328371006e023412e40378036319c63283fb06d2023c19e8c5f1d2e027c630808d006e02545ba409f800e2c9c49f85f90d2200cc23c8c630c3a144463683c30dd1025600d833d1d2e317c1b48c6718ca0fec003809518c22c9c49f85f70d4a00cc22b4095867a317c1b4801b18ce31941fd8007089619e43528457096604fc6074037889600dc04a408f80360e6c00d833d011e194c2c7879b0765023e30e8cf4811b10742108c691b822f4a019c4b3095e303c6868c68803731941fd8413081e317c0468b27043a001c53680b3006624fc2f985f90cda1a4400d832f066631841878313072e318c635806d0c3a35cc26f8c6d185e034c28d81a6811b31942098c5f043a0fec0038b27006624fc2f9866d00360cbc6308313010f) (ReplayFast.packedGroup 6 0x354c4098443100635e432186a718a2048c09082391e46292c55f408180ca1fb401a8727160e207c0408d790c92197c31f80870f9e09e411387910e522c542a340878aa6147c10984f30ac2080410f857081032c1c053881e80cb019441140758b420a1426d85830cf6190c2708d7880cb00d416c828509fe03ec3e7406381023a6a030cbf51249017602e80610dba02b42d680210f41018603a865700ca01840318e8b0eb901d632b861880cb021c032805d00c2018c0108074810f019402e8021010e07043ae408780ba01940108b070f7101d6577875c80cb01d436e806500ba195c07b8d030b12161c30c805d0b321d72032c6dd1aaa1aa432b861900c201943a28e590e9501d603a80870eea070439f40878e7e04840dd872c80eb1cfc030806315dd017e32a8d9c80bb01743bd875900be1cdc03080630c32021c577865701be06d433183a480bf018403189450eb10176069805f16ba161c3ac80d105aa0644168805d04f2108c043807501be024c0b880a281a71cdc1f387b5037a01840318aef0eb103463ac86190cb234a40688ccd0e6d034602f819107dd017e3d6805f0f46018403287590f8211c4356865d0c31021e740861880bf0f9c3da875900be018c30c865b0c7e088404e8736801b03dc14880d3001a154c008801511d22f1c19380d108fe021c46b40d381a6355400640d3801a034c07b8377088202643a0847f0076226a069c0f70b52170436d8cef0aa62bf43b7801115b612ac6a640a1814208ea006c07d0aa600342c6857b001a01f42a98011156a2332006c07d0aa60ddc0068aba81a32b541c540cd8a0a11440f381e909fa10e411740c79b7608f2062ca2b0b9902f605e801b118d02f60e080bc8187140475840c18b7a053a05ec1bb10d102ee3308034815f039c14a40ad81ee1702055c3f7184d02a6054800f003d02a601a87f90f5e1fda053c1c10069029623f848918f900b60878426800b00b4002409f8aa6159204ecda90949024e04981da812b120465940458ad2254201bcced04b9008607b8d7e803f22bc4c0897f01ee35840da801f12460a3c20b8852803f26044bf85a901ee170437386670dba195c6b081b505b22c446ce8405040209a400f88528023011404c8021111e004415f88d90f2214fc46d81d90139008646e80990042025401b88d8812b0484022402191ba03dc022875311be35fc36e8695012a2eec5ab8327038e0cec0104095812a026204ec6fd03ca0002010c02100fa23142eb8f4e8133237407b88dd008a22740a488de808b2374417809d11be011446d875301ee2b5403e85450132236204ec553160e2362048c041001d0116022841101ee20bc46c855311be35fc36e863d09e602541008cc7113901165dd832711be16a419f8345115a01f40108ab7008a39e409e4045875e23144428044806f236c04884c70b5603dc2cd87530e9a1d4446f8c290dba1b8c36d86950d8233bc04e8553105e0b3c2528d53119e00841f5819306520cb436a82890516177472f86750aae20145ee80370a0d02765ca81b5051e1374208409988222e5204ac8dd01ee237c46c809515aa005403e409581ee1d4c2a9882f087a0b3c25288df115a354c4678d7f004217ac0c9409191ba03dc3a985ab0122154c2e0882f0dba0b3c25286951aa6003409e40918336237203ac0750852037c0918516811f02b405d408d8382207a040c0810e4e0a7c40f808d0aa619fc3e7408d8f4e0204393829f006a116440c839d011a204c23f8ef0811b11640408819101e1c9c14f881f1aaa1fb401a839d07e20a643808a9d1045020607b8081085a171436e86a9011a33d41d183af1022338440a408d9aaa020421685c519ea08b41d1808d0fd22d34403408d8db633bc36e86a919c22a743f5408181ee10b422c8809062e1b7402088170b8601fc3e584e70069010626787a8806b1f8c01a8b070fbd00d601a80410fc900d63f2808d0fa60b6401a8acf16820204242817b0fb6122425f87dc810302343e982d901021c3c567408d8fca397c07b8d7f0db633bc38985571bd20b541f7818b0fba1d9c25287da810f3c441f88e8d02723a12020c7e3010e1f4c07b8d7f0dba1af43e180410a3e1f82020c7c301ee35fc36e890909aa35543eb848100821f6a043c7e305de021c01ac52b0a5a00d43f0408785de1f8c6bf86e70cce1b6c67785a90f86154c3e98afd1a9a34fc03984ad0fb902063f187d305b237a203ccddd0ae101ce16c80f700e3167c30f8b5880d3221c16c884a80b72da444081bb11c9011e2038a5a800f0aec0034045836610ea021c2d904650106682859880770fc40968721168e026201bc4911c5100d62b084f3006a068c01b8bbb008e07241128572806f00d42b085330add00d616187e50b5213cc10085610fa61c445ab87df0a72170465e8c450dba1b6c37382bb0cae33bc333820705b23a2c6a68d9d1a7e36bc1458ce31942054c1e78271048e0ba42f1817517d900ce1f580e2804f0b641ea4021933e03dc4d08d7f0dba22ec322802110ba35e40728d06804326844cf80f71afe1b743228ccd1175006e0de882a800f1f340dd87de8007148c55240018002303c5368035056e2dd2000c00118ca12c405b800318c60f1c0ac80070e4500060018c6300020ef463240018036319c0008b93000e319425985bf164d)))) (q (q (ReplayFast.packedGroup 6 0x296452b8a6114be211c0b183c10c1619dc22540478b4602f2018c0050a6100be0028847017227ea00dc42d097a16940e54007800e006c4fa81ed14a9006e0f98054800f00144fd8a5903d229aa002c01b000e00142d185a500ce005c4fa84071ab600b62308a068037001400d80299a2e00a424f401b800e001400785a30b4a006c5538389070e2aac554845b00ce15ac2548017155a298401683c300620f2200dc005001e16941ba807e800f168c1068017041a001c016801b000a168c2b585470a56003c2c385850b4a27a450289f5141a101c1e1805b13fa00bc2948a0304ae01441b88dad1d96281c17d89f308b627fc05b8b0d0952094c046402d800a003c0168a1b06ea127c50c402d800a011c0168005001e1694553807f86f211845574047800a003c2d28375070e00bc2308aa8805f0014016cd17005323dc1d9401b800a003c00d8ab11442271c50588f70139001e014820d000e006c12a80050b4616940168ecb098601f45618a6504362ae4203402d808e001400785a514b62a542248385086500a600289da803700142d1852b09a2102a003c00500de127c003800f00360dd453f821514c5006e4fc821513e9001e530821514f900166f58007005a006c05f846f05860ff40ca856b1536001450a8603164207a4000825700ce34ba002c2c306d200bc54a8029000900be2548369072e0e6425d83cd1526023c54740298b96045c08e8a351b6e031200dc5a5060a022a003c02d015214ac1b482690b0a162c05282c3057e0bbc17d8007148e27d452e81570036031c0bf81d5005e0ae40148a288037291c06180d2800f00b42d180d90152029415f809b0db61a7c36e86a90d2a0b0c2d2800705f60bbc2d185850b16172c2c480bb082a01fc02d85a901b606f400d810107d203ac00887330a4e3544242842b010603d406b882c81b716a404d86db0d3e1b74354869505de168c2c2858b0b9616942c488c7117a0fa407580110e66149c6a884850856020c07a88d101af0ae412b82608177169429585a30382096403f838500b6039c585407f962a3a8c5288a070052044c51f400786d2168c2d28065006a001c0e081bb162a01fc12c8276814b168c0528a5b00ce001a054c5cb0b4a180c13640a5814a02a2014c5cb0b4a1aec01440a593fa29242e585a5014a04640b78029018902a652485cb13fa029408c86f70189022e0c88343046100b6016808b068d00b606b836908de061c06d82bf01361b8c31c86dd0c8a03dc529829b08de0bec13485850b16172c2d280dd192a05bc52182b90152075405d802d03f9037615f80f714a6168c2808129020614645348a430152001a06dc0f71531035e06b846f030e035c03285a300ce005c023840713ea030e52382bf0b961694061816f0206325206bc5a301ae0366033840681af019c2d185a5002e011c5908305037e17b42b6858108be2992045c27d0115034e06181190dee28a2045c0bf01160b0c54c80d301ee0192069c2c314920ff408c80a50dee28b2061c5a30b4a04640898a25018628ba052c0a51469031e03281f9013502a60898a0a808f168c00b8046814b27f40898a48813b0dfc551408983522a3203dc2d91b85018616c84891a0202941d185571c99007e330807b1af1003e030800f003d00861f5848906e60d5200fc01f004202a2030c09d10aa01844c380d305a625e4459828512e61e2c03f85cf124a09e406380a908c61c2c044896081a722cc04e885501a6249415780fa81a722cc04e885500c225cc3c58279148a258415a8b0f085a1ca204ec09d001e22cc0308973003e154c0e18ef1090235544b0409d924a22cc15786a080c322cc04e8855001e007c0e18553130e35e432286631de2034c03e8d5500c1034e04e8855001e007c0e18d790c8a198c4c3806105a2354c0c883f8813b02744928987076e22ca068c0b5012503362088d79002102b60568b07137502b610988c901361b743228f60814f225c4988b07125e1ebc49940a391821204040409b81ee171405685ab0b5a35fc4e0844706dd017602e8626812701746b2408d80ba1eca042c05d1a9101ae02e808480af0174304405380ba1ae201bc05d0c69008601084dd05da070445a822701ba151c2ab879100a60f52010c021186e1b7401b40218042169407b85cd014e0054051402180d6137407b808d116a229c219802107da22ac09780e8804322d401086dd0d7a03dc21988a701be015c413855309d6100c55c408d81ee35844b1809b01ce2c12035c08d036a03dc0498d53014603dc0538eed00d5029e1698826812702340da84dd01ee024c03586dd0146209c42780e71f05028e148855306b5024e68380670b0e151c1b08a8b14ee07b4505408d89ba089c00b4087897e075c2b8408193a6235c0408b071399020604088750522021c4ba852d088e2742040c08102422732040c08712ea020433f899a810f021c4e9853d0b8a1b743228a11139a3d8446b4087902a10fc4d9408191ae274c3c68abd1029019601a8087011a021c0da808100ca1fb401a84cf0a8213d45ab8e8301521c0c23281bb09921f3c167827905ce0332043c0870f9e01943f680351af21924326865f01260ebc39e82130a3e0f9c40f40938f9e204c040881908fe00d42d085c90aa62c1c40f40878102206403287ed006a1c9c1678279099a) (q (ReplayFast.packedGroup 6 0x1a2038c003042501b6001840680d7000c0924067800630aa031c0031785017e001873480bb000c3be40598006232a02bc0031295015600188a280a7000c448404f800622fa026c00311f1012e00188608093000c43d40478006212a021c003110d01060018956807f000c4e1403d8006277a01dc003135900de00188ea806b000c41e4033800621aa018c003106500be1f880048007002c001401b89160072001cb070032026c36e8645000600bc018809b0dce199c36e864501ee000c5fa88310e6235e40db801a8063220466688e4805f000c4248ccd113d00861b18d170e79000e00580190005005623b8004801b0e0c0024003802a000c01b800d0061000e26e8015006e1aa434a864500660024066807d001a03dc0018445005d000e0018005169a008405340039a42010c00e83270006029a019c015001a03dc3d78099104a1c945a680430009005600a80330f5e01cc4124033802a00dc018c6451ec220d200ac031001e03dc01b86bd09ce00cc00a803508aa2dcc6f5809b0db61a7c07b803b000a01cc4508d4f003900ce01b80f709ce242426c8031001e1a5426e80c9000a028c0c980a705b201c2018c049006e1aa434a8009006610b401e84bf090a010401f849b000a00c41aa86ab012900c601b80a7166223040188862808301dc306403f9bd60bd41a385710e320ea201ecdeb002606240c7814309760d1c39583b8806737ac19a852104f6111c26184bd0412063c019834d114a0bd416184c90ae206ac15840378dba026a019c189031e077c0ce81b0806319140e18d78805f20a43d78862805b10c4007402993ca00644a788e305de13b4350800b10fd009e02f8058803b24ec3f48027005224dc00e84550012003a014c0270ee21512013c89901361b7432280a701ce198200ec8991276005400580ad0d9e210c2968742800300043074009867a0fcc020822d0052002424e801d060e0b9416081a9193d0096274801080130cf47b8833d1a4200a418385c30012000419e822308310026016833d07660eb42c9854d0012103c01340098002170c19e8697004a00fc00481a1042d00962e18593005a153419e869707660eb401283ab0002164c57380630a960fd42c7833d0d2e354429082db1c66059c16181dd056600bc0278b8f02322c62017cc07160607cc60b402d8052000419e84190766152431b80f11f1615c2014c5c30002088a013c0d5009a0e82012c59704f600f420c401f9b3a083c6d7401380021732005c0011a0d001604080130016007c5838911000a0a8c4e540058026007c00c800b160e2444143894105ba13cc1008005058d007e00980490017004c04d86e70cce1b6c67786e30d821b7432b80f7053616a400c801f004a21143978b591b3a009c6a68159048e02d41e7802900ae0814310800b033e049c16640258026026c00f8b07004a1b6c67780f7003200341bb889b16b2187c6a640258dba19144388ccd11a1007e00f802480530b646d782cb0afe0a2c14481270c4a188c359803700d6156c028850a803f004c04d86dd0c8a007a012c01301ee00640a4889a803735fc37386670db633bc36e865700b22c445ac8d4d1b3a009c0af824d016a0f3c10240198002340a009c0011a0602044a182d9002621cc07d88d48027235404081471285001e195800e800b0b8414386590cba1b7c32887051cee0a944d74001800e004c00285890ae2006c23e800102f23772000c025000a172c185801907fa0b0c00040258b12001c00d847d002600142b883db1bf1006e1d7806d002600142b883db0c1a12746fc8ddd02ee006400285a30b0a162c2e5808706160b0c15c8088800f004c003847502e6001403c40078036001c6da83b48037161c2a840078032001a000ca8103da000200cc01900360da40098485000a172c2ba85710a56150c132855709723b4c11b802513ea298c52c8a611876295c52d804b077e090415582a7145e29740b08084804b168c203880500b5006600285750ae2168c02680cf0032001a00dc029005a003c00d8379070e2a9a00dc02d001e00142ba8571140a0dc41be8a0305f22802009c005005e004c00d8025150e2a5451f82bf055607b45394025800a00bc423804b00620da400985a508be12a425f8025146a28cc51e8a4105860f0417e83e3146e1a24122805c804b00142ba85430ae2168c6dc80250a02078c003402f800a15d401883690026006c2d289fb140a28244f78a07005e0f041cb8a0300a2117c35d89fd095227c415483e302be27fc344824500a500c600d802d800a15c42ba85a509e200b400785a508c207d2009c01b000a15c42ba85a3006206d4009801704ca011c02a8033000a15c42b185870992172c2c483190dc2265423b82f50a923aa2019c5a30066231c56089bc806703d42ab85a500ce3124466878d0136264c2c486dd0d2a1aa473d80330101019e2c2858b05aa0ae40244055800a0152023c0050aea15c42d1803100320134132804700ab282454481ed14e9011e2128046809b0f647044047800a2a0c50181ed14e100c600d80050ae2155c2ba85a30b9600c400385131da6033c11b8047080e016c0cb8425150607cc501404794ce10945304031800a15c42ba80310a26001a018c0050aea168c2a3804d003615c42e580071da6033c11b80310732011c4fa8a6314ce) (ReplayFast.packedGroup 5 0x7c2ea85d3090a123c24a8247001a048c6c681990a2e06e40e280b50115008e58e8027090a123c091800c803f1bfc38286450cae199c6bc86611c222b7469f81b900720384120815301a10056014820d000a005402c800900ee006c0384015806e006402a82d9000a01640018553003e004423f800900ee0054038401f92121bfc2ce8b531af600bc012401b80321d3a00bc019006e0b6402a4015808a004e017807308e601cc0178014800f0024002c019005a0014009800b006200dc56c800700fa1b1c3318bf4802700b40028013002e2b64003807d0dda35ac14e8663050a3bc400d803b003e012a00dc07d000e3bc456c86ef0d361bb46b5829d0cc60a1400d8f4f085e03f400f803c803700fc00f80328027001c00b800500fa004c05780648027008c0164005805a001402780130046012a009c0050076013c01680670d410016016801715b2001c01a8037001600c416c801b0902004c002848500b216cc0a04005897e04dc002401b806e2c1c369865f00a6006c0324035805a005c01a86490c86191432f8cef0cc6002c02482d91a7e36740bd8269097e0d242b84049960e000c0218f5f013e14ac2688070806b19840738064805b015400b8007160e000c0058047038629bc6bc852b0c92197c268809f00e1005e00b802d13d6011a016c01700aa029c1938ad9000e333432685c90902022200bc0170076013c14282d9004613fc0254023876e00ea00bc327002e008c583800280470ee4037800b006200dc16c8c2719be3c3200dc2d900f6021c2f7817b1abe004200bc9eb064e006c583801700ca0b0c0738b8f1602004a00dc1b509ea01b2007c041009a006c4b840078016003c02b8b070006154c2e3804b0086179c024800700461cf403884c70b62023c058803280470e8c0118072801f015c58380030aa6002c0258043001e00b4019400f800612a42a985c70006001c02f80331e9e1a4c6b5800f019613cc2de82010e9200d2007c003000e3d3c34c86c10cfa16cc038840b098e01dc3ad850b0a0e02140078493092a0944059808c80af2c1c0018553001600cc02185b3088e01c42638553009600cc1f485c700ae12dc03a408f850a015a031c0630b5e335a045c0e10125022603983b2810f05f403d40538006002c01b80570aee16c42da84e300e2014c29582f680c7018c01e8487007d00160398004801f0e3c0074085871a003a041c34f001d02061a8800e80ff14ec0074079887e003a03bc353001d001623d800480e70ebc002406185b2015c23f84a30af201841b64057960e000c2a98029801600c200dc01b00ad000e001802880cb000c03240698006))) (q (ReplayFast.packedGroup 3 0x131c20685d2801f001400480030aa6070c006cd790c92197c00d800e800300143d38019050a0104002801d00ba00240038003008e154c0e18065052601e432486430cbe193c34f85bb09ae01340178b47001a0c9c20c80ef001e0004015400f801e000a006c019008e070c2a98024800f002c0028009000e01ac00c8041002a000c00681c31af2192431f836709e5001e00a800d050a007c003400f80e2102c74f4007801a001c00a8003038635e43218cef0032007403b80710032006c2798561001e18dc060402580fe29ba00fc2d909fd003600c80150006001403480470066010c0328009004616cc02880810106) (q (ReplayFast.packedGroup 2 0xc400d80ab00e1001e005800500120004001859d003200dc02a8061002100060058001000a001c004c0130ac60282003c0050012002c26c80210002001c231809700c5000600280090006002c000804300b6154c0064001800a0004005800f0066008c13485b305b200240038003003615c4038840b0aae) (ReplayFast.packedGroup 0 0xa024400180190002005c003800b00aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21402 : (runProg 6 (evenMask 217) (s21402,get4 s21402 0) p21402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h68 h76 h78 h84 h90 h93 h102 h104 h107 h117 h120 h124 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4863 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R Z5998 u68 68),Z1023,Z1023⟩,⟨Z2151,(R Z7358 u28 28),Z2151,Z2151⟩,Z3376⟩,⟨⟨(R u7 Z314 7),(R Z5302 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R Z6494 u28 28),Z1235,Z1235⟩,⟨(R u62 Z2354 62),(R Z7633 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3661⟩,⟨⟨Z519,Z5448,Z519,Z519⟩,⟨Z1643,(R Z6782 u68 68),Z1643,Z1643⟩,Z2629,Z3883⟩,⟨⟨(R Z780 u14 14),(R Z5697 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1833,Z7049,Z1833,Z1833⟩,(R u57 Z2947 57),Z4474⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4896 u76 76) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),Z6094,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,Z7461,Z2198,Z2198⟩,Z3443⟩,⟨⟨(R u71 Z332 71),(R Z5347 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,Z6614,Z1361,Z1361⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7739 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3718⟩,⟨⟨(R Z572 u28 28),Z5591,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1698 65),(R Z6803 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2661,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5773 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z7123 u104 104),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5237,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z6222,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2252,(R (R Z7526 u28 28) u104 104),Z2252,Z2252⟩,Z3550⟩,⟨⟨Z387,(R (R Z5381 u90 90) u127 127),Z387,Z387⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z6721 u28 28) u68 68),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7777 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3780⟩,⟨⟨(R u78 Z690 78),Z5626,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u102 Z1751 102),(R (R Z6839 u28 28) u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2695,(R Z4264 u90 90)⟩,⟨⟨(R u20 Z879 20),(R (R Z5810 u107 107) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1986 7),Z7157,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4731 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5275 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z6374,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7590 u28 28),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3614⟩,⟨⟨Z443,(R Z5403 u90 90),Z443,Z443⟩,⟨(R u29 Z1566 29),(R Z6746 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2579,Z3861⟩,⟨⟨(R u7 Z722 7),(R Z5670 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,(R (R Z6875 u68 68) u104 104),Z1814,Z1814⟩,(R u120 (R u117 Z2852 117) 120),Z4322⟩,⟨⟨(R Z964 u84 84),(R Z5855 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7248 u28 28),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3322,(R (R Z4794 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4869 u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z6018 u68 68),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2160,Z7404,Z2160,Z2160⟩,Z3384⟩,⟨⟨(R u71 Z319 71),(R Z5315 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z6522,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2404,(R Z7693 u28 28),Z2404,Z2404⟩,Z3689⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5466,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1655 u128 128),(R Z6787 u68 68),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2635,Z3907⟩,⟨⟨(R u78 Z788 78),(R Z5753 u107 107),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1837,Z7075,Z1837,Z1837⟩,(R u121 Z2952 121),(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5198 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z6114,Z1105,Z1105⟩,⟨Z2210,Z7472,Z2210,Z2210⟩,Z3469⟩,⟨⟨(R u7 Z336 7),(R (R Z5354 u90 90) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,Z6638,Z1373,Z1373⟩,⟨Z2454,(R (R Z7749 u28 28) u104 104),Z2454,Z2454⟩,Z3735⟩,⟨⟨(R u78 Z626 78),(R Z5608 u107 107),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1720,(R Z6811 u68 68),Z1720,Z1720⟩,Z2665,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5781 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1899 102),(R (R Z7132 u28 28) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z3019 57),Z4654⟩⟩,⟨⟨⟨Z88,Z5241,Z88,Z88⟩,⟨(R u7 Z1141 7),(R Z6310 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2256,Z7532,Z2256,Z2256⟩,Z3568⟩,⟨⟨(R u1 Z401 1),(R (R Z5385 u90 90) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z6731 u68 68),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z7800,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3817⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5633,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u102 Z1757 102),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u117 Z2761 117),(R Z4282 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5822 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z7167,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5279 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6394,Z1182,Z1182⟩,⟨Z2299,(R Z7594 u28 28),Z2299,Z2299⟩,Z3620⟩,⟨⟨Z460,(R (R Z5411 u90 90) u127 127),Z460,Z460⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6753 u68 68),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2585,Z3866⟩,⟨⟨(R u71 Z736 71),(R Z5674 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z6881 u68 68),Z1818,Z1818⟩,(R u117 Z2863 117),(R Z4362 u124 124)⟩,⟨⟨(R u20 Z973 20),(R Z5954 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2086 57),(R Z7253 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3333,(R (R Z4829 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,Z6050,Z1079,Z1079⟩,⟨Z2171,Z7416,Z2171,Z2171⟩,Z3390⟩,⟨⟨(R u71 Z324 71),(R (R Z5325 u90 90) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1296,(R Z6542 u28 28),Z1296,Z1296⟩,⟨Z2415,(R Z7713 u104 104),Z2415,Z2415⟩,Z3696⟩,⟨⟨Z550,Z5482,Z550,Z550⟩,⟨(R u1 Z1663 1),(R Z6791 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2645,(R (R Z3987 u76 76) u90 90)⟩,⟨⟨(R u78 Z800 78),(R (R Z5759 u107 107) u124 124),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1844,(R Z7090 u104 104),Z1844,Z1844⟩,(R u121 Z2957 121),Z4562⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5202 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z6182,Z1114,Z1114⟩,⟨Z2244,Z7494,Z2244,Z2244⟩,Z3475⟩,⟨⟨(R u7 Z340 7),(R Z5358 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z6682 u104 104),Z1389,Z1389⟩,⟨Z2463,(R Z7755 u28 28),Z2463,Z2463⟩,Z3754⟩,⟨⟨(R Z651 u93 93),(R Z5615 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1735 u38 38),(R (R Z6819 u28 28) u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2674,Z4229⟩,⟨⟨(R u65 Z856 65),(R (R Z5794 u107 107) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1957 102),(R Z7136 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3029 57),Z4674⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5249 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z6334,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2260,(R Z7558 u104 104),Z2260,Z2260⟩,Z3575⟩,⟨⟨(R u65 Z421 65),(R Z5391 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z6737 u68 68),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2541 121),(R Z7823 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨Z705,(R Z5642 u127 127),Z705,Z705⟩,⟨Z1770,(R Z6849 u68 68),Z1770,Z1770⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4287 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5831 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),Z7199,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4783 u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5286,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u20 Z1199 20),Z6422,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2319 u61 61),(R Z7607 u104 104),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3641⟩,⟨⟨(R u78 Z484 78),Z5435,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1614,(R (R Z6759 u68 68) u104 104),Z1614,Z1614⟩,(R Z2607 u118 118),Z3875⟩,⟨⟨(R u71 Z745 71),Z5680,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,Z6939,Z1823,Z1823⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z4436 u107 107)⟩,⟨⟨(R u20 Z980 20),(R Z5966 u68 68),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2115 121),Z7265,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351,(R (R Z4840 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4887 u76 76) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z6074,Z1088,Z1088⟩,⟨(R Z2187 u110 110),Z7437,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3424⟩,⟨⟨(R u71 Z328 71),(R (R Z5343 u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6562 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2429,Z7727,Z2429,Z2429⟩,Z3712⟩,⟨⟨Z557,(R Z5502 u127 127),Z557,Z557⟩,⟨(R u1 Z1675 1),(R (R Z6796 u28 28) u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2651,(R Z4002 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5766 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1858,Z7104,Z1858,Z1858⟩,(R (R u121 Z2964 121) u125 125),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5210,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1126 u118 118),Z6202,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2248,Z7515,Z2248,Z2248⟩,Z3512⟩,⟨⟨(R u7 Z344 7),(R Z5374 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z6717 u68 68),Z1393,Z1393⟩,⟨(R Z2479 u64 64),(R Z7763 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3763⟩,⟨⟨(R u78 Z683 78),(R Z5620 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u102 Z1744 102),(R Z6832 u68 68),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u20 Z2681 20),(R Z4250 u127 127)⟩,⟨⟨Z873,(R (R Z5801 u107 107) u127 127),Z873,Z873⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z7153 u104 104),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R u57 Z3033 57),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5268 u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1163 71),Z6358,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2279,Z7584,Z2279,Z2279⟩,Z3593⟩,⟨⟨(R u65 Z428 65),(R Z5397 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1557 29),(R Z6742 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7828,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3854⟩,⟨⟨(R u7 Z714 7),(R Z5663 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z6865 u68 68),Z1788,Z1788⟩,Z2842,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u20 Z926 20),(R Z5842 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2022 71),Z7224,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3317,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5293,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u120 Z1223 120),Z6446,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7616,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3647⟩,⟨⟨Z500,(R Z5441 u124 124),Z500,Z500⟩,⟨Z1633,(R Z6775 u68 68),Z1633,Z1633⟩,Z2613,Z3879⟩,⟨⟨(R u71 Z751 71),(R Z5691 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z7042,Z1827,Z1827⟩,(R u57 Z2940 57),(R Z4462 u124 124)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5982 u68 68),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z2131 u107 107),Z7275,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3359,(R (R Z4848 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4866 u76 76) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1025 29),(R Z6002 u68 68),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z2154,Z7398,Z2154,Z2154⟩,Z3378⟩,⟨⟨(R u7 Z315 7),(R Z5305 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z6506,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2360 62),Z7634,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3663⟩,⟨⟨Z531,(R Z5452 u124 124),Z531,Z531⟩,⟨Z1644,(R (R Z6783 u28 28) u68 68),Z1644,Z1644⟩,Z2632,Z3885⟩,⟨⟨(R Z782 u14 14),(R Z5700 u124 124),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1834,Z7050,Z1834,Z1834⟩,(R (R u57 Z2948 57) u61 61),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),Z6098,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2204,(R Z7463 u104 104),Z2204,Z2204⟩,Z3446⟩,⟨⟨(R u71 Z333 71),(R (R Z5350 u90 90) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),Z6622,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2451 u127 127),(R Z7741 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3722⟩,⟨⟨Z599,Z5592,Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z6806 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2662,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5774,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z7129 u28 28),Z1871,Z1871⟩,(R u126 (R u121 Z2996 121) 126),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5238 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z6226,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2253,(R Z7527 u28 28),Z2253,Z2253⟩,Z3563⟩,⟨⟨(R u1 Z389 1),(R (R Z5382 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z6724 u68 68),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7780,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3786⟩,⟨⟨(R u78 Z692 78),(R Z5630 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1752,(R (R Z6840 u28 28) u68 68),Z1752,Z1752⟩,(R u120 Z2698 120),(R Z4266 u90 90)⟩,⟨⟨Z882,(R (R (R Z5816 u107 107) u124 124) u127 127),Z882,Z882⟩,⟨(R u7 Z1987 7),(R Z7163 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5276 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z6382 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R Z7591 u28 28),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,Z3615⟩,⟨⟨Z450,(R (R Z5406 u90 90) u124 124),Z450,Z450⟩,⟨(R Z1600 u93 93),(R Z6747 u68 68),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2581,Z3862⟩,⟨⟨(R u7 Z723 7),(R Z5671 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),(R (R Z6876 u68 68) u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u120 (R u117 Z2854 117) 120),Z4330⟩,⟨⟨(R Z966 u84 84),(R Z5856 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2055 u56 56),(R Z7249 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3326,(R (R (R Z4797 u76 76) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4870 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u93 93),(R Z6022 u68 68),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2161,(R Z7406 u104 104),Z2161,Z2161⟩,Z3385⟩,⟨⟨(R u71 Z320 71),(R Z5317 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z6526,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2407,(R Z7695 u28 28),Z2407,Z2407⟩,Z3690⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5472 u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1656 u128 128),(R (R Z6788 u68 68) u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2637,(R Z3939 u107 107)⟩,⟨⟨Z794,(R Z5754 u107 107),Z794,Z794⟩,⟨Z1838,Z7078,Z1838,Z1838⟩,(R u121 Z2953 121),(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5199 u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z6130 u28 28),Z1108,Z1108⟩,⟨Z2212,(R Z7481 u104 104),Z2212,Z2212⟩,Z3470⟩,⟨⟨(R u7 Z337 7),(R Z5355 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,Z6646,Z1375,Z1375⟩,⟨Z2455,(R Z7750 u28 28),Z2455,Z2455⟩,Z3737⟩,⟨⟨(R u78 Z629 78),Z5609,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1726,(R (R Z6813 u68 68) u104 104),Z1726,Z1726⟩,Z2666,(R Z4190 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5782 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z7133 u28 28),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u57 Z3020 57),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5245 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z6318,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2257,(R Z7547 u104 104),Z2257,Z2257⟩,Z3569⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z6733 u68 68),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u57 Z2522 57),(R Z7808 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3818⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5636 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1758,(R (R Z6844 u28 28) u68 68),Z1758,Z1758⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4283 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5823,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z7192 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3206 126),(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5283 u107 107) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1183 20),Z6406,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2310,(R Z7595 u28 28),Z2310,Z2310⟩,Z3632⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5417 u90 90) u124 124) u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1604 u127 127),(R (R Z6754 u28 28) u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2586,Z3868⟩,⟨⟨(R u71 Z739 71),(R Z5675 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,(R Z6882 u68 68),Z1819,Z1819⟩,(R u120 Z2911 120),(R Z4366 u127 127)⟩,⟨⟨(R u20 Z974 20),(R Z5957 u68 68),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2089 57),(R Z7254 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3337,(R Z4830 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4881 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1080,Z6054,Z1080,Z1080⟩,⟨Z2177,(R Z7418 u104 104),Z2177,Z2177⟩,Z3413⟩,⟨⟨(R u71 Z325 71),(R (R Z5326 u90 90) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z6550 u28 28) u104 104),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2418,Z7714,Z2418,Z2418⟩,Z3707⟩,⟨⟨Z551,(R Z5487 u127 127),Z551,Z551⟩,⟨(R u1 Z1666 1),(R Z6793 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2646,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z804,(R (R Z5760 u107 107) u127 127),Z804,Z804⟩,⟨Z1846,(R Z7097 u28 28),Z1846,Z1846⟩,(R u121 Z2961 121),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5206 u90 90) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z6190,Z1116,Z1116⟩,⟨Z2245,Z7497,Z2245,Z2245⟩,Z3501⟩,⟨⟨(R u7 Z341 7),(R (R Z5361 u90 90) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R Z6713 u68 68),Z1390,Z1390⟩,⟨Z2472,(R Z7758 u28 28),Z2472,Z2472⟩,Z3756⟩,⟨⟨(R u78 Z679 78),(R Z5616 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1738 u38 38),(R Z6822 u68 68),(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u20 Z2675 20),Z4230⟩,⟨⟨Z859,(R (R Z5795 u107 107) u127 127),Z859,Z859⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z7145,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u57 Z3030 57),(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5252,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),Z6342,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,(R Z7568 u28 28),Z2261,Z2261⟩,Z3579⟩,⟨⟨(R u65 Z422 65),(R Z5392 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z6738 u28 28) u68 68),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2542 121),(R Z7824 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨(R u7 Z707 7),(R Z5645 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R Z6852 u68 68),Z1773,Z1773⟩,(R u62 Z2790 62),(R Z4288 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5837 u124 124) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z7217 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4786 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5290 u124 124),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1206 u56 56),Z6434,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2320 u61 61),(R Z7613 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3642⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5436,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6760 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2608 u118 118),Z3876⟩,⟨⟨(R u71 Z746 71),(R Z5685 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,Z6950,Z1824,Z1824⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),Z4446⟩,⟨⟨(R u20 Z982 20),(R Z5970 u68 68),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2117 121),(R Z7267 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352,(R Z4842 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4888 u76 76) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z6082 u104 104),Z1095,Z1095⟩,⟨(R Z2188 u110 110),(R Z7446 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3425⟩,⟨⟨(R u71 Z329 71),(R Z5344 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z6566 u28 28),Z1341,Z1341⟩,⟨Z2431,(R Z7734 u28 28),Z2431,Z2431⟩,Z3713⟩,⟨⟨Z559,(R (R Z5508 u124 124) u127 127),Z559,Z559⟩,⟨(R u65 Z1689 65),(R Z6799 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,(R Z4010 u76 76)⟩,⟨⟨(R u1 Z825 1),(R Z5767 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1865 u104 104),(R Z7108 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5215,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u118 118),Z6206,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2249,(R Z7517 u104 104),Z2249,Z2249⟩,Z3519⟩,⟨⟨(R u71 Z362 71),(R Z5375 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z6718 u68 68),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2487,(R Z7765 u28 28),Z2487,Z2487⟩,Z3775⟩,⟨⟨(R u78 Z684 78),(R (R Z5623 u107 107) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1746,(R (R Z6834 u68 68) u104 104),Z1746,Z1746⟩,(R u20 Z2682 20),(R Z4254 u90 90)⟩,⟨⟨(R u20 Z875 20),(R Z5802 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1977,Z7154,Z1977,Z1977⟩,(R u57 Z3034 57),(R Z4702 u124 124)⟩⟩,⟨⟨⟨Z163,Z5269,Z163,Z163⟩,⟨(R u71 Z1165 71),(R Z6362 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2289 u107 107) u124 124),Z7585,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,Z3594⟩,⟨⟨(R u65 Z430 65),(R Z5398 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1558,(R (R Z6743 u68 68) u104 104),Z1558,Z1558⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7843 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3858⟩,⟨⟨(R u7 Z716 7),Z5665,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R Z6866 u68 68),Z1790,Z1790⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4310 u90 90) u127 127)⟩,⟨⟨Z943,(R Z5845 u124 124),Z943,Z943⟩,⟨(R u71 Z2023 71),Z7241,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318,(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5296 u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u120 Z1224 120),(R Z6454 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7623 u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3651⟩,⟨⟨Z503,Z5444,Z503,Z503⟩,⟨Z1637,(R Z6776 u68 68),Z1637,Z1637⟩,Z2620,Z3880⟩,⟨⟨Z758,(R Z5692 u127 127),Z758,Z758⟩,⟨Z1828,(R Z7043 u28 28),Z1828,Z1828⟩,(R u57 Z2941 57),(R Z4463 u124 124)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z5986 u68 68),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2136,Z7287,Z2136,Z2136⟩,Z3372,(R (R Z4859 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4867 u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u53 53),(R (R Z6010 u68 68) u104 104),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2157,Z7400,Z2157,Z2157⟩,Z3380⟩,⟨⟨(R u7 Z317 7),(R Z5306 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z6514 u104 104),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2401,(R Z7648 u28 28),Z2401,Z2401⟩,Z3665⟩,⟨⟨(R Z540 u76 76),(R Z5453 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1649,(R Z6785 u68 68),Z1649,Z1649⟩,Z2633,Z3886⟩,⟨⟨Z783,(R Z5701 u127 127),Z783,Z783⟩,⟨Z1835,(R Z7058 u28 28),Z1835,Z1835⟩,(R u121 Z2949 121),Z4482⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5195 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z6102,Z1103,Z1103⟩,⟨Z2207,(R Z7469 u104 104),Z2207,Z2207⟩,Z3447⟩,⟨⟨Z334,(R (R Z5351 u90 90) u127 127),Z334,Z334⟩,⟨(R Z1364 u28 28),Z6626,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7743 u28 28) u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3729⟩,⟨⟨(R u29 Z618 29),(R Z5596 u124 124),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u65 Z1701 65),(R Z6807 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2663,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5777 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u38 38),(R Z7130 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5239,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z6254 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,(R Z7529 u28 28),Z2254,Z2254⟩,Z3564⟩,⟨⟨(R u1 Z392 1),(R (R Z5383 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u29 Z1461 29),(R Z6727 u68 68),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2507,(R Z7798 u104 104),Z2507,Z2507⟩,Z3787⟩,⟨⟨(R u78 Z695 78),(R Z5631 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u102 Z1755 102),(R (R Z6841 u28 28) u68 68),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u120 Z2704 120),(R Z4275 u90 90)⟩,⟨⟨Z884,Z5817,Z884,Z884⟩,⟨(R u7 Z1990 7),(R Z7165 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3097 u28 28) u64 64),(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5277 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z6386,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7592 u28 28) u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3616⟩,⟨⟨Z454,(R (R Z5407 u90 90) u127 127),Z454,Z454⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6750 u68 68),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2582,Z3863⟩,⟨⟨(R u7 Z725 7),(R Z5672 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u107 107),(R Z6878 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u120 (R u117 Z2855 117) 120),Z4342⟩,⟨⟨(R Z968 u84 84),(R (R Z5862 u124 124) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z7250 u28 28),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,Z3327,(R (R (R Z4798 u76 76) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4871 u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R Z6026 u68 68),Z1076,Z1076⟩,⟨Z2162,Z7412,Z2162,Z2162⟩,Z3386⟩,⟨⟨(R u71 Z321 71),(R Z5319 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z6534 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2411,Z7705,Z2411,Z2411⟩,Z3691⟩,⟨⟨Z547,(R (R Z5480 u107 107) u127 127),Z547,Z547⟩,⟨(R Z1658 u128 128),(R Z6789 u68 68),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2642,(R Z3982 u76 76)⟩,⟨⟨(R u78 Z798 78),(R Z5755 u107 107),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1839,Z7079,Z1839,Z1839⟩,(R u121 Z2955 121),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5200 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R Z6150 u104 104),Z1110,Z1110⟩,⟨Z2242,Z7483,Z2242,Z2242⟩,Z3471⟩,⟨⟨(R u7 Z338 7),(R Z5356 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,Z6650,Z1379,Z1379⟩,⟨Z2458,(R Z7751 u28 28),Z2458,Z2458⟩,Z3741⟩,⟨⟨(R u78 Z632 78),Z5610,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1732,(R Z6814 u68 68),Z1732,Z1732⟩,Z2668,Z4203⟩,⟨⟨(R u65 Z853 65),(R (R Z5788 u124 124) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z7134 u28 28),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u57 Z3021 57),(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5246 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z6322,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2258,Z7548,Z2258,Z2258⟩,Z3570⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z6734 u68 68),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z7809 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5637 u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1762,(R (R Z6845 u28 28) u68 68),Z1762,Z1762⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4285 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5827 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),Z7195,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5284 u107 107) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1193 20),(R Z6410 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2316 u61 61),(R Z7596 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3633⟩,⟨⟨(R Z462 u14 14),Z5431,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6756 u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2589,Z3873⟩,⟨⟨(R u71 Z740 71),(R (R Z5678 u107 107) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1820,Z6894,Z1820,Z1820⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z4422⟩,⟨⟨(R u20 Z976 20),(R Z5958 u68 68),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2095 57),(R Z7255 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3339,(R (R Z4836 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4882 u76 76) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R Z6062 u28 28),Z1082,Z1082⟩,⟨(R Z2183 u110 110),Z7420,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3415⟩,⟨⟨(R u71 Z326 71),(R Z5340 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6554 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2420,Z7716,Z2420,Z2420⟩,Z3708⟩,⟨⟨Z553,(R Z5493 u127 127),Z553,Z553⟩,⟨(R u1 Z1672 1),(R Z6794 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2647,(R Z3990 u76 76)⟩,⟨⟨(R Z809 u76 76),Z5761,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1847,Z7100,Z1847,Z1847⟩,(R u121 Z2962 121),(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5207 u90 90) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,(R Z6194 u28 28),Z1119,Z1119⟩,⟨Z2246,(R Z7512 u28 28),Z2246,Z2246⟩,Z3503⟩,⟨⟨(R u7 Z342 7),(R (R Z5362 u90 90) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,(R Z6715 u68 68),Z1391,Z1391⟩,⟨(R Z2475 u64 64),(R (R Z7759 u28 28) u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3760⟩,⟨⟨(R u78 Z680 78),(R Z5617 u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u102 Z1739 102),(R Z6825 u68 68),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u20 Z2676 20),(R Z4245 u124 124)⟩,⟨⟨Z864,(R Z5796 u107 107),Z864,Z864⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z7147 u104 104),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R u57 Z3031 57),(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5256 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),Z6350,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2262,(R Z7578 u28 28),Z2262,Z2262⟩,Z3589⟩,⟨⟨(R u65 Z424 65),(R (R Z5395 u90 90) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z6740 u68 68),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7825 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3835⟩,⟨⟨(R u7 Z710 7),(R Z5646 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1779,(R Z6859 u68 68),Z1779,Z1779⟩,(R (R (R Z2795 u38 38) u53 53) u56 56),(R Z4290 u90 90)⟩,⟨⟨Z917,Z5838,Z917,Z917⟩,⟨(R u71 Z2019 71),Z7220,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z5291 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u120 Z1212 120),Z6438,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2336,Z7614,Z2336,Z2336⟩,Z3644⟩,⟨⟨Z493,Z5437,Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6761 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2611 u118 118),Z3877⟩,⟨⟨(R u71 Z748 71),(R Z5686 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z6961 u28 28),Z1825,Z1825⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z4447⟩,⟨⟨(R u20 Z986 20),(R Z5974 u68 68),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2119 121),(R Z7273 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4889 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1097 u30 30),Z6086,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2194,(R Z7449 u28 28),Z2194,Z2194⟩,Z3427⟩,⟨⟨(R u71 Z330 71),(R Z5345 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,Z6602,Z1355,Z1355⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7737 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3715⟩,⟨⟨Z561,Z5588,Z561,Z561⟩,⟨(R u65 Z1692 65),(R (R Z6801 u68 68) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u1 Z827 1),Z5768,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z7118 u28 28),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5220 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u118 118),(R Z6214 u104 104),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2250,Z7518,Z2250,Z2250⟩,Z3528⟩,⟨⟨(R u71 Z363 71),(R Z5376 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6719 u68 68),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7768 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3776⟩,⟨⟨(R u78 Z686 78),(R (R Z5624 u107 107) u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u102 Z1749 102),(R Z6835 u68 68),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u20 Z2686 20),(R Z4262 u90 90)⟩,⟨⟨(R u20 Z877 20),(R (R Z5806 u107 107) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1981 7),Z7155,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121),(R Z4706 u127 127)⟩⟩,⟨⟨⟨Z194,Z5270,Z194,Z194⟩,⟨(R u71 Z1167 71),Z6366,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7588 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3596⟩,⟨⟨Z436,(R (R Z5401 u90 90) u124 124),Z436,Z436⟩,⟨Z1560,(R Z6744 u68 68),Z1560,Z1560⟩,⟨Z2560,(R Z7844 u104 104),Z2560,Z2560⟩,Z3859⟩,⟨⟨(R u7 Z719 7),Z5666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R Z6867 u68 68),Z1791,Z1791⟩,(R (R Z2849 u53 53) u56 56),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z954,(R Z5846 u127 127),Z954,Z954⟩,⟨(R Z2052 u38 38),(R Z7243 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3319,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R Z5297 u127 127),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u120 Z1228 120),Z6466,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7624 u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3656⟩,⟨⟨Z514,(R Z5445 u107 107),Z514,Z514⟩,⟨Z1638,(R Z6779 u68 68),Z1638,Z1638⟩,Z2623,Z3881⟩,⟨⟨Z777,Z5693,Z777,Z777⟩,⟨Z1829,Z7046,Z1829,Z1829⟩,(R u57 Z2945 57),(R Z4464 u124 124)⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R (R Z5990 u28 28) u68 68),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z2140,(R Z7322 u28 28),Z2140,Z2140⟩,Z3373,(R Z4861 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4868 u76 76) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1053 117),(R Z6014 u68 68),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2159,(R Z7401 u28 28),Z2159,Z2159⟩,Z3382⟩,⟨⟨(R u71 Z318 71),(R (R Z5312 u124 124) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6518,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2402,(R Z7688 u28 28),Z2402,Z2402⟩,Z3670⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5465,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1654 u128 128),(R Z6786 u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2634,(R Z3895 u76 76)⟩,⟨⟨(R u78 Z787 78),(R (R Z5707 u124 124) u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1836,(R Z7072 u28 28),Z1836,Z1836⟩,(R u121 Z2951 121),Z4486⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5196 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,Z6110,Z1104,Z1104⟩,⟨Z2209,Z7470,Z2209,Z2209⟩,Z3449⟩,⟨⟨(R u7 Z335 7),(R Z5353 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z6634 u104 104),Z1372,Z1372⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7748 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3733⟩,⟨⟨(R Z621 u14 14),(R Z5597 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1712,(R (R Z6808 u28 28) u68 68),Z1712,Z1712⟩,Z2664,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z5778 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7131 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3018,Z4650⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z6294,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2255,(R Z7530 u28 28),Z2255,Z2255⟩,Z3566⟩,⟨⟨(R u1 Z398 1),(R (R Z5384 u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z6729 u68 68),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7799,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3789⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5632,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u102 Z1756 102),(R (R Z6842 u28 28) u68 68),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R (R Z2716 u84 84) u124 124),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z897,(R Z5821 u124 124),Z897,Z897⟩,⟨(R u7 Z1992 7),(R Z7166 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3191 62),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5278 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z6390,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z7593 u28 28),Z2295,Z2295⟩,Z3619⟩,⟨⟨Z456,(R (R Z5410 u90 90) u124 124),Z456,Z456⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6751 u68 68),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2584,Z3864⟩,⟨⟨(R u71 Z733 71),(R Z5673 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),(R Z6879 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u120 Z2858 120),Z4350⟩,⟨⟨(R u20 Z971 20),(R (R Z5868 u124 124) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2083,(R (R Z7252 u28 28) u104 104),Z2083,Z2083⟩,Z3328,(R Z4826 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z6042,Z1077,Z1077⟩,⟨Z2166,(R Z7413 u28 28),Z2166,Z2166⟩,Z3388⟩,⟨⟨(R u71 Z322 71),(R Z5320 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z6538 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2413,(R Z7707 u104 104),Z2413,Z2413⟩,Z3694⟩,⟨⟨Z548,Z5481,Z548,Z548⟩,⟨Z1659,(R Z6790 u68 68),Z1659,Z1659⟩,Z2643,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u78 Z799 78),(R Z5756 u107 107),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1842,(R Z7085 u28 28),Z1842,Z1842⟩,(R u121 Z2956 121),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5201 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,Z6178,Z1113,Z1113⟩,⟨Z2243,(R Z7491 u28 28),Z2243,Z2243⟩,Z3472⟩,⟨⟨(R u7 Z339 7),(R Z5357 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,(R Z6674 u104 104),Z1388,Z1388⟩,⟨Z2459,(R Z7752 u28 28),Z2459,Z2459⟩,Z3752⟩,⟨⟨Z638,Z5611,Z638,Z638⟩,⟨(R Z1734 u38 38),(R Z6815 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u20 Z2670 20),Z4221⟩,⟨⟨(R u65 Z854 65),(R Z5790 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7135 u28 28),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u57 Z3022 57),(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5248,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6330 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,(R Z7557 u104 104),Z2259,Z2259⟩,Z3572⟩,⟨⟨(R u65 Z418 65),(R Z5390 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R Z6735 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7810 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3824⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5641 u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1767,(R (R Z6846 u28 28) u68 68),Z1767,Z1767⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4286 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5830 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z7198,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231,(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨Z247,Z5285,Z247,Z247⟩,⟨Z1196,Z6418,Z1196,Z1196⟩,⟨(R Z2318 u61 61),Z7605,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3635⟩,⟨⟨(R u78 Z473 78),Z5433,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1606,(R Z6757 u68 68),Z1606,Z1606⟩,Z2602,Z3874⟩,⟨⟨(R u71 Z742 71),(R (R Z5679 u107 107) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z6896 u104 104),Z1822,Z1822⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z4434 u107 107)⟩,⟨⟨(R u20 Z977 20),(R Z5962 u68 68),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2099 57),Z7258,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3341,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4883 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,Z6070,Z1083,Z1083⟩,⟨(R Z2185 u110 110),(R Z7434 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3422⟩,⟨⟨(R u71 Z327 71),(R Z5342 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R Z6558 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2423,(R Z7723 u104 104),Z2423,Z2423⟩,Z3710⟩,⟨⟨Z555,(R Z5498 u127 127),Z555,Z555⟩,⟨(R u1 Z1674 1),(R Z6795 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2649,(R Z3998 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5762,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1852,(R Z7102 u104 104),Z1852,Z1852⟩,(R u121 Z2963 121),(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5209,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u118 118),Z6198,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2247,Z7513,Z2247,Z2247⟩,Z3505⟩,⟨⟨(R u7 Z343 7),(R (R Z5373 u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,(R Z6716 u68 68),Z1392,Z1392⟩,⟨(R Z2477 u64 64),(R (R Z7761 u28 28) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3762⟩,⟨⟨(R u78 Z681 78),(R Z5619 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u102 Z1743 102),(R (R Z6829 u28 28) u68 68),(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2680,(R Z4247 u124 124)⟩,⟨⟨(R u20 Z866 20),(R (R Z5800 u107 107) u124 124),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7152,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u57 Z3032 57),(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5257 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z6354,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2264,Z7581,Z2264,Z2264⟩,Z3591⟩,⟨⟨(R u65 Z427 65),(R (R Z5396 u90 90) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1554 29),(R Z6741 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u121 Z2548 121),Z7827,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3840⟩,⟨⟨(R u7 Z713 7),(R (R Z5652 u124 124) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R (R Z6864 u68 68) u104 104),Z1787,Z1787⟩,Z2825,(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u20 Z922 20),(R Z5841 u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2021 71),(R Z7222 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),Z5292,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u120 Z1217 120),Z6442,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7615,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3645⟩,⟨⟨Z496,Z5438,Z496,Z496⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6762 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2612 u118 118),Z3878⟩,⟨⟨(R u71 Z749 71),Z5687,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,Z6983,Z1826,Z1826⟩,(R u57 Z2939 57),Z4450⟩,⟨⟨(R u20 Z989 20),(R Z5978 u68 68),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2128 121),Z7274,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355,(R (R Z4847 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4892 u76 76) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),Z6090,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2196,(R Z7450 u28 28),Z2196,Z2196⟩,Z3439⟩,⟨⟨(R u71 Z331 71),(R Z5346 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z6610 u104 104),Z1358,Z1358⟩,⟨(R Z2449 u107 107),(R Z7738 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3716⟩,⟨⟨Z564,(R Z5589 u107 107),Z564,Z564⟩,⟨(R u65 Z1694 65),(R Z6802 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2660,(R Z4022 u76 76)⟩,⟨⟨(R u1 Z828 1),(R Z5772 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1867 u68 68) u104 104),Z7121,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5221 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z6218,Z1129,Z1129⟩,⟨Z2251,(R Z7524 u28 28),Z2251,Z2251⟩,Z3531⟩,⟨⟨(R u71 Z368 71),(R (R Z5380 u90 90) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z6720 u68 68),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7769,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3778⟩,⟨⟨(R u78 Z689 78),Z5625,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u102 Z1750 102),(R Z6836 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u120 Z2693 120),(R Z4263 u90 90)⟩,⟨⟨(R u20 Z878 20),(R (R Z5809 u107 107) u124 124),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u7 Z1984 7),Z7156,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3092 u64 64),(R (R Z4730 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5271,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z6370,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z7589 u28 28),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,Z3613⟩,⟨⟨Z440,(R (R Z5402 u90 90) u127 127),Z440,Z440⟩,⟨(R u29 Z1564 29),(R Z6745 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2576,Z7849,Z2576,Z2576⟩,Z3860⟩,⟨⟨(R u7 Z720 7),Z5667,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),(R (R Z6874 u68 68) u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2850 u56 56),Z4318⟩,⟨⟨Z958,(R (R Z5852 u124 124) u127 127),Z958,Z958⟩,⟨(R (R Z2053 u38 38) u56 56),Z7245,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3320,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R Z5301 u124 124),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R Z1229 u84 84),(R Z6474 u104 104),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2351 62),Z7627,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3658⟩,⟨⟨Z515,Z5447,Z515,Z515⟩,⟨Z1640,(R Z6780 u68 68),Z1640,Z1640⟩,Z2625,Z3882⟩,⟨⟨(R Z779 u14 14),(R Z5696 u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1831,(R Z7048 u104 104),Z1831,Z1831⟩,(R u57 Z2946 57),(R Z4466 u127 127)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5994 u68 68),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2149,(R Z7343 u28 28),Z2149,Z2149⟩,Z3375,(R Z4862 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21402 ok21402)
