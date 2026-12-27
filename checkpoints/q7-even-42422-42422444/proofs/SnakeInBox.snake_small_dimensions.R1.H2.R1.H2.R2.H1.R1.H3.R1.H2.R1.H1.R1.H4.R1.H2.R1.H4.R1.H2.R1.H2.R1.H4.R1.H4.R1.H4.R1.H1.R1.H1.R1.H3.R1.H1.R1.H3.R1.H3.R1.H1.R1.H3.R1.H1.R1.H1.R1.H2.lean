import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20554 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 125352782102586) (lf 1138821) (lf 1138821)) (node (lf 3557179412) (lf 828747003226963980) (lf 3557179412) (lf 3557179412)) (lf 17248821457) (lf 8043735262827291246616)) (node (node (lf 14161191059) (lf 1026930673317609544) (lf 14161191059) (lf 14161191059)) (node (lf 35738356162593) (lf 7010555471708161441828) (lf 35738356162593) (lf 35738356162593)) (lf 69826572574823) (lf 1117015863359963164)) (node (node (lf 12819095707) (lf 8855464095949909688410) (lf 12819095707) (lf 12819095707)) (lf 927853687049044106) (lf 2105581) (lf 864790091615698996)) (node (node (lf 163834346438699) (lf 16845947030) (lf 163834346438699) (lf 163834346438699)) (lf 1728659) (lf 954873081494143048) (lf 1117002670965063734))) (node (node (node (lf 11074117765) (lf 8265096213702441074752) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091751) (lf 936849886958714892) (lf 105015777091751) (lf 105015777091751)) (lf 6778552356) (lf 8855446045267516456984)) (node (node (lf 99516071190661) (lf 8486457149184428113996) (lf 99516071190661) (lf 99516071190661)) (node (lf 15235326147) (lf 7231979457584931782704) (lf 15235326147) (lf 15235326147)) (lf 16175194289) (lf 864785690750566444)) (node (node (lf 12013887651) (lf 136354475098208) (lf 12013887651) (lf 12013887651)) (lf 130305886871693) (lf 3162411) (lf 8412670159695316156468)) (node (node (lf 130304007577765) (lf 138000119152682) (lf 130304007577765) (lf 130304007577765)) (lf 2023623) (lf 16644137086) (lf 1117015865104793654))) (node (node (node (lf 147337511141389) (lf 8855464081656258527296) (lf 147337511141389) (lf 147337511141389)) (node (lf 136901614297269) (lf 936830091722489876) (lf 136901614297269) (lf 136901614297269)) (lf 131407143297191) (lf 819740897981153308)) (node (node (lf 12282224791) (lf 136353133084748) (lf 12282224791) (lf 12282224791)) (node (lf 125908377182403) (lf 8781650085962545086532) (lf 125908377182403) (lf 125908377182403)) (lf 2023669) (lf 1117002670293975084)) (node (node (lf 125906229502117) (lf 136354877915238) (lf 125906229502117) (lf 125906229502117)) (lf 16040714443) (lf 900805696709787676) (lf 1008905281033994292)) (node (node (lf 16040583343) (lf 138004682702958) (lf 16040583343) (lf 16040583343)) (lf 16711950549) (lf 810731502924365848) (lf 1026926274868150330))) (node (node (node (lf 1302667) (lf 918844283602698312) (lf 1302667) (lf 1302667)) (node (lf 34088820293658) (lf 101165404782618) (lf 34088820293658) (lf 34088820293658)) (lf 1117024664420122824) (lf 1117004868243521564)) (node (node (lf 981871590588432522) (lf 1026937271729553492) (lf 981871590588432522) (lf 981871590588432522)) (lf 15503777987) (lf 2007269) (lf 1117018063456993324)) (node (node (lf 12416508041) (lf 138001863737412) (lf 12416508041) (lf 12416508041)) (lf 132506252353741) (lf 16644472884) (lf 1026920777309962294)) (node (node (lf 12953460881) (lf 114361558433872) (lf 12953460881) (lf 12953460881)) (lf 69825498701915) (lf 8855301930079440338968) (lf 136353132675130)))) (node (node (node (node (lf 1204363) (lf 8456585274) (lf 1204363) (lf 1204363)) (node (lf 99517816152213) (lf 765688905285763084) (lf 99517816152213) (lf 99517816152213)) (lf 7181475939) (lf 8855392002071987912728)) (node (node (lf 1220629) (lf 1035937872572366920) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 8781505953182282924068) (lf 106115691389105) (lf 106115691389105)) (lf 1080995317645164718) (lf 1117024659453116444)) (node (node (lf 14966841503) (lf 1080983764853407834) (lf 14966841503) (lf 14966841503)) (lf 1679437) (lf 69826908110910) (lf 8412616116499787612212)) (node (node (lf 95668988559498) (lf 1130496975293464602) (lf 95668988559498) (lf 95668988559498)) (lf 5704925252) (lf 981896878281670732) (lf 8043735279319965663286))) (node (node (node (lf 13221798021) (lf 954868682575216704) (lf 13221798021) (lf 13221798021)) (node (lf 100617327796375) (lf 7674755338759085572108) (lf 100617327796375) (lf 100617327796375)) (lf 9003074083391570215076) (lf 1026904286380720152)) (node (node (lf 117108525670533) (lf 8265123241897275113548) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 909834889216999492) (lf 14161633475) (lf 14161633475)) (lf 16175177905) (lf 94566456180780)) (node (node (lf 11611185315) (lf 1035953265735155812) (lf 11611185315) (lf 11611185315)) (lf 1062963875027697860) (lf 3260721) (lf 954862085505450036)) (node (node (lf 1062946280693907596) (lf 138002669289552) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1108007568218308758) (lf 8412417942723020161048) (lf 1026920779055136822))) (node (node (node (lf 112710479093893) (lf 1117019164310814784) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639129) (lf 855785094202769428) (lf 12416639129) (lf 12416639129)) (lf 16712081639) (lf 864776894657544220)) (node (node (lf 10268893333) (lf 8855419056655101018196) (lf 10268893333) (lf 10268893333)) (lf 125908377247941) (lf 2056439) (lf 8265096202707324796972)) (node (node (lf 12282290339) (lf 136355549003888) (lf 12282290339) (lf 12282290339)) (lf 8781650092566125297862) (lf 85771235967004) (lf 1035926877456089140)) (node (node (lf 167133284016172) (lf 1130534363252768862) (lf 167133284016172) (lf 167133284016172)) (lf 1794139) (lf 7822239225953552613400) (lf 136352327270458))) (node (node (node (lf 1695903) (lf 954873079279550536) (lf 1695903) (lf 1695903)) (node (lf 35738356244535) (lf 936849887898239002) (lf 35738356244535) (lf 35738356244535)) (lf 60480320782378) (lf 1117009266290098204)) (node (node (lf 15944730714125) (lf 1035944470984310868) (lf 15944730714125) (lf 15944730714125)) (lf 114912455614601) (lf 8523800631) (lf 136350985437228)) (node (node (lf 11879620745) (lf 138003608567902) (lf 11879620745) (lf 11879620745)) (lf 8265082710607389065360) (lf 1008906381418037302) (lf 136351656132662)) (node (node (lf 1466419) (lf 108864402948158) (lf 1466419) (lf 1466419)) (lf 15101321375) (lf 8265042148516679974936) (lf 116556688949306)))) (node (node (node (node (lf 1597587) (lf 8412616123096857378880) (lf 1597587) (lf 1597587)) (node (lf 9002839869819446395028) (lf 936825693675978764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15369789603) (lf 8412697165899917639704)) (node (node (lf 46732801187861) (lf 1080973869248757832) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115624272048) (lf 828759099868315690) (lf 106115624272048) (lf 106115624272048)) (lf 1974385) (lf 8264952087519248678956)) (node (node (lf 53330676293657) (lf 8486529217773582450784) (lf 53330676293657) (lf 53330676293657)) (lf 44535388872717) (lf 17249018081) (lf 1117002670830846004)) (node (node (lf 24741897609229) (lf 1130514567479771162) (lf 24741897609229) (lf 24741897609229)) (lf 14295916693) (lf 136353670062164) (lf 1117009268034928694))) (node (node (node (lf 13490135177) (lf 1117012567240949824) (lf 13490135177) (lf 13490135177)) (node (lf 9076653869361651925158) (lf 828747003763834900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911075) (lf 136349643423768)) (node (node (lf 7822122132367603810436) (lf 1117015866581188684) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 46734412161093) (lf 1071971072872398928) (lf 46734412161093) (lf 46734412161093)) (lf 141303419117745) (lf 8855301941074556616748)) (node (node (lf 125905692565667) (lf 1080989262411546724) (lf 125905692565667) (lf 125905692565667)) (lf 1062962225558880396) (lf 2031755) (lf 8855419039062914973748)) (node (node (lf 11879702695) (lf 1130514568553513002) (lf 11879702695) (lf 11879702695)) (lf 1745049) (lf 702645113209454616) (lf 136351656525878))) (node (node (node (lf 7526974222789667537028) (lf 105561572851776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416622745) (lf 765696609114996762) (lf 12416622745) (lf 12416622745)) (lf 16712081637) (lf 8043645193033766928412)) (node (node (lf 828746454143238280) (lf 8486511196778003169364) (lf 828746454143238280) (lf 828746454143238280)) (lf 8412670172896167502018) (lf 2056419) (lf 954857687458938924)) (node (node (lf 1035927981531652258) (lf 16845439008) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 62128917192781) (lf 94567328596012) (lf 1080962874132480052)) (node (node (lf 132503030849709) (lf 12349145120) (lf 132503030849709) (lf 132503030849709)) (lf 50033282596890) (lf 954846689523875864) (lf 1026930672914726970))) (node (node (node (lf 11879456909) (lf 8855419050058031251528) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372719) (lf 114361557975072) (lf 106115691372719) (lf 106115691372719)) (lf 16175177901) (lf 8486484144393913319452)) (node (node (lf 17594132365324) (lf 1117024663211212884) (lf 17594132365324) (lf 17594132365324)) (lf 14027399305) (lf 16577781943) (lf 8043600170231632674868)) (node (node (lf 1351817) (lf 1103489670777962516) (lf 1351817) (lf 1351817)) (lf 8855446076609772716176) (lf 109960491499578) (lf 8412580088802280210486)) (node (node (lf 12282405043) (lf 1071964472581406788) (lf 12282405043) (lf 12282405043)) (lf 1843297) (lf 8855337958876459368472) (lf 1080983764853276730)))) (node (node (node (node (lf 10000343173) (lf 900825487046672448) (lf 10000343173) (lf 10000343173)) (node (lf 64875347238962) (lf 828759097855049740) (lf 64875347238962) (lf 64875347238962)) (lf 1876069) (lf 1117012564556595224)) (node (node (lf 117108525670547) (lf 1080973870188331080) (lf 117108525670547) (lf 117108525670547)) (node (lf 140750441873584) (lf 7231979454286396899370) (lf 140750441873584) (lf 140750441873584)) (lf 62129789599792) (lf 7084369473998944649260)) (node (node (lf 15235063971) (lf 1035951066711900256) (lf 15235063971) (lf 15235063971)) (lf 43985633050636) (lf 17248821441) (lf 8855355988668131672116)) (node (node (lf 24741830492172) (lf 138002265882656) (lf 24741830492172) (lf 24741830492172)) (lf 1728663) (lf 136354072715354) (lf 8855419040162426601526))) (node (node (node (lf 1400971) (lf 8855446067257749012544) (lf 1400971) (lf 1400971)) (node (lf 9076653868811560468630) (lf 765693303332274196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911047) (lf 810733701947621404)) (node (node (lf 10268893331) (lf 1117019165116121164) (lf 10268893331) (lf 10268893331)) (node (lf 112713432342723) (lf 8781532989073698357310) (lf 112713432342723) (lf 112713432342723)) (lf 811091) (lf 8265042159511796252716)) (node (node (lf 15369347237) (lf 1080989263351119972) (lf 15369347237) (lf 15369347237)) (lf 14966989007) (lf 136349643530264) (lf 8486511179185817124916)) (node (node (lf 12819226795) (lf 1130534360165761072) (lf 12819226795) (lf 12819226795)) (lf 2040009) (lf 7379508360984463310872) (lf 900825483422728250))) (node (node (node (lf 1187979) (lf 8486421118188385828936) (lf 1187979) (lf 1187979)) (node (lf 16711622809) (lf 122058139943006) (lf 16711622809) (lf 16711622809)) (lf 16712081609) (lf 1116998271173656604)) (node (node (lf 120407060603027) (lf 1008922873220038740) (lf 120407060603027) (lf 120407060603027)) (lf 8412670172896167501956) (lf 1859763) (lf 1117012565898772524)) (node (node (lf 1368229) (lf 138000521560112) (lf 1368229) (lf 1368229)) (lf 132505178595533) (lf 1008900883859898412) (lf 136351522471988)) (node (node (lf 11879686289) (lf 882798994580340778) (lf 11879686289) (lf 11879686289)) (lf 1126021967331803290) (lf 7822284261949826400280) (lf 136352864206906))) (node (node (node (lf 14027202705) (lf 8855446071655795523656) (lf 14027202705) (lf 14027202705)) (node (lf 105565935550622) (lf 936859778536783904) (lf 105565935550622) (lf 105565935550622)) (lf 1080994217999302828) (lf 981870489130188828)) (node (node (lf 10537353356) (lf 8855446081551400173658) (lf 10537353356) (lf 10537353356)) (lf 113813212455107) (lf 2039993) (lf 136351521914932)) (node (node (lf 1515657) (lf 138000119021610) (lf 1515657) (lf 1515657)) (lf 14295916739) (lf 2031674) (lf 8412616117599299239990)) (node (node (lf 12282388627) (lf 7010429357724455305228) (lf 12282388627) (lf 12282388627)) (lf 53332622835744) (lf 8265060162915189489688) (lf 1035951066443415610))))) (node (node (node (node (node (lf 1204357) (lf 136354877718586) (lf 1204357) (lf 1204357)) (node (lf 29140413874196) (lf 7010456379322219577356) (lf 29140413874196) (lf 29140413874196)) (lf 140752589668560) (lf 8265096191712208519192)) (node (node (lf 10403111059) (lf 8855464086054305038408) (lf 10403111059) (lf 10403111059)) (node (lf 4362584112) (lf 936849888569327652) (lf 4362584112) (lf 4362584112)) (lf 69826438324327) (lf 1117018062383251484)) (node (node (lf 14966579355) (lf 1117018066544001114) (lf 14966579355) (lf 14966579355)) (lf 981897982156300426) (lf 140754267570412) (lf 8855301945472603127860)) (node (node (lf 783720904639398026) (lf 138004682424430) (lf 783720904639398026) (lf 783720904639398026)) (lf 14698569923) (lf 981894679258415176) (lf 900819989488533558))) (node (node (node (lf 13221601413) (lf 8486457142587358347328) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091735) (lf 1071957875780075532) (lf 105015777091735) (lf 105015777091735)) (lf 15906676963) (lf 1117015863091527704)) (node (node (lf 117108257235077) (lf 954875278302806092) (lf 117108257235077) (lf 117108257235077)) (node (lf 13624729795) (lf 882809992917844030) (lf 13624729795) (lf 13624729795)) (lf 141303419363537) (lf 900814488306401324)) (node (node (lf 15235113123) (lf 1117024664016519264) (lf 15235113123) (lf 15235113123)) (lf 130306155323589) (lf 3195179) (lf 954862084163272756)) (node (node (lf 130303739076749) (lf 138000521805872) (lf 130303739076749) (lf 130303739076749)) (lf 1630359) (lf 7822122132363240767512) (lf 1026920777712959542))) (node (node (node (lf 95118293082253) (lf 1117018064799170624) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953526455) (lf 7453223277486374420500) (lf 12953526455) (lf 12953526455)) (lf 9076870067985174806694) (lf 7084369465202851627036)) (node (node (lf 819742003801809042) (lf 8412697198885266473044) (lf 819742003801809042) (lf 819742003801809042)) (lf 125907840344261) (lf 2056437) (lf 900814491930394668)) (node (node (lf 125905692565637) (lf 136355548889194) (lf 125905692565637) (lf 125905692565637)) (lf 14966972615) (lf 918820095219302428) (lf 1026919678201331764)) (node (node (lf 1450033) (lf 1130511271360757822) (lf 1450033) (lf 1450033)) (lf 15101239449) (lf 8855247886883911794712) (lf 1035933474257109050))) (node (node (node (lf 1433739) (lf 8043735289215570313288) (lf 1433739) (lf 1433739)) (node (lf 34088820228122) (lf 855768595756744730) (lf 34088820228122) (lf 34088820228122)) (lf 61030076604459) (lf 8043735265026314502172)) (node (node (lf 1286173) (lf 1035944469642133588) (lf 1286173) (lf 1286173)) (lf 1035941177416278210) (lf 2007253) (lf 1035922479409578028)) (node (node (lf 1515687) (lf 16845947016) (lf 1515687) (lf 1515687)) (lf 123709085556881) (lf 136351522578484) (lf 1035927976698921014)) (node (node (lf 16174817457) (lf 122058139828318) (lf 16174817457) (lf 16174817457)) (lf 15101321435) (lf 1116998270905221144) (lf 1008922871206674490)))) (node (node (node (node (lf 1335435) (lf 136355548889146) (lf 1335435) (lf 1335435)) (node (lf 101716973625493) (lf 101164465258508) (lf 101716973625493) (lf 101716973625493)) (lf 7181492323) (lf 1117009266021662744)) (node (node (lf 29139004497941) (lf 8855473093253559795784) (lf 29139004497941) (lf 29139004497941)) (node (lf 141300197744825) (lf 104465954029630) (lf 141300197744825) (lf 141300197744825)) (lf 131957436039342) (lf 136349911859228)) (node (node (lf 35736342732825) (lf 136354072445018) (lf 35736342732825) (lf 35736342732825)) (lf 44535388921925) (lf 69826907979838) (lf 8486403092794760036404)) (node (node (lf 1417261) (lf 1130500273828397082) (lf 1417261) (lf 1417261)) (lf 5704925204) (lf 1008918476045942860) (lf 8265096208204882935862))) (node (node (node (lf 7231862348606289805445) (lf 8265123235300205346880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015642742935) (lf 693635708623208468) (lf 105015642742935) (lf 105015642742935)) (lf 1892455) (lf 1117019161626460184)) (node (node (lf 117110136348821) (lf 8412697194487219961932) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235375299) (lf 936856486981271620) (lf 15235375299) (lf 15235375299)) (lf 132507057660081) (lf 7379562415175108132908)) (node (node (lf 12148056227) (lf 8855473108646722584676) (lf 12148056227) (lf 12148056227)) (lf 936861435992506508) (lf 3285391) (lf 8412697181293080428596)) (node (node (lf 1062944631225090188) (lf 138003608813662) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1843413) (lf 8486204919017992585240) (lf 1117019163639726134))) (node (node (node (lf 112711552835717) (lf 1035933475868033088) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953526453) (lf 936849887495585812) (lf 12953526453) (lf 12953526453)) (lf 1974503) (lf 981870486714007580)) (node (node (lf 10268893321) (lf 1117012568583127124) (lf 10268893321) (lf 10268893321)) (lf 117111747289221) (lf 2023651) (lf 8412670155297269645356)) (node (node (lf 12282355879) (lf 137998105640972) (lf 12282355879) (lf 12282355879)) (lf 1712209) (lf 1080949681804935196) (lf 8855473082258443518004)) (node (node (lf 1369155863667154988) (lf 12349259912) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 52232909840411) (lf 8412535036313332006936) (lf 105561572507706))) (node (node (node (lf 1695919) (lf 8855392028460266979400) (lf 1695919) (lf 1695919)) (node (lf 69823350956091) (lf 7674755346455666966554) (lf 69823350956091) (lf 69823350956091)) (lf 58830449360938) (lf 954848891365916700)) (node (node (lf 18143888187405) (lf 1080980466318524500) (lf 18143888187405) (lf 18143888187405)) (lf 1646789) (lf 2040055) (lf 94566456573996)) (node (node (lf 1450149) (lf 138004682309742) (lf 1450149) (lf 1450149)) (lf 8855378520966094717072) (lf 16644489270) (lf 7379562420672666271798)) (node (node (lf 3691421747) (lf 936853185225162814) (lf 3691421747) (lf 3691421747)) (lf 14967070927) (lf 8412616101106624823320) (lf 1008926169741606970)))) (node (node (node (node (lf 1597603) (lf 900825485704495168) (lf 1597603) (lf 1597603)) (node (lf 1098977826827436180) (lf 828752500785184780) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15504007363) (lf 8486484142194890063896)) (node (node (lf 99516071190675) (lf 136352864485448) (lf 99516071190675) (lf 99516071190675)) (node (lf 1153027620231119024) (lf 882806693443436586) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129856716849) (lf 810742498040643628)) (node (node (lf 1297089473536073756) (lf 1026943867457142880) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 43985633099844) (lf 17249018049) (lf 900818889976905780)) (node (node (lf 26941055082509) (lf 1130534358689366042) (lf 26941055082509) (lf 26941055082509)) (lf 14295802005) (lf 1008926172627337306) (lf 954863185017077814))) (node (node (node (lf 900803498022609028) (lf 981890280339488832) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 9076653869361651925142) (lf 7010456383720266088468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15504007367) (lf 1116987276057215004)) (node (node (lf 7822230220957885309074) (lf 8486529206778466173004) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 55530505183301) (lf 891820491110121534) (lf 55530505183301) (lf 55530505183301)) (lf 9445818464107209818288) (lf 1116998272247398444)) (node (node (lf 125906229436579) (lf 136354743533668) (lf 125906229436579) (lf 125906229436579)) (lf 1062963875027648652) (lf 774702708119928856) (lf 1117012566435643444)) (node (node (lf 12819243183) (lf 1130534359763107882) (lf 12819243183) (lf 12819243183)) (lf 1843401) (lf 7379472332187444281368) (lf 100064014712886))) (node (node (node (lf 7527046280383705464964) (lf 1117024661869035584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622837) (lf 12349390998) (lf 16711622837) (lf 16711622837)) (lf 1974501) (lf 8412580074508629049372)) (node (node (lf 1269787) (lf 1008922871877861460) (lf 1269787) (lf 1269787)) (lf 7822338331541218279556) (lf 2056403) (lf 8265123224305089069100)) (node (node (lf 11879637157) (lf 16443031688) (lf 11879637157) (lf 11879637157)) (lf 62128917192777) (lf 109962706092076) (lf 136351522308148)) (node (node (lf 12953460911) (lf 12349390984) (lf 12953460911) (lf 12953460911)) (lf 122610245001371) (lf 1026904284635545624) (lf 1035937872303685690))) (node (node (node (lf 14026940557) (lf 1117012567777820744) (lf 14026940557) (lf 14026940557)) (node (lf 106115691372703) (lf 882809985133166624) (lf 106115691372703) (lf 106115691372703)) (lf 15906676941) (lf 981870487788011548)) (node (node (lf 86322065875085) (lf 1080980467258097748) (lf 86322065875085) (lf 86322065875085)) (lf 1646729) (lf 2023607) (lf 819754095341912116)) (node (node (lf 12416589961) (lf 137999045279770) (lf 12416589961) (lf 12416589961)) (lf 6107603027) (lf 123154631229498) (lf 8486367065097252634678)) (node (node (lf 12148170915) (lf 747678911399362572) (lf 12148170915) (lf 12148170915)) (lf 53332689952801) (lf 1117002668951797784) (lf 136354072313914)))) (node (node (node (node (lf 11074084997) (lf 7822338327135587500096) (lf 11074084997) (lf 11074084997)) (node (lf 105015777091763) (lf 7010555458514021908492) (lf 105015777091763) (lf 105015777091763)) (lf 6778798148) (lf 981868290106933272)) (node (node (lf 117110136283283) (lf 136352864649288) (lf 117110136283283) (lf 117110136283283)) (node (lf 13356277955) (lf 7674701312056231444522) (lf 13356277955) (lf 13356277955)) (lf 7583957040) (lf 7379517379178834346028)) (node (node (lf 11476983971) (lf 8855473106447699329120) (lf 11476983971) (lf 11476983971)) (lf 130306155323595) (lf 1157561459784024256) (lf 1117004869854134324)) (node (node (lf 97318390292621) (lf 138003608223776) (lf 97318390292621) (lf 97318390292621)) (lf 1827015) (lf 136354743804004) (lf 1117012566569861174))) (node (node (node (lf 1663115) (lf 1117015865775882304) (lf 1663115) (lf 1663115)) (node (lf 106115288719541) (lf 101165002129428) (lf 106115288719541) (lf 106115288719541)) (lf 16040911015) (lf 8855247889082935050268)) (node (node (lf 10671562903) (lf 136353132920908) (lf 10671562903) (lf 10671562903)) (node (lf 117111478853827) (lf 1071965575716913214) (lf 117111478853827) (lf 117111478853827)) (lf 811059) (lf 8486403088396713525292)) (node (node (lf 12148056197) (lf 136354743697508) (lf 12148056197) (lf 12148056197)) (lf 16040730831) (lf 774704907143184412) (lf 1008905279691817012)) (node (node (lf 16040452267) (lf 138001461477438) (lf 16040452267) (lf 16040452267)) (lf 1646745) (lf 7822230218754297856024) (lf 954868679756480570))) (node (node (node (lf 1302673) (lf 918844282260521032) (lf 1302673) (lf 1302673)) (node (lf 9150449853405433594008) (lf 130854232965230) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 2040049) (lf 864776898818342940)) (node (node (lf 711654513434574986) (lf 8486529211176512684116) (lf 711654513434574986) (lf 711654513434574986)) (lf 13490512067) (lf 1728691) (lf 8412724198492798189612)) (node (node (lf 12416589991) (lf 16443179144) (lf 12416589991) (lf 12416589991)) (lf 123709085556937) (lf 94567328989228) (lf 900819985864540214)) (node (node (lf 16174686381) (lf 104465953783870) (lf 16174686381) (lf 16174686381)) (lf 1126020317460381850) (lf 8265006119719660945432) (lf 109959619084346))) (node (node (node (lf 10134659219) (lf 1117015866312753224) (lf 10134659219) (lf 10134659219)) (node (lf 105565935485086) (lf 999913472794427424) (lf 105565935485086) (lf 105565935485086)) (lf 1957999) (lf 8412724189696705167388)) (node (node (lf 86321998758028) (lf 1117015867520712794) (lf 86321998758028) (lf 86321998758028)) (lf 120410416455883) (lf 2056411) (lf 7379562419573154644020)) (node (node (lf 828759099600830600) (lf 138000521674800) (lf 828759099600830600) (lf 828759099600830600)) (lf 14295916691) (lf 16644137018) (lf 8486403093894271664182)) (node (node (lf 819754100241744018) (lf 891794099475218444) (lf 819754100241744018) (lf 819754100241744018)) (lf 6510215200) (lf 8412634115505134338072) (lf 136354475016250))))) (node (node (node (node (node (lf 1335429) (lf 126452293746746) (lf 1335429) (lf 1335429)) (node (lf 3557064724) (lf 891797398010150924) (lf 3557064724) (lf 3557064724)) (lf 1859683) (lf 8412670144302153367576)) (node (node (lf 12013723795) (lf 1117018065336041544) (lf 12013723795) (lf 12013723795)) (node (lf 4362584096) (lf 1071957877390688292) (lf 4362584096) (lf 4362584096)) (lf 131957436235982) (lf 1117019161894895644)) (node (node (lf 12819095703) (lf 1026940570264436826) (lf 12819095703) (lf 12819095703)) (lf 981896882577490058) (lf 69826438225983) (lf 1116998272784269364)) (node (node (lf 95669055742090) (lf 1130493676758532122) (lf 95669055742090) (lf 95669055742090)) (lf 14698569875) (lf 1008916277022687304) (lf 7822338321638029361206))) (node (node (node (lf 11074183301) (lf 8855392024062220468288) (lf 11074183301) (lf 11074183301)) (node (lf 101717107859607) (lf 7231979437793722482700) (lf 101717107859607) (lf 101717107859607)) (lf 15369789637) (lf 8486529178191163850776)) (node (node (lf 117110136316053) (lf 8855392030659290234956) (lf 117110136316053) (lf 117110136316053)) (node (lf 14161600707) (lf 936853188446388286) (lf 14161600707) (lf 14161600707)) (lf 132507191877809) (lf 94565114003500)) (node (node (lf 1351717) (lf 1080987064327864416) (lf 1351717) (lf 1351717)) (lf 130306155323533) (lf 3178801) (lf 8855392017465150701620)) (node (node (lf 792728653582860428) (lf 16845947046) (lf 792728653582860428) (lf 792728653582860428)) (lf 2023575) (lf 8043483061248158040088) (lf 8855464076158700388406))) (node (node (node (lf 112710479126669) (lf 1026926276613275712) (lf 112710479126669) (lf 112710479126669)) (node (lf 106115288719513) (lf 7453250299084138692628) (lf 106115288719513) (lf 106115288719513)) (lf 16175128805) (lf 8264961085922410414108)) (node (node (lf 1253401) (lf 8486484175180238897236) (lf 1253401) (lf 1253401)) (lf 125908377215173) (lf 2007251) (lf 1117004869317263404)) (node (node (lf 125906229436549) (lf 131949851967594) (lf 125906229436549) (lf 125906229436549)) (lf 16040714439) (lf 981870490002604060) (lf 1117018063993864244)) (node (node (lf 62126769446957) (lf 1130525565817438282) (lf 62126769446957) (lf 62126769446957)) (lf 15101141145) (lf 1116991673835356184) (lf 105560230330426))) (node (node (node (lf 1695883) (lf 8412670170690432434248) (lf 1695883) (lf 1695883)) (node (lf 32438948806682) (lf 108861986177050) (lf 32438948806682) (lf 32438948806682)) (lf 60480320979018) (lf 8412670146501176623132)) (node (node (lf 18143888236565) (lf 8855473099850629562452) (lf 18143888236565) (lf 18143888236565)) (lf 5369307204) (lf 2007221) (lf 1117019162968637484)) (node (node (lf 1368201) (lf 138002266390602) (lf 1368201) (lf 1368201)) (lf 132506252353681) (lf 954863185889493046) (lf 100062672142390)) (node (node (lf 132504104607889) (lf 130854232850542) (lf 132504104607889) (lf 132504104607889)) (lf 123710025195727) (lf 7527172385566955733016) (lf 1026937269984591930)))) (node (node (node (node (lf 1597579) (lf 16644030522) (lf 1597579) (lf 1597579)) (node (lf 1098979476296319140) (lf 855760899175350284) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15504023779) (lf 954846692342661144)) (node (node (lf 46731190542357) (lf 1117019164847685704) (lf 46731190542357) (lf 46731190542357)) (node (lf 141300197744817) (lf 13289062566) (lf 141300197744817) (lf 141300197744817)) (lf 1080995317645164718) (lf 7379508371979579588652)) (node (node (lf 53328528777241) (lf 1117024663613866074) (lf 53328528777241) (lf 53328528777241)) (lf 44535388921869) (lf 69826371108926) (lf 900818888634728500)) (node (node (lf 26941055131685) (lf 138001058578458) (lf 26941055131685) (lf 26941055131685)) (lf 46734747664404) (lf 136353133191244) (lf 8486457137089800208438))) (node (node (node (lf 9731907717) (lf 8486484164185122619456) (lf 9731907717) (lf 9731907717)) (node (lf 135802505322647) (lf 747682210471165972) (lf 135802505322647) (lf 135802505322647)) (lf 64878568857698) (lf 136349643259928)) (node (node (lf 117110136283269) (lf 1117012568046256204) (lf 117110136283269) (lf 117110136283269)) (node (lf 8338874188302428700867) (lf 936859785516154954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17248952529) (lf 8043645201829859950636)) (node (node (lf 15369281699) (lf 1117019166726733924) (lf 15369281699) (lf 15369281699)) (lf 8707800064226900869260) (lf 3187075) (lf 8486484157588052852788)) (node (node (lf 1062946280693858444) (lf 138004682555502) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1745097) (lf 8855139800492854706200) (lf 1035927978309894198))) (node (node (node (lf 112711552966797) (lf 1080969471202246720) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288703129) (lf 999900282278887444) (lf 106115288703129) (lf 106115288703129)) (lf 2040039) (lf 136349911302172)) (node (node (lf 12416393367) (lf 981901275455766612) (lf 12416393367) (lf 12416393367)) (lf 125907840311429) (lf 2023635) (lf 8855392013067104190508)) (node (node (lf 15503581351) (lf 16845553800) (lf 15503581351) (lf 15503581351)) (lf 53331750395977) (lf 136349911965724) (lf 1117019163505508404)) (node (node (lf 11879702701) (lf 13288784008) (lf 11879702701) (lf 11879702701)) (lf 51683154083914) (lf 1116992773347000344) (lf 918844280247222330))) (node (node (node (lf 927837191354318986) (lf 1117009269242888264) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 69823350956087) (lf 107764488110112) (lf 69823350956087) (lf 69823350956087)) (lf 16175177957) (lf 8265123215508996046876)) (node (node (lf 17594132414484) (lf 136353669791828) (lf 17594132414484) (lf 17594132414484)) (lf 13490495625) (lf 16712130743) (lf 1117024660526858284)) (node (node (lf 12416491657) (lf 137999850504204) (lf 12416491657) (lf 12416491657)) (lf 8855446076609906966672) (lf 136351656796214) (lf 7822284278442500816950)) (node (node (lf 3959857203) (lf 1071961174046523454) (lf 3959857203) (lf 3959857203)) (lf 14967070879) (lf 8486403077401597247512) (lf 1026940568519524410)))) (node (node (node (node (lf 873787397950750852) (lf 8855337980866691924032) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1098979476296204436) (lf 7010501415318493364236) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15504007331) (lf 981868288764755992)) (node (node (lf 117108257235091) (lf 109959619362888) (lf 117108257235091) (lf 117108257235091)) (node (lf 140750441922744) (lf 936849888971980842) (lf 140750441922744) (lf 140750441922744)) (lf 7584202832) (lf 1116991675177533484)) (node (node (lf 11476967587) (lf 1117018066946654304) (lf 11476967587) (lf 11476967587)) (lf 43985633099788) (lf 17248952545) (lf 8265060178308352278580)) (node (node (lf 26391299309604) (lf 16845684768) (lf 26391299309604) (lf 26391299309604)) (lf 1098995421161226388) (lf 14630600794) (lf 8412697182392592056374))) (node (node (node (lf 1155211) (lf 8412724209487914467392) (lf 1155211) (lf 1155211)) (node (lf 9076626847213796245654) (lf 891797398547021844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007335) (lf 8043591149838238384156)) (node (node (lf 7822230218758660702340) (lf 1117018065604477004) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 55531042054213) (lf 7453367415764194721854) (lf 55531042054213) (lf 55531042054213)) (lf 974947) (lf 864785694911365164)) (node (node (lf 12148121765) (lf 125352782151780) (lf 12148121765) (lf 12148121765)) (lf 14027448523) (lf 819738704393715736) (lf 981883683269722164)) (node (node (lf 16040468655) (lf 138001058758704) (lf 16040468655) (lf 16040468655)) (lf 2040033) (lf 8043555118842196099096) (lf 1117024661197946934))) (node (node (node (lf 7527046286980976582794) (lf 1080969472141819968) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953526425) (lf 104465953898558) (lf 12953526425) (lf 12953526425)) (lf 2040037) (lf 8486367050803601473564)) (node (node (lf 50031738724379) (lf 8855446078252865290324) (lf 50031738724379) (lf 50031738724379)) (lf 8412634141899923931268) (lf 2056371) (lf 8486484153190006341676)) (node (node (lf 12416508069) (lf 16845684872) (lf 12416508069) (lf 12416508069)) (lf 114912858317001) (lf 119858310889516) (lf 98964503085108)) (node (node (lf 132504104607919) (lf 13288915080) (lf 132504104607919) (lf 132504104607919)) (lf 1126021967331868874) (lf 136349642866712) (lf 109958276907066))) (node (node (node (lf 11879456905) (lf 981894678385999944) (lf 11879456905) (lf 11879456905)) (node (lf 864796144030826654) (lf 936856480001851424) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906676909) (lf 8855419025868775440412)) (node (node (lf 86321998758028) (lf 136353669955668) (lf 86321998758028) (lf 86321998758028)) (lf 1663051) (lf 2040055) (lf 900818886352912436)) (node (node (lf 1515697) (lf 16845553696) (lf 1515697) (lf 1515697)) (lf 1745107) (lf 868410) (lf 864791191127326774)) (node (node (lf 12148170899) (lf 6272559594774731063308) (lf 12148170899) (lf 12148170899)) (lf 6510329936) (lf 900803496814116888) (lf 119855223881786)))) (node (node (node (node (lf 13221568645) (lf 8855355995265201438784) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957927) (lf 882806691430170636) (lf 101717107957927) (lf 101717107957927)) (lf 6778798116) (lf 8412724187497681911832)) (node (node (lf 99516339658901) (lf 8043735291414593568844) (lf 99516339658901) (lf 99516339658901)) (node (lf 13624713411) (lf 8781505956480817807402) (lf 13624713411) (lf 13624713411)) (lf 16175194349) (lf 819749697295401004)) (node (node (lf 12013854883) (lf 1117019166458298464) (lf 12013854883) (lf 12013854883)) (lf 114912724082829) (lf 3195149) (lf 8043735278220454035508)) (node (node (lf 95119232770189) (lf 138001058660388) (lf 95119232770189) (lf 95119232770189)) (lf 2023647) (lf 16644137066) (lf 981884782781349942))) (node (node (node (lf 1155085) (lf 8486529200181396406336) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 855765297221861396) (lf 12416639157) (lf 12416639157)) (lf 16577781959) (lf 1116991674103791644)) (node (node (lf 12282175639) (lf 1117024662674341964) (lf 12282175639) (lf 12282175639)) (node (lf 117111747289283) (lf 8781587032269226901566) (lf 117111747289283) (lf 117111747289283)) (lf 679987) (lf 900814490588217388)) (node (node (lf 15369412773) (lf 136354877751398) (lf 15369412773) (lf 15369412773)) (lf 13893198023) (lf 819740903416971292) (lf 8855446060660679245876)) (node (node (lf 12819226791) (lf 138002266783818) (lf 12819226791) (lf 12819226791)) (lf 2039961) (lf 8043591147639215128600) (lf 981890277923356730))) (node (node (node (lf 1433745) (lf 8855355999663247949896) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 91269800132634) (lf 34638576050203) (lf 34638576050203)) (lf 1974473) (lf 1117002669220233244)) (node (node (lf 981871590655615114) (lf 8855464092651374805076) (lf 981871590655615114) (lf 981871590655615114)) (lf 13893165251) (lf 9224480056518695862450) (lf 1117015864433705004)) (node (node (lf 11879637129) (lf 16845832328) (lf 11879637129) (lf 11879637129)) (lf 132505178579145) (lf 16644407340) (lf 954863182198292534)) (node (node (lf 132504104607917) (lf 107764488667204) (lf 132504104607917) (lf 132504104607917)) (lf 9224371956382669815962) (lf 8412580072309605793816) (lf 954875276826345530))) (node (node (node (lf 10403094675) (lf 1008916276150272072) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 828755800930730020) (lf 105015575691422) (lf 105015575691422)) (lf 62129856929895) (lf 8486511165991677591580)) (node (node (lf 10537304204) (lf 8486529214475047567450) (lf 10537304204) (lf 10537304204)) (lf 120410282221763) (lf 2105595) (lf 8043645206227906461748)) (node (node (lf 1400875) (lf 16845832342) (lf 1400875) (lf 1400875)) (lf 1794259) (lf 119859653066816) (lf 900819988146356278)) (node (node (lf 1482805) (lf 747682209934295052) (lf 1482805) (lf 1482805)) (lf 15101321425) (lf 8855355973274968883224) (lf 1080989262411497530))))) (node (node (node (node (node (lf 1597573) (lf 16643866682) (lf 1597573) (lf 1597573)) (node (lf 101716973740181) (lf 7674539165976971395084) (lf 101716973740181) (lf 101716973740181)) (lf 6913040483) (lf 8486457120597125791768)) (node (node (lf 12013756563) (lf 1026930674659786824) (lf 12013756563) (lf 12013756563)) (node (lf 4362469408) (lf 7231979450987862016036) (lf 4362469408) (lf 4362469408)) (lf 131957436235950) (lf 136349911695388)) (node (node (lf 14966579351) (lf 1117019166055645274) (lf 14966579351) (lf 14966579351)) (lf 981897982089117834) (lf 69826908110942) (lf 7527172400960118521908)) (node (node (lf 94569476931722) (lf 137999850618906) (lf 94569476931722) (lf 94569476931722)) (lf 1744981) (lf 954875280517398604) (lf 1117004869988352054))) (node (node (node (lf 13221666949) (lf 1117009268706017344) (lf 13221666949) (lf 13221666949)) (node (lf 105015642841239) (lf 8781505939988143390732) (lf 105015642841239) (lf 105015642841239)) (lf 15369543845) (lf 1117018062114816024)) (node (node (lf 99516339626117) (lf 1117009269511323724) (lf 99516339626117) (lf 99516339626117)) (node (lf 15235342531) (lf 1071961177267748926) (lf 15235342531) (lf 15235342531)) (lf 16175177937) (lf 136350985044012)) (node (node (lf 55528894341157) (lf 136354475262048) (lf 55528894341157) (lf 55528894341157)) (lf 130305886822541) (lf 3211569) (lf 1117009267900710964)) (node (node (lf 1062946280693907620) (lf 138002266636362) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14966907031) (lf 8264843990133075312664) (lf 1117018064128081974))) (node (node (node (lf 95118293049477) (lf 8855473088855513284672) (lf 95118293049477) (lf 95118293049477)) (node (lf 136902151184567) (lf 7453277320681902964756) (lf 136902151184567) (lf 136902151184567)) (lf 1892581) (lf 819740902544556060)) (node (node (lf 101715094462613) (lf 981901274113589332) (lf 101715094462613) (lf 101715094462613)) (lf 117111478853765) (lf 2007219) (lf 8043735273822407524396)) (node (node (lf 8412526040113556504708) (lf 16644030570) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040845519) (lf 1008892087766876188) (lf 1026919679543509044)) (node (node (lf 167130062790700) (lf 1130534361910591562) (lf 167130062790700) (lf 167130062790700)) (lf 1117015867118911640) (lf 810731504266543128) (lf 1080969471201902650))) (node (node (node (lf 1433759) (lf 8486457146985404858440) (lf 1433759) (lf 1433759)) (node (lf 1564735) (lf 936833390257373210) (lf 1564735) (lf 1564735)) (lf 60480320978986) (lf 8855392004271011168284)) (node (node (lf 18143888236557) (lf 1117019165652992084) (lf 18143888236557) (lf 18143888236557)) (lf 13490512069) (lf 8523800679) (lf 1080958476085968940)) (node (node (lf 12416589989) (lf 138002669043792) (lf 12416589989) (lf 12416589989)) (lf 8855446076609906966728) (lf 981884783653765174) (lf 1080963973643714614)) (node (node (lf 8855301943827497320592) (lf 882809989696618558) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101321423) (lf 7822320290746845429784) (lf 136353669611578)))) (node (node (node (node (lf 1335443) (lf 7822320312737077985344) (lf 1335443) (lf 1335443)) (node (lf 1098979476296319124) (lf 108861046652940) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15369789635) (lf 8265123213309972791320)) (node (node (lf 46732801155093) (lf 1035937873914544200) (lf 46732801155093) (lf 46732801155093)) (node (lf 141300197695665) (lf 111063023796298) (lf 141300197695665) (lf 141300197695665)) (lf 131407076245678) (lf 8043591158634331406380)) (node (node (lf 53330676293661) (lf 136354072608858) (lf 53330676293661) (lf 53330676293661)) (lf 42336231399437) (lf 17249018097) (lf 8855337974269622157364)) (node (node (lf 26941055131661) (lf 1130507970409906202) (lf 26941055131661) (lf 26941055131661)) (lf 5704810516) (lf 1008922874092453972) (lf 8855392018564662329398))) (node (node (node (lf 13490004101) (lf 8855419045659984740416) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 6272586620770541846548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 64878568857698) (lf 1117024659184680984)) (node (node (lf 6641530511650192507012) (lf 8412724216084984234060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1613893) (lf 999913478834339920) (lf 1613893) (lf 1613893)) (lf 16174948529) (lf 864785693569187884)) (node (node (lf 99517413499043) (lf 1035953267077333092) (lf 99517413499043) (lf 99517413499043)) (lf 1062963875027697804) (lf 3219847) (lf 981883681927544884)) (node (node (lf 11879702699) (lf 138001058709546) (lf 11879702699) (lf 11879702699)) (lf 2040021) (lf 1116978479695626264) (lf 1080963973644107830))) (node (node (node (lf 6346382602072256233604) (lf 136352327614528) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136902151184565) (lf 1071957876316946452) (lf 136902151184565) (lf 136902151184565)) (lf 1892553) (lf 85770363158556)) (node (node (lf 10268876937) (lf 8412724220483030745172) (lf 10268876937) (lf 10268876937)) (lf 125908377182341) (lf 2023603) (lf 1117009267363840044)) (node (node (lf 15503646887) (lf 137999045165082) (lf 15503646887) (lf 15503646887)) (lf 62127843418185) (lf 85771236130844) (lf 1035926878798266420)) (node (node (lf 106114751783085) (lf 114359276732496) (lf 106114751783085) (lf 106114751783085)) (lf 51683154083866) (lf 900803493190123544) (lf 1008916274136809530))) (node (node (node (lf 9731940489) (lf 954873080621727816) (lf 9731940489) (lf 9731940489)) (node (lf 69823216705591) (lf 13289062432) (lf 69823216705591) (lf 69823216705591)) (lf 16175177933) (lf 8412697168098940895260)) (node (node (lf 15944663597068) (lf 116556689129556) (lf 15944663597068) (lf 15944663597068)) (lf 1712329) (lf 2023655) (lf 136350985601068)) (node (node (lf 1515685) (lf 1130514566540247052) (lf 1515685) (lf 1515685)) (lf 8855446076609906933904) (lf 12885426234) (lf 8043645207327418089526)) (node (node (lf 3959873587) (lf 909834885995774020) (lf 3959873587) (lf 3959873587)) (lf 1008928926708908190) (lf 900803495471939608) (lf 1035947767908483130)))) (node (node (node (node (lf 9463472261) (lf 1117002671636152384) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 828755799320117260) (lf 1499191) (lf 1499191)) (lf 1035953273856082082) (lf 8855419023669752184856)) (node (node (lf 99516339626131) (lf 1117024662405906504) (lf 99516339626131) (lf 99516339626131)) (node (lf 140750441922736) (lf 1071957877793341482) (lf 140750441922736) (lf 140750441922736)) (lf 7584202800) (lf 819749694074175532)) (node (node (lf 12013838499) (lf 1026943868799320160) (lf 12013838499) (lf 12013838499)) (lf 42336164282380) (lf 17248952513) (lf 918833287144243252)) (node (node (lf 26391299309580) (lf 16845832224) (lf 26391299309580) (lf 26391299309580)) (lf 1728711) (lf 119856096428122) (lf 8486484158687564480566))) (node (node (node (lf 1269899) (lf 8486511185782886891584) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 7674539170375017906196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577847527) (lf 8412526031313100505116)) (node (node (lf 7822230220957885309060) (lf 1026932873683042380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 55531042086981) (lf 7674728344649111994430) (lf 55531042086981) (lf 55531042086981)) (lf 974899) (lf 7822320301741961707564)) (node (node (lf 11611185285) (lf 1117024664284954724) (lf 11611185285) (lf 11611185285)) (lf 14027448519) (lf 16644243480) (lf 8412724202890844700724)) (node (node (lf 11745452199) (lf 1130514568956166192) (lf 11745452199) (lf 11745452199)) (lf 1843353) (lf 1116987275788779544) (lf 136351656689718))) (node (node (node (lf 7527046286980775231620) (lf 136352327778368) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711688377) (lf 114361558548560) (lf 16711688377) (lf 16711688377)) (lf 1876169) (lf 8855301932278463594524)) (node (node (lf 120407194837147) (lf 1117015867118059604) (lf 120407194837147) (lf 120407194837147)) (lf 8412670170696942895236) (lf 1859795) (lf 8855419034664868462636)) (node (node (lf 11208532105) (lf 138000118906922) (lf 11208532105) (lf 11208532105)) (lf 123709085573325) (lf 981879286095626284) (lf 1117024661063729204)) (node (node (lf 12953460909) (lf 111061815590986) (lf 12953460909) (lf 12953460909)) (lf 1126021967331868826) (lf 7379562404179991855128) (lf 1080973869248479290))) (node (node (node (lf 14026940553) (lf 1008916274808094792) (lf 14026940553) (lf 14026940553)) (node (lf 105565935550638) (lf 1071964470836232224) (lf 105565935550638) (lf 105565935550638)) (lf 15906480301) (lf 1117012564825030684)) (node (node (lf 10537353364) (lf 8412724223781565628506) (lf 10537353364) (lf 10537353364)) (lf 58829979623499) (lf 2105593) (lf 981883680853540916)) (node (node (lf 1450121) (lf 16845684886) (lf 1450121) (lf 1450121)) (lf 14698586323) (lf 131950724382778) (lf 1116998272918487094)) (node (node (lf 12282388643) (lf 828743704692031500) (lf 12282388643) (lf 12282388643)) (lf 6510329888) (lf 7822338305145354944536) (lf 1026943867054456890)))) (node (node (node (node (lf 10000375941) (lf 1117004870659440704) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957911) (lf 909828289194442764) (lf 101717107957911) (lf 101717107957911)) (lf 55531914428452) (lf 8486511163792654336024)) (node (node (lf 117108525703317) (lf 8265096220299510841420) (lf 117108525703317) (lf 117108525703317)) (node (lf 14161584323) (lf 936849889374634032) (lf 14161584323) (lf 14161584323)) (lf 17248952559) (lf 819749698637578284)) (node (node (lf 15235080355) (lf 1035951068054077536) (lf 15235080355) (lf 15235080355)) (lf 112713566560397) (lf 3277089) (lf 8265096207105371308084)) (node (node (lf 97318390243469) (lf 1130534359360454692) (lf 97318390243469) (lf 97318390243469)) (lf 1826967) (lf 136355549110384) (lf 8412724203990356328502))) (node (node (node (lf 42334217805837) (lf 1026926275271098432) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107974297) (lf 108861583523860) (lf 101717107974297) (lf 101717107974297)) (lf 15503777959) (lf 810733703289798684)) (node (node (lf 12282159251) (lf 1080976069211586636) (lf 12282159251) (lf 12282159251)) (node (lf 125907840311491) (lf 8781587035567761784900) (lf 125907840311491) (lf 125907840311491)) (lf 64877763379250) (lf 8855337969871575646252)) (node (node (lf 99517413499013) (lf 1117024664419172454) (lf 99517413499013) (lf 99517413499013)) (lf 14966972619) (lf 105563585773596) (lf 1117015864970575924)) (node (node (lf 16040452263) (lf 138002669437008) (lf 16040452263) (lf 16040452263)) (lf 15101239497) (lf 8412526029114077249560) (lf 1008911876090232890))) (node (node (node (lf 1695889) (lf 1117004871196311624) (lf 1695889) (lf 1695889)) (node (lf 34088820293674) (lf 765696601867157530) (lf 34088820293674) (lf 34088820293674)) (lf 2040009) (lf 900805695837372444)) (node (node (lf 981870491076804746) (lf 1117018066141347924) (lf 981870491076804746) (lf 981870491076804746)) (lf 127007486173379) (lf 2040053) (lf 8855464070661142249516)) (node (node (lf 1450151) (lf 138001461084222) (lf 1450151) (lf 1450151)) (lf 114912724066449) (lf 136350985707564) (lf 981884780365168694)) (node (node (lf 132503030833297) (lf 13289062536) (lf 132503030833297) (lf 132503030833297)) (lf 1826911) (lf 8486367048604578218008) (lf 1080976068271767610))) (node (node (node (lf 12013707411) (lf 8486529204579442917448) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 828759099465662500) (lf 1581121) (lf 1581121)) (lf 69826572574827) (lf 8855446047466539712540)) (node (node (lf 10671579287) (lf 1026940568922259546) (lf 10671579287) (lf 10671579287)) (lf 120410416439491) (lf 2056429) (lf 8486367063997741006900)) (node (node (lf 58827831877675) (lf 138001461198910) (lf 58827831877675) (lf 58827831877675)) (lf 1728707) (lf 12885770304) (lf 8855337975369133785142)) (node (node (lf 3557179428) (lf 6272586616372495335436) (lf 3557179428) (lf 3557179428)) (lf 17248821471) (lf 1117004867975086104) (lf 136354743484474))))))
set_option maxRecDepth 524288 in
private def p20554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe40db46eb836609ea371c8fd05ee22ca34ecb0100fa03f2292c26b05050e9e01a8071033e0e9a0dbc11b036e0622252c4a509150a2614482768a4307b410044c389861a744b9852501c214844bf46a582c626ea2adc17912bd148607084fd0a421ecc2ad84d5099213fc11c823302962c840aa8243034e1a92290c55b09aa132427f827f0d4a148411c823302962c84371452592e6263c37589850a4309fc3ba87651011071e2908525038d261627e869d12e6263c37587b3852e2612375c7b30296261a357c1ed04c91a9635286eb04d61aba3d9c9730d3a130c4c3898f0ab613f459087b313161a94375826b0d5e090c149498b89fe262a3d9c98f09fe1ecc4c5c1a702aa26324c2c7750f891ece3d986a48ab713fc01c80350352156a4b9c69d13091b8e0aa81a68d3b130c26a84c90d3a2cbc4b98b3901c21bcc0808b1b04f608d40eb81e3029e1b9c2438b290dc525ce34e8b2f09aa132437581d704ee09ec082817502be08d234ec97309aa132458c898f0d3a075c3ba8175131521460ba82308d3b2c644c7897309aa1324375826b04de1abc34e824313151ece375826f0d391dd63ba826904de21423bac7b304d61dd258cc17501c225cc26a84c904662c640eb86eb165a1a7258cc4d5099208cc4b98b190eea2144596c26f13752c6626a84c9046625cc4dd826b04d21eca4b9c4d50992202435281d7039a1f144b98b3901c205d41198b1892e709ec080898d165e25ca3b2c26d0ec9130e261857496331d9413689ba936b13f427f8361096526165978985131a25ce59689729313041411a4985965e040458c8b1b13691bce597852f820209f2261c4d5099214bc133898504ca07bc0f6898901c22ccc13584c30de6055459882390ee91bce07084d5099213f459b44c389aa13242618b310a5a08cc37944c3898613543808775047a08324c4c18b131200e40c3811b130d262e0af8230930b262c4c24b3982ea26324c5c267131609bc1348851167213f40ba8296967313f414a498b81c2099c599826b01c2135426484fd13162cde11982950ee92cd61f083f6931703844c5877504ae1ec24c5c4d50992262a599c4d509921ecc119898b82c608e2297c4c309aa1324130826303de07b429787b30eaa08f4107820d13162cac070823293171354264898f165e2ccc13d8105046a054c4be452f966a14bc4c2c94f131a05cc0b6898b031a261259ac98f12fe038607f80e096672634598c24304961bca297cb2f02022c64297827a965f07040d9819c8a5f04040708b2b09861354264852f03c6074c144827d041e08d40a78751090e1d24594c48104f12c6608084fd038606740e08b18961f07bc137826095b32b644a74b079652070c27e8b0f16522cbc0e1819d0382135426484fd046a04145834b2f8386067427e829904ee053c57e4b2d820a088c13e4b2b80fa1552585c05b00c22c2a594cb2503822c6c593c069091e112c2454b23820a2c8a592c1c303392c8e11180c2963f07b40ff496395ca258a58dc27b048609f22cac29d0665149e034827c8a4705e44a841c98a46149c0e4419d92fa06744bb43a78042013a0cec97d074e268401c81b9030a067408284ff09fa05c40bc81a703722c1a1d3c10516360e9c070897d130e26ac13c897d16362c7c23184fb0796165258fc4fb15ca269a58ac39301ed067601c81b9030a067458a4b1d802e006407d4b1b92fa2692589c3351625067601a81050372061413e819d044605ea589c03509f62c4a587c29904ed14be4be89a281c300dc070451d88c626f2020c041038e1474293c52f0a4d215601d833500d9213642a884d0906211a4bec1bd09fa2c74082816312f909e627f8279161e00d458d89ad037a2c7c0d38b218236062258fc9ad13820a24110c22104ed2c7613e827b04420a6258dc96b02da270258cc27d04f62c5e1218298961f09e458a81b3161e09ec0828982961f09e45878b1589fe26e60d481ad007206e408a818884f309e44e040dd806e03724cfc4fd04ee09f40d9829884f309e44dc828904ee088c4c14279932626cc13c818d133e05b44b5455582022c0213cc4fb04f21552587c2891381264e01c8b0e84f3260c4c98b1504f209f258ac1bd13592c4e18e830293931024232499389f6134c2648109020a04044e489930796271c588cae50751038627d80e0961f06e40c24b0d806e038604180e09617007c0274b0980b6017413e4b07853209ea582c4e70a112c0e09e852c960313ec57fc03701c109e611189c084ef09e4033827695fb0704247811f80d209ea08ec11d023e137257dc0bd04690116022833295f303540764af789ca07c41074af582320052579c4e90a152bc6088828483cb043c14241d583ca07540364aef893a140a576c00f0022105a575c04501f12ba60db818286e311cc164832886cf0d9c02f837095cf13a4136821895cb00ec19e82a3060d14b6272824b04191496296852495c7016c02f83ee887b10cc21e84dc95c3019400a4119822e046426e4adf88de11dc36f42f185e200ca56ec07b01612b6e19c836e95b325941e5896895af14642814ad585360b8a569c14502660052262c4d3098a140a568c4d3098a2b3e23b850287a30bdc1e84acd86f20dec00a4acb838a126a564c1ef04d2097a563c11b036e0542562c1c503292b0e1a783531161) (ReplayFast.packedGroup 6 0x16660928b1e868728bc5a38b43001201840618343145910c621884dc86870ef42a681ef04c203542cc803b006e0df41a185a107be2bca516c00900c2030c1de856c93fb00d401b8a5d145a03ac4fe4a2f9686002403080c3077a15b413785a093ff00d401c803713fe297c0758a2e941b05fc2334a03881210724fcc035006e280c4fc8a3d01d22832501ca0314c52d4e01a803714c228040758a3096a30dbc1974b4f87c20f3a5a6c03b006e2d2e1be83da969313942814b47806a00dc07c4b45806a00dc07d4b438012018406183bd0af5281e07580e5140d2d060e18498967f0dcc1c54a338696126a501ca3301d6280a4fcc0e501ce27e259ec48316092cee0bf825e8247048409184dc9673093459bc0a104292cce00d80329663120444b4b2d8812107a594c1c5050506062318180964f009405a4b21810e2bfa58dc41309e213724dec33d137909d608081b904e92c66038805295d305fc23f8a9c95bf06cc13e4ad9880e1072547c1d70531275e04e820e938f04d410649c58a26140a05bc07d01b502ce05b80030165270623f8508937b0a8c17149b189f6140a16cc50f0a050b46168800705b126b603980529357008c18f829d05a526a60f581fe934f13641ee49a58976106a4d1c377072926860a082129337013407e499785920e524cac4f30751263e2798232931b04f410a498b8a2a140a4c3c2c907b9261627980bd0465260628b81e305310ce6270833892f704441fd49798822103c00a497586ee0f524b9c37d07ad1306260850292df02ac109496d812203ba4b5c255053125a6271850292af075c149484d86a20c52419c40908d520260dc852e8feb008c02845958606165418347eb802e01423e5c3eb0f8f0df41ea47c581fe020c06d47bf88ee0cc23b7c05f00ba122a3b2c08701b51d7e1be83e307a906060c681808d4b01ac1b54679809a03e2324c41709b915fe15382a509b915f619b82e28aeb07c410644b1820a01b2255c4b10956140a2b7c407083d08b605880b700fe0832113c22d044e137229fc2d708e60cba295c33706d112b625684a70a05148e0f6825e8347068c281428b8516140a28fc1ef04c1051e08c81468a3b04140e4c07b018506060e4818085cf0a6c17382d685430a6c16b429f85420a7c26e43138326010211bc2b3069e0c4a117c22f099e08da252c35106251286295851e89272cbc58d443b80722ba2214c47315bd015e01a805680a700d4029421189ca0842109c4e504250c0601d8300860b00ec1824189807206220c1c0390305061601c8184830f00e40c343d789f60f5a1ecc4fb07b10f6e27d83da87ab13ec1ea4051806a0142027c035009d015601a805487bb1384214439589c60e52107c4e5041d08562728214841b139410640db806e036a06fc03701bd0d0e27d83dc82e70bd40b940c7818e1d920e3c1c703010ce62398502851311dc0d342238446275a140c4770651088e0bc8a8e837f0fbc1be83da82e705dc083c95d01c2088c0b9894c81c30a244de82891376041c0d8828909fa0a4c19c80e112ea25ec14081be86730ce40834289820e05e4144433981c225da144c0e1129906fe0db857f130206fc4b741b192f2056c0ae895c833700dc081864882c314744e04107820e066c4a781611319066e0cd86a5020d066e27e819b052e041c0db81b112ca26dc4cc89b10ede0a0412e801700de1f2c3e286790876271c23f84830f8e112c3e141b1820e066c27e829702ca06dc4ac875f08761efa0cdc1070672041c144819b020e05740db896b12ae118c12e85748337041c0d8819b068e12820cdc10703360ce60ae895e8337041c0cd828982ba25920cdc107051205740cd4289820e06dc252815d051106fe1a281be8513255c12e87ea820f041c4c68179129d041e083855b1375041e4d383390512041c4bb428992f20a244d14339934e13f44bc82970ade268c144853f0672148c4cb433989f60a044aa801700de1fd44d684d1099213f427f8339068612cc4d48443092514fe07c8995050225b4073853e851313f44bc82970ade13ec4048289050226ac1e5857c85130a244cd480989f625ac4a88ad912d20a0428288328927124c42647bf92d6255c4a8846304ba20222b7c9790ade06ec59384ff007206ec0c28189022a06b44aa806f12e601b233cc4fb0f7a1f2c4b289c507c219e43df476f936226dc27f876e8adf25e427e82971342268c4ca825d050215ba3afc4fb12ae25644a88ad904ba1d7a144c3cb02f2135426484fd04620a4c14447f587de19e61db83b30065066e4b58ad912d225443fa8957033603e433c894a8fd713f420184fb15b225a44b3895107e61faa4c1c079066e01b2324c079067201b2320c64104da19224bfc1d300d925e60bb895492e70d144d2496f9306118c4bc44a5867612923afc2810f790a26144875e8feb13ec12e85050fe912960da84a48cf3039c33c430380760c0a220c4fb060f00ec18341bf837e1102404c2810f8910ee1a381bf0875066e0d7819a8edf25bc0d4818f0edd1e761c980c9078d19e627d8505079619e23b7c28104ba1a82144c4fb051209a413687f48ebf13ec3b7883304de1ef2220c441091d10ee21d848e851313ec3ce826b0ebd088e11182888f6706d42454775822a06a23b2c07b1645066e01a819b03091286250848a836f)) (q (ReplayFast.packedGroup 6 0x2fa6278841509b92f9e00f8071009d2f96165833297c3080c5f0841e97c713bc26e4be1855e02241ca4bdf8762189a5eec029004a0e525edc2b7056a216a1aec35d13e903c601f80f08b8f02342e34bd98e4e23b43678bd111bd2f5e278823497ab049c5be4bd388b61d4a5e8c12714052f3e09389a8979b102c2418464833300fc0cc4bcb824a2f260e181a6978f10245184bc58556105a5e1c335068212ca5e0c33506012efe1a683fa867b0a8c19e8300977b04e40d34bbb86c22e3a5dcc33506dd1876087810b0c392ede183833506652ed608683fa976704341fb45dd8bba194a5d8c12508412ebe121822e975b138c4d84bab80d2030a5cdc06700d22e6a5d4c0890a412e9e06986ae974b004400380b49747120c47e435f86be01b2288c4df0a22140a5d0c37f00292e7e2778442973b02442904b9b8312004c1834b9984ce14225cbc58b060d2dde0eb8b7691d723ac24088e2911711fc241888a923711fc241891a91cb11fc24188e48b63024404785b08e9711fc241874a972b0e0426e4b93870202fc4ca4b9192420f8448542d989be0b625c7c51508052d3e1b98b4e938b137c4e24b8d88fa23a25c5c26b0ffd2e260eb81ac970f2d8c4484b858122286a166c2cd149b050c1ee4a499492293c2828a4c97071a2404888f0970312045824b7f812208025bec09104092dee15a8b2c96f32c7c4034b77827206b22eec10d0bb92dd6048838e96e70d4c1fd40ed821e03b25b8c10f10a512f61c584bd0401285608783fa885b139c2164a09942a28225b7c2b30a990f3623f83cc8aef138c2bb4a178206285a4c6c24b1319037627d80df002203740348307020203822b4c09d0ad12db6181830106ee0a741ca4b6b824e06625b4c34716cf04241f74b65856e2cb2447cb63111e11f444a4b63890211fc4444b6191ce0adc45c47eb80de1faa5afc37707ad2d7608180b696b7137414f843b882a0052178c07705e1046e08d843a9647048c0c44a17867e285a515c0831645121e28a8a2a890b1214035848685db008c027401d803a0bb40194b5993160daa5abc1c5050d2d5626b839496a7283c1e34b4d851e140a5a1c17f159110b6240842c950312041368b0494cb10042814a6389b6297626783a8945f049c1024a2b88e2140a507c375072928165028a6501d2283a502c0eb01ca28124cbc375132d285e1e983ee93eb11dc0268332934f0dcc1c449a588ea140a390c08f071d199627384810a0d18de23a81410b2f269c1064593802e01bc019458f95c20b8a2c6c05f00ba123a2c5c37f055613722c4c07f000a07cc057458785f61f2a2c2c3630805160e0268477065d16062c085830b52023c33245838116024430245818b7e18dc04687208aef0dd42b9c4f309b915c615a856d8812106a2b4c23f15ed155e1be83d5137a0ea22a8c2b308350f361e684b908c909e613c81c1090d153e07c80f7003e014a2a6c4070835152e01f83188a932694100454783ea026c10943cd87c20f322a2c47d081611922a1c477009a06a22a0c2930386125a29dc53b001514fe01a803908ea05040d5453b806a00e40eb8135034914d609a8214865b136c106400b801615ec0058531076a116c2a885770ae6019402c845f0ae20dbc1a980350072288454a818f03222a7c0b58a828017002c1da832c8a6700ec01a800d000214fc195432d80162d1c29a853100ca018c03080390abe153419689f90b3e09f42d0848b14a21672196c58d007e0cb40bf859c865b00d401c8a168017002c2af85350b3a1684177c1ef05a709bc59d425d8326285a005c3af169a0ee4177800b0b1e16142c9858b04470dcc1588388801714c41dc822300160ebc006800105de0b4c032805906d22d3412e832d145615a42c4432d8ad2160a12ec5810b0e0d341fa400b875e088c289853100ca01640058547077209741b784af053109761fa8541007600d4006800106a60d342a5854308a211bc16b832c8017002c0318061001200041de80b104fa0972111cb4d0a620d0c2b685330b2e002c01d8223001200041e583af077a02c45a985490a7514ce2a283af0a9e14ec06a83bd0a65153e1de817f0012000405889f50a8e0f842a74545801200042ab83af077a02c42a2456d8a26137c5178035006e03ec2818a5d0ad9297e1a7849494bb14c40318061095209f4149456d8a2628bc26f850300ca016401d803508be115423c836f05de0e4c1954567807600dc1ec456586a61252005c063001614f62268150894f0d441fa42ef807600d425382ef05d60caa253c06500b200ec01a800d000214f416b832b0662129c1b7453d80ca016401d803508e611445a845358ada297429a8b4d0acd14d61d785350a7a15a42b24a2b869a0ac45554569806a00dc07d8089167d14d62b48009000200dc07180d5075e0ef42b28535016204340468a2a94bb0ed42b64a5184de2ba2518c2b7083527fe225815093fb11b42814559947628c407389f68a6714ec29980370ab20434530453184ae14c24fcc46f13fd09764fa89f904ba27f251ec1eb1473022c1004a1b83d608022a4c039006e15240bf8a50942b06440c68a1a941328540c78a8093ff00ec01a8361065d15162a2859702fe27d601c89ff13ea039c0748a3893eb27fc01a803913ea03945044a2f80c6018401d827d01c128b61b9808f0715) (q (ReplayFast.packedGroup 6 0x261a6a6c135034d352e31183510bfd352622184609a8f0c74039833506d535160938ad89a8705440bd4d418d02024446b4d3f8b8a049c3134d3d8cd2023c31e4d3b8c56023c3a64d3989d209bc2844d3784ae255a69ac1c31a0d33b603f801496bb0f6c5ae83d4994f007c02b4a61994e005251fc01719d928d601089ac9417110414e80e0940309bc0f7825e81d703ac5308a00909701f404083d68f8708f42ba40eb81d628023b9c84b0f8609bc3b941bb837606224fdc9fb147e039c51a4a01941603945004a6181d22982105c20b053114a60e0848a894312842944d3389c62b5a698c00f015d34be09181829a5b03744a74d2b80b601a41b54d29807e16da693c0db0cfb000c33e4d258206036a33ec01105a91956009801103f60a7a2d5c67d0b56044432a40b5803202d2691c29d184d348628081a69a3f164c0bd4d1d88e2069a68dc0a50429346665180150126083a68bc0ab15ed34164e082671a09345609e8d108a83099c2a04d13848a0a4211dc23b15ed344611d85749a0f1024683841c9a1f077428b82969a1b00a46644d0b83da0982684c4d9099608d210cc1ef04d20862683c35f024a05f40d34d0583860a4a681c47516aa0f72680c04d0f7d33fe28c8402859b11dc166498788e6261a67ec0c9010533ee00c803299f30dcc046838a839f06b40d581cf031133de0338069091533d601a803b066133ce01b803b07b533c64de857d065133be05f8234994f327c6534ced80de014a675c26b0de9056e0ad823884671364265823299d30dcc1c64ce787c62bfa672c10904f5338e1ea83db0f96040c0364c99859e3262593c0fd01f201f45934ce1804e02d265eccbd10ad337e1bf82ac987b13cc61e41d1835606b40e88188996705146594cdd82fe1aba53ec0fd01f2025c53e419582fe065266dc3e312e52c1e583895899b30b24199426382fa034c1314cd7831a0a0a66ac2c106f20e525cac18d0a452a462778b9494fb00dc00a425d9522097453e4cc98076332234bc26d04d61a5a669c959160e0382668c3df12e5321606c8c848ae70df42b9469d8a061a7407c41bf837e0f62667c1af03050da602d8368822b04540c3408381fe020c0614ccd82022bfa665c0f901fa00dc65c807d1656009c0708cc9853a0052663c305081e0a741ee422391ea226c4608223121d331628b81dd034e0a5c661c1b9031132ae65586949973004c00784fb15fe1554034844188820382621c4e1197213846538c4299830d844d64cbf8382123a654cca90ddd32f640682690f6d32ee1358284997307c42b94ae1870a03645708cb7984e0f6a570c3d507ae0c0406c8ae0996b035c1eb4bc397860c0a659cad3194632ca64dc4f1193e1372647cc8f193532ce04b820e8eb709ac3ad4cb18536328a657c39f01a132b602e805b04f532ae37c817f0ea532a64a3817f1019329e2798b94994b025c00a4ca383e607d400a4c998582326264fc1f7193d087e10f84dc817302e406880bb15fd32861d2839909b902e605c80d0993f07e400a4c9d95fa038264cc0ab1931326e3e4826f0eed32662a3821303e6005264bc8070906200a64ac34d0631324e0558214870313cc1c081f909b932462868b05120e0f8448e4afb89e62bea3ddc09d04291db63dd826f0ed9323e136826b0ed132360608994991709ac12f48bf91320d3445f407f80fe020426e4c8989f22aaa643c26b170132161c283d68e331c641a6870e990705ac1064c81829208d263fc24b130131f6637820c98eb0adc63a4c7b8dda049c3ab4c7982b208d263bc24f052931d615a885e86c711f4631435786c60d5c0364c3f8816119a5d5cc3f175531ce28b81d5053131c627784dd0877104c21d4c5b857a0e5225dc127040a07fc04484bb18b60e52637c12b02760052636c255130131ae237833298d30dfc2098be298cf0dfc58d4c6589d22fb2631ca03092e06341af485d856e0ad442e4c3388b623e2492c04901f9246e48d8c33124931861d7872298bf0d441fd48c7811e12f2431c8c708fe159422f8862901f117c4074c5d838a0a1a62dc2af083d316623f835e98af14f40bd4c558a1612dc1004c53864203e2628c127189f07fc25d841c989b0d4c1fa435f8812119a1aac35506bd312e0478a1a989311e42814c4781ee03e4622c01f01690da6034836898870dfc56945b5822216d2620c25113ad093612689d6987f0cfc1814c3d86fe137261dc223117530e647983e1119130de01180fa986b0d344bd4c3388fa247a618c08f040130be0478204985b071423f84969857140414c4c29867a0f6a605c92112461e84605892697f32fe41004c27867e0c02612c35117f5308e1868498850f04441434c2181a62fe260fc08f0be53076158872087a30dcc1e84c1b857e0f7260cc4e90a11305e23f8564982b05ac1484c1388a6146a5a8c035007601640328b50825b104409683dc98230d441a98706981f102c23e8466981b0f84605c47f09d2141a0b3c29502ce0a5a604c34f06312eae572830317560ea25dbcbb70661301e1568014980b129c45d4c0386a21252600c3e107e92ffe17b8bcc97fb12145584bfb88fe125225ac47f08ca12d42844bf9811203da18ac351007e0c525fbc481092d2fd62408bf3838a125a5f8c29d06092fbe06183a897db0f8428546d5824e1b525f5c12717c1) (ReplayFast.packedGroup 6 0x9a466b8ac88e4b01343924d4981560e5426d820e986f009c61b47df82b235220dcc1b901bd1f363ef87cd06a21f5a3efc34d06a61f7a6aacd5509292846489817f0fed039607280e901ce2902072c43701ca28426b5c90307c224526abc03f086d284e0c68a1280c3018413d4c3d959a0e52530c2b70631264e61e8a60870b245449d893712660f344814383870a0e0c00a48b386ca12ca08dc11b132608c2450c1010ec9193e42c88a1056a22ca321c05b00d20dba320c6410c86193a6aac30b08c933b600c8cec9a7b049c58f45c38dda1bbc5c086e48b5b18ec2d680910b85338e08280c2810f021c3a48ca2998b01e41b74c619b263632618c23d15ed0dee26d837906f631bc4b742ed865e0bb41944be98cce2db25f1c13915dd2f4e290864c9717139c5f648f788aa23da5b8c35317152c3615a854c8fb71d6c3ed471d82460692335c33b06dd196e06a8b0e8c7f00d40d245b18b6218fc335808b0e51191e06a851e8c83190c3204129825204dc00a46438c8e196c13786428b7b1c7430080910b792b065608d3d011a022c3934ac18c1616bc04885c4957f35ac3174a77958229dc1f98abe8c8f09ac134864695eb07b461847678a42286c3b34ae182be06dc0d24a338e36022c3304a158c42178408785ac8f8b248c5b886888437086c13b475581ca32ea354c39f0f8a25ca350c6a10d511d4e1358d0a81bf133c26384d509b62c8a043c08701bd1d462718be28e930bf46aa470d801e1c323a1c5171afd1cee1288d568e5f077468e40ff81fe2c32391c47119891c5e1be8ce283a311c40e8470d80062b822b9c4fb0ae51c060fb8be88b0b14642c24693804a2bd218fc023053a0c7c16a428d851a140a31cc0a9013210ea04fc09f0ea5170619e897488b3070c519409f9b3e1cec04f87170b820d441a684590ea117066cf873b0e5e365c380444988e225a204fc7550e46117c3868d9f0c721cec397870108921d441a9897b1596170404f8692889311543a1845f0e1a11243a4840718c2106a3aac4550e86117c3868389856a0e2425c841a8c73116c3a886390e5e1c046cf873b142a0d4c22f870c8e5f1d4c22f851309be36945e98d9f0e761c346d38c610e8611cc28184fb0eaa1cbc1f08d9c9b4f367c39d8bd30ea20b961a982e49b4b369c1ef8da49b4f1d5438b8d9f0e762f4c3a883511b4e30043974da78e2e1d4c6cf873b17a61d443e382f507720ebc3868723056212924fec4e113f9318615a8c6088b311643864da597a636763a88da51b3a1d226d2c6650ea9368e23b8968879f0dcc59f8c21079d36861218d4c881b10344c34baf829e2eba6cfc3b50ea536762268752934b13844d24d9b88e22b5a6ccc0d319b5365e1de83fb022217026cac47503ae2ef26c9cd93127e120c4a14d9388fe120449e4d8d9282252423e89469b0f11cc17e82bf066108ae082822b039132d61f68cb49abb14645a44af18902125235bc3931b0d16ce0138d5c8aeb15d41d7868d011212f435b457588b615d41de85b28aeb1afc2ba86ab049e144c6c681c305311ae60bd869b837a05422bac2410d360ed435186b904d22bc2120c2410ae9364627b85029b1f101c5184c4383e2310a6c6c45f089a1aec5fb86c29b17120c61f4347868e122a42ec85d10d60acc4524d8983c20a62603c0a90726301a63bc51318ed036e06d80df02060f526c3c027174a0b5a6c2c03d031e09726c1c005001e02c26c0c26904de20625d0c17f181d02060408ba09aff11c45d64d7d92f205045774a6b94f20c3c5084a2994f229ac0738a289af7007c0284d7989ca328c22084dc9aef004c0c34d7584a21eea5d1c46f131523fe4828ba311fd35ce651821285970b2c1ca423f9a22009411d421183e208fc0508210930b07c411f89849ae307c411f8afa9adf04d43e1472588ee06b2333c011000e02ba31dc667011a023c31d46678cce022c392471d9ade198c045871c9adf023404786349adb1bb436e83510d8935ae344808b0ead35a628082929acf040c57f4d4d8a320a525d8c47108ee0daa5b5c07915b5080e0f6812719ba05fc5b580e904052e2e23e8494965f2cbc13d4aef88ea0f724fbc517169127ce15782f51a0120161578bb090030abc0928b2c8f8304fc05682128f5b0ca41988073009d1ea618f8bf0863b0c744d680071781122624f8aee843f10e424440cd819a030c1cc83a5043d1dce0038032886f27cc0b189f6886310dc2184771808603f23b1c20d15ee0094058455988e2076c6a640eb81d615623b0cb8b10851ad63b9880504d21eb2354c7a9108a09a440046a18d421dc413787c08d4309b413587608d331dcc136826b0ec50e5e1d0839709b91a5e34b86990d4209bc35a46978d2e1a7c13486a8997b323c65e4d65904e196404887048c7f16c430645c796c224b22d8c5b10b8e18fa3adc26d0eb51fa63c987e904d220a26b1c111197535860878af897c70dd45f14d5f81562d126adc473059233d25bbc47516ed2816031806104fa356a0dfc4fb00ca018401d8037037d27ee50289fa9ab714c46ad4d5d87260b5a6adc0350072002c0eb89570a0206a26acc013002207ea6abc1350f750b6623882d896ab0b245aa89869aab00441c18d2587b634941ea409f813e266a6a9c2fb07ca0f52526c475059e29326a8c1ab00e201426a7c4110262)))) (q (q (ReplayFast.packedGroup 6 0x388619983029c3f08b410a4e1d88e60afc2cb4da9836634ac13e4c4194ca0d5c23c49f1866e33124f7c6cf0ae21b82028c215014213941668da9034e014402e8b2293b30704620488b911e222a35cc9d913e2118c4f742938d720a4a70dcb070525383e1a9849a9c032ccc01980ad042937d628c8d889bb30e4c49ac2bd1269364e5588aad08c62a526c2c2c906cd35f623989689ae713641564d4f89b2104c20a87e59aa6083a365c7e502fe1b2a69bc631124e0434345488b9116226268fc17f0d9d340e1a688bc99ab331414c477f91321dfc3eb82ef0d7d149e0358526996f1b244678d970fc52b76106820f004a2b7264ccc611a7118de2138e01041902364768893011a0e24499408d928e1a1c476862d011a201c1c7865b0562242c45d84fb1ab9177631b83930bb9050631b814118b7386c10a4b87970e225261ec4fb13492ede4bc8c9f0aed2d565aa8d5b059211cc66a8bb7004230f46a7804f00be01cc183837090d30ddc434829d07b52b1e58d843b19351d563928db3035e2c8a06fc7530eaa1482051c0df00a2074204acd5b16aa261c04a80a312f10b36166853f028218dc10680a1158d306e01c803503550b360a0847704260b3426c8c1a859b050429f82131ae613641664bbd83862ef2604c97917c5301e15789a29717016403181e693430b244d145dd8a7e05042ee89a119aa0b3c6514ac7857e328a49acc07041d21a61bb8cb716bd20164028c928f83042c30e46539a92357c16086528f1b2d544c381df815202644bc40df88e201740ef80df034d116622c87248f171e2c3c6879317161e2231dc93112522a0449a403f807e3022304c8e311462dbc43445ad8b5a18ec304467b83b611c433d467f89ca262a1bdc37b1b2504b623a813915de340c096840f01523762099c13d026519ee0d381ad158e347a32bc9871ab637d45aa461d8cae044433f45dd8a8e19ec57784d90f8116a62d4861d0bba20d2603c4db1c1d08a626782289167145445941339932357c0994b1d8a2634da386c0110e190de61bc8c5a802f2c7406e8017003203f21c8c391180d087e1a2821e8ec707c43b14cb3838636125aec37d16b919ee29f8d7c8ca732cc70145a98ca616a4088867a95970d3c5654e1b804e08b264ccd5f19312b8600f801915c205ea70bc4ef09b2385c6514e1388ee04d429a89c703e6349c116804b1bcf06b40e681aa9a4f36cc39281cd839a0622180c4db040e384a05bcde3060201a405b8de68bef0ad415985f68fbb01a46934049856a0acc3ee402b809200aa402c8051a9138661ab840280c3018c0304e1785c2110a278c1f109e208f40a7823509ca02fc6338c6e9c2b04ec01382149c27316c7074e119aa631bc10a4e0f83e6354c1658ca29a0b11fc6828496801f0944651800e9bcb33dc1a38bee828b016c6f2400f9a32003c63e41338156367c1ca8145026538362098cde96330f8c702419f833e2c6259cc13b1671382e0eb8cd09c1311fc49746b58676122a34cc6990d69381e701813b0256370a702ccb506fa32145f74e03841a08540538ca29b873294651820e959b07cc6e1413382662b32132c0d504c935d609e8d749c030b040f98d52943b138c50e4de186ea0f541ed8de107da1d92620ccf704f910de0598436946b09442728c41013a35d426a8a348ffb0bbc3fe4dff80fe02c21c1c38307a937f609e87c29bf7090c6fcc1d71b4937de23a8ad69b5311d46d44df5881e10446a9436d80ba01ac1b6466b8ede19aa30fc5ab0216043c30f4c43859e25e2569cad3081e310a6f9c57d065537c6576807e8dc71b8c4944def95da0e026f6c123034d37ae00180529bd30dd41d44de796be0cfc6f14de581ae153a65ac37d1969349e4d18d2716bd378e1bb8b5c9bc3138c27d837709b9377e00c83948453136c11483a89aa702b46a94ddd994a03f26edcb2f0881354e04d801487cb0f941ea8d5319fe0bfc5e04dd9813200526ebc27300d9084609d82109bab0dfc6384d81808e0b52668c2551b4932be1378c6495e7099c6874a3581fa121c5d18a35147e32bc5c7437b9abe0dea1b9c3730f02226c3ec8d8110e6147e1378af307be334428f4d818fb209bc27483ab17da21ea668c0d316bd309e28c82968fb7092c29a437386e6226c3c087d904de13a43dccb0f097f034c668850a86e7226c43688850f021f6443984e903de0dcc25f840911251dae3ad876b0eb636043dc475b8fb609a43ad878297d32fa46134dd38246061a6e8c10f01e12aa658f87d8943f09544ab4a1d86ea31c2352c05d0d4907660e681d900d90c460b781a4861f0c3c188830d06162872188caa90622287a187ca21155a0c3c5554dcf999a0a5a22cc45913e9195632a82d49b9b04141d44dcb80ea00ca6e4c08301ed371e0558c309b8b164c07e4dbd820236f4201832501f1370e6c1821292ff07844bf44b382d612ca6e0c44d0bd936fe15b85e49b7b34ac2014dbb88ee27126dccb2101ed36de0eb8724984330846854db589ca2b3a6d9c477009a06aa69acd35092d36c609287c29b5f0ef42f54dad90da31d44424dab84aa0a42652c0a7194936a60a081ac9abb11cc6ae4da788de25a26d2c519053136366c682129b3f02ac6c6896e9b3b27444f183f313c127de23789f69b2f05fc1af4d9381560e526c6c4db072935fe17a875e99af) (q (ReplayFast.packedGroup 6 0x11846ea8e0680430234005800f04960fcc04e87bb01a20a4407e80bb073e008407b827d194602e402e87c705fa014a1f9c3f3011a093c1e3442989b2133c26d8cdf0752285c07b429385260f1a1f9c1f303ea133c046800b001e092c0558d490bfa2c9407b80831bd2040c57f87cb0496002c0078d49164a0ebc64984d9099e1f7c1258529052102360b5808c843f087c36f43ed8f3e1fdc48986db14a2245a10fc4290f4902360f1824b001e08340058c930f76380c10a83c703e6333c0f480a7038611340e981e1011a27c459282dd05460e6c1d1848d0e2e31dc13384b107e6014c4e28433043e0fb41a98c8887db1ae44a2890907c2296210fce0f14b2087c1f68429056a30e2219c4f108661b6c5088a9289e313c436d8a111226246c54b44f1856a1f8c3648b3b11a50fce19584f10a7e29b464483f314b114fe70783ed10ba10a436f44f1865614fc27884338866153448c453f86560c3c45744f185660ad444f408d8496003c10684cf19261eec10a83c709b60232258c88b092e1dfc4484433923615c465b442992721ff449843ed8f4a1ebc2b8878e843f1b9c36685710851023663b851d0752042410f400f8496003c28c808d1c36023412584d519050236125800f1b4a0234007824b07560edc27981f11a222b740a98234811b092c0078da503c6003c28c824b053205ac007824b1b4a075c00783b7001e0fb41d581d30a3202346ae8da908060fa4714408d801e092c133820d03d20ed41b9808d0c422cec3f385710ffd0fb61258d4d001f092c4ae800e874f05fc326417389f613fc0708a0b1c410326070896502e62c1a007c24b001e0ef427583af019234440f889cc8193003c22d800f09d60e9c06486a90aae0fb410fc21f049d0326125800f075e0ef40648dbb08660bfc62d44338496003c06485131c5a335429d84eb049e31dc0e981e102d62b7c2588215041a2c2c08484db16220caa1d3c44d001f31fc1d3800f1bfa11821d3c44b001e032468a8d11024a13c401a803b00b201941b7832b055e10842cd400f801e27dc06443a1925a2cf449d42ed8d06240c3ff865b0f4d0a8632387b0801f003c5b4422b89ca05340128209025610cc548414d887e05ea007c00f0456032412589f10542053410a820f074e07d4592832b054631ba0a6c0c90456003c4f882a1029a0bb2150c001006a00ec005832b0a7e0a82176c9bd03a6075c5f382ed027a04ec150832b0c86260a176c9bd049608341768b251be505361258c83001e0b841158ca316720f1a007cc7f045614ec0a680c9078e2ce40078e2f05d90d261a4806c85db092c70e8460829b112c11580c904960534095813b0742083c26c8ca3026a049422384ef02d61f7c2cb866b13b21dbc6b482ec8b2f1d2422382f5070a280c2bfce250f610e8627282091a190536277824b042a083426d81f5078e028431b83a102f60a440a68a228743074c0af83471c2908ae11580c913ee0dd41d8824b09ca14ec6ec83a116a6026c54285970d2608242bf4a8585c2353a115c0c913ee08ac71785978cae1182115c3b10192092c29d8dd916a6026c05689f706ea139463882090b2e057c0a684ef052208ac6f48a23821209f22cbc4ef0a760dd41d8817b1c2a074c6f240c98496032468881f109e6165c1de83af139b2b7463c4597819231fc6fe84611bfa344409284f10b3a280c2cd421f95be31da064c21f01920bfe0b5824e843f092c0648c7f075e0ef456684550526075c23c89c4819331fc6718e330192087c0b589bd0a76092c10a820d164a11842cb850116ba0a54133822318c2324210fcce302d60dd471980c9137a338c0eb81e100aa074c29d8c7f06ce092c272820d099e2c9410f8d2f170e31846c98a85152e288c0c88d6c81930bfc671816b04960f1c10a80c9139918de06483a885ff38cc6718c7f04960dd41d881e103a614ec0b58461042a083431b80ad099e13646518cdf17560bfc354806d07da37a2719cce318fe092c719853b05c2353c0e9816b02be087c10a820d1c2e02841e34d4f9a9e1d440fa81f31c2138ce12589de99c731fc5b4cb6919c638be09e846099c7092c106817b03e61a6a5b4c53b16d2092c6718215041e04ec7194ce38a7613946718025041204ac686c08118e2024c1e34ce389de092c106817b09b6053421f8291078e03241d481091c512da663f824b1c5e26342308215027614ec0958159041e07d426c84cf042a0ec45078d0d1bc20a4465181f519c62da2717cc7f049638bc0f9820902f638d434dc69b052138d663f8e2f049602b429d8e33994638c617089de9c5f026c056853b160628742304e2d8a4e31da70ac4ef0876110a592ce1519612b9627d8ae50992134c1fe8b130752020c07c4959984e25644ec8b2483ab12ac0ea8cfe8b830e6c2e04bab9756004418241d587d20f9c0ea4e2b88660e5a548ca911baa00525b4c4cf1c2e0b845b48de89c53344413e4dbd821236f249acd5f015624d2310c9ef0dd117a644b885f06a221ea2f2c5f10bca0d442f445fd9c2a00ec14e87e48bf317f4310834f0bf1389e17f806c9c4b251c34388070cb6242a5c3c30f1175222e4458b868fcb328c3f245fd869a0d4c2fe42938a261134149424f849e144c14c42d7804e0b5a711c8ed056222ea046c08d0f61014623a80508c8f1a1c40386471215) (ReplayFast.packedGroup 6 0x272a064c1e7139502ee02b89cb00160542058c0bb016200640b8822c816302ec6c183c709d611540058277019204ec05880810022039c5f3804f1616017c6ed8d7913be08ac57640e789ca002c1e38455016213ac0738dff089a2bb2064c00b020e0f1c22a80c91b0613ac1068c5b045a136c003801f02e606cc0df83a90afa27c40a641bf96d62b6c0bd805d0a7906ce22682fe82e7041c1e383670526277c19e827713b60c3c3508697089a0e2434c88a506c6228a064cd8300162b740e4820900ce016c0df40bb817604ac09d87e501920de402b800b02e2272c0a8c08303cd039e13b895f1a5a25444a580e70c81032605d812b02761f940b8820909ca277c15182a701920e5a05dc00b04ee02ec10a820d01120e4c0f9845b02e605a42c9807700ba31ac1c2844b02a22a2a0b9c20d08b608541c981f309aa02b4044800b09ca12b40b98be7009e05ec02e89fe82e709dc635838513b502ee0d98171036604ac09d813d0016272c3f2801104ee139406183af04960e9403486431616146c3ce820902e602ec28141b3841a135427284db099e374c26c8215015a0224005827706aa05a42c9807700ea1dbc0d98987088e11546308385157a2a745048d6c870b1a5c64783f283671dbc0d9836d82ca385a1aac2150726083426d84cf03e6151c70884d90692261c2238455090a318452d86a907462eac15643499c6206ca17fc32b137a277a149c2770ed6276a13ec135089619ea139c4e502d2164c03a805d027d092e3f2837900ae0044061808300b638040f3c3a304ee27ec32089e883ab187c2ef41c183ce350a0dfc1e718ad06ce1d7846083331d240df80148017002c1dd800e82d7243c0cc88f4801705ac005419999f21a2a0b5c3b3001d002e007845d049605ac10781f5036604d411d800b0276328c09e800f05b606640e081d501860bac21441d5899e136c0848dcc8383092c60a81b28333117c1d682db09b2136c09281d504ce2284227802118c2170c1758cdf05ea07043a483d703320f7c2868ca883ab117c227802118c2125c0e1829082d731fc00781b3025609f4149809705fe09c4227813504e613cc055845f041204f4125816b18f2099c00784e5073e0e8c6508bc5082e12143e3800d199a07545758355069107562198c6103aa170a0b5c48502d6067217fc27d09e606cc104824b05bb0564118429384fa06cc104824b09e60b744e6427d98fe06cc17f84f105260e1465a84fb027604d4005812b010202ac6528209027a003c12584e507720084630827d16960f54079839d05220a6414f82670a02170c19881d583aa318c1d0427d98c2121401084fb0b160bf414e839d0a760a44133827d0b860db453b81d507420d8c5b041d583aa22ea28ec47d1c110e160d9813b026a002c095808105fe329400782db09e20a4c09e812504960a4428e8527070a2d9c1d484cb0a590e161dc82f5070a14fe5018ad9127914ee46b88b1122a363c48e452d85d6337a294c51d0a4e2d9c1d444f1889e003a258c3f30ddd06660cc8941127623d46c788c088db237459f890083332e040cc4433917a24dc49f8d8f11e1066645c81990d090fce3458d3701e223021bfc2b711e10d5e3c588d118ca231217fc29304960a640d9813d05ba04ec05884fd09ca0bfc425839d1bfe06cc09e800f089e2bb217fc2990a2604942bf82ed940608fa16ec3ad001d0a4e0b581b2849f32d47138716849b241c59f88e6847f0bb449d420b85f20ab20d9c00f05e606ca0eac8ed127a363c49941c18afe27241c241b3801e1174007824b041a34440f981b302f6113c34d41b39a22003c0eb844f0386117c630849700431bb44a1880b0f6a0bbc4a4400f801e00820b4cb330066006410a400f89aa13f4007824b0a5a083c0b4820a8043092c010419f88da0f7209fcb2303490086007802102e23442010cc7f0042003c09f81710f7504fe29d8e07000e003c019805d00b6078413e82908043008400784e50a762c0c09e898d099e13640f98ced019e00646ff80330582078461583dc804304fc00784e50a7604d44e387db099e136400c819f004104fe0078171027d06865618d03181504fe00784e5042a083400c84cf09b204fc0cfc3bd075e37fa09fc00b004308340078215003205940bb84611c2e0a440e0827d00b6033c019400f89ca092c00780211a2208fc09f8b470a3236946a6827304e2068427f869d00e2067c036835707ce33fa0d0cd4d04e209cc6d28b470476025c68884e515ae2b4c0ea81a11bea01b41f38c4119fd04fe010800f0496345c2b48d1105fe0f1a083c45b078d0236444889117022252010c00f049600846d28d4d076e02344cf83e919fe2b94083408d801e00841258d4d1b4a14645a384e515ae07546de800f049600846d28d4d03660edc5a38e071bea0234008837f00da2c0c06183e705ba2972046c00f049600846d28d4d03660edc1d58b471c0e37d4008837f00da030c1f382dd19fe0ea41ab885509960b4466f40218496003c01084d5049a083c05583c705fe0832010c53b0042003c39d808d004104be701812f027e370a046c00f0496381c09a81d70026324c149402180421154010898d001e092c0108653013a0f1a010c24b011a008428b82988043003c1258021041e029c04b808d0016093c05c40bb8b160cac23c40b989ca))) (q (ReplayFast.packedGroup 6 0x2c13b82a5026611540b48049005e039c070873b026a271c26782730a6a11546a4839b07aa02244f688ff167e06ca0e0c6e3125224bc49583cd122106ce46d88e109022372017c00b001203b4152829b1a92027407382e1026611540b4873b0a6a022413b80e1026a271c2678273009209dc1cd83d5036609dc4f68389038200bc0284169801203b407382e1001604cc22a847904ee03842728d9081db002c04e827701da117c227815081db002c13b82a901c2027400484e501da04cc22a816905a202ac27b8535189105a6154818f138e05a20c7c4db1ae505a6004809d01da04cc27b84f51a921154005801104ee139423c89b1009227a40b8832d02d104ce23081331aea0f1a076c44d082603b422382d1031e056464942a98556117c00482a9059a271c09a873b09aa133c13989de859b0aac22a8479089a002414e8d490552002c008827709ca13d427b89b1009205a44f442ab853a0aac004809d059a002c65e8277089e0a4a166c00b197a09dc076829398c22aea0c7c0070022003470a4169801205c43dd816900b62b8c5f740ed9a92111c27787df0f760f1a04ec00b04ee002404e80e701c2063c5a38e07053603b42378b4909460ca20c7c009031e06d65a38e06831f002404e80e705363524149845b002606ec2ac800b05b632f400981bb0536001c1a2827708a60dcc1168ab515320b842c6848f0a56014c0da8ab7144a2a84186818f0d890a8609a873b08ba19ea149c09d01db0b8424240e780760a8c703409d801609dc073829301c2027423782a081471ffc49d87a701da1b8204ec0a3001609dc14980e10012039c28d8b49090a0b3419382eb013a03f2175c00901ce24d45a38e0705720f1a166c009168e3834703429381ce0a4c22d800901ce0a4c27282cd13ae135424442cd8012039c01d8e07053a352414982ad88ba0f1a150c49f16910a4e004803b1c0e0bf4008848519ee0a84226800b04ee32f428d829316910a8657f8c52852713544af81710419039e073845b0146039a13ec05d00be1232073c00901ce07343dd40e781ce00245a38e0704fa271c09a84db09b2324c15682eb078d09f6005827701ce03842728489090a113c005851b04ee039c070800909ca0f1c0998c4881cf039c22d80a281cf002c00480e713ae133c04e873b0076381c1548277197a27a451f80cb01ea285c1d441cd82e2277a073c0e708ba113c24240e7801200ec703829d1a920f1c08380a3889a1212028c8f3171a23ba016c87f1106221c3bc8a811021002601680090146039c09a82cd08ea09344e381f3099e135426d81cd00a1028e01683bd014509a6478847f11e9028e01683b7014509366a881a68147002429a802d026a028c0ed8559036e033c0bd40a38012028c4e384d50016146c6da40a3805a002409a8d1b138e07cc005827701ce028c65e824d006209a4630848513d909a6016800b04ee002409a8d1b138e07cc07380a3197a113c126c2d106e60d9c126822d844608b446f424d956e2b0c3e28a72849732f4010408d9406108420e808d056a101c47142098ffe24dc421893b190e24b20dfca0308422f6c30441998fd21db4135826d0eb9002601683b70011039e09d8b3681431214445857515122a740c88a2680931dac35080490d3100be20d885d1702039c518864e801300241de802c80431ffc3d3893303de06fa004c02d0776028409d813d02560494005802f005a0dcc65e8021041206643a480091a310826150823f16f6235c47a8791119632bc3f34021801600bc0508125027a0dcc65e802104120e8449942098446024e56c8b2d12790086225800b014204f41b9802f027604ac0928277005a32f4010818704960824107809303320bb41504209997a07a40fa820884970b441b38ac3156e2a6c71182230d9608b615882b51169088e15982b5114d05362af817f0af5028601683bb014103b61778932814308340f981e9005a08540508093001600bc0a6845306e632f410480ec837f1ffc59d86e08283050436740ed805a002c10a820d09b632f406781e9011209dc0df80ed01a630a44f440ed84c21fec32680ed0f9106fe0058215005e053465e808904460a842258c91090609320a6c02d042a033c10681f3099e136c0508093001609dc65e814d004208b40cc84471c3a06fc2c78636845b0d9c552822b958617a20a6c02d001632f413b814c841306640f3c57f047e27bc2b88140829b0854067820d03e6028400589e908c20b840a68b8b1a3100be1d8802d805a117c01741c18972101c1c580e786ae23a2043c10d021620ea017c02f001605c4073402f805a021c70f802f0016117c07341bf837e0fbc571806b038106fe033805b038102c6311810f0bc5021e1d6802d810e05a401680b102e2387a0d9c88b154d05ce156843b08c105064768b3b0fcd021e0a083b5010d0126203841b16de0ad4024878504d2206a0a8ccbd18c22a9a0a0c00b01cf09dc064ccbd13b502c61d58087810e01640b483431395021e0438535026a02c4116801f138e135426d84cf04e609f470983670282316c00583c7089a0a4c4ef89bd04ee276c18786a10d320e2420387e9085a229205dc3a313bd02c60438535138e07cc6a984d5026a136c267827304fa17741a44087816208541078171027607d400580bb010e0324027805b0186) (q (ReplayFast.packedGroup 6 0x84229802a80cb044408586808057002c004802b04a632f2015c02b001609dc010800900ca11c40b540658016002412980650012094c2b5809702e613a410c41738012094c2bc416b8ab619fa04bc0210012094c00587770f9207bc0b580970ab105ae005800904a6210c35987c910ae0084427840902fe119c241844b109100ae0048253001632f4010802b0ab205f40048253001605ac3fd87a1159220ea0b5c00904a60084015855902fa002c12881730eee215c50087c880570024129800b197a0024129800b00420944225816b0ff61e8441d8915123a00ac36e416b82d605ce14281110a6d05ae3bb88570f9213a45f687b91061021e043802d02221a020a8c933116a24b449d8bff120505062c688b2826b221c45b89170c5230d4422402d8bc6021c32c4021804200b2076c17d181d02e6449885f05ee21ca053c17d187d00862238020812f05f412f4021804200b6005800904a6318413b8cbd090a05e44f6402b99ae2b62010c44f0012094c230800902f200ac0168021001209440ba816f02c6025c10983ab05a213642678b45124a32c42218cf7163236e204bc4e5040e02ac053809705ae003414e8cd31ba900ae01080b900160dec004825302de058c1098cbd04ee2d144f4843901da00ac70b40ed997a0dcc13b8150804300841d5802c8043002c004825302de02e41b98277005a32f44af821309b607a401080ed045a0b444f340ed880213940b98db503cd0086005800904a60944016816f02c602e410984d906e600845cf847b01da336c67b876481db32f40a0813501d9050631388df120633e434140218012002c129816f0172084c0fa81f303d20dcc65e82e102820b441738023004211dc6f3414186e632f413b802102a211dc299833300960052010c1410712008209ac13502d502e6004800b04a602e20b9ca6507fa0c6c1ea40b9840e139413b8cbd12be02e20a8c22d13cd04d6284838909d21e42076c63118321732058c62d0c5e11fc318402d8012094c016846080c702c42d7402d801205e40048253001609440b7802d078e146c13b8063026a36d2031c0630602084c1ba827709ca081c04d80ad00c632f44af8c70805b00241298251078e0d9c004816f04a6002c128802d01da02ac6cf8d5f12de133c10d8373197a05446588169808e03f20a8cdc91bd20f7c0d089ea81db00240b78253001609dc65e854706ea05446c682af009203b20a8c95f09ca081c05cce2b13d100b6004816f0016094c016896f09aa139428d8c48805b146c23c8bad06e615fc05c856d056600b209dc5e71b7e17aa099c62d0ada189a046c6a9074a2e5a032c6ef128e203442b8b430f6d018e0318065011903b6692857f0ada08fa05cc8b5126e1b845658842813b2ee4198404997e2348c3ee8b6c805b01243f04009813a11740058009005a139404e83b5197a09dc51a8515017211bc5d189f906c226c4070895f1c0e0be42c985948173002c01683b5017204f41b98cbd075609dc168822d1545028e05180fc81730024016809d0a2a083426a89fd1926133c22d800b09ca32f45d1898b090e07a426d8277146a04cc5d5824b0282117410684db09ca13542678dd308b6324c24882d106e631d45438a99156a127425480ed03022a8204ec02d076a0274242800b04ee0542051c05300b62bfa046c48b01190276004809d041e025c106813b0256111c01683b50016113c0b880b9001a028a05cc277017204d665e895e826733cc3af83e31c0e0a8c1db8e04813b00b41da8447089e0dcc00483ab013a381c2ce85910ae2166a04ec09d001a001c170836d13bd0276227844709de00b40048439026602741db8b18813b0edc003800d076a07d426a84db09de0eac04e813507520ffc1f48b4915fe03e4193832102e504d60fa8cf7018504ce0f98e070002028e01a8a7c813b0b440c78341060500b6004802d0369023601c82770b3a157c2bd85a10b3e32f45744049903e1e1c3628b43117500be51f80fc805b00b404e800b04ee002422d844b08a600bc024808d055e0a6c0518abb01ce1534372893d12820bbc3d5408d805a0234237800900260124005809d08ba061c017845308b60dcc225827709ca352405180ed02660ad44e184ad06520a8c559413391da239c24188f481db2ae454e82b501410236004802d0092002c04e845d005e114c22d8373089609dc046829b05a22aec402893b125a120c49940e7992e2032046cd490146088c2a680518ada24f2024c44b054100be005845b197900b60178009002602740768d770092002c13b808d05720afc016809d005e00240468049057224d4073800b04ee2a9c445838900a10236073809d0092002c13b808d08be0b6c14940a191da347c3f3408d801200bc009809d01da35dc024800b04ee04cc22a808d005b087c1f6802d06a6125428e883f0c761e8a046c0e7001609dc55180e7013a00bc004801301da01240998d491aee04d405081250119028600582770012027444580ed042a1eec050859313d904d66a4800b04ee0ad4553805180a2239447540e78092002c65e8455026a0abc07341358016002465e845f0ed6115435080491a92066415a80e681db04d469340e78d42153434c404985c2002c04e844d197a09dc0038011001a27a40b28e14805f03b416d8009013a03b414d8d4905c2) (ReplayFast.packedGroup 6 0x2234199891d00a2241c1f083f5069a0d4c07e80f7117224fc2c980ff0a2e25346d3405186662474044823b1a76239c4d182af00a222e41a3803d075a32544464347811203f41254051811208ec69d88e713460abc164805112590cce044823b1a760eac473424b80121d3440181ed0d0a0804125808b06650cfe2428a9686670ec4315432f80121d32196c4e107ba13fc26e4329888e1212193c009013d0c861c98ce086370014698430d84aa05dc1cd89de85ff005464f8c80848b091434a4293912e0a4c3eb83bd0be2003c38782ff0a410a4e1da8879077a17c440a811105260a12180c26716390a4e3eb8455110622641358815001e1c3c1de85f1075e21ac0478a2d145e0e3c43886bf0526217217fc08f075e21aa17ccb3111190bb6045810d15f10166000805885d718f458f864c8467226c40b826b0fb1050e67586fa8263050c098801482b7132c26c815b04650b9e318826f0ba90b7e446889b0906224a16ec0fd01f201f405a4181818a16ac0c0810d106d0b6e30e810d0f8220e2016c029005900ee01a803b065d0b5e23f84b50a1a0f2c3a942cd88fa34d2156cba716950aae093856e8553146419c42a58b6e05fc2ea42a19a7e16da00ec033003a377a0a6c14d0b390a766a5862e81cb039453380e5140e28da105c2df04150a4e27d8dba84e710941c041298252069211ac4f30469097e289820c80ab01542db42538a32141c28483df04ce100c6d5834b168101562ff80b3158201546ab85ae84a3251c6548c3f1281093e621810a849b1a1c04888ec8497239c0488684848b1b3c0488632848311fc52f423f8ada27cc232409d813a0d9a11ecc1f0e2108d60fc8cee84631b742db810d0c6508b60548c370729088e0fc807b044508ae11589231a06225a114c35315e1088e0a78bd684431d2c04f4039807200d40d4421f89aa131c56740c1808e030210cc3470fbd019e0338069091d085601c863e841f069c0db817a841301344cd820901f101160228032841b075c4b5420980fa33820fac16f1711011603b804483bf132426041c198421482063c0c7145603da0dfc4ef0752135c0b18b9e836b03545a7408d811a379a0d9c14f082d06862fd8605056217aa09dc5f702750036006824e82bb25f40ae822112b906660128ae0831f0cfc5f4418981320e420a3c009028d060613f861e816f14046de40a581c616f204bc377077e025c05280b682e7202407c416b88fe35520abc2f51099054e2408a5e82a30adc159886e829310fc114413d99920e0a046c01f011904d626883dc823f01ac08f4119848a0a62085c4d703be0e52068c2cf05822eda060c0a901f902de04b89a2815b2a4400a84db05c20ea204dc1d7033901d603a81ac812f199c05b409384ce148a046c24d1af601740c440818c320bdc2ff4065916a240c17b893280c3046432440218112002e4d08b548013008411e81f10012053c27782310016018400481f109ca002c277823d029e08c45eb80c1165e319c05f8c7c809f008c1ca402b81fa00ac07b402d8046379a004c00904a613ac016800b168e381c01081f104820ee400385690256056405d8234805b00241de810b005a0024275825300c900b61d78009809e0204010856909e600b4156800908de1f0c0f8823d00160d8428a81a08103013c6e38020809f008411e802d009e114c08580d1004208f42798064809f00b4010816b015a1f0c0ac802109e6002423781f1047a35bc00584e5046208d465680610182013c04d8dd9165e0d640468330805b002c0858125027a14fc104400989ca025c0048d6f1bfa020422d8479005a13dc4d8402d8016025c00481f1005a15a43e18c31010213b46fe8dc707720ed422d8089012504ae0ab81b50065024e0928159037e08c41338093026a2e042364093838223f2040c097001200b43e1812b024a30c40448dfd1b8e15a40f8800b09ca020422e820e81030844049818f078d016602c803280cb05640a8402d805a13ec04b800903e213940a9821900ca37bc0b98afb0292052c040417383e213946c1818082a7025c00484f3005a13ec0f884e5041a05aa052c0490cfa3492016c0a50776025c00484f3005a05cc0a840a5812e00240d98199014a025c00481b3005a13cc0f884e502a209043b18add02ae054c6f78b07131d054600481f115ba08d2052c1b3005a084404b80091b62024a032cdfd001100b61d683af012e0024052800b1ade2bdc0448dfd02a20eac01681f5096201941118407042a087a111c8030d0a2be4483421f9126217c5ff8872842308b46d6409381260542107c209041e084210dc7611275086657b8008842b154445886610fc23584456421386fe22f2108c41f0972101c1c688e6841f2b642e3420d816e162c6f141f58bc616dc2ff85af1ba2188a0f9c6e90ada1b82078c3f7116100b63598659103e00b407841e78bf217920d9cdfd0041026e57b809b015a345c27981f1001606cc15e8c6b0f86013c0ac81b5995a08c20d9c1f118f906862598afd05b9066606887c2831f15cc5e2875e81a304ac27289851ae202f40a5815302ae2c1c0688def010313cc0f8800b09ca08444c280bd00c233944c98081002a0a9c1d441818ae62f145ae417382b2042a052c0a515ed05ae618802082171f0c01040a3880e10ba04bc23d004100ae01180a28043))))) (q (q (q (ReplayFast.packedGroup 6 0xa341a08cb503b207340d2400183f20004003812902ee277a014c3b1004f164c4ef400d83f207dc26c84d509e60dd42718027005200d400a80d105360aec00683af01fe075c12185010a2e0a440dc822704e2069c10c8a62801b07e426a8029006a0344006845b0756009c0fb801505760af4157844b003a1534024c0db071d00b600e80e70d5e0d5a006c3ab004e07dc0fc8029006a00541d882bb057a00f415781f103d200341d7822b06320f5c330400d804e07dc0fc8029006a005414d8375001a32d46468d67162900360148043004e07dc0fc8035002a0af426a80d107560a6c15d84d909e600b457f83af027a00341ef814b08c208ac221847b0091036e4218915116a30d45ef4049892a0fd4491402d804e07dc0fc8029006a005415d83b109aa03440f886b701ed00a61d58027075a0ebc1c980fd03ee07e466484d909e637840f8837501b600a409282eb02de03aa014c2af1bce074423b832306c1009e15781f903ee13642798375149a0eac025802700520b1c011802d03a20ebc19180fd0092378406d83618456039433086810d120d84252404b86ea11dc02582cb004a379a120c921124e22c4491824110f505260fb81f9002a0b840a48e1487ff0a4428d428d83f2359c6468afe80eb164c03a803282b70a340ad408783b6146a031c08700c509ce1218222819f033c00483930165033e1248011077616cc06784e112ba09ca1fccac104010fce58f839c87df0d4c5da426582fa09920b9c17303490fb604181c9018637ac07a432386460d9a1f4c5410a110f5e2ff8a390e350f36004875683ab07542ec439d873a174c2ea83b9075e094c1c485d0873b11542ea425b8012096a1c6cd4505f311541c742538bde17cc2fa82530a26095c226845b0bda0a4c2738d0484a717d42f9825309ce3702129c5f50bae094c149847f0a1209ac2e7426188b60a4a129c45b0be508f60ae8d7c841713ec130412b8826082a056c4ef0159006e00d812a827b159c09e4021873a0e3c22a802108a60eac3ec889b10da07b414981fd040208f4223801d05f2139c6438253102d0086229829311361f6444981ed08fe0f3432e8b7f07420804436802107190f3622982931126226c23f87d9092a08ac03384470d820e965d0801c8743037c40b439d871e11543c0438f910a116c1c78811001e1c243e881ed04020e3c408800f0e1222141ce8865011e36ba1cec3af11090e3e1c787d0872f07ac57343918486255a1c7c293110a221c135888108fe1134582887e86c71cfc0b5c38f013e0d8c1c8873708121d0423f8d350ada11dc0b58714871f116c39e4363871e0e5c39e809f0e720e4439b83630d210e5e226873e8723115439f438f88b61cfa185c9c9092a0c2c20d438d8486111c1b3822b17f90e163fd845f0ff611541c2438b88b2266c15780890a910e163fd87f70f9e11343fc83af161a06ba1c1c2d119110dfe2db8695011e1b3a1bdc08b0d010dbe2c980f886db17141d785c508be16e41b7836d0b7d0dbe22a85c486db0e242dd43618d0e19dc17b866081030204316435980121c421abc09f09061d621aac40f07b90bee38d875905f61cca0e5c4a103950d262ff8d290b5d0d1e35386ef04d61aca0d8c47f03610cce40481a8865f2b0421b42dd8b260b72196c4e11bed0c1e1338da085f72ffc04f40fb809a03ec6d941af91ae06bc410845b089a115417d88ce835f235c0d7827f065a0c1c46a432d88b6235a183c8210fc6321c46c42fb91a2236446a83070d920bec46b43078012351438f42fb91a212042738b9916390bce19b82f316b214aa179c325176226b216dc3c9060d0b5e00480ae8497033c67d423f875602ca10fc2f30b25077e54683a314a50756301810f0b4506c6204823e835f11344684185830a01ac220409b889a116c58e8485013503ee07d817d174d067616d8a14830306040ea419b84d60b5a0aec47509a6132426884d509f6111c2298139090a0cb406b80e10f5204c60d881ac81af1354264809b033a2cbc13b815d02ea2622033c47509c201340338acf15a2087c0ef84d1199604e4196406780ce035c27e899b0cf201f401b804d09c2066c09882bf1b0e34042c58b9b1641066e229899b0cf201f41258725035e035c27e84e106fa2c8a06bc679006e133403381390e4a06bc19780d703360bec0ec419b8b06066c1ea432f88a6019c33c899b00fa092e57f805b00d22e6c2c18401049509865cd8b008497160c68082c306dd08ee28283f8803b007440141ef963e04941418523038605f468e41419752266a033c1391b6500764a0832f003a212413581c10d0a007406f884880a30ad4390401d9006014449f8453003901462488050803b014449e801d11ce117449685711119007600e805180a21eac64c8940803b01440f7851703ba11c43a1801d1786019c11d891c80cf138c56b80e10a4e32fc0ce401d83de11c40ee851700a21eac6d184d3128209bc11d891d08ba0f0c0a089b5003a019c4ae849312bd08ee02887ab03de250413784e90e862fb448341ef8dca01443d5893d100607bc59d826f1281014611d86e51006092c02885690e9a07b4100808901ee034c66e893c8477200c12580510ad21d340f681d717f2344c069826704c1014619780510a42200a07fc243151d01464a08089047634ec473824b075a) (q (ReplayFast.packedGroup 6 0x1514030405980b218c2035cd7f1391016602c85d480c3111c00e405980120db402c80df0b5d0166135800903820db2027c197184611a201dcbd5071d00e604781ae806f09c46eb402d89020fa2013c36d0a420e72011c0210e21005600a80f707560eb400a8375045a00b4055809901120ebc000803704ee008c01c847708ea28142308a1d03d208ac0138201013e2fec3ac4037806e00e428081d7052d00e6016801506ea08b40558099000200ec02781d70071013e502843a80770eb4016802307260ebc0008a0500b100e6000837509c613bc3a881fb022e37b201bc3ad076200541ba822d006a0ebc000825b019100d6019806f01f100b600a83b1075a00041ba83ab09f613241b7802d0a52038433c8baa805b0e8c4a64015875e00d405580f3013202a401b83b1075a00041ba84e3005a0054277843b0072372c4ae875103f6045c0918755035611d432a83ab009e27444ef81d7067a0c3c01d881f11820e5c38d4039800200d4079802d002a00e413b8061197a26ea030c037006a02a404c843b09de02ac079800106ea138c3a881fb022e1c7201cc29118560cca00ac015006e0eb401c8058809f0eac0168015006a03cc04c83ad0002190c1b3804f1602150c6d1880907fd01660968460809f01e41b38477013900e61c98034805b0ec4000825b006a03cc0eb83110762000412d803501e6075c40482970a0207d200ac1db006a11c40798099005206a4027800104ea00e41d8850f04b613f413a80a9013200dc00a80ab01a6138c016403b8eee173408887a0805b05f46ac81bb197a31a40168aa6807325a410580e0806b00d401c80110076013e3a1851703ba373a024c03300de03f201dc375072a00e414d82c106f2001c00883ad006a003c1d7800108c20ec404184e309de37a40818b010ca900e61d68375072a0ebc1d583b10002266c0b482d508a604e41b38475010601d411589ce806b00041d683af0762096c04180fd0b26272a014c7750359009e3b38756801b1e9c48a8903127632bc3ff4001875a00341d78027000200a423080238a2e1122000c02302de138c1ba84f30002003401180270762006c2bb8061054e073200dc01b12b900a627e80fe804f008c09b8023004e053c0144027804e00d423b800109c6287401d803909560eac5a8403586ea00042718027163613cc01183b1001a0b541ca80350d262d1c16b403580020eac0a783b1075e026413984f3017e08e4133804e805305bc11a4027804605c40b7895c80470ec41d68029004e00341ba802309fe0e540988035063e038459780d7089633da01ac4ff03ae069c0d681b70b262552011c029004e003400084f306ea138c58d80350a0211dc1ca82d5004601240eb839104e204fa024c02706ea0e54000800d055e15dc20283ab075e106c0244035805200042bb843506ea138c58d8027001a0ebc2798c1b006a06ac0d381d700d6021c02c826710a1021e6c0839480d700042bb843509e60dd42718a0f05962d6c0ba823480b30eac027c063050a20ec40b8bbf103d00d660d8029000215dc21a837509c61c0401a8a1d009e330c2798850809f009c1ba804f035900d627980bf198608e2014c001004e00341d7837508c211c40ed81a7035a164c014895d072a090c18f80e1193a035a014c4f306ea138c2bb8123082e0a7c1ca4027801a0ebc014847108c2053c01a802908ee0dd400084ff09c60eac1d7806b0aee11c42188027003205e402c82231c29009e013817513bd009e10a817b0c72090c0134035801a00a41d7803480d7138c1ba8001001a00a427f83af087a00d62388460805300d4006800109e60dd427180ad0aee021c014811d036500a604380ad018200a40008577001a105c1ba84e3087900a6060802909e6000411c80ad0aee021c1ba84e3082a048c17181a700d601a40ad827a818300a42798001047202b42bb8d09010e0eac00683af06ea138c6f481090a060a2c28d80db0246030206dc44b082d021e00080ad0aee00a427984e300260a9c6f48503010e342411c828b0212330c060c6eb1a41021e27180ad000200a42bb83ab075e140c0db8d2102b6021a056c02900ea2532025c9f51a021c9419a84af198900a601480a9074601d4025822513a9012e05f8c1b001a0ebc000837509c62574563846103b6083a014c029006b001400f8de6805302fc16b400d82ba0eac00683af134a090c609400d82ba11d41d783750272003416783ab08a626941ca801f1712146a006c00102ba15dc20784750272306c5db80bf131e08d44d2815f027210446618d20800313640068be3075e0eb40068375072a0ec401a8089000207c40fb81f9001a012c19e8029075607a40cc801f03b627c418782010e3500d604481f103ee07e40068001009613640f484d509c602bc5a385c107460e6c0568034809711dc67a804b0762283c00a80af05463402014c00d03f207dc0f884d509e60dd4271824902de00a40258a0f0eaa02ba014c17502de08541248243000200340f881e906ea00a422583950112170401ac01d04020bea014c3ab08c20b8464f80c1004f0904115806307f500060008179043a2752000c3b103ee000401381cd03a1000600681f709b213cc1ba8461029e110c0dd802900020e540fb84d909e611840a7844303760ec40fc81f106ea02bc5a380f90312) (ReplayFast.packedGroup 6 0x4e43be8bcf0d79056e0a2838e827f11340114139827e04e20a5c45b004504fe09f8023001e140412b8145071e1c4c5e88a8f0d85051622a8022827f008c17c80fb027e003c011844d0ef61c2c2748bd113820c0435d413f8a02008c27382571a0903ee28080ff004611541c7813901f611345b182470a020fa427388890d76365c3e9413984c2008a07dc02305f2003c38980b9912a2f443614097812e0d8a053c59319f603f201dc26b0381008e1ac803b0cba008c3ec8233038100ee3ec889b0742008e007871101f6197409c86c1014e21b401d84190122286c0118780814f029c14981390d82003c38880fb0cba04fc1c780230f02286c51e89a90112009c09280950786217c115887b062a152c60380b88047003c10b8022827f003c388813918a21b0209cc139112504f650d808b025904e607d865d014e0a4c00787110fb22e74436889b08fe34e40008780825b0ec401340fb8fb2029c149800f0e2203ec360812d112604c65d08060825b04b436040fb9126003c38881ed014e0a4c0988201163e022409280fb026e0dcc1218015016104de2238d9501db03b400e4131801e1c443ec8519112604c409980ff0d8104ce0f68307167504c644987d9014e0a4c3c0889b025313a413789c0814f04a43608009014e1c42094c00902521c42096cd3d071d04a6229838f024e2aa2053c8930fb211c458f812503b6112c0d3801d05be029a091c24d040104761bd8362822f2f4c31e41158ffe049c37c405d84ba01745098a1882170c344b54109852e0a54298897e81df08ec24a40e784ae260206ec82701ba113441140dd9052209c40780dd104a120407383b5104d039e06e80c11049037622d882681b70574196401b89aa006c4ce40c988e63362060c565035d02c61b382d10456084455540ad8f9a0e1204bcc110e31020635685b50da501e636a872c80ef1154308407188aa2402037c44d0e5901ae5bf88ca80bf243c02f845f10e9017e48783bd121e186c1d78455120a002439a80511199017612e8cb3032229fa02cc8c31196144c12b844d118a351454786c680ab15f403b877280830eac1e688f10082023c1db802680830ecc0078757101633fc28c859f075623c459f890d0f8e32d44b9833501a60424685403f8d121a1c23f868a804f004c01f862f004e0a743168bfb0c6100fe03c8027804e18b402c85e30c6200fc28b80410c4e111400e840b090608f41528466808300241b6802700b2178c01f839d03da11bc28b862d081201042628beb17c216dc09281dd0e490106316800906da009c02c85e3007e0e740f685af040616dc58f874303ba049430c8265051100fe316800906da18bc058803f0c4e2f4424a856d139216dc1a580da807f02c431780270c5a01642f1800906da14e4164803f00ce042c2db8987073a0a9408a81ed16760b9c2e6844704860cfa01fc62d0026188c013800906da002c04483ad04a608145b88125081a0072013c00900d600fc31682a5073a00241b6802705ea182c35780d3169618641e583ce807f01642f18027007e019c0408d9502fa015201fc03f009a009c17a87bf055e04ca01fc013007e18bc313818b00b2009c305862d0bfe0a7404082b7008201562ea802705ea0024156836c8083038c23183190082126201fc62700b2178c0ee802705ea182c3168bc70bfe013439288010f7d009e01f817d0c5a01543178453004d015601f817d0c5a20cc60780610c4d00fe02c85e3007e182c0098055024a1cbc02e862703ae0a240d285ff053a00f4530405d80b2178c6ca803e80ab00fc02a80591b2a178a02ac0590bc600fc31381d70c5a182c004836d16ca17fc1028543158100fe31682a50c5a002405682a108d6102c03040279066189a009c0090182009c037803f0102004c2db834907562b040598055065e017402f805700e20c0c0028a471486060c0c68a448027009c01f80810c3217fc03785af018201642f180970192189c00984710c5e0eb411b8252802734cc06e839d01aa253c4c887eb060a004c0e740c988ea0efc1968cc709a225945268074812f01bc004806b86da2b0429085d4807f01bc01380590bc6002427d803f0c5e114c03582a10e86366c22e8ac101660b44108897080d700fc31784530c4e002403780270bfe18b45b280970c1500fe31884fb0c5a01642f1851908fe00fc4d2806b0c4d00fe6cc806f004e0d242db85ff0b5e00241b6896d01de182c0448377072a0efc157803f04a501be01380590bc61464064806f187a1c342db814501ce0ddc1f2800906da16dc31680590bc614e41ce81ed16760426133897f052d039e004836d0c5a311c0698cdd073901be06484530c5e009c037862c81930eac06480890c4e009c2ff860b056e039c02c85e3004e00240648ba507c61d7c5e08cfe81cf33a430c40c98c5a009c2ff80f701a603243b880150c16039c1e8861881cf01642f1802701820f8c1be875f19fe0f945e083b306d6004c39140c981ee034c316800906da16dc66e85d4804f030402c85e300120db40138db70b6e039c064862681cf01642f180c10a32138419c84731362134430c898707ba182c15789a681b70bd41578280819334f41ce40c1824a02b600483f306d9021e0f683f880f3114c31385ff0896007422e8b6f04a5009e004802700120eac560406f8102))) (q (ReplayFast.packedGroup 6 0x17e05c8059061204f4005836715560d341a788f880b301dc1da813f014a020403b83bd00b2051402f405980ee113422a83bd021e099c03c805f00ee115402c809b1b7501e603c879901de1e5a087c077027a01e40058b1d00be051402c879507121e2202cc13d001e043c6258058828b04f400586170c1e305c30a4081827e01dc09e800b113a0e24040413f875e01da087c079021e1bc2040c455115500ae168867d072600aa03cc0770012113422a808111fa1cb43f7813f00f22c7a09fc13f00ee091c2898a8e8103017c03b813f048e116c22a8513001202044808731151e351436b4081827a002403b8455075e0ef41da800b01021cac3f688c315ea184209fc01300ee03e622d882f028a20b409e800b076a04fc41540138012004a037c0f904c606a2009c01300ee01bc009807708b61cc402f8b81002609ac37b410f8d1e027c17786f6818311fc04f40818902153415a80c0802701dc1de810f18a201dc05c81531866052c05c8081002600540878153035e023c3908205056e04941c588a882a70204009801500be01dc052815310c623220a9c8c70295020605c827f01021b4c03b83b900162dcc22d86d682a309ac0f7414b80be004c01d839c821f043c02f801300761fb20a2c44d00ed04f622f8076821f115403b40b9876a01da052c45b00ef04f403b88ad014a240c009810f056e02e2087c0a5120615b448540b9802a232a052c453121a017c03b8139115901de03b890d02a21fcc00980b90db2050405240b9828a1fca03bc01300ee240c03380b9057e017c23982c3055e242c23f86d909221fcc0bf810f088e121413c81851365043e005807508fe043c56b883104d62cec0a1c4b70a1102e602f890b08fe004c03b890300ce1b6405c8405141a1fca05cc7f300ee240c23983dd024a02e2087c2e511f503be5c0805e80ef017c0098077028502e60048b1f0e650296004873280ef06c44854051869e002a009c013076e0142035c2b50171004e0358051002601dc035805100260f04035860100a2004c2d2800906da2dd422f8071856a002a035c0ef00d6002439980c500e20024052806b097a232a077c3ab00a101c633b806b876a0146028845b00d5014602888310fe60024399814b0ced01ae0a9806b0fe201444178675021e32ec02f406b80d601444188051001201ac3de86510dfa07b45bf83af01b901ae0a9806b0c96017c13580710ced01ae087815b00be0a14035835301dd056e087805f19761fca0a9c00906c601441c2882b0cda052e06f805e80e319cc23f850909ce1134338406b88be002a028c051027a01c400487330cee1fcc0f6800100d504f609e890d0fe6052c0a8c4531205052e36c8145801234f4399413d8db20024399813d1206242c223801d17421fca09ec127163e1fca038c05100e21e6c33b8009027a1cca0a1c0090e66314436c407180a200240388732827f08a402f413988ae002c0a9806081cf115c00540718cee1e6c5c288ca80a30ed41de845f001600241d7805102d619b40d78b75056a23da028c3af08be002c004813f00a218d40868b7301ce1cc2028c45f001601c43318051027101c622f800b021a050c07383ef00e1050e22f800b16e6039c02888c8827f017c1d7845f0016113408386130452185a09cc4550cdd01d609c817900e904e603a80fb82ca077a05cc45d0015028e1dd800a80eb254c0b1895a805b09a44764023901a202c23f8806804311dc02682fd05720cc2005c15100460084005813f10ce231c1de82528043008c004800b089a1c2a005c02d0042002c273842b0046116c58e888b17310086215814b0526222c03a817d187e0084005877d1502204a03ac02d0856222c14980b9004611541c78ad91796125a010c0750856052c44582170016139c051802080eb10ac0a5888b0012002c27381430a11005e1b38ab0801700b4011800b002e094c04d802309be02e428989b100be003c389896901f5005e12f80228017002c1de8022801720640168139001602e4129814504ee1d6c4dd895f02da005c03a4145805a04e43c180090e2607ac40c88950172008c288887d028a143c1498c0f03fe05f40928bc9050d051601180b909be26c44b4805f01f728b4437400b801603ec1c7400b80160024389400b912a008c22882930856222c24281390f06197c20581eb1436119c5bf8089011605f443782530a8a002c1e082f510c20d9c43e825906a2364a09cc21700121c4c01080fb912a00b405c802308b60b34149402d828a154c1c78d45005a0024389868d0046116c5fa8292805b008c07d8513001e04e438984e704ae116c016829282a30ebc01141398aa60e3401140fb8d5605141c780091a8a1bea05cc02309fe03ec16c829308ea02e40048713013e11fc23b870702a20e3a07dc0fb0172002437d86f50d1a1c4c135814b16520a4a05cc15b027202e409c80fb02ba1aac5e8881282bb008c130813902ba008c22686bb190e1a8a0aecbf3024e2c7c23f87d4827313fc01182d908ee0a4c0ae813910b621dc226888f180504e60b4847710c2008c1d783bd0272094a0b4c409004613fc16c829308ee05a4226842d10b105a601184ff05b20a4c0afc47f02a31024185413990de054439040fb8a0203ec0118257151d03ee09c800f01f6027a0aec3b5004503ee0a2838f01f6) (q (ReplayFast.packedGroup 6 0x309a0b4c3df018d059e1628d8481c70304071416382a6031a005c353001505761e4830282b70f2457f401387b6004a0abc3d3002505561f5801282a70df4009401b8992006a09bc455026d04ee015854e80ab0ba402a4133883204ea097c9ab1811020628d80808247313400540e39956008409180211956111c0714129888e0032091c0c1187e007208cc2431301043e25d800c81cf0acc00540e386be003206cc1ed03d61da206bc71b024e1b12036c30905ea0bdc0098de300d90356229800c817b15b401040a19a1e145c23880a108a600340ee847108f6341c01040a181ae020204fc0d90025010e225801c8043028402180150086008442789470d0e201c13581e507562482021c8ed0086002404f824d0979028637488070042213c4a3826b0506002405e809e80870c9c4a38021109e201c135812e8043008449083b301410086010801300861a1c0508807128e0eb40da88ec80870c9c01080e7005624844a38b910086250c40381411809010e40380210026039c4a3851708a6077400680d50d0e00ac0218449021e248447688bb056e002404f8721195e009c08c87b081ab0c9c0108013100e035407340a1900e008400980e7001e027c05080e30042028428b800b0026039c0218449021e30ec47640e38d0e035606a8af31a150286403800f013e07b405080e312420eac09140e38142201c01081288143250c005802101ce251c015892117223132010c15300420024099809e8043201c073859d0142038c010800e81c7039c0a0809e8143039c071894302a600ac49088ed100e22ec1a88009013e055401e831914c2003422b80a082ab2ea407e415381ce201c4a380010a3e1ec20a5c05304862c22073c009013e1ba4073800d024e2de2073c4531286039c0ae814b128d039e2298943128e039c133814b97020182073cda108a624844a38943088e007411480e6826709342908806825f070440341298026251c3438009013e06d4176812d11d9044e37686e908fe1bba07cc1e318c2111c00481e3018200b400684bd011e028e0138389014503063ac80c10ead005e115801680df11cc15f8354805332140094021808611dc026806f004203e401440ff87b2004a06dc33d1329031e1ea8012816f2d7c00940a58712002a050c2b10015022e12280a1195602441d3824c80db21a44d14059813e1a5437c81310ead010e02184fd02f22a3a021c04309fe075c0d381b712a9010e27e820d02e2257427d804312c60382021c155018e25da015c0db002a37e470581d7184e031c12b851901fe002402c8b4707660b4416e821112c2054c07780a5016e05cc021804700560dac0368cff037a0e6c4ea402b80120b741688257042225841f38cff02b60cec0df8460801b00340c2800d025e022c421802b0026058c1db8a2d004d022e341816302520eac006c113004e24540978843127605ac045802b1ad60eb4005800d07ea090c1a98981126d022e0b181130116009a094c7ff173a237a089c7ff02c607b408983bb127635ac0058915025e210c6268c6d126d044e0898683076204a2097c16304fe086c3ff81c11276037c341408b8d06022c0b3412996fe237a089c02b00121d143ff821b038100ae004802a80cb11bc28b80808057019401580650dc209fc099893b0f4e00243a281eb12660b4c3ff406582260024032411389f6166c026810f08ee044c007806f00420a3c014c0291bb9044e4cd808902d101be0078021025d01963a288b502260df43ff8065122a038c49b81d704aa0a4461582671a1601bc069803d02ae0f6a089c0270e8a005446f808f02cd038e28b814a80571ffc48a86e10e8a166c0f6802b01c624cc59d82670486161c1488cb512fd038e3d3874503da1b8449d82d3126501963ff8065025224ea032c27f00b2062c28c83f101c624dc0a9847103ba052c5e18065136e26640e581128267210c6fd813282db135408d89ae8267210c00486e10e8a24cc09987fe825324cc0948dfb0f4d02f65ca8b1e805700ac0c4862702d6210c45a8c35075a002a015c02b12761e9c274826f07e22c3c25f800c805722d405e862702d605b41218375075a26041ca802b030624da0c4c6e1017a210c3d380090e8a335c58f40bd8ad21d141248521011203f451f80bd139506161d588de83070ddc25383df12ea0bd425282af072a05b604480ab0a421d120b5c8df0012231c3a241698e8a059e29087fe829711c40a5416380121d120aec7b1100e09bc4a340a5814a2c9a03ac0751be1056e03a82f282a701d46cd414b80ea26c20a3c0751941051603a8ba2827f01d463840cd80ea033209ec0751935043e03a8ace820f01d41c0407f80ea01fa07cc075169903be03a8ad6817301d425540a580ea068a04dc0750959020603a850280f31d6449d86ef17a2251a03bc09f0e8a32ac419405f80ea2f740a3405980ea146423b899b159e013433c8cb91656059c6f3401380ee016400980f880b302e402c830900ee04f400583af00f20d34052836700be1064159838280bf01dc1d78059027a002c02f82b108aa230a02fc0a500ee0ebc02c8309027a095c02f4079817201dc1d7807900b204f4007800b06c630740d7407980ee0ef403c8077075e180203cc0b900b20c2403b813d00160e1c158807904ae041c02fc45505a2017a03cc3bd00ed) (ReplayFast.packedGroup 6 0xec401a800505920b1400884f3000201041218119002e059c1158a95137e05340688425020d001601a8005002204642238243002600241ba8395015e02fc1948c6114b5006627f8134802f046c09081868027004412183ad006a114c1d580050652111c630801708e601144f24005806a115c000803700420eac01a82cf000a00440c38013004a007c00c847317ca1034198809d0486007417a81e100ba2f3437740198756006400883670456090c4f04013802600d201bc4530069006e0108a3300da2f32008c035000200441d583b10036007c054803700920d2c06480d68093018c2298100803700d40088013859e283a008c0350022265c1d580370026114c115836707622d141ba83950092259c4e780bf01a1004e01a8009006e0ec400883ab132e018c229802706ce08ac5208a33023a317c55f4011806a111c000801b0132019402b83b1019e0eac031803500fa02fc008803700120dd403b801300f20e6c2be808101af114c115408194f629e41e58a6680f3018c5c983df08a60d9c1158a7514d603c203bc375031e036a032c01b0132033c01a83b1004e00dc00084730f5a111c17a803508e600841d58011003a33c45c983df00bf2f343458bb3124d006e1d88037006a0024057845300be356c239878d075604940b7801b0101017e01a845301120eac00083b1004e002403c805f0e0a0d8c3ab811118bd017e29086a7070a1f2462e880a806f115c01ac009075e0eac00681390112000401a83b1004e00dc0a18362806f28bc36e86b30d4e358c3774035801a13cc00083750756043c1d68035048626041b3822b137e2aac02f80e701ad00d61218077021e0eb409c80a9076200dc4ae8065006900de12580450a02362201ac077168e00d408783ad027213cc000837512ba017c2308375015202644ae8639027e053c09e814902f604ac3d94035806a0dd403b810f073e0eb409c80a9013213cc5a380f315d6090c4c082ff08c204ac01b8bae81e701dc01a810f075a04e404c83ab01e6040c0ad8b0102ae0194198832b0a022dac58b403586ea01dc08783ad027202641d5800d09e600045a3803501e6040c0ad8b0102aa055c02f824318e60d9c115830f01af035c541403580ee043c1d68139076202a40068089006a090c4ee80e700f301e438d410f872604e203bc3b102720eac013800106ea01dc04486950a421a9a080c3fb02021b7203bc145021e18f43ac810d17662cd41ef80c705ea01da09cc13b075e0eac09c8145801a0d8c69e838482730ebc09c800d02760dd41d88027023212ec0a1c7590df2358c382413b875e00041ba8395055e07ca09cc0010aba002400080e306ea043a099cd3d00190416082801c82131c8401341058042318461f410190762d5c49140ef80121c1205cc1390019029e0048560813722f44588787181a2302048c367045605cc556408b876e010203cc5210fc101061da80090ac20ed405c83b50082002407480430486260403c8c61090a08fc52740798012010c10285210d4e111c08a40418116024467f834b1b4a090c0748009076a1464010809b008203bc2c2835b014e256419c8bfb00f103be04d8091011636941218c2719fe2c2429383b306d5026e0458da50486309c0488cff17760d9409d86f3013503a61da851901d20e4413380090ac20284021852104022034011814281d30ed400480b90ac102461da80090ac20ed40458091048603a41ef80430a321edc62a8267052d02e602180d881233694045c3b5004e022c05c83ab03ae078c0048043088e024401080e3001a148409387e716ca1f82074c043143502e61da851901720eac0ba81e3052a33dc07c810514b50386038800c818303040898127028902e60e98009076a146405c8e1900120ed405c818481b3036410040b98086158c290857a81231b3c34a8af50d4d022e1d581e3076a3184242801d0116024400e81e3008614844058665101902461ef81e3038600241da8043092e25240208b050166099c0ba8a488117078c0e183b500121d645fb875680a704cc0d04043876a0eac02980091582382c048802101c6022c229800d06be00241ab80428123014c00480b901c2014c048864d075600245608e0b048a00840458d8b003a34f409440e18eb2024434540b98756014c0048ac11c161c9c33480b903861f9c07780e901c103be029800907562b04705824519ba0082070c2450116065a05cc0090756014c6688ac080a7022407e802b0a3204242018073017203dc07080ef064a0ecc1db8a3f00a6351c3528d2b000604041f689cb02ea05aa080c0f70486272c0ad8399018d038606984c909862c4c07081010de609c4249816d0d6a0582084c08901ee1464081818902960f9c0844189968e090c6d2818587ce25fa0a5c5190216002405c808901ee00ac07e83ab0de6020c1da8027029628fc1fe89cf0766061404788a700a223c20c2c75700a21c6a0a5c3b50a32042c013800900560eac1bf80b9055200340718127011e2c7c3f341458042044c0ca80228173022407b80b90206339c05c808901ee14640f1829901fa00ac6138185028a000c0a541858206124a05cc08901ee00ac07e8b8f19820c740018185017215540704185971e022407e802b177628fc18e8cd30135060e5108a9f03262a0a0b9caaf079629a20b5c13b0a5e)))) (q (q (ReplayFast.packedGroup 6 0x2ec4e54021877a001200fc455000900761da80048037117c002401995060c4c54f401787c2054a00ac00509d60f7c1f083a9137a031a009c03906c50046004819d016628ea007c44d0009003622d80058002029c007801700221a9c00c80130fce00840eb8137001a20340028c59024a05f40d28289007a1f8400a8a60802f005c002c0110fce00145be864c802f004400c8385002607f408a818b08ae005a00cc08b001d00460f680110402001400780431a81004600281fd010e006c009801100321b3a00dc011002600145ce863300332c7c09383bb001a005e0058018802300441dd800d0026124400580a5005a1252002c013001e00140158017070a15ec406801b00ce2ddc00a804718020fd40a983df018e00a422b812e8037001400b87e7101a003c01583850026003400d87e1002a0fd41ef801d07c20bd40b1401d856e129200dc005002e1f9c00781d70e4a049400d8c2f004d006e0eb8477009a09544dc8290802f00140a08599002e0014007802b03ae006c12a80311856083a00dc0130922009c57a81af005a300c4534017800a004c248800f0056004400681d7031609fc1e382110456126c12a856d038e024c1484011801e004c09b8020800b003c0028519008233440858403038603e41a58499002500160088019004215e400b80130922004409880048033111c0098491003a31845788250802f115c0084015870a0d443f040118022003409386a70d9e2bd405140138026114c00a8013001e02840048bd8802b004c22e8453002d004e1e6880b11e200944058013002a05041e64015802a003440580090eae31ec58f4015802625240338447003a00540104013917a23c40108019001a2d94009800918f5004e004801311e200640068213001e1d5c39080e9004e113c12a80b0802722f401088f1003200345b281251292084c007801d18c2004c61f800903ae099c0be87571a42287c08440198042003c00d8d95088e006200dc94900c200563768d8b02fe202a009c01d18c22c12007c00f002a004c1e68b830a42202a00bc0a50019004e00a801300120112009c00f002a005c05380210026007c23f801a803f2e74406401b803609ac2bc401b8a1212dc5bf401380421a2c326803f04d61d4c0cd84b50a1a034c17a8012802f23d43f3800901ba005433480df0e4d0056007801f002a005c47a88c1101a215c01a86ef00420714017804f0012030400d4035901a00243ac8b1f024a00d40e18021178e003423a844701da069a01ac80d00121d642908089163e04942d080fd01ee00f402380d30d5e00841e8809f178e003423a897907ba0abc24b8463062d005e0048021006e005400b871b00761f8200bc017001a057c00f4017803e11fc01b8035002a005c38d87e10d8a07b423a8c8b02fa2ef424b401788fe005c24a4037802a007c06e881f0f9200243828af5004e008423f8495184a01441e2883a806b00d400a881f003e03bc3e48b1f024e02e201ac021185a007a011c071083500560048023002a05042b0401580420024011801f001e00d40bf80e3006e012442b801515890126024840902510126011801f08fe283201bc3a5004100d6010800f0226007c01186ef0d66002434a819b068e054c25a82f502d21432017c02102fe32a429286b28047003c00f802f0d4e008c5f987c8805f019c006880d003e06c4010401f801e252400783cd001e214c01d880a801f007c229800e803f002401787050f92007c01780490d66037401a8037103d012601780090e0a01243e440458e0a037432c8b9d0f9100be004802f0fce1c9c02286cf0093114c099404582a223d201bc2b701a900d6157806706ba0382017c45300d60032012cb9d0d11007e6b28520803704c4006401788ae014200ac1270251004e1ef80fe8023313c00640058dda002c36e400180120ebc002800d000200842b682af141e022406c8560801f02f40064005875e0eb400283ab132e114c115836700020dd41ca83b1084e009c007801f04b600544f0859302ee060c53886dd02221aca007c3af000a0ec41d683ab132e114c11583670002003c00a80f7005e020c4e7400f875a00141d883af000200441ba83950756265c2298367045610940bc8967088e00740078027139e020c0a38085019a016c3fa80e50d16006c08b4011875e00141d88375072a109c1d683ab132e114c115836713c2164c0bb8a7116ee060c1184005800a05c40b7815913a50016229801300220eb41d780170cae11cc1648095075610344c3806f004e007420284cb19e200846f483df000a0dc417a805e800b00041d783ad05920eac2398cf1004a00740448adb00e62ddc002402584b6018c537401787560ebc00b800100260eb41b3822b0762007e12d806314e1005e1d78017025900660be8104802f0eb406283af0002003c009831b0112005c65384750119005e5bb80d900b1004e0558089075e00540008021088e0074205800581b20012008c393000201ec1d683af07560ec467e839f039202dc02d8069002213644c3819f15de153c0ae80910b12081c0fd40118032051c2118001068601ec00c814712f2007c1d881c9082233f41cf80b700d2103c16d8d53049e0eb41d5808906620da422983af00420eb4000822b022e28a4036809a800b008434a86f906ae2832000c03508aa) (q (ReplayFast.packedGroup 4 0xd9c0168018802f007400480168083006c02080210c5101060108001014a1832011c01b007600243a384070012000401187288077006c007803b0002008430380a50c4900ee0078009125e1d3c000804d11d100c600780090002006c01080510062010401d803d009b01c439040318002014401380308023002400080210021012e052879e802f01341048b270095005600b801480b300840614025804a047a02bc0251959014e012883680a3009406e404f804a2072024c0251081011e0128834808b00942f04043804a176a020c0250dfd00fe0128702807b00942ef403b804a20f201cc025108d00d601286b080630094422400589f2001200cc00508be00141de8005076a00140128a71000200c45258009003200d40ea8039155601c422a858080730abc002802508aa11342d4854d030100d60188dc513c100c60028009137e00c455584f5006a006422a844d137a0004029832b00ea311201bc2e300022e9201ac0fb13bd00c619086b7000a13d4212807e8033278452b8005001229c4062802f149600041da83b90026164c0868111144205c40bb8018805f01ec00080b4805b002c45f402b8002001422a81af122e01c4002844d0a9a247a008c0250b5a0042012c00504ae0092014c00b15e1009e038854c804b0014289829902ee) (ReplayFast.packedGroup 3 0x41cb85cb014a1722009c01d003600040098015009606ba00ac0170046006c0078111002a0fda009c0170036008c00784e904da004c00a850a8027002400e80010025005e00d801d0002003c028801700a6009c02340178002014400e8023001a006c0078031002a00ec01f80390092314420380351462005c027403f8036048a01dc123002100c6004803f0442002c24a401386c6004c50d4023808200c400e801b005600340118939001625ea011c01d00360034016803b006200ac0208111018a008c000804d002e016c34f879300e20aaa02dcbcf18961b4200bc001002d01360008009016616c451d402d8056))) (q (ReplayFast.packedGroup 2 0x640f3802d012e02b452a8a49011e09ac0284003801a004c1d189df0026032c0418009005e087c00d8001003a03d400880030032002c07580148007006c32182f10006016200ac00906c606bc2d38c4b0c89004e00f80210026003400d8023001e007400a803d008600a402240158026006c004836d0046) (q (ReplayFast.packedGroup 1 0xd14012822f02ca006c4f18d9d13ca276c282802a80030e8c4e5801b05c6001c0048021006e2b544de839b07460034000859300660154195827d00ae) (ReplayFast.packedGroup 0 0x5003a003c07d89df00020e6c1d18003066e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20554 : (runProg 6 (evenMask 217) (s20554,get4 s20554 0) p20554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  intro h3 h15 h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s20554 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5576 u93 93) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6922 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u108 Z2497 108),Z4860⟩,⟨⟨(R u65 Z422 65),(R Z5694 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1614,Z7513,Z1614,Z1614⟩,Z2830,(R Z5040 u60 60)⟩,⟨⟨(R u71 Z745 71),Z5825,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1920 u117 117),(R u126 Z3201 126),(R Z5348 u117 117)⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R Z6208 u11 11) u35 35),(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,(R u121 (R u107 Z2125 107) 121),Z4476,(R Z5452 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5610,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1372,(R Z6996 u28 28),Z1372,Z1372⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4886⟩,⟨⟨Z480,Z5712,Z480,Z480⟩,⟨(R u65 Z1695 65),Z7697,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2911 116),(R Z5222 u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z5848 u60 60) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1960,Z3517,Z5376⟩,⟨⟨Z1115,(R Z6404 u19 19),Z1115,Z1115⟩,(R u108 (R u107 Z2223 107) 108),(R (R Z4732 u60 60) u127 127),(R Z5492 u60 60)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z5640,(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨Z1424,(R Z7077 u80 80),Z1424,Z1424⟩,Z2658,(R Z4952 u93 93)⟩,⟨⟨(R u107 Z538 107),(R (R Z5752 u60 60) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1746,Z7816,Z1746,Z1746⟩,(R u121 Z2949 121),(R Z5256 u60 60)⟩,⟨⟨Z908,(R (R Z5868 u60 60) u127 127),Z908,Z908⟩,(R u71 Z2019 71),Z4076,(R Z5402 u127 127)⟩,⟨⟨(R u71 Z1175 71),(R Z6568 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2280 108),(R Z4795 u117 117),(R Z5515 u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5662 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z7297 u28 28) u80 80),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u116 Z2713 116),(R Z5010 u60 60)⟩,⟨⟨(R Z651 u93 93),(R Z5778 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u107 Z1805 107),(R u126 (R u121 Z2996 121) 126),(R Z5301 u60 60)⟩,⟨⟨(R u84 Z1004 84),(R Z6000 u4 4),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2070,(R (R u3 Z4305 3) u60 60),(R Z5425 u93 93)⟩,⟨⟨(R u84 Z1225 84),(R (R Z6843 u4 4) u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2404,Z4835,(R (R Z5540 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1322,(R Z6934 u80 80),Z1322,Z1322⟩,(R u57 Z2512 57),Z4865⟩,⟨⟨Z440,(R Z5698 u117 117),Z440,Z440⟩,⟨Z1637,Z7538,Z1637,Z1637⟩,(R Z2874 u117 117),(R Z5054 u60 60)⟩,⟨⟨(R u71 Z751 71),(R Z5832 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1924,(R (R (R Z3233 u61 61) u64 64) u191 191),Z5357⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6248,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z4524,Z5465⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5616 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1381,Z7022,Z1381,Z1381⟩,Z2611,(R Z4893 u127 127)⟩,⟨⟨Z484,Z5725,Z484,Z484⟩,⟨(R u65 Z1703 65),(R Z7742 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2917 116),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u84 Z891 84),(R Z5853 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1971 u110 110),Z3548,(R Z5381 u127 127)⟩,⟨⟨(R Z1126 u94 94),(R Z6432 u19 19),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u107 Z2241 107),Z4745,(R Z5498 u127 127)⟩⟩,⟨⟨⟨Z291,(R Z5645 u60 60),Z291,Z291⟩,⟨(R u84 Z1428 84),(R Z7128 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u116 Z2697 116),(R Z4966 u93 93)⟩,⟨⟨(R u108 Z576 108),Z5765,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1755,(R u121 Z2954 121),Z5270⟩,⟨⟨(R u84 Z945 84),(R (R Z5872 u60 60) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2024,(R Z4108 u117 117),(R Z5408 u117 117)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z6708,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,Z2295,Z4803,(R (R Z5519 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5668 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1554,(R Z7357 u28 28),Z1554,Z1554⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5019 u60 60)⟩,⟨⟨Z657,(R Z5782 u127 127),Z657,Z657⟩,Z1851,(R u57 Z3031 57),(R (R Z5308 u60 60) u117 117)⟩,⟨⟨(R u84 Z1008 84),(R Z6020 u4 4),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2078,Z4344,(R (R Z5429 u60 60) u93 93)⟩,⟨⟨Z1235,(R (R Z6849 u4 4) u35 35),Z1235,Z1235⟩,(R u107 Z2434 107),Z4842,(R (R Z5550 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5592,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1338,(R Z6941 u80 80),Z1338,Z1338⟩,(R u121 Z2542 121),Z4877⟩,⟨⟨Z459,(R Z5702 u117 117),Z459,Z459⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7633 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2878,Z5201⟩,⟨⟨Z777,Z5838,Z777,Z777⟩,Z1937,(R u126 Z3302 126),(R Z5361 u60 60)⟩,⟨⟨Z1082,Z6272,Z1082,Z1082⟩,(R u108 Z2166 108),(R Z4584 u60 60),(R Z5471 u60 60)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5630 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1389,(R Z7058 u28 28),Z1389,Z1389⟩,(R u116 Z2640 116),(R (R Z4903 u60 60) u127 127)⟩,⟨⟨Z488,(R Z5736 u60 60),Z488,Z488⟩,⟨Z1723,(R Z7762 u28 28),Z1723,Z1723⟩,Z2924,Z5244⟩,⟨⟨Z897,(R Z5857 u117 117),Z897,Z897⟩,(R Z1975 u110 110),(R (R u3 Z3966 3) u60 60),Z5394⟩,⟨⟨(R u71 Z1161 71),Z6472,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u108 (R u107 Z2272 107) 108),(R Z4750 u127 127),(R (R Z5504 u60 60) u117 117)⟩⟩,⟨⟨⟨Z295,(R (R Z5649 u117 117) u127 127),Z295,Z295⟩,⟨(R u84 Z1434 84),(R Z7176 u11 11),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u116 Z2703 116),Z4983⟩,⟨⟨(R Z593 u80 80),Z5769,(R Z593 u80 80),(R Z593 u80 80)⟩,Z1759,(R u121 Z2958 121),(R Z5276 u127 127)⟩,⟨⟨(R Z969 u67 67),(R (R Z5972 u4 4) u80 80),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2044,(R Z4200 u93 93),(R Z5412 u117 117)⟩,⟨⟨Z1212,(R (R (R Z6783 u4 4) u28 28) u80 80),Z1212,Z1212⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4816 u93 93),(R Z5526 u93 93)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5684,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1584,(R (R Z7448 u28 28) u80 80),Z1584,Z1584⟩,(R u126 Z2813 126),Z5031⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5786 u60 60),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u108 Z1862 108),(R u121 Z3059 121),Z5319⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6138,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2082,(R Z4376 u93 93),Z5437⟩,⟨⟨(R u121 Z1265 121),(R Z6862 u4 4),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2454,Z4846,(R Z5563 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5597 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1363 u19 19) u28 28) u155 155),(R Z6982 u28 28),(R (R (R Z1363 u19 19) u28 28) u155 155),(R (R (R Z1363 u19 19) u28 28) u155 155)⟩,Z2560,(R Z4881 u60 60)⟩,⟨⟨Z473,(R Z5706 u127 127),Z473,Z473⟩,⟨(R (R Z1658 u80 80) u94 94),Z7652,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z5209⟩,⟨⟨(R u65 Z847 65),(R Z5843 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u126 Z3306 126),Z5370⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6328 u80 80),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u108 (R u107 Z2219 107) 108),(R Z4644 u60 60),Z5485⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5635,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1393,(R Z7070 u80 80),Z1393,Z1393⟩,(R u116 Z2645 116),(R Z4948 u117 117)⟩,⟨⟨(R u107 Z523 107),(R Z5745 u60 60),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1739,Z7775,Z1739,Z1739⟩,(R u57 Z2945 57),Z5251⟩,⟨⟨(R u84 Z903 84),(R Z5861 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u71 Z2012 71),(R Z4044 u60 60),Z5398⟩,⟨⟨(R u71 Z1169 71),Z6532,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 (R u107 Z2276 107) 108),Z4787,(R Z5509 u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5658,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1440 84),(R (R Z7254 u11 11) u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u116 Z2709 116),(R Z4989 u60 60)⟩,⟨⟨Z632,(R Z5773 u127 127),Z632,Z632⟩,Z1764,(R u121 Z2962 121),(R Z5290 u60 60)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5988 u4 4),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2059,Z4228,(R (R Z5417 u60 60) u127 127)⟩,⟨⟨(R u84 Z1220 84),(R Z6821 u4 4),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2345 u110 110),Z4828,(R (R Z5530 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5690,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7474 u80 80),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R Z2821 u117 117),(R Z5035 u127 127)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5820,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,Z1898,(R u116 (R u108 Z3117 108) 116),(R (R Z5338 u60 60) u93 93)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z6188 u11 11),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u121 Z2117 121),(R (R (R u3 Z4413 3) u60 60) u93 93),Z5448⟩,⟨⟨(R u121 Z1277 121),Z6892,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4852,(R Z5567 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5579 u60 60) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6923,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R Z2504 u80 80) u110 110),Z4861⟩,⟨⟨(R u65 Z424 65),Z5695,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7526 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2836,(R Z5045 u60 60)⟩,⟨⟨(R u71 Z746 71),(R Z5826 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1921 u117 117),(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5349⟩,⟨⟨(R Z1072 u117 117),(R Z6232 u11 11),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u121 Z2126 121),Z4484,(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5612,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1373,(R Z7000 u28 28),Z1373,Z1373⟩,(R u116 Z2587 116),(R Z4887 u60 60)⟩,⟨⟨Z481,(R Z5713 u117 117),Z481,Z481⟩,⟨(R u65 Z1698 65),(R Z7733 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2912,(R Z5223 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5850 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1962,Z3519,(R Z5378 u117 117)⟩,⟨⟨Z1121,(R Z6408 u19 19),Z1121,Z1121⟩,(R u108 (R u107 Z2224 107) 108),Z4741,(R Z5495 u117 117)⟩⟩,⟨⟨⟨Z287,(R Z5641 u60 60),Z287,Z287⟩,⟨(R u84 Z1425 84),Z7089,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2665,Z4953⟩,⟨⟨(R Z540 u67 67),Z5762,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1750,(R u121 Z2950 121),(R Z5257 u127 127)⟩,⟨⟨Z909,(R (R Z5869 u60 60) u117 117),Z909,Z909⟩,(R u71 Z2021 71),Z4080,(R Z5404 u117 117)⟩,⟨⟨Z1182,Z6572,Z1182,Z1182⟩,(R u108 Z2281 108),Z4796,(R Z5516 u93 93)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5664,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7298 u80 80),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2735,Z5013⟩,⟨⟨Z652,(R Z5779 u117 117),Z652,Z652⟩,(R Z1814 u67 67),(R u126 (R u121 Z2997 121) 126),(R Z5303 u117 117)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z6004 u4 4) u35 35),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2071,(R Z4308 u60 60),(R Z5426 u93 93)⟩,⟨⟨(R u84 Z1226 84),(R (R Z6845 u4 4) u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u107 Z2428 107),(R Z4836 u60 60),(R Z5544 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5584 u60 60) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1328,(R (R Z6936 u28 28) u80 80),Z1328,Z1328⟩,(R u57 Z2518 57),(R Z4866 u60 60)⟩,⟨⟨Z452,Z5699,Z452,Z452⟩,⟨Z1639,(R (R Z7588 u19 19) u28 28),Z1639,Z1639⟩,(R (R Z2875 u117 117) u127 127),(R (R Z5056 u60 60) u127 127)⟩,⟨⟨Z770,(R (R Z5833 u60 60) u117 117),Z770,Z770⟩,Z1925,(R (R (R Z3234 u61 61) u64 64) u191 191),Z5358⟩,⟨⟨Z1076,Z6252,Z1076,Z1076⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z4528,Z5466⟩⟩,⟨⟨⟨Z87,Z5625,Z87,Z87⟩,⟨Z1384,(R Z7053 u80 80),Z1384,Z1384⟩,Z2613,(R Z4896 u60 60)⟩,⟨⟨Z485,Z5726,Z485,Z485⟩,⟨(R u65 Z1704 65),(R Z7743 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2920,Z5235⟩,⟨⟨(R u84 Z892 84),Z5854,(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1972 u110 110),Z3823,Z5391⟩,⟨⟨(R Z1127 u94 94),(R Z6440 u19 19),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u108 (R u107 Z2269 107) 108),Z4746,(R Z5501 u60 60)⟩⟩,⟨⟨⟨Z292,(R Z5646 u127 127),Z292,Z292⟩,⟨(R u84 Z1431 84),(R Z7132 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u116 (R u84 Z2699 84) 116),(R Z4971 u93 93)⟩,⟨⟨(R u108 Z581 108),(R Z5766 u60 60),(R u108 Z581 108),(R u108 Z581 108)⟩,Z1756,(R u121 Z2955 121),Z5271⟩,⟨⟨(R u84 Z948 84),(R Z5956 u4 4),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2030,Z4112,Z5409⟩,⟨⟨(R (R Z1206 u8 8) u23 23),(R (R (R Z6754 u4 4) u11 11) u28 28),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,Z2310,Z4807,(R (R Z5520 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5669,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1557,Z7383,Z1557,Z1557⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5020 u127 127)⟩,⟨⟨Z663,(R Z5783 u117 117),Z663,Z663⟩,(R u116 (R u108 Z1858 108) 116),(R u121 (R u107 Z3047 107) 121),(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z6028 u4 4),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2079,(R (R u3 Z4361 3) u60 60),Z5431⟩,⟨⟨(R u57 Z1239 57),(R Z6851 u4 4),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2438 107),Z4843,(R Z5559 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5594 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1339 u94 94),(R Z6949 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u121 Z2547 121),Z4878⟩,⟨⟨Z469,(R (R Z5703 u60 60) u117 117),Z469,Z469⟩,⟨(R Z1654 u94 94),(R Z7644 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2888,(R Z5204 u117 117)⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5839 u117 117),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u126 Z3303 126),(R Z5362 u127 127)⟩,⟨⟨Z1088,Z6292,Z1088,Z1088⟩,(R u108 Z2177 108),Z4624,(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5631 u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1390,Z7059,Z1390,Z1390⟩,(R u116 Z2642 116),(R Z4935 u60 60)⟩,⟨⟨Z489,Z5738,Z489,Z489⟩,⟨Z1724,(R Z7769 u35 35),Z1724,Z1724⟩,Z2928,(R Z5245 u60 60)⟩,⟨⟨Z899,(R (R Z5858 u60 60) u117 117),Z899,Z899⟩,(R Z1976 u110 110),Z3984,(R Z5395 u60 60)⟩,⟨⟨(R u71 Z1163 71),Z6492,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u108 (R u107 Z2273 107) 108),Z4772,(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨Z296,(R Z5650 u60 60),Z296,Z296⟩,⟨(R u84 Z1435 84),(R (R (R Z7217 u11 11) u19 19) u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u116 (R u84 Z2705 84) 116),Z4985⟩,⟨⟨Z599,(R Z5770 u117 117),Z599,Z599⟩,Z1760,(R u121 Z2959 121),Z5285⟩,⟨⟨(R u84 Z997 84),(R (R Z5978 u4 4) u19 19),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2047,(R u3 Z4205 3),(R (R Z5413 u60 60) u117 117)⟩,⟨⟨(R u84 Z1213 84),(R (R (R Z6808 u4 4) u19 19) u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2336,(R Z4820 u93 93),(R Z5527 u93 93)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5685 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1585,(R Z7453 u80 80),Z1585,Z1585⟩,(R u126 Z2815 126),(R Z5032 u117 117)⟩,⟨⟨Z683,(R Z5787 u127 127),Z683,Z683⟩,(R u116 (R u108 Z1864 108) 116),(R u121 (R u107 Z3060 107) 121),(R Z5323 u117 117)⟩,⟨⟨(R u84 Z1013 84),(R Z6172 u11 11),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u57 Z2089 57),(R Z4396 u93 93),Z5438⟩,⟨⟨(R u121 Z1270 121),(R Z6888 u19 19),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2463,(R Z4847 u60 60),(R (R Z5564 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5598,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1368,Z6983,Z1368,Z1368⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4882 u127 127)⟩,⟨⟨Z476,(R (R Z5707 u60 60) u127 127),Z476,Z476⟩,⟨(R u65 Z1689 65),Z7655,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z5210⟩,⟨⟨(R u65 Z849 65),Z5844,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1953,(R Z3315 u127 127),(R Z5371 u60 60)⟩,⟨⟨Z1105,(R Z6340 u80 80),Z1105,Z1105⟩,(R u108 (R u107 Z2220 107) 108),(R Z4688 u60 60),(R Z5486 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5636 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1421,(R (R Z7072 u28 28) u80 80),Z1421,Z1421⟩,(R u116 Z2646 116),Z4949⟩,⟨⟨(R u107 Z526 107),(R (R Z5748 u60 60) u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1740,(R Z7781 u35 35),Z1740,Z1740⟩,(R u57 Z2946 57),Z5253⟩,⟨⟨(R u84 Z904 84),(R (R Z5862 u60 60) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2013 71),Z4056,(R Z5399 u117 117)⟩,⟨⟨(R u71 Z1171 71),(R Z6536 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 (R u107 Z2277 107) 108),Z4789,(R Z5511 u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5659 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1443,(R (R Z7256 u11 11) u28 28),Z1443,Z1443⟩,(R u116 (R u84 Z2710 84) 116),(R Z4990 u127 127)⟩,⟨⟨(R Z646 u93 93),Z5774,(R Z646 u93 93),(R Z646 u93 93)⟩,(R u107 Z1793 107),(R u121 Z2963 121),Z5292⟩,⟨⟨(R u84 Z1001 84),(R (R Z5990 u4 4) u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2067,(R Z4240 u117 117),(R Z5419 u93 93)⟩,⟨⟨(R u84 Z1221 84),(R (R Z6839 u4 4) u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2346 u110 110),Z4831,(R (R Z5531 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5691 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7480 u80 80),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2825,Z5036⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5821 u60 60),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1899,(R u126 (R u121 Z3156 121) 126),Z5340⟩,⟨⟨(R u84 Z1017 84),(R Z6192 u11 11),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 Z2119 121),(R (R Z4416 u60 60) u93 93),Z5449⟩,⟨⟨(R Z1282 u93 93),(R Z6894 u35 35),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z4853,(R (R Z5570 u60 60) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5580 u93 93) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6925 u35 35),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2507,Z4862⟩,⟨⟨(R u65 Z427 65),(R Z5696 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7530 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2872 u117 117) u127 127),(R Z5049 u60 60)⟩,⟨⟨(R u71 Z748 71),(R Z5827 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1922 u117 117),Z3231,(R Z5350 u60 60)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6240,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u121 Z2128 121),Z4488,Z5454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1375,Z7001,Z1375,Z1375⟩,(R u116 Z2589 116),Z4889⟩,⟨⟨Z482,Z5714,Z482,Z482⟩,⟨(R u65 Z1700 65),(R Z7736 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2914,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z864,(R Z5851 u127 127),Z864,Z864⟩,Z1966,Z3545,Z5379⟩,⟨⟨(R Z1123 u94 94),(R (R Z6424 u19 19) u35 35),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u108 (R u107 Z2225 107) 108),Z4743,Z5496⟩⟩,⟨⟨⟨Z288,(R Z5642 u127 127),Z288,Z288⟩,⟨Z1426,Z7112,Z1426,Z1426⟩,(R u116 Z2693 116),Z4959⟩,⟨⟨Z546,Z5763,Z546,Z546⟩,Z1752,(R u121 Z2952 121),(R Z5266 u60 60)⟩,⟨⟨Z910,(R (R Z5870 u117 117) u127 127),Z910,Z910⟩,(R u71 Z2022 71),Z4092,(R Z5406 u60 60)⟩,⟨⟨Z1197,Z6664,Z1197,Z1197⟩,(R u108 Z2286 108),(R Z4797 u60 60),(R (R Z5517 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5666,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z7300 u35 35) u80 80),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z5015⟩,⟨⟨Z653,Z5780,Z653,Z653⟩,(R (R (R (R Z1844 u4 4) u44 44) u52 52) u164 164),(R u126 (R u121 Z2998 121) 126),(R Z5305 u60 60)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z6008 u4 4),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2076,Z4332,(R (R Z5427 u93 93) u117 117)⟩,⟨⟨Z1228,(R (R Z6847 u4 4) u28 28),Z1228,Z1228⟩,Z2429,Z4838,(R Z5545 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5586 u60 60) u93 93) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1336 u94 94),(R Z6937 u80 80),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u121 Z2535 121),(R Z4867 u127 127)⟩,⟨⟨Z453,(R Z5700 u60 60),Z453,Z453⟩,⟨Z1641,(R (R (R Z7590 u19 19) u28 28) u35 35),Z1641,Z1641⟩,(R Z2876 u127 127),Z5196⟩,⟨⟨Z771,(R Z5835 u60 60),Z771,Z771⟩,Z1928,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5359 u117 117)⟩,⟨⟨Z1077,(R Z6256 u28 28),Z1077,Z1077⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4548 u60 60),Z5468⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5627,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1386,(R Z7055 u19 19),Z1386,Z1386⟩,(R (R (R Z2634 u35 35) u52 52) u179 179),(R (R Z4899 u60 60) u117 117)⟩,⟨⟨Z486,(R Z5730 u60 60),Z486,Z486⟩,⟨Z1706,(R Z7754 u28 28),Z1706,Z1706⟩,(R u116 Z2921 116),Z5239⟩,⟨⟨(R u84 Z894 84),(R Z5855 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1973,Z3866,Z5392⟩,⟨⟨(R Z1128 u94 94),(R Z6448 u19 19),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u108 (R u107 Z2270 107) 108),Z4748,(R Z5502 u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5647 u117 117),Z293,Z293⟩,⟨Z1432,(R Z7134 u28 28),Z1432,Z1432⟩,(R u116 (R u84 Z2701 84) 116),(R (R Z4977 u60 60) u93 93)⟩,⟨⟨(R u108 Z582 108),(R Z5767 u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,Z1757,(R u121 Z2956 121),Z5274⟩,⟨⟨(R u84 Z950 84),(R (R Z5964 u4 4) u11 11),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2041,(R Z4116 u60 60),(R Z5410 u60 60)⟩,⟨⟨(R u84 Z1209 84),(R (R (R Z6757 u4 4) u11 11) u35 35),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4811 u60 60),(R Z5521 u93 93)⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5670 u60 60),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1560,(R (R Z7445 u28 28) u80 80),Z1560,Z1560⟩,(R u126 Z2809 126),Z5029⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5784 u60 60) u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u116 Z1860 116),(R u121 Z3048 121),(R Z5310 u60 60)⟩,⟨⟨(R u84 Z1010 84),(R Z6052 u19 19),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2080,(R Z4364 u60 60),Z5433⟩,⟨⟨(R u57 Z1242 57),(R Z6855 u4 4),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2440 107),Z4844,(R Z5560 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5595,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1340 u94 94),Z6950,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u121 Z2548 121),(R Z4879 u117 117)⟩,⟨⟨Z470,(R (R Z5704 u117 117) u127 127),Z470,Z470⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7647 u28 28),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z5206 u60 60)⟩,⟨⟨(R u65 Z843 65),(R Z5841 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u126 Z3304 126),Z5366⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z6300 u19 19) u80 80),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R Z2187 u110 110),(R (R u3 Z4633 3) u117 117),Z5482⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5632,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1391,(R Z7061 u35 35),Z1391,Z1391⟩,(R u116 Z2643 116),Z4944⟩,⟨⟨Z490,(R Z5741 u60 60),Z490,Z490⟩,⟨Z1726,Z7770,Z1726,Z1726⟩,(R u57 Z2939 57),(R Z5246 u127 127)⟩,⟨⟨(R u84 Z901 84),(R (R Z5859 u117 117) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2007 71),Z3992,(R Z5396 u127 127)⟩,⟨⟨(R u71 Z1165 71),(R Z6496 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u108 (R u107 Z2274 107) 108),Z4776,(R Z5506 u60 60)⟩⟩,⟨⟨⟨Z297,(R Z5651 u127 127),Z297,Z297⟩,⟨(R u84 Z1437 84),(R (R Z7248 u11 11) u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u116 (R u84 Z2707 84) 116),Z4986⟩,⟨⟨Z609,Z5771,Z609,Z609⟩,Z1761,(R u121 Z2960 121),Z5287⟩,⟨⟨(R u84 Z998 84),(R (R Z5980 u4 4) u19 19),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2057,(R u3 Z4221 3),(R (R Z5414 u117 117) u127 127)⟩,⟨⟨Z1217,(R (R (R Z6811 u4 4) u19 19) u35 35),Z1217,Z1217⟩,(R Z2342 u110 110),(R (R Z4824 u60 60) u93 93),(R (R Z5528 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5686 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1600 u93 93),(R Z7463 u80 80),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u126 Z2816 126),Z5033⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5788 u60 60) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1871,(R u116 (R u108 Z3105 108) 116),(R Z5328 u93 93)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z6176 u11 11) u80 80),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u121 (R u107 Z2112 107) 121),(R (R (R u3 Z4405 3) u93 93) u117 117),(R Z5439 u117 117)⟩,⟨⟨(R u121 Z1271 121),Z6889,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z4848 u127 127),(R (R Z5565 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5605,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1369,(R Z6993 u28 28),Z1369,Z1369⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4883⟩,⟨⟨Z478,Z5709,Z478,Z478⟩,⟨(R u65 Z1692 65),Z7659,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2905 116),(R Z5218 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5845 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1954,Z3373,Z5374⟩,⟨⟨Z1108,(R Z6364 u28 28),Z1108,Z1108⟩,(R u108 (R u107 Z2221 107) 108),(R (R Z4716 u60 60) u117 117),(R Z5487 u127 127)⟩⟩,⟨⟨⟨Z247,Z5638,Z247,Z247⟩,⟨(R u84 Z1422 84),(R Z7073 u80 80),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u116 Z2647 116),(R Z4950 u60 60)⟩,⟨⟨(R u107 Z529 107),(R Z5750 u60 60),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1743,Z7790,Z1743,Z1743⟩,(R u57 Z2947 57),(R Z5254 u117 117)⟩,⟨⟨(R u84 Z905 84),(R (R Z5864 u60 60) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u71 Z2016 71),Z4064,Z5400⟩,⟨⟨(R u71 Z1172 71),(R Z6548 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 (R u107 Z2278 107) 108),Z4791,(R Z5513 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5660,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,(R (R Z7294 u19 19) u80 80),Z1461,Z1461⟩,(R u116 (R u84 Z2711 84) 116),(R Z5000 u60 60)⟩,⟨⟨(R Z649 u93 93),Z5776,(R Z649 u93 93),(R Z649 u93 93)⟩,(R u107 Z1802 107),(R u121 Z2964 121),(R Z5296 u60 60)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5992 u4 4) u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2068,(R (R u3 Z4245 3) u60 60),(R Z5421 u93 93)⟩,⟨⟨Z1223,(R (R Z6840 u4 4) u28 28),Z1223,Z1223⟩,Z2347,Z4832,(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5692 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7502 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2826,Z5037⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5823,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,Z1902,(R u126 Z3195 126),Z5344⟩,⟨⟨Z1023,(R (R Z6196 u11 11) u28 28),Z1023,Z1023⟩,(R u121 (R u107 Z2121 107) 121),(R u3 Z4437 3),(R Z5450 u117 117)⟩,⟨⟨Z1288,(R Z6919 u19 19),Z1288,Z1288⟩,(R u108 Z2485 108),Z4856,(R Z5574 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5582 u60 60) u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1317,Z6927,Z1317,Z1317⟩,(R u57 Z2509 57),Z4863⟩,⟨⟨(R u65 Z430 65),(R Z5697 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7531,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2873 u117 117) u127 127),(R (R Z5052 u60 60) u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5830 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1923 u117 117),(R (R (R Z3232 u61 61) u64 64) u191 191),Z5352⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6244 u19 19),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2136,Z4516,(R Z5462 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5615 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1379,Z7008,Z1379,Z1379⟩,(R u116 Z2602 116),(R Z4892 u60 60)⟩,⟨⟨Z483,(R Z5715 u60 60),Z483,Z483⟩,⟨(R u65 Z1701 65),(R Z7740 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2916 116),(R (R Z5233 u60 60) u93 93)⟩,⟨⟨Z882,(R (R Z5852 u60 60) u127 127),Z882,Z882⟩,Z1969,Z3546,(R Z5380 u60 60)⟩,⟨⟨(R Z1124 u94 94),(R Z6428 u19 19),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u107 Z2233 107),Z4744,(R Z5497 u60 60)⟩⟩,⟨⟨⟨Z290,Z5644,Z290,Z290⟩,⟨Z1427,Z7122,Z1427,Z1427⟩,(R u116 (R u84 Z2696 84) 116),(R Z4965 u127 127)⟩,⟨⟨Z575,(R Z5764 u117 117),Z575,Z575⟩,Z1753,(R u121 Z2953 121),Z5269⟩,⟨⟨Z915,(R (R (R Z5871 u60 60) u117 117) u127 127),Z915,Z915⟩,(R u71 Z2023 71),Z4096,(R Z5407 u127 127)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z6672,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R u108 Z2294 108),(R Z4798 u127 127),(R Z5518 u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5667,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1553,(R Z7302 u80 80),Z1553,Z1553⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z5018⟩,⟨⟨Z654,(R Z5781 u60 60),Z654,Z654⟩,(R u116 Z1847 116),(R u57 Z3029 57),(R Z5307 u117 117)⟩,⟨⟨(R u84 Z1007 84),(R Z6012 u4 4),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2077,Z4340,(R Z5428 u93 93)⟩,⟨⟨Z1232,(R Z6848 u4 4),Z1232,Z1232⟩,(R u107 Z2432 107),Z4839,(R (R Z5549 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5588,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1337 u94 94),(R (R Z6939 u35 35) u80 80),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u121 Z2541 121),Z4876⟩,⟨⟨Z456,(R Z5701 u127 127),Z456,Z456⟩,⟨Z1650,(R (R Z7591 u19 19) u28 28),Z1650,Z1650⟩,(R (R Z2877 u117 117) u127 127),Z5200⟩,⟨⟨Z774,(R (R Z5837 u60 60) u127 127),Z774,Z774⟩,Z1931,(R u126 Z3301 126),Z5360⟩,⟨⟨Z1079,Z6260,Z1079,Z1079⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z4564,Z5470⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5629,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1388,Z7056,Z1388,Z1388⟩,(R (R (R Z2635 u19 19) u52 52) u179 179),(R Z4901 u60 60)⟩,⟨⟨Z487,Z5732,Z487,Z487⟩,⟨Z1712,(R Z7760 u28 28),Z1712,Z1712⟩,(R u116 Z2923 116),(R Z5243 u117 117)⟩,⟨⟨Z895,(R Z5856 u127 127),Z895,Z895⟩,(R Z1974 u110 110),Z3868,(R Z5393 u117 117)⟩,⟨⟨(R u71 Z1158 71),(R Z6456 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u108 (R u107 Z2271 107) 108),(R Z4749 u60 60),(R Z5503 u117 117)⟩⟩,⟨⟨⟨Z294,(R (R Z5648 u60 60) u117 117),Z294,Z294⟩,⟨Z1433,(R Z7136 u28 28),Z1433,Z1433⟩,(R u116 (R u84 Z2702 84) 116),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u108 Z587 108),Z5768,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1758,(R u121 Z2957 121),(R Z5275 u60 60)⟩,⟨⟨(R u84 Z952 84),(R Z5968 u4 4),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2042,(R Z4120 u127 127),(R Z5411 u127 127)⟩,⟨⟨Z1210,(R (R Z6759 u4 4) u11 11),Z1210,Z1210⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4814 u93 93),(R Z5525 u93 93)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5671 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1566,(R (R (R Z7446 u28 28) u35 35) u80 80),Z1566,Z1566⟩,(R u126 Z2812 126),Z5030⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5785 u117 117) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u116 (R u108 Z1861 108) 116),(R u121 (R u107 Z3058 107) 121),(R (R Z5312 u60 60) u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6080,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2081,(R (R u3 Z4369 3) u93 93),Z5435⟩,⟨⟨(R u57 Z1248 57),(R Z6857 u4 4),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2451 u127 127),(R Z4845 u117 117),(R Z5561 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5596 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,(R Z6972 u28 28),Z1341,Z1341⟩,(R Z2556 u117 117),Z4880⟩,⟨⟨Z472,(R Z5705 u60 60),Z472,Z472⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z7651 u28 28),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5208 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5842 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u126 Z3305 126),(R Z5369 u117 117)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z6312 u28 28) u80 80),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u108 (R u107 Z2217 107) 108),(R Z4636 u117 117),Z5483⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5633,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1392,Z7063,Z1392,Z1392⟩,(R u116 Z2644 116),Z4946⟩,⟨⟨Z492,(R Z5742 u127 127),Z492,Z492⟩,⟨Z1729,Z7771,Z1729,Z1729⟩,(R u57 Z2941 57),Z5248⟩,⟨⟨(R u84 Z902 84),(R Z5860 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u71 Z2010 71),(R (R u3 Z4041 3) u60 60),Z5397⟩,⟨⟨(R u71 Z1167 71),Z6512,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 (R u107 Z2275 107) 108),(R Z4782 u60 60),(R (R Z5508 u60 60) u127 127)⟩⟩,⟨⟨⟨Z298,(R (R Z5652 u60 60) u127 127),Z298,Z298⟩,⟨(R u84 Z1438 84),(R (R Z7252 u11 11) u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u116 (R u84 Z2708 84) 116),Z4988⟩,⟨⟨Z629,(R Z5772 u60 60),Z629,Z629⟩,Z1762,(R u121 Z2961 121),Z5289⟩,⟨⟨(R u84 Z999 84),(R Z5984 u4 4),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2058,Z4224,(R Z5415 u60 60)⟩,⟨⟨(R u84 Z1219 84),(R (R Z6812 u4 4) u19 19),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2344 u110 110),Z4826,(R Z5529 u93 93)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z5689 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7467 u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u126 Z2818 126),(R Z5034 u60 60)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5817,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,Z1879,(R u116 (R u108 Z3114 108) 116),(R Z5332 u93 93)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z6184 u11 11) u19 19),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u121 Z2115 121),(R Z4412 u93 93),(R Z5441 u60 60)⟩,⟨⟨(R u121 Z1276 121),(R Z6891 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z4849,(R Z5566 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5606 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1370,(R Z6995 u28 28),Z1370,Z1370⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4884⟩,⟨⟨Z479,Z5710,Z479,Z479⟩,⟨(R u65 Z1694 65),(R Z7692 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2909 116),(R Z5221 u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5846 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1957,Z3472,Z5375⟩,⟨⟨Z1114,Z6400,Z1114,Z1114⟩,(R u108 (R u107 Z2222 107) 108),(R Z4724 u60 60),Z5488⟩⟩,⟨⟨⟨Z267,(R Z5639 u117 117),Z267,Z267⟩,⟨Z1423,(R (R Z7075 u35 35) u80 80),Z1423,Z1423⟩,(R u116 Z2649 116),(R Z4951 u127 127)⟩,⟨⟨(R u107 Z535 107),(R Z5751 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1744,Z7811,Z1744,Z1744⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5255⟩,⟨⟨Z907,(R Z5866 u60 60),Z907,Z907⟩,(R u71 Z2018 71),(R u3 Z4069 3),(R Z5401 u60 60)⟩,⟨⟨(R u71 Z1174 71),(R Z6552 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2279 108),Z4793,(R Z5514 u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5661 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7295 u80 80),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u116 (R u84 Z2712 84) 116),(R Z5001 u127 127)⟩,⟨⟨(R Z650 u93 93),(R Z5777 u60 60),(R Z650 u93 93),(R Z650 u93 93)⟩,Z1803,(R u126 (R u121 Z2992 121) 126),Z5300⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5996 u4 4),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2069,(R Z4248 u60 60),(R Z5423 u93 93)⟩,⟨⟨Z1224,(R (R (R Z6841 u4 4) u28 28) u35 35),Z1224,Z1224⟩,Z2401,Z4833,(R Z5539 u93 93)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5693,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,(R Z7512 u28 28),Z1606,Z1606⟩,Z2827,Z5039⟩,⟨⟨(R u71 Z742 71),(R Z5824 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1908,(R u126 Z3197 126),Z5347⟩,⟨⟨Z1032,(R Z6200 u11 11),Z1032,Z1032⟩,(R u121 (R u107 Z2123 107) 121),(R (R u3 Z4453 3) u117 117),Z5451⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6920,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u108 Z2486 108),(R Z4857 u60 60),(R (R Z5575 u60 60) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20554 ok20554)
