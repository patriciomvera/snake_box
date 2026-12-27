import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39785 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035926879402246196) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 8265060173910305767468) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695665) (lf 138002266423308) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175177901) (lf 7969849198544423469064) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 1080983766396960858) (lf 1155085) (lf 1155085)) (node (lf 11879637157) (lf 8486511179185817124916) (lf 11879637157) (lf 11879637157)) (node (lf 5369339916) (lf 138001058578458) (lf 5369339916) (lf 5369339916)) (node (lf 2040053) (lf 747678904554356756) (lf 2040053) (lf 2040053))) (node (node (lf 5570224147) (lf 810731502924365848) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 9150566950839874437184) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621060246) (lf 137999850012710) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3293455) (lf 972881979022753824) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462613) (lf 810733701947621404) (lf 101715094462613) (lf 101715094462613)) (node (lf 1098977826827436180) (lf 8855464095949909688410) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287299617) (lf 1130525565414785092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3252619) (lf 972874282441506864) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 1080966172666970123) (lf 1204359) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 8486511174787770613804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 1103478675661520916) (lf 1613893) (lf 1613893)) (node (lf 7449960495) (lf 666609717644263436) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552966797) (lf 1035953265466703883) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 8265006138411358617658) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 138000118136864) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812229816) (lf 7010528441314304147476) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46731190542357) (lf 8855301930079440338968) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 8265096220299510841420) (lf 62125695672337) (lf 62125695672337)) (node (lf 1843417) (lf 1130525563669954602) (lf 1843417) (lf 1843417)) (node (lf 3277089) (lf 765702103586127908) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 8265060165114212745244) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711688377) (lf 1117015860944126048) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 16845979752) (lf 15504023779) (lf 15504023779)) (node (lf 1026904284635267083) (lf 8781532989073698357310) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 4630683653) (lf 1080969471201902603) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 8855274923874838855732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931077) (lf 137998642249748) (lf 13758931077) (lf 13758931077)) (node (lf 62129454063665) (lf 828753600296828940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723245044590002182) (lf 136347495776267) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 981886980462428218) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 138003608223776) (lf 1745107) (lf 1745107)) (node (lf 17249018097) (lf 82470351667222) (lf 17249018097) (lf 17249018097))) (node (node (lf 117108525703317) (lf 9150566928849641881624) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 8855473095452583051340) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 138000521297968) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 111063023796262) (lf 3244337) (lf 3244337))) (node (node (lf 837756402579759250) (lf 8486511165991677591580) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004372998013082) (lf 1103478674856214536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099004218327990436) (lf 909804099669688328) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1008892087498440732) (lf 1071975465952673872) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 581639) (lf 1026937269984591883) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 918833287144243252) (lf 11611185285) (lf 11611185285)) (node (lf 1605768) (lf 134700241305622) (lf 1605768) (lf 1605768)) (node (lf 2023669) (lf 101164465651724) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 7822194189957278826520) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 9150666026733141884986) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48384216432660) (lf 138002266619940) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178761) (lf 8191120065332397817882) (lf 3178761) (lf 3178761))) (node (node (lf 10268893331) (lf 6641602571436743295004) (lf 10268893331) (lf 10268893331)) (node (lf 12148170899) (lf 1026937270387376212) (lf 12148170899) (lf 12148170899)) (node (lf 6510338079) (lf 1130511271360757822) (lf 6510338079) (lf 6510338079)) (node (lf 3211601) (lf 1071957877793341482) (lf 3211601) (lf 3211601))) (node (node (lf 10537353364) (lf 7822230229749414133804) (lf 10537353364) (lf 10537353364)) (node (lf 106115691405487) (lf 1130485979237498892) (lf 106115691405487) (lf 106115691405487)) (node (lf 135255434215590) (lf 855758700152094728) (lf 135255434215590) (lf 135255434215590)) (lf 1035922481355735084)))) (node (node (node (node (lf 155655) (lf 1080962875676033076) (lf 155655) (lf 155655)) (node (lf 14966841503) (lf 8412670155297269645356) (lf 14966841503) (lf 14966841503)) (node (lf 140750441922736) (lf 134699570495500) (lf 140750441922736) (lf 140750441922736)) (node (lf 1080994217999302828) (lf 6051198665889813790732) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 81000833945388945089052676) (lf 1117012562409111563) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 8486529193584326639668) (lf 11879637129) (lf 11879637129)) (node (lf 130305886871693) (lf 137999044624410) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 81368558338068) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 7822257240352062128152) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 9150593972437638709312) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 137999850209318) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 107757508788256) (lf 3227925) (lf 3227925))) (node (node (lf 119309428007063) (lf 8264979100320919928860) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228177943) (lf 9150621008329054142554) (lf 4228177943) (lf 4228177943)) (node (lf 53332220182560) (lf 16442327110) (lf 53332220182560) (lf 53332220182560)) (node (lf 9060565003) (lf 111063426596926) (lf 9060565003) (lf 9060565003)))) (node (node (node (lf 1597587) (lf 954868683179196480) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972785569808) (lf 1026915280154820652) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11953868503918561476612) (lf 1130507970007253012) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 132507192058063) (lf 6272586616372495335436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918828892453732493) (lf 1080989262411497483) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 58827831894059) (lf 8855301948771138011194) (lf 58827831894059) (lf 58827831894059)) (node (lf 130856783569098) (lf 16845832224) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056379) (lf 855785094202769428) (lf 2056379) (lf 2056379))) (node (node (lf 46732801187861) (lf 9150503878454858579992) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191824) (lf 9150539935839179931724) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777817) (lf 134702523875376) (lf 1777817) (lf 1777817)) (node (lf 3227941) (lf 972878685588357156) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 9150503880653881835548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 1117018059967381604) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 16845176912) (lf 15504007331) (lf 15504007331)) (node (lf 1080947482513244184) (lf 1071961172301447230) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 11074084997) (lf 112157300195339) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 8043645206227906461748) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 134700240994326) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192107185) (lf 7231889365801174908940) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695889) (lf 6641530511643681980440) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 8486511182484352008250) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 138004682096672) (lf 1794259) (lf 1794259)) (node (lf 17248952513) (lf 855785094336987158) (lf 17248952513) (lf 17248952513))) (node (node (lf 117108525670533) (lf 8855446045267516456984) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174817457) (lf 8265123246295321624660) (lf 16174817457) (lf 16174817457)) (node (lf 6308978714) (lf 138001461477438) (lf 6308978714) (lf 6308978714)) (node (lf 3350935) (lf 101166210678822) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952621714) (lf 8486529180390187106332) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592315) (lf 1103489669972656136) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 7969660047360073564168) (lf 61029942616135) (lf 61029942616135)) (lf 85770967531548))) (node (node (node (lf 1122313) (lf 116555346771979) (lf 1122313) (lf 1122313)) (node (lf 15369281669) (lf 8412670159695316156468) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 134700241387542) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 909834886264160268) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 8486276976612030644248) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693858444) (lf 8043735284817523802176) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098997070630109332) (lf 137999715991588) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293449) (lf 91264163037216) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 8264916049926136627228) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 8855473099850629562452) (lf 1482805) (lf 1482805)) (node (lf 15101321435) (lf 138001460625470) (lf 15101321435) (lf 15101321435)) (node (lf 3227993) (lf 8191210146121038413866) (lf 3227993) (lf 3227993))) (node (node (lf 1302559) (lf 8486313016404165951532) (lf 1302559) (lf 1302559)) (node (lf 105565935583390) (lf 1103472078054785036) (lf 105565935583390) (lf 105565935583390)) (node (lf 66527500755045) (lf 828752500516749320) (lf 66527500755045) (lf 66527500755045)) (lf 1116987274648551468)))) (node (node (node (node (lf 286739) (lf 1116991671687872523) (lf 286739) (lf 286739)) (node (lf 53330676293663) (lf 9150539918246993887276) (lf 53330676293663) (lf 53330676293663)) (node (lf 5570601027) (lf 1130488178797658132) (lf 5570601027) (lf 5570601027)) (node (lf 62129856929871) (lf 828743704692031500) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95117487743109) (lf 1035951068658057312) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416491657) (lf 1035926877456089140) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 1130522264061280282) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121024600) (lf 81370840039444) (lf 8121024600) (lf 8121024600))) (node (node (lf 12013756563) (lf 9150422813661565763608) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 9150611986836148224064) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 1130500274902138922) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 13556645920) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007049) (lf 9150422815860589019164) (lf 119309428007049) (lf 119309428007049)) (node (lf 4161060886) (lf 8486529217773582450784) (lf 4161060886) (lf 4161060886)) (node (lf 17181712606) (lf 16442523718) (lf 17181712606) (lf 17181712606)) (node (lf 774702701744422923) (lf 1071961177267748926) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 872488965) (lf 1008911876090232843) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 13758931139) (lf 137998641971220) (lf 13758931139) (lf 13758931139)) (node (lf 1080995317645164718) (lf 8191048000041778364428) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 1080990363466727526) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 8412670162993851039802) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553901350691461298487312) (lf 138001863180320) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2105581) (lf 7969849205141493235732) (lf 2105581) (lf 2105581))) (node (node (lf 86321931657363) (lf 8486457120597125791768) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 981896876067078220) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493337) (lf 138000521019440) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260711) (lf 855774093852000292) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 954848890023739420) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820228122) (lf 9150666050922397696102) (lf 34088820228122) (lf 34088820228122)) (node (lf 57731139018789) (lf 134704670769240) (lf 57731139018789) (lf 57731139018789)) (node (lf 810733703893778460) (lf 999906875724660804) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 13221601413) (lf 981901273039798279) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 864790091615698996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 1130496975025029142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507124990128) (lf 8191120057635816423436) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433759) (lf 8264843990133075312664) (lf 1433759) (lf 1433759)) (node (lf 26391299260428) (lf 1026922976736215098) (lf 26391299260428) (lf 26391299260428)) (node (lf 14698569875) (lf 1130496975964553252) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 101165136936982) (lf 3187075) (lf 3187075))) (node (node (lf 7822122132367603810436) (lf 8855464059666025971736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 8855419056655101018196) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 16845979832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342661) (lf 111061815050278) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 1035913683316555804) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 137997836746760) (lf 532543) (lf 532543)) (node (lf 61029808136231) (lf 675614716265152520) (lf 61029808136231) (lf 61029808136231)) (lf 1116978477548142603))) (node (node (node (lf 1188963496839159814) (lf 1117009264881107028) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 125906229436549) (lf 9150539922645040398388) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982156300482) (lf 137998776467478) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023603) (lf 111060070498316) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 6862999526919656341528) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 954868681233039424) (lf 4228259887) (lf 4228259887)) (node (lf 14564352151) (lf 1130500274633703462) (lf 14564352151) (lf 14564352151)) (node (lf 3244301) (lf 104465953177632) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 6862999529118679597084) (lf 18143619768329) (lf 18143619768329)) (node (lf 29140413874196) (lf 9150666041026793046100) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101321375) (lf 134702925938750) (lf 15101321375) (lf 15101321375)) (node (lf 3342687) (lf 93465468338218) (lf 3342687) (lf 3342687))) (node (node (lf 6375612447) (lf 837764095804915756) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1103475376589717516) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311524) (lf 855785093397463048) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 918833285130780679)))) (node (node (node (node (lf 1106053) (lf 1026922976333217803) (lf 1106053) (lf 1106053)) (node (lf 35736342700049) (lf 981879283881033772) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 1130493676355878932) (lf 15235326147) (lf 15235326147)) (node (lf 7584211023) (lf 909808497984700428) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552868493) (lf 1080987063388209163) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768164659336) (lf 1116991671688314932) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 134701180551200) (lf 6376005711) (lf 6376005711)) (node (lf 141303956299961) (lf 909817294614724628) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 29139004465171) (lf 8265006119719660945432) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622125) (lf 1080969471202246720) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272277) (lf 138000118366250) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 130849266532384) (lf 3277083) (lf 3277083))) (node (node (lf 7969822186296669536392) (lf 8412580074508629049372) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622745) (lf 1035951066711900256) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 16443326544) (lf 7181475939) (lf 7181475939)) (node (lf 954846692946640920) (lf 130855441203310) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1409392645) (lf 1035933474257109003) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 7084387492795500675124) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 1103500665894404116) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974385) (lf 6272631652368769122316) (lf 1974385) (lf 1974385))) (node (node (lf 647179) (lf 131950455947370) (lf 647179) (lf 647179)) (node (lf 95669055742114) (lf 9150539925943575281722) (lf 95669055742114) (lf 95669055742114)) (node (lf 6107603027) (lf 16442327072) (lf 6107603027) (lf 6107603027)) (node (lf 901214) (lf 101165136347158) (lf 901214) (lf 901214))) (node (node (lf 117108525670547) (lf 8265123213309972791320) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 9150593979034708475980) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950553) (lf 138000521101360) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 828759099599880230) (lf 3244331) (lf 3244331))) (node (node (lf 102815008776339) (lf 981870487788011548) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 1130488177992351752) (lf 105015911211163) (lf 105015911211163)) (node (lf 57181383196708) (lf 1130534363252768862) (lf 57181383196708) (lf 57181383196708)) (node (lf 918820090991050763) (lf 13556842566) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1105927) (lf 1008922873824018516) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 8043699249423435006004) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106338197510) (lf 138001058545686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811091) (lf 909823891147718668) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 8855139800492854706200) (lf 1187857) (lf 1187857)) (node (lf 130303739125901) (lf 8855473085556978401338) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 138001058660388) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 855768595756744730) (lf 3293443) (lf 3293443))) (node (node (lf 7822230220957885309060) (lf 9150620972045170425880) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417827) (lf 1008922871877861460) (lf 417827) (lf 417827)) (node (lf 1126020317460381850) (lf 138003608961118) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260743) (lf 792726999885283370) (lf 3260743) (lf 3260743))) (node (node (lf 17594132414476) (lf 1116978477548781596) (lf 17594132414476) (lf 17594132414476)) (node (lf 516155) (lf 1130534357481406472) (lf 516155) (lf 516155)) (node (lf 135805726941351) (lf 828747002958528520) (lf 135805726941351) (lf 135805726941351)) (lf 954857688062918700))) (node (node (node (lf 1253513) (lf 1026940568519524363) (lf 1253513) (lf 1253513)) (node (lf 10847144907794593103878) (lf 981883681927544884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860593516738) (lf 1130493676758532122) (lf 119860593516738) (lf 119860593516738)) (node (lf 1859795) (lf 675621310113693716) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 8043591147639215128600) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 8412697187890150195264) (lf 7449468971) (lf 7449468971)) (node (lf 14967005335) (lf 134701315047462) (lf 14967005335) (lf 14967005335)) (node (lf 3162383) (lf 122058139484192) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 8043591149838238384156) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973625493) (lf 8855446081551400173658) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 134703328313412) (lf 1843297) (lf 1843297)) (node (lf 3309929) (lf 101166881767472) (lf 3309929) (lf 3309929))) (node (node (lf 4228112407) (lf 8265006130714777223212) (lf 4228112407) (lf 4228112407)) (node (lf 35738289045536) (lf 1103486371706159116) (lf 35738289045536) (lf 35738289045536)) (node (lf 7382851626) (lf 972878683709308936) (lf 7382851626) (lf 7382851626)) (lf 1008905279020367883))))) (node (node (node (node (node (lf 155653) (lf 1035926877187244043) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 9150503889449974857772) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272048) (lf 134699570298892) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676941) (lf 5534689831825006821388) (lf 15906676941) (lf 15906676941))) (node (node (lf 42333143932933) (lf 1080983764853276683) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416508069) (lf 1008905279691817012) (lf 12416508069) (lf 12416508069)) (node (lf 5167939596) (lf 1103486372645683226) (lf 5167939596) (lf 5167939596)) (node (lf 2007269) (lf 792714901499150356) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 8855247886883911794712) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 8412724209487914467392) (lf 11879702695) (lf 11879702695)) (node (lf 135254427451542) (lf 1103500667102363686) (lf 135254427451542) (lf 135254427451542)) (node (lf 3326223) (lf 999903577189629984) (lf 3326223) (lf 3326223))) (node (node (lf 119307280507029) (lf 8855247889082935050268) (lf 119307280507029) (lf 119307280507029)) (node (lf 1098979476296204436) (lf 9150612001129799385178) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332622901328) (lf 134703328591940) (lf 53332622901328) (lf 53332622901328)) (node (lf 3187075) (lf 96764003221552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 1116994971229945914) (lf 1335431) (lf 1335431)) (node (lf 87046201075363972919820312) (lf 1008900881645305900) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 46734412128323) (lf 134702523645972) (lf 46734412128323) (lf 46734412128323)) (node (lf 7449927759) (lf 8781316788803793485836) (lf 7449927759) (lf 7449927759))) (node (node (lf 774704907479523460) (lf 125353386131556) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827026571307) (lf 8412580091001303466042) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 134701985955872) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 909820593149657108) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801155093) (lf 9150449835259330035736) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 8412670172889455689804) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711950553) (lf 134701583761450) (lf 16711950553) (lf 16711950553)) (node (lf 3326241) (lf 7010555471708161441828) (lf 3326241) (lf 3326241))) (node (node (lf 50031738724379) (lf 8412634117704157593628) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184537) (lf 9150666047623862812768) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789635) (lf 138004682850414) (lf 15369789635) (lf 15369789635)) (node (lf 1035911486239457304) (lf 111063425663038) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 4630814725) (lf 1116998269764829248) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 9150422829054728552500) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 1103512760522489876) (lf 15369674949) (lf 15369674949)) (node (lf 62129789796432) (lf 909818393589497868) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1187975) (lf 1117024658043895920) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8855419042361449857082) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 16442523680) (lf 14698586323) (lf 14698586323)) (node (lf 17249018081) (lf 828753600967917590) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108257235077) (lf 8412724187497681911832) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607917) (lf 9150621000632472748108) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909905947) (lf 1103512762401538096) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260721) (lf 101166210482214) (lf 3260721) (lf 3260721))) (node (node (lf 981871590655615122) (lf 1008892085552283676) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1126002723126591642) (lf 134702523547656) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074083391570215076) (lf 5534689829625983565832) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1026906486007955484) (lf 1071978764487606352) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1122439) (lf 1035944471588290644) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 9150503893848021368884) (lf 15369347237) (lf 15369347237)) (node (lf 14497120392) (lf 137998776188950) (lf 14497120392) (lf 14497120392)) (node (lf 2056437) (lf 101164465848332) (lf 2056437) (lf 2056437))) (node (node (lf 2214731785) (lf 8043555118842196099096) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907620) (lf 8043699256020504772672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117112149942421) (lf 134701180911652) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 855774093314916384) (lf 3211529) (lf 3211529))) (node (node (lf 10671562903) (lf 7084324429206577840156) (lf 10671562903) (lf 10671562903)) (node (lf 12550824099) (lf 8855464092651374805076) (lf 12550824099) (lf 12550824099)) (node (lf 6376087631) (lf 138001460543550) (lf 6376087631) (lf 6376087631)) (node (lf 3244369) (lf 7231979454286396899370) (lf 3244369) (lf 3244369))) (node (node (lf 10537353356) (lf 8043591158634331406380) (lf 10537353356) (lf 10537353356)) (node (lf 106115691405471) (lf 1130488178260787212) (lf 106115691405471) (lf 106115691405471)) (node (lf 135255904018598) (lf 74771488571400) (lf 135255904018598) (lf 135255904018598)) (lf 94565113888779)))) (node (node (node (node (lf 155659) (lf 1080962874132037643) (lf 155659) (lf 155659)) (node (lf 999903581552459926) (lf 8486457131592242069548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441873584) (lf 1130534357749841932) (lf 140750441873584) (lf 140750441873584)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 1026943867054456839) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 1026919678201331764) (lf 12416508041) (lf 12416508041)) (node (lf 130305886822541) (lf 134703731654682) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040055) (lf 81369229426708) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 8264979098121896673304) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 8486529200181396406336) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1103512761730449446) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293461) (lf 972885277557686304) (lf 3293461) (lf 3293461))) (node (node (lf 101715094446217) (lf 8412553052910864777244) (lf 101715094446217) (lf 101715094446217)) (node (lf 4161159206) (lf 1080983764853407834) (lf 4161159206) (lf 4161159206)) (node (lf 140752589668568) (lf 16844980294) (lf 140752589668568) (lf 140752589668568)) (node (lf 136348502523915) (lf 104465953325118) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1597603) (lf 954868679756480523) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 1103489670777962516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507192058031) (lf 7010456379322219577356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828892453707908) (lf 1117018060974129252) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90067113590792198824411146) (lf 9150449853951027707962) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 134702925594656) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105595) (lf 101165002440724) (lf 2105595) (lf 2105595))) (node (node (lf 46732801122309) (lf 8043735262827291246616) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333678096) (lf 8265123241897275113548) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711884953) (lf 1130507971886301232) (lf 16711884953) (lf 16711884953)) (node (lf 3162407) (lf 101166076461092) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897477251082) (lf 8265096193911231774748) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 9150666049822886068324) (lf 34638576050203) (lf 34638576050203)) (node (lf 1035953273856082082) (lf 134706147213392) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 1116976279532273688) (lf 972881980096708670) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 13221568645) (lf 1080976068271767563) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 8265006135112823734324) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 137998775877654) (lf 117111747289221) (lf 117111747289221)) (node (lf 141303419363505) (lf 765688907164893196) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302663) (lf 7084252369413516525592) (lf 1302663) (lf 1302663)) (node (lf 26391299309604) (lf 1008908578226700346) (lf 26391299309604) (lf 26391299309604)) (node (lf 1728707) (lf 1103473179177041956) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 111063023665174) (lf 17248821441) (lf 17248821441))) (node (node (lf 117110136348821) (lf 9150593950447406153752) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686353) (lf 8412697198885266473044) (lf 16174686353) (lf 16174686353)) (node (lf 6107578394) (lf 134703329247300) (lf 6107578394) (lf 6107578394)) (node (lf 3178821) (lf 1071957877524906022) (lf 3178821) (lf 3178821))) (node (node (lf 1286173) (lf 1026906484061798428) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 134703731507208) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616103) (lf 675614713043927048) (lf 61029942616103) (lf 61029942616103)) (lf 85769020735499))) (node (node (node (lf 9739988966106397196292) (lf 1080980467862077524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 8486457135990288580660) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 137998776270870) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 111060070219788) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 774702705905336344) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 8265096213702441074752) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 1130534359360454692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 91264834125856) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 8412490002516081475612) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 9150621005030519259220) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025195727) (lf 1103500668712976446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277145) (lf 111062083567658) (lf 3277145) (lf 3277145))) (node (node (lf 2214846491) (lf 810742498040643628) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299262110) (lf 1130493675819008012) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66528037642343) (lf 828753600028393480) (lf 66528037642343) (lf 66528037642343)) (lf 1116987273641295883)))) (node (node (node (node (lf 548883) (lf 864793387331960843) (lf 548883) (lf 548883)) (node (lf 35736342732825) (lf 8265123224305089069100) (lf 35736342732825) (lf 35736342732825)) (node (lf 5570617411) (lf 134700106776596) (lf 5570617411) (lf 5570617411)) (node (lf 62129856929839) (lf 7010429357724455305228) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112709673787525) (lf 1035951066443415563) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416589961) (lf 8855473082258443518004) (lf 12416589961) (lf 12416589961)) (node (lf 129756131000460) (lf 1130525562596212762) (lf 129756131000460) (lf 129756131000460)) (node (lf 991336) (lf 6272631656766815633428) (lf 991336) (lf 991336))) (node (node (lf 14161240211) (lf 7527136356769936703512) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1035933474525855808) (lf 16040583343) (lf 16040583343)) (node (lf 1549291054346960920) (lf 138001058709546) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3293463) (lf 122052099571744) (lf 3293463) (lf 3293463))) (node (node (lf 828746454143238280) (lf 7822284264148849655836) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 1026943867457142880) (lf 12953526453) (lf 12953526453)) (node (lf 17181712600) (lf 16845176902) (lf 17181712600) (lf 17181712600)) (node (lf 810731504870522904) (lf 130854232637510) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1409359877) (lf 1026926277217255488) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 1080958476085968940) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 138002266488852) (lf 14295802051) (lf 14295802051)) (node (lf 131957436039342) (lf 8781343810401557757964) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 647185) (lf 1080990361923141643) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 8486457139288823463994) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396716473473078771728) (lf 16442245152) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007277) (lf 999880487445594132) (lf 2007277) (lf 2007277))) (node (node (lf 99516071190675) (lf 954846691000483864) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 9150566957436944203852) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885013) (lf 134703731834928) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 855774096133701668) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 8855392004271011168284) (lf 102814874558611) (lf 102814874558611)) (node (lf 32438948806682) (lf 1117024657037197418) (lf 32438948806682) (lf 32438948806682)) (node (lf 57181383442500) (lf 1103512765085892696) (lf 57181383442500) (lf 57181383442500)) (node (lf 810733698323546123) (lf 1071964470836330564) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 11074183301) (lf 981901276059746388) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 8855301945472603127860) (lf 11611185315) (lf 11611185315)) (node (lf 1468216364241534982) (lf 1103478675795738646) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1153054011731837104) (lf 765688909446594572) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695903) (lf 8412417942723020161048) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 8855464078357723643962) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1103478676735262756) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 7969849206241004863510) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957885309074) (lf 9150611964845915668504) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434227) (lf 9150566961834990714964) (lf 434227) (lf 434227)) (node (lf 1126021967331868874) (lf 16443179088) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162439) (lf 111061815328806) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 8855473069064303984668) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 1103503963624030216) (lf 4362592303) (lf 4362592303)) (node (lf 495453140528414790) (lf 7969669054559328321544) (lf 495453140528414790) (lf 495453140528414790)) (lf 810742494416699403))) (node (node (node (lf 1122437) (lf 1117009263874179083) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 8265123228703135580212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113263389532354) (lf 1103512760656707606) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056419) (lf 1071967771384725516) (lf 2056419) (lf 2056419))) (node (node (lf 11879456905) (lf 7084360455804573614104) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 8855392024062220468288) (lf 7449485359) (lf 7449485359)) (node (lf 16577716441) (lf 134702523793446) (lf 16577716441) (lf 16577716441)) (node (lf 3260685) (lf 13557497888) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233367) (lf 7084360458003596869660) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557064724) (lf 8412724223781565628506) (lf 3557064724) (lf 3557064724)) (node (lf 14967070927) (lf 138001460822078) (lf 14967070927) (lf 14967070927)) (node (lf 3178857) (lf 1071950177185366058) (lf 3178857) (lf 3178857))) (node (node (lf 2080595991) (lf 9150422824656682041388) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1130496974353940492) (lf 35738356162593) (lf 35738356162593)) (node (lf 1621361844068098150) (lf 882806691161735176) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 954862086109429812)))) (node (node (node (node (lf 1204357) (lf 1035930175722176523) (lf 1204357) (lf 1204357)) (node (lf 53330676293657) (lf 8855419034664868462636) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 1103473178103300116) (lf 14161633475) (lf 14161633475)) (node (lf 7584210991) (lf 666609716033650700) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049477) (lf 1117015861950873696) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166211170440) (lf 9150666023434607001652) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449747535) (lf 137999715434528) (lf 7449747535) (lf 7449747535)) (node (lf 141303956054201) (lf 828753600833699860) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46731190509587) (lf 8412580072309605793816) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446959) (lf 1116998268758081600) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777877) (lf 138002266669098) (lf 1777877) (lf 1777877)) (node (lf 3178785) (lf 828753601907441700) (lf 3178785) (lf 3178785))) (node (node (lf 972878684850667656) (lf 8486367050803601473564) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16711622837) (lf 8855473106447699329120) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 16845979728) (lf 7181492323) (lf 7181492323)) (node (lf 1008889888475185176) (lf 12348883024) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 2483134469) (lf 105562176831552) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 8264979113515059462196) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 1103503964429336596) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856913489) (lf 7010501415318493364236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 385055) (lf 131948912394251) (lf 385055) (lf 385055)) (node (lf 102266259734699) (lf 8265123232001670463546) (lf 102266259734699) (lf 102266259734699)) (node (lf 5704933395) (lf 16844980256) (lf 5704933395) (lf 5704933395)) (node (lf 901182) (lf 855766396733489174) (lf 901182) (lf 901182))) (node (node (lf 117110136283283) (lf 8412697165899917639704) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 8486529206778466173004) (lf 12953460909) (lf 12953460909)) (node (lf 15101272217) (lf 1103500667773452336) (lf 15101272217) (lf 15101272217)) (node (lf 3309867) (lf 855785095410728998) (lf 3309867) (lf 3309867))) (node (node (lf 120407194820755) (lf 8855419025868775440412) (lf 120407194820755) (lf 120407194820755)) (node (lf 102816351084699) (lf 1103472077786349576) (lf 102816351084699) (lf 102816351084699)) (node (lf 125909316706469) (lf 134706147213416) (lf 125909316706469) (lf 125909316706469)) (node (lf 954848891969896476) (lf 130855440597062) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 73735) (lf 1008922871206674443) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 8265060178308352278580) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564237449) (lf 1103486372377247766) (lf 14564237449) (lf 14564237449)) (node (lf 811059) (lf 792710507210866700) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 9150287705672744402968) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 9150620990736868098106) (lf 97318390243469) (lf 97318390243469)) (node (lf 48384216547396) (lf 1130507971080994852) (lf 48384216547396) (lf 48384216547396)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1080947480969691160) (lf 1237015) (lf 1237015)) (node (lf 417811) (lf 8855446078252865290324) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 16443179112) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 855785095679164458) (lf 3293511) (lf 3293511))) (node (node (lf 15944663597068) (lf 9150666010240467468316) (lf 15944663597068) (lf 15944663597068)) (node (lf 4228341807) (lf 1103463281961631756) (lf 4228341807) (lf 4228341807)) (node (lf 135255904018658) (lf 7010456377123196321800) (lf 135255904018658) (lf 135255904018658)) (lf 954857684640038923))) (node (node (node (lf 106507) (lf 1035947767908483083) (lf 106507) (lf 106507)) (node (lf 15503515811) (lf 8855419039062914973748) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1130494776270176282) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 828744804740546580) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 8264952076524132401176) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 8486484164185122619456) (lf 4228243495) (lf 4228243495)) (node (lf 16577716375) (lf 137999849930790) (lf 16577716375) (lf 16577716375)) (node (lf 3211535) (lf 12348882976) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 8264952078723155656732) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098979476296319140) (lf 9150593986731289870426) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690018385) (lf 138001863196740) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342697) (lf 1071957878195994672) (lf 3342697) (lf 3342697))) (node (node (lf 6375596055) (lf 8412580083304722071596) (lf 6375596055) (lf 6375596055)) (node (lf 4362469408) (lf 1130507969470382092) (lf 4362469408) (lf 4362469408)) (node (lf 7181451306) (lf 999900281473581064) (lf 7181451306) (lf 7181451306)) (lf 1026919677798285319))))) (node (node (node (node (node (lf 286725) (lf 98965107064884) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 8043735273822407524396) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 137998105182220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676909) (lf 5682263784414951669772) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 1117012562409111559) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532105) (lf 8855446060660679245876) (lf 11208532105) (lf 11208532105)) (node (lf 43985633050636) (lf 1130507970409906202) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007253) (lf 101165002129428) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 9150395792063801491480) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 8486511185782886891584) (lf 12819243183) (lf 12819243183)) (node (lf 135254830153878) (lf 1130525563401519142) (lf 135254830153878) (lf 135254830153878)) (node (lf 3178773) (lf 104460584468512) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462601) (lf 9150395794262824747036) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228276263) (lf 1035947768177016922) (lf 4228276263) (lf 4228276263)) (node (lf 53332622901280) (lf 1130534361507938372) (lf 53332622901280) (lf 53332622901280)) (node (lf 3219847) (lf 972874283515314224) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 1116994970222805003) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 8855446056262632734764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 138001058529300) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927727) (lf 909809597496344588) (lf 7449927727) (lf 7449927727))) (node (node (lf 918820095555379332) (lf 125351439925259) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 58826892337187) (lf 8486367067296275890234) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714443) (lf 138000520839200) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410180837560) (lf 828759098391920660) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 29139004465157) (lf 7822338305145354944536) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 8486457149184428113996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272217) (lf 138000118644778) (lf 15101272217) (lf 15101272217)) (node (lf 3178789) (lf 792723701350400036) (lf 3178789) (lf 3178789))) (node (node (lf 50031738740763) (lf 8486421093999130017820) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 8855473108646722584676) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 138003608223824) (lf 15369789603) (lf 15369789603)) (node (lf 1035911484024225803) (lf 999903577189695550) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 9463472261) (lf 1116998268757737483) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338083) (lf 7527136372163099492404) (lf 29140078338083) (lf 29140078338083)) (node (lf 14295801989) (lf 1130534358286712852) (lf 14295801989) (lf 14295801989)) (node (lf 62129789796400) (lf 828755799320117260) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1302673) (lf 1117024657037197323) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 9150566947541339553850) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 16845176864) (lf 14295916739) (lf 14295916739)) (node (lf 17249018049) (lf 747680008495218710) (lf 17249018049) (lf 17249018049))) (node (node (lf 117110136316053) (lf 8486511163792654336024) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833297) (lf 1117004865827848268) (lf 132503030833297) (lf 132503030833297)) (node (lf 6308978770) (lf 1130534360165761072) (lf 6308978770) (lf 6308978770)) (node (lf 3309873) (lf 972878685722574886) (lf 3309873) (lf 3309873))) (node (node (lf 981886983952629915) (lf 8855446047466539712540) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227823600260169882) (lf 1103486371437723656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008066820014244) (lf 666607513789169672) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1026906483658555403) (lf 1071975465952804952) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1237127) (lf 1035944469373550603) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 8043735278220454035508) (lf 12148056197) (lf 12148056197)) (node (lf 1769608) (lf 134703731621910) (lf 1769608) (lf 1769608)) (node (lf 2007267) (lf 7231979437793722482700) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 8264916047727113371672) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907596) (lf 918839884214009920) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 137999715794980) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 90166933094432) (lf 3227913) (lf 3227913))) (node (node (lf 10671546515) (lf 7527046286976412385308) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 9150611997831264501844) (lf 12550824083) (lf 12550824083)) (node (lf 6376087583) (lf 138002266832958) (lf 6376087583) (lf 6376087583)) (node (lf 3342673) (lf 909831589742493738) (lf 3342673) (lf 3342673))) (node (node (lf 86321998758028) (lf 8264952087519248678956) (lf 86321998758028) (lf 86321998758028)) (node (lf 864796144299262110) (lf 134699569905676) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108016365720846502) (lf 972852292208558088) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1080958476085461003)))) (node (node (node (node (lf 286731) (lf 1116991671687872519) (lf 286731) (lf 286731)) (node (lf 35736342749209) (lf 954857686116761644) (lf 35736342749209) (lf 35736342749209)) (node (lf 1597507) (lf 1103464382010146836) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 6272559594774731063308) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017453136398098442) (lf 1026943869403299936) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589989) (lf 8855464075059188760628) (lf 12416589989) (lf 12416589989)) (node (lf 129756131049668) (lf 138002266538010) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023655) (lf 972858889278324756) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 837753100688637976) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 1026926275271098432) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 1130534359494672422) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 999906875724562464) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 837755299711893532) (lf 119307280490633) (lf 119307280490633)) (node (lf 4161159190) (lf 1117012562409242714) (lf 4161159190) (lf 4161159190)) (node (lf 15101313240) (lf 134704670638150) (lf 15101313240) (lf 15101313240)) (node (lf 702645113813434392) (lf 972881985465417790) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 873787397950718084) (lf 981890277923356679) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2617548835) (lf 1035922479409578028) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565910645915652) (lf 1130511268542185492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957436235982) (lf 693631313126834188) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 139275) (lf 1117018059967332363) (lf 139275) (lf 139275)) (node (lf 90068884478223274941366282) (lf 9150503897146556252218) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 138001460477984) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056429) (lf 972878684514615316) (lf 2056429) (lf 2056429))) (node (node (lf 83417800140907063963435012) (lf 8265096191712208519192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333661712) (lf 8412697194487219961932) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101272277) (lf 1103489672657010736) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 1071957877390688292) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 8412670146501176623132) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293674) (lf 1080990361923174502) (lf 34088820293674) (lf 34088820293674)) (node (lf 1876069) (lf 138004682096720) (lf 1876069) (lf 1876069)) (node (lf 1116976278524854283) (lf 8781650082664010203198) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 10000375941) (lf 1117004866834595916) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 8412580087702768582708) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 1130493676490096662) (lf 125907840311429) (lf 125907840311429)) (node (lf 140753663541484) (lf 909820592612786188) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1433735) (lf 7526974227183351070744) (lf 1433735) (lf 1433735)) (node (lf 26391299309580) (lf 8855446063959214129210) (lf 26391299309580) (lf 26391299309580)) (node (lf 1728659) (lf 1130494776941264932) (lf 1728659) (lf 1728659)) (node (lf 1157561459784024256) (lf 972878684648833046) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 117110136283269) (lf 8486529178191163850776) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607889) (lf 8486484175180238897236) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 16443179078) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195205) (lf 7231979452087373643814) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236565) (lf 8855464061865049227292) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 138002266390536) (lf 4362592315) (lf 4362592315)) (node (lf 57731273252903) (lf 828744803935240200) (lf 57731273252903) (lf 57731273252903)) (lf 1080949679992307723))) (node (node (node (lf 9739988966106397196292) (lf 1080980466318344203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 954862084163272756) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 1130525562327777302) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 111060070301708) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 8855211858086892765208) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 8412670166292385923136) (lf 3288719403) (lf 3288719403)) (node (lf 1098995421161226388) (lf 1130496976098770982) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178765) (lf 855777391849848864) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 774704904928591900) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557179428) (lf 1080980466318524500) (lf 3557179428) (lf 3557179428)) (node (lf 123710025195679) (lf 1103503967247908926) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244383) (lf 999910179359932458) (lf 3244383) (lf 3244383))) (node (node (lf 2214846487) (lf 8855247897879028072492) (lf 2214846487) (lf 2214846487)) (node (lf 105565935485086) (lf 1103473177566429196) (lf 105565935485086) (lf 105565935485086)) (node (lf 66528037642341) (lf 747672310303211528) (lf 66528037642341) (lf 66528037642341)) (lf 864790093561856052)))) (node (node (node (node (lf 548899) (lf 954865381221548043) (lf 548899) (lf 548899)) (node (lf 53328528777241) (lf 8412697176895033917484) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 137998641659924) (lf 13624713411) (lf 13624713411)) (node (lf 7584211047) (lf 7231790286609372577804) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 123154362876000) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 9150620987438333214772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 137999044902938) (lf 1695823) (lf 1695823)) (node (lf 991320) (lf 6493992585651732906004) (lf 991320) (lf 991320))) (node (node (lf 7748434236364146507923) (lf 7822284261949826400280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 8855473088855513284672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1549304248956297240) (lf 1130507971483648042) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3195163) (lf 122052770775072) (lf 3195163) (lf 3195163))) (node (node (lf 972861642219094152) (lf 8043645193033766928412) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288703129) (lf 8855464099248444571744) (lf 106115288703129) (lf 106115288703129)) (node (lf 1859683) (lf 134706147213382) (lf 1859683) (lf 1859683)) (node (lf 864774695634010119) (lf 13557497936) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 2483101701) (lf 1026926274868150283) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 1116987273641803820) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 134700107169812) (lf 15369543875) (lf 15369543875)) (node (lf 1080995317645164718) (lf 855760899175350284) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253963) (lf 1117019160485757030) (lf 253963) (lf 253963)) (node (lf 102816082649251) (lf 954865382698156090) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396716473473078755344) (lf 16844898336) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140754267570412) (lf 8781623037976501747732) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 117108257235091) (lf 8855392002071987912728) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 8412724216084984234060) (lf 12953460911) (lf 12953460911)) (node (lf 14564368537) (lf 138002266718256) (lf 14564368537) (lf 14564368537)) (node (lf 3162411) (lf 8781505953182282924068) (lf 3162411) (lf 3162411))) (node (node (lf 120407060603027) (lf 9150539909450900865052) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 1103463281693196296) (lf 105015911276715) (lf 105015911276715)) (node (lf 57181383442468) (lf 134705073422430) (lf 57181383442468) (lf 57181383442468)) (node (lf 837755296490422283) (lf 8191327254005001420868) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 13221666949) (lf 981901273039798283) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 9150449850652492824628) (lf 12148056227) (lf 12148056227)) (node (lf 12027736546106338197510) (lf 1130500273559961622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663541424) (lf 8781415867995595816972) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1695919) (lf 8486204919017992585240) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 9150611983537613340730) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369429) (lf 1130500274499485732) (lf 48933972369429) (lf 48933972369429)) (node (lf 3252619) (lf 1071939182068891670) (lf 3252619) (lf 3252619))) (node (node (lf 7822230218758660702340) (lf 1035911484293300248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 8412724220483030745172) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868826) (lf 16845832272) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211591) (lf 1071967773129556006) (lf 3211591) (lf 3211591))) (node (node (lf 144131132739452940) (lf 9150620974244193681436) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 4362592287) (lf 134699302060040) (lf 4362592287) (lf 4362592287)) (node (lf 495453140528414758) (lf 6125012661583527231496) (lf 495453140528414758) (lf 495453140528414758)) (lf 837764092583575563))) (node (node (node (lf 10268844169) (lf 1008926172358901850) (lf 10268844169) (lf 10268844169)) (node (lf 1368103) (lf 8412697181293080428596) (lf 1368103) (lf 1368103)) (node (lf 119860593524939) (lf 1130534358420930582) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056403) (lf 76972793921548) (lf 2056403) (lf 2056403))) (node (node (lf 96766755176584) (lf 7527082313574408159256) (lf 96766755176584) (lf 96766755176584)) (node (lf 3154468903) (lf 9150539929242110165056) (lf 3154468903) (lf 3154468903)) (node (lf 14967054487) (lf 138001058676774) (lf 14967054487) (lf 14967054487)) (node (lf 3293453) (lf 12348686368) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 7527082315773431414812) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973740197) (lf 8486511200076538052698) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967070879) (lf 1103512763341062206) (lf 14967070879) (lf 14967070879)) (node (lf 3211625) (lf 855785096081817648) (lf 3211625) (lf 3211625))) (node (node (lf 4228112411) (lf 7822284272944942678060) (lf 4228112411) (lf 4228112411)) (node (lf 4362584112) (lf 1103478675124649996) (lf 4362584112) (lf 4362584112)) (node (lf 7382851682) (lf 111063023550472) (lf 7382851682) (lf 7382851682)) (lf 981883680853491719)))) (node (node (node (node (lf 1335429) (lf 102261695397895) (lf 1335429) (lf 1335429)) (node (lf 53330676293649) (lf 9150566939844758159404) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 1130494775867523092) (lf 15235375299) (lf 15235375299)) (node (lf 7449960551) (lf 7969660049559096819724) (lf 7449960551) (lf 7449960551))) (node (node (lf 112710479093893) (lf 1117015860944044043) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275464) (lf 7822284280641524072506) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989319) (lf 134701314785312) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284696) (lf 6494019607249497178132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46732801122323) (lf 8486367048604578218008) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605713) (lf 9150666030031676768320) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711885013) (lf 134701583564842) (lf 16711885013) (lf 16711885013)) (node (lf 3211553) (lf 7010510435711887654948) (lf 3211553) (lf 3211553))) (node (node (lf 972878684850651272) (lf 864776897476165660) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 136901614280857) (lf 9150621011627589025888) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181459523) (lf 138003609108574) (lf 7181459523) (lf 7181459523)) (node (lf 1008889885857349643) (lf 130854232637544) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 4630618117) (lf 105560230330379) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 8412553066105004310580) (lf 12013887651) (lf 12013887651)) (node (lf 14295867589) (lf 1130525562193559572) (lf 14295867589) (lf 14295867589)) (node (lf 62129856913457) (lf 909817294077853708) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647199) (lf 136347495776263) (lf 647199) (lf 647199)) (node (lf 102266125508770) (lf 8412697184591615311930) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107586627) (lf 134704670638112) (lf 6107586627) (lf 6107586627)) (node (lf 770110) (lf 82468069965846) (lf 770110) (lf 770110))) (node (node (lf 86321931657349) (lf 981868288764755992) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686289) (lf 8855464088253328293964) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930329) (lf 1130525564072607792) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178801) (lf 882806693175001126) (lf 3178801) (lf 3178801))) (node (node (lf 120409073901723) (lf 9150566931048665137180) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004372998078634) (lf 1103473177297993736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1099008066820260036) (lf 5460866824533992112136) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 954848888546885643) (lf 130855440597096) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 188423) (lf 1026937269984591879) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 8412634130898297126964) (lf 125906229436579) (lf 125906229436579)) (node (lf 1769668) (lf 1130507970141470742) (lf 1769668) (lf 1769668)) (node (lf 679987) (lf 855785093665898508) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 6641602569237720039448) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577741) (lf 1080966172667363386) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216547348) (lf 134701180829732) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326211) (lf 765696603746287642) (lf 3326211) (lf 3326211))) (node (node (lf 2080579607) (lf 1116976278525526040) (lf 2080579607) (lf 2080579607)) (node (lf 12550840499) (lf 9150593983432754987092) (lf 12550840499) (lf 12550840499)) (node (lf 6510338139) (lf 134706147819630) (lf 6510338139) (lf 6510338139)) (node (lf 3342663) (lf 972878685991010346) (lf 3342663) (lf 3342663))) (node (node (lf 17594132365324) (lf 7084360466799689891884) (lf 17594132365324) (lf 17594132365324)) (node (lf 516143) (lf 1130484879725854732) (lf 516143) (lf 516143)) (node (lf 1108016365720846502) (lf 747672307484590088) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1008900883591462956))) (node (node (node (lf 221195) (lf 119855827992666) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 9150566944242804670516) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 1130496975293464602) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7969669061156398088212) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 8412526029114077249560) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 981890278997311552) (lf 7449468967) (lf 7449468967)) (node (lf 135254830153938) (lf 138002266636326) (lf 135254830153938) (lf 135254830153938)) (node (lf 3244303) (lf 882809985133166624) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233353) (lf 8412526031313100505116) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098979476296319124) (lf 8486529214475047567450) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690018337) (lf 134703328395332) (lf 53332690018337) (lf 53332690018337)) (node (lf 3285391) (lf 909831590145146928) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 864785693569187884) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 1130511268005314572) (lf 106115691389105) (lf 106115691389105)) (node (lf 16175177957) (lf 101164197412872) (lf 16175177957) (lf 16175177957)) (lf 1026919680147488820))))) (node (node (node (node (node (lf 548869) (lf 98963160465419) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 8265096202707324796972) (lf 14966579351) (lf 14966579351)) (node (lf 140750441922744) (lf 1103503963892465676) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906480301) (lf 666609712812425228) (lf 15906480301) (lf 15906480301))) (node (node (lf 80999653353768227677749252) (lf 1117012563415990362) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589991) (lf 9150593965840568942644) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 1130511268944838682) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 855765297221861396) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 7084387477402337886232) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 1008911876761583680) (lf 16040468655) (lf 16040468655)) (node (lf 135254830104726) (lf 134701315325990) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195157) (lf 111063828299808) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 7084387479601361141788) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228276247) (lf 8855473103149164445786) (lf 4228276247) (lf 4228276247)) (node (lf 53332622835744) (lf 16845979718) (lf 53332622835744) (lf 53332622835744)) (node (lf 125353386082315) (lf 8781623053369664536624) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 1335443) (lf 918839882200645643) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 9150593961442522431532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412128261) (lf 1103486372243030036) (lf 46734412128261) (lf 46734412128261)) (node (lf 110620845065368920025317422) (lf 6125012663782550487052) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918828891648401540) (lf 1080989263955099748) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831877675) (lf 864793390150582330) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 16443179040) (lf 16040845519) (lf 16040845519)) (node (lf 2056411) (lf 909823891684589588) (lf 2056411) (lf 2056411))) (node (node (lf 46731190509573) (lf 8855355973274968883224) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124826914795126800) (lf 954875278302806092) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2040025) (lf 1130534359763107882) (lf 2040025) (lf 2040025)) (node (lf 3195173) (lf 855785095276511268) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 918820093004709916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998273120764056) (lf 9150621013826612281444) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15504007363) (lf 16442523728) (lf 15504007363) (lf 15504007363)) (node (lf 83571944275992) (lf 104460584534078) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 10000343173) (lf 1026932871938015243) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275619) (lf 7822284277342989189172) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543813) (lf 1130488178931875862) (lf 15369543813) (lf 15369543813)) (node (lf 62129789599792) (lf 7010528436916257636364) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1433745) (lf 6346382606463792283672) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 8412724206189379584058) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 134706147213344) (lf 14295916691) (lf 14295916691)) (node (lf 17248952545) (lf 7010528442413815775254) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339626117) (lf 1008889886529028120) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 9150666036628746534988) (lf 12953460881) (lf 12953460881)) (node (lf 51683154083866) (lf 134702926594110) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326257) (lf 999900283486847014) (lf 3326257) (lf 3326257))) (node (node (lf 981886983818403986) (lf 9150593952646429409308) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 1130507969201946632) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455)) (node (lf 1035913683047514123) (lf 1071978764487688286) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1368199) (lf 116557293109332) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 8265096207105371308084) (lf 15369412773) (lf 15369412773)) (node (lf 14497120392) (lf 138002266505238) (lf 14497120392) (lf 14497120392)) (node (lf 2007251) (lf 909831587729227788) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 8412490000317058220056) (lf 5435957257) (lf 5435957257)) (node (lf 1062944631225090188) (lf 9150503900445091135552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109380) (lf 134701181108260) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260681) (lf 101166210138144) (lf 3260681) (lf 3260681))) (node (node (lf 711652314142883974) (lf 7822194192156302082076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 837768498751226002) (lf 1035944469642133588) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12913153249393756454942) (lf 134702925742142) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178841) (lf 7969849217236121141290) (lf 3178841) (lf 3178841))) (node (node (lf 10537304204) (lf 8412526040109193527340) (lf 10537304204) (lf 10537304204)) (node (lf 105565935583406) (lf 137998104789004) (lf 105565935583406) (lf 105565935583406)) (node (lf 62129454243941) (lf 74773770272776) (lf 62129454243941) (lf 62129454243941)) (lf 1116987273641295879)))) (node (node (node (node (lf 548875) (lf 1116991672695062580) (lf 548875) (lf 548875)) (node (lf 53328528793625) (lf 8855392013067104190508) (lf 53328528793625) (lf 53328528793625)) (node (lf 4765294659) (lf 1130485979774369812) (lf 4765294659) (lf 4765294659)) (node (lf 7584211051) (lf 6493920523659648335884) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000834017453136196747268) (lf 1026943867054456843) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879620745) (lf 9150611980239078457396) (lf 11879620745) (lf 11879620745)) (node (lf 129756131049612) (lf 137999044706330) (lf 129756131049612) (lf 129756131049612)) (node (lf 2039929) (lf 999880487445200916) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 8855274908481676066840) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 8855464081656258527296) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 1103478677137915946) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 1071964470836232224) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007061) (lf 8855274910680699322396) (lf 119309428007061) (lf 119309428007061)) (node (lf 3355754518) (lf 9150666044325327929434) (lf 3355754518) (lf 3355754518)) (node (lf 140752589668568) (lf 138003608223814) (lf 140752589668568) (lf 140752589668568)) (node (lf 774702707851493400) (lf 104465953521726) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1089541) (lf 981890277923356683) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 8855473077860397006892) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565911115702276) (lf 134700107087892) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131957436235950) (lf 909811796519632908) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 139271) (lf 126450951569419) (lf 139271) (lf 139271)) (node (lf 90068884532267569981440010) (lf 8265096210403906191418) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716465226540220432) (lf 134703328296992) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2105589) (lf 101165002719252) (lf 2105589) (lf 2105589))) (node (node (lf 83418980732527781374738436) (lf 8412670144302153367576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 8486484170782192386124) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930389) (lf 134701986136112) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 7231979450987862016036) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 8486457122796149047324) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088820293658) (lf 1117019159479009382) (lf 34088820293658) (lf 34088820293658)) (node (lf 57731139264549) (lf 1103503968992739416) (lf 57731139264549) (lf 57731139264549)) (node (lf 774704900767711243) (lf 1071961172301643838) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 11074117765) (lf 1117004865827602443) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 8486367063997741006900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182341) (lf 1130494776001740822) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153054011731837104) (lf 765688907835981836) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695879) (lf 7822122132363240767512) (lf 1695879) (lf 1695879)) (node (lf 24741830492172) (lf 9150593969139103825978) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698569923) (lf 1103475378200330276) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 999900282413105174) (lf 3162371) (lf 3162371))) (node (node (lf 6641530511650192507012) (lf 1026904285038542872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320592) (lf 981901274113589332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 16845832262) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227973) (lf 855775195645329446) (lf 3227973) (lf 3227973))) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592303) (lf 134699301863432) (lf 4362592303) (lf 4362592303)) (node (lf 61029808365607) (lf 7010438362724686807048) (lf 61029808365607) (lf 61029808365607)) (lf 1116978478555529244))) (node (node (node (lf 1188959098322862084) (lf 1117009263874179079) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905692565637) (lf 8855392017465150701620) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 134700241584150) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 999910177346666508) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 9150359763266782461976) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 8486457142587358347328) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070629994644) (lf 1103478676869480486) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195149) (lf 111062083256352) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 9150359765465805717532) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557179412) (lf 1117009263874359380) (lf 3557179412) (lf 3557179412)) (node (lf 15101321423) (lf 1130525565012131902) (lf 15101321423) (lf 15101321423)) (node (lf 3318163) (lf 1071967773397991466) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 9150395803058917769260) (lf 4228128799) (lf 4228128799)) (node (lf 105015844126878) (lf 1130494775330652172) (lf 105015844126878) (lf 105015844126878)) (node (lf 1621357445551800420) (lf 909820592344350728) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 864790088797028363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886979388424203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 8486484153190006341676) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 1103472078591655956) (lf 14161584323) (lf 14161584323)) (node (lf 62129856897103) (lf 666609715362562060) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112710479126669) (lf 123152416636939) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275492) (lf 1080962874132480052) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465223) (lf 1130534358689366042) (lf 5436465223) (lf 5436465223)) (node (lf 8121024600) (lf 828752501322055700) (lf 8121024600) (lf 8121024600))) (node (node (lf 1220629) (lf 8043645190834743672856) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9150620994035402981440) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987481624) (lf 1130511270018580522) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244315) (lf 1071978764487606304) (lf 3244315) (lf 3244315))) (node (node (lf 972878684850667668) (lf 8265006121918684200988) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 136902151184565) (lf 9150612004428334268512) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 138004682096710) (lf 6913040483) (lf 6913040483)) (node (lf 864774695634010123) (lf 118760813297752) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 4630585349) (lf 1035933476472012864) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 9150666019036560490540) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 137998642053140) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407076245678) (lf 111060069908492) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385035) (lf 1117019159478976523) (lf 385035) (lf 385035)) (node (lf 837765199746654370) (lf 8855392020763685584954) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1728595) (lf 16845979680) (lf 1728595) (lf 1728595)) (node (lf 7449862207) (lf 747680004065984534) (lf 7449862207) (lf 7449862207))) (node (node (lf 99516339626131) (lf 9150539907251877609496) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 1008918473831350348) (lf 16174686383) (lf 16174686383)) (node (lf 136903762026649) (lf 134701986218032) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179))) (node (node (lf 120409073885339) (lf 8412697168098940895260) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 1103464381204840456) (lf 105015911276699) (lf 105015911276699)) (node (lf 55531914428452) (lf 138003608305758) (lf 55531914428452) (lf 55531914428452)) (node (lf 864776894657298443) (lf 8781650085962545086532) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13221798021) (lf 1008922871206674439) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 7822338320538517733428) (lf 15369281699) (lf 15369281699)) (node (lf 1468229558850871302) (lf 134702523662358) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 140753663525040) (lf 7010555458514021908492) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 927837191354318982) (lf 702645111867277336) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 95119232770189) (lf 1035930175990972474) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 134702523777060) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 765696601867157530) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957683957892) (lf 8855473066865280729112) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 483379) (lf 8486511196778003169364) (lf 483379) (lf 483379)) (node (lf 1126021967331803290) (lf 134704671424600) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227975) (lf 1071947978161913894) (lf 3227975) (lf 3227975))) (node (node (lf 17594132414484) (lf 1080949679992946716) (lf 17594132414484) (lf 17594132414484)) (node (lf 4228341807) (lf 137997836943368) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526567) (lf 6272586614173472079880) (lf 131407143526567) (lf 131407143526567)) (lf 864785690750451723))) (node (node (node (lf 1187977) (lf 1008926169741606923) (lf 1187977) (lf 1187977)) (node (lf 6912598055) (lf 8486484157588052852788) (lf 6912598055) (lf 6912598055)) (node (lf 119860459299010) (lf 137999044313114) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056371) (lf 1071933684510949388) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 7822230218754297856024) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 8265123235300205346880) (lf 4228243499) (lf 4228243499)) (node (lf 16577667223) (lf 1130507971215212582) (lf 16577667223) (lf 16577667223)) (node (lf 3326221) (lf 118759604551712) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 7822230220953321111580) (lf 18143619751945) (lf 18143619751945)) (node (lf 99517816152213) (lf 1008926170412744794) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008928926708908190) (lf 1130534361105285182) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3228009) (lf 972878686393663536) (lf 3228009) (lf 3228009))) (node (node (lf 6375596059) (lf 8043645201829859950636) (lf 6375596059) (lf 6375596059)) (node (lf 4362584096) (lf 134702523580428) (lf 4362584096) (lf 4362584096)) (node (lf 60480320978986) (lf 101164197216264) (lf 60480320978986) (lf 60480320978986)) (lf 1008905281637974068)))) (node (node (node (node (lf 1597573) (lf 102261695397899) (lf 1597573) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 8412724198492798189612) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1017928978064244931) (lf 1130496974890811412) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7449960527) (lf 8191020978444014092300) (lf 7449960527) (lf 7449960527))) (node (node (lf 112711552835717) (lf 1035953267681312868) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882259080) (lf 8043645209526441345082) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731143) (lf 137999849668640) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284664) (lf 828755799856988180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004497941) (lf 864774698452910104) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 8043735291414593568844) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564368537) (lf 138000118448170) (lf 14564368537) (lf 14564368537)) (node (lf 3244321) (lf 909820594223398948) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 1080987063388291168) (lf 12953526425) (lf 12953526425)) (node (lf 7181459491) (lf 16443326568) (lf 7181459491) (lf 7181459491)) (node (lf 1026904286984699928) (lf 882809985267433534) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 2483200005) (lf 1080969472745799744) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 837768493851426868) (lf 15235113123) (lf 15235113123)) (node (lf 15369609413) (lf 134700107366420) (lf 15369609413) (lf 15369609413)) (node (lf 62129856716849) (lf 738667311682322444) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 136348502524010) (lf 647215) (lf 647215)) (node (lf 102266259726498) (lf 8486484160886587736122) (lf 102266259726498) (lf 102266259726498)) (node (lf 6107586579) (lf 134705073340448) (lf 6107586579) (lf 6107586579)) (node (lf 7382745150) (lf 972859988789952534) (lf 7382745150) (lf 7382745150))) (node (node (lf 99516339658901) (lf 8855419023669752184856) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686381) (lf 9150611993433217990732) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 134701986414640) (lf 16711884953) (lf 16711884953)) (node (lf 3211569) (lf 101166210400294) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 8412724189696705167388) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126004372998078618) (lf 1130496974085505032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008066820260004) (lf 6272523563778688778248) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 981870486713761803) (lf 118754235842640) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 319495) (lf 1026937272333533268) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 8486421107193269551156) (lf 12148121765) (lf 12148121765)) (node (lf 14497120392) (lf 1103489670912180246) (lf 14497120392) (lf 14497120392)) (node (lf 6577340466) (lf 111063023583244) (lf 6577340466) (lf 6577340466))) (node (node (lf 3288473613) (lf 7084324427007554584600) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 1116994970223198266) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734747664404) (lf 137999715713060) (lf 46734747664404) (lf 46734747664404)) (node (lf 3350935) (lf 765696604417376282) (lf 3350935) (lf 3350935))) (node (node (lf 10256524826167014998022) (lf 9150666008041444212760) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170915) (lf 8486529211176512684116) (lf 12148170915) (lf 12148170915)) (node (lf 6510338127) (lf 138004682702958) (lf 6510338127) (lf 6510338127)) (node (lf 3178833) (lf 101166479114282) (lf 3178833) (lf 3178833))) (node (node (lf 86322065875085) (lf 7527082324569524437036) (lf 86322065875085) (lf 86322065875085)) (node (lf 516127) (lf 1103464381473275916) (lf 516127) (lf 516127)) (node (lf 130857387704486) (lf 101164196823048) (lf 130857387704486) (lf 130857387704486)) (lf 1008900880973791243))) (node (node (node (lf 352267) (lf 119853881704459) (lf 352267) (lf 352267)) (node (lf 1035923583015338118) (lf 8412724202890844700724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5369339972) (lf 1130500273828397082) (lf 5369339972) (lf 5369339972)) (node (lf 9224480056518695862450) (lf 7010456383720266088468) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 8486313005409049673752) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 8855419045659984740416) (lf 7449600047) (lf 7449600047)) (node (lf 122060287918230) (lf 134701315129382) (lf 122060287918230) (lf 122060287918230)) (node (lf 3260687) (lf 104458973855776) (lf 3260687) (lf 3260687))) (node (node (lf 84122774184073) (lf 8486313007608072929308) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 1026940568922259546) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332689952801) (lf 138001863278660) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309935) (lf 1071967773800644656) (lf 3309935) (lf 3309935))) (node (node (lf 10671579287) (lf 9150449846254446313516) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 137998105100300) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177933) (lf 855758701360300040) (lf 16175177933) (lf 16175177933)) (lf 1026919677798285323))))))
set_option maxRecDepth 524288 in
private def p39785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4437c872b0182431c0d28c7aa18b34046c590c7093e4312057d06320a602bc85c50c58e661b6c3ad8456815f03b405782f30d5243248628d1f1a020c2c866c279219708ac15f50c981d202bc17990c5193e431e1188278a18b03a405980af0e661b6c3ad8457196943060718ca4a1770a9c56c50b9a17232940758d38a173414c85b906319e20bf402f86a9217203440f4820118fe01f406086fd0daa1cbc6a085cb04f208ac11882bf1a2142e68318cf120a6430485d90b8a1331aa484c50c38ba21152860c6a900fa01fc63f8d1107d20c2c85fc027057d42e685b82fd00be1aa406086fd0daa1cbc1f7830b1a2208c485c50bd86160afa85dcca503d607b463f905918a942e613c85cb1a8142de24f8d30a16b18fc31e8da8a16728bc30e8a32a147428c06050b1810e0c94857c6ef215b1e1439f5063a0c60a0c855c6ab0d52102c1f350a98f021c3a853cb190c3a2c52852c6ad0d56193a851c70106521d1636d8744a143001c22a509f85e6413c02e806118c5427603e807f18f92f4607680e517a1426e30e89e8a12f1e0c3864c1983960734051804d1831412603580c120921b82831c30f20c6019c339866b20d7176c13f47198efa1c62831c02b061e418c82986a90d4e0f9c1f783f101a607a4104820508f2346c633805d05f201fc69a8ce1196e367416180e90942413a831c6a9212d414e35686a920c6414c82a830f20d60b8c84bc23b057d41d63549074a0ab415484b509986160fba84bd0971a8a41ae354906b07cd425e8298d0d20c60b0435686a9062e0b8c18582bf004e41dc64b807d212e423c0748cc8a12f1aa418582bf004640f424a904101ae08246dc508f85de017c3549097209d414e82981e9211e418c16b8d2700fe0b6c6a282ed041236e4820820518ea017466480e901821be4368873d05820c94354909787e20f9a829c6a920a6425618783eea0a73324847906305b6351416b8d271a1a017c176807f05821aa482983e707e2411a837d06f0e55424e3c1872aa11f302c831908d1992037403d86ad211e349c1739093041208141008db918ea325c84b81712129425e02e904120a641ec06082f505023432849d063211a0c143549092a12b0a3c5ec5093a0d60faa848c7850e29423e831908d060a1aa435382bf0056423c1f580d308f2368a847d06320d6423635686a905ca0ba41859088a1170ba4844c235057d3f7e23d86a7090e365c6c28dad00c2125c20790851b72128c2bb85791fbd421e3c18752a10b125c03081f701821bf436a875708a5420e3c286faa0c7418c6af507b81fe017483d5081a0921c6a83fc6a90d4e0712831d0571a4e1aa48318063019603345ec83eb07fa332483f8d44a0c71aa48318d4520eb0ff41f35063a0ae349c83182c319d641d4664829117b241fe02d80e920a60bb403f9069041208141008db918ea325c820817101fe41f6060907b8dfa41e636a870f02bd41de10083e8a0eb418c82b8d270d52031c068830f060a34346a282c3058a33ac605804f0146072c1f383f1199241d41488bd8a0eb41d40b4817702e2311463a810302cd41d6074905300be087c38f90738daa1b9403850718e221df4398506f8f061b82836c71d0e0f1e143835063a0ae418c693506b87fa357a831c07f20b60fc483190550d520fbc175830f060a34346a2805f208f411c6d650698d520fba833c6db0e6541962cc85f4a0c719d4335906184120814283505f81d6087a82ec73301821b6c380505b8d520f9a82cc6a90d4e414282bc6a906160aea82accc920a707a435486a703d607b463a8c9720a3042c0e4504f864a4136060904b8e7a41263c186f8a08f03b4192873d0da21be406084971b2d41160e581cd039e31146059043809a028a820c49d1b2d40fe35480cb019a0fba81ec6a92077031406383eea073099c80043e98d521a9c0e443e787d203441f350378d0a10f427350358d0a1474350469d8d0214cc34e5033868e102a818c07708c140be10a8584a05b19742a3502b862e0fd2814c6810d821a7a813c6810d821a72812c2390059407e34084c10a3a407a811c4b90a8d0e7609f839ca043086c1fb501f829613a21cec68106ba0e741be501d8d0a130428f814109d1406e10b83f6a03301e423250178d021a721a6c6a9077e0f041b182b886730d3419c80d6a02b009c01485aaa02708fc18682b8812f025c0f150118ce6199435a500f86160ada805c5450b6616d420880430baa08b4805500d86120ae2805c4b9097e10a400b874b0f061b3a804c68309cd401e1e8838a846f08dc11a83c2a00b0efc1e1823520070c2c15c50018d0e0e4c1bd4b418206053a59ecb3d1682179c2f68b4296832d1c2f48b40967b2cfc59e85eb16751a9636186a487871aa41e14fff818a03242bb4ffd82be3fee3ac8ff98efa1c427fbc35d06f53fd6067802c847308dc11c867e9fe7128c23c4ff18d161a727f7c64d0cae0c1c7f6c4a701ad3fae33686790a013fa636286a49fcf1a243514fe5820605427f1c5390d493f8634086a49fbf114c2568fdd8ea63f6e3c1875e8a0b0c1c31a44ff8a0a19bc27f4fd98d56164a7ebc68704ce171212ec27104ba00b27eac5110d293f4e18682ba9fa319d43338fcf8c0e1ad27e6c1130385184e26284c700591846308861301813f2e1ab83c907593f2611d830904fd) (q (ReplayFast.packedGroup 6 0x27c635483e707fa320240ec81d07b227c418b8d7307ea19cc331828d0d5a16fc51482870cd627f4586833f1632179c2f08b1294530cec1d08349146628a42f68a3493e320741ec8d48903b1aa44f8833f06760cbc553881d17721aa456e86630ce619ac3568287051a16fc56883d11ae6179c2f08ad6903b1aa41f5820119d10c5640e90b9103a0c548728ce9990231dc87c86a921da0a4c868910f1219207618a90e50d52207485286ab080d207618b86630ce61ab4354828d0b7e2b4439f8aa707420e4c1a48adf147e33a456e473f87a20fd218ad0e50d52444418a873f1a56207487ec3d1154d207635584088e7f1aa4355873f22020f4418e83190582441482c86a9103e207462e8d1522160b0c1628cf719b62fec118829121fa0abc5e38c290e7243fc0b687810dca01aa880c6ab0d521014852caa717730f446a44315990231fc8729111190a1aa43559101062a31e41618c7d061a429456e831f0e7f10245534315a1ca44446428c7f22021aa4160828305222ee4072910918f603546428c7f05e21aa440f881d18fa0c5411882af0e721cdc3c087850e5e1cfc86383d10b8e0cac31c862ca2030bc435490e5103e207416082bb18fa0b0c8808c7917720a0c0728c7b192a08c415787390e6e1e043c2872f0e7e431c1e885c70b960cac64b86390c5d444616086a920ae43e485c8c7d190243b48689101121a31dc887cc4702e22ee2886cd4922170a0c1438cdb058634aa882c6a92209442611a82bca20f08041f75105857a0aec01380d107d1440e01b806e99d3092c2f68ce8875f0d5c1d7510185260a4463f82c318f141660ff9058a1fb1a9c35490fca1ff1a9c354803100662fec61490fd820a077c0e350fb893a43ce24c8d8aa17343e4354820121e642e41f550f9862643de18280aea173080435490b9066a0fba85cc20121720c4c83450f384021aa418b80af21df0c4c1f750e586ae0f641d750df86aa0eba864c4b90cbd42ee2f08636a16b129c2bb50b3862e1aac35680af062641a406990ab8cae18ca84fc0ef2191423e0829076a08703148214d099a12423c5ee81cd17c5423e0e981cf1821342660a8c7703a22f9a662c065040a059a5e8c7810e5d2eb638f8a2d8f021b9236ac171043d1b4607b80ff175902be35483e70da2418c67e9053217202bc6628ced00fe33ec24f866b0ce617948778c4f0daa1ab435586a907e2327c0f6909f0c9e3424153863d0b922b62368d0ab0daa02bc82990b920c61ab435586730cd643b436882910c9e17745168c67179a368431e85cb12ae05c465b4a2d8522090c35490f317a228b412f90b515b22a4c68bc35506d92f468798cc517a20bcc68b863d218a0a9c6924d17916642ec30f8bbf18a243e465046d18daa42e483190530d5a1aac339866b0c9e17743688ce119d2331431e85cb05c6334485d8a2c8da319cc33186ad0b7e0a643688cc505c6345c31e860d1a4a0b0c5164d17a1660b0c1648d1917e634942e880ef008a2e9405385b1090e345a662c6a90d4e423a368c22d00be0bcc87a8da1198a09e431e872b0da21cf48728326998b0b0416190571a352eb683b8c7a8dab02bc35486a70daa2eb4633908f18a12eb636a80af2172418c82986a90d4e2eb46628ced211f0c2c15f802b08f2364e06983ee998b1a9c02e82f3198a035418584791a323284014840d093e174407481ed20ee11643ab909d21bd331635486750cd631c61f782090a0d2eb63548d1b19fa0c2c15d82bf0582009c65b907701d207b464683ef00fa082484784a11b391b5603f80af2172418c82986ad0d5619cc335864f0bba2eb463890f7198a07b407486d5093e364a5d6cd090c7a33ec2e48baca14f2c4c30a90a6a1db1aa41cf83e6998b1ab435586730cd6193c2ee90f719891b5602f82f30d52030437c86fd0da21b5439e872f21da431a87cc05f03da030437e86d50e5e1be436886e102e201ac0028d250b9609e2638c6ad0d5619cc335864f0bba31c487bc63d0b962eb287accfd0ba2361a057c0af21ea43da377c7850ddd41368268326a1ef418c8298cfb0b92342287ac0af20a643ce2e885cb1b2543c663d85d1191143be0768d00a1db0f9c1f88615065543ae02780a2a1d301fc02f8231218e0ab439687850e6d439e02f90c6a1cb03b46cd50bb8d5242ec5d650e38c1e42ca870c6f90f061bb286dc051014d436606f82c9064d432602280a2a18b1aa43078ad6945f1aa43538b8715b2068c4e94a2d945a183c51740afa0c6081482c90b920a602bc8648bd121893f6624f8d868dbf1d7406086df0e051b6e39587330da21b6c370875b1fb1432683190d9219219ac33985e5040a416482990db2171437e36a90dd8dfa030286dc6ad0d56194c86b50d9840a426286bcbd105e61aa4353909d18fa346468f8bbf093e18fc5c38ad9034a428606086f90dfa1b4436a86e10eae3f66850806e815f418c864866b0ce61794102905920a642e417986ad0d561aa435380af218a194c85a88b3175a2e1c56c861f1fb2116c868830b18fa346468b81a5081e435606084550dfa434e3c08756a1a308148344fd9840a1aa435386750cd60fbc7ec80d50aee13f2867c7330ede1d6a862d0c90cd619cc2f286ad0d56194c86250c980be018467d50c580fe0bcc35486a7218a126c31f8bad170e2b6415383270e7a) (ReplayFast.packedGroup 6 0xbbc19f8c549903417413c4701870e1844636913f189e1bd48a88c4700fa07a406980d100b60bd46488c750c6e171c13c87330ede1c046404c91870e313c17a861118da44fc6339151188e01f40f480d300b61a9c23c8c63081a174422a87570f021bf4640c0c118f3038c6254611870e081c1048c5d07a20e1c1038c4f0dea082462e82fb01a6034402d861104f2171c31b8c7517f7174463146f581a21aa41158231057e3142308c05b070e081c1048c5d22a2311c6278c4b01c601f417d81e901a6034435587330e561dbc3c187010e7a1bd489e840906562c4c31c86110c6631d237ac207070e312c0719151188e01f4627820918ba0bec0f4805b0e661dbc38080c10e5e1e0439c86f501a60344339866b17f6314411883ab055e187c85d8c7497f745441038c4700fa312c07180d10d520aec89882c122ba2f82368c49f19690e1e368838917f60e1c6564c1185fa016c07280c10df21bf43c187810e7a1cbc19582790c7218342e390a697f703441c38bfb0da2034c82d8c1105de0bd417e8ca51942332482b83430c65304606980d100b61aa465483fd194a03946088cc90c6e18cc2e3863906561d043c0872f04f2431c8654c118c1602ba5fdc38717f630441048cac982303440ad838717f633041f886d101a61aa482d8c7905de0bd417e8c11227931e6859805b18f209e4399876f0eb6359406986a708f2358c206849d08b131e606980d10b8e18dc6bb85cb1ae5304668a8d7705760cfc3194bfb87121b42398c2c105551b461c38c9e8c2f1adc67b4387870e459c30b86d122d91c3602d917300e1185e0b880e300b6185c38f87810dca1c3c035817103d2016c001815e8c2f2fec104817101c607a402d8227043e072c608870d0e221e0c3be86e10e7a1bfc398806b005e000400280310c2e34f42bf8d388c2f07a406980c501a20bbc192832b018209e416086390c2e028c3198c0a982307a40718171043e072c1138ccd0d561aa41f38bfb081608248a8805b190231e4649857d1922057c07b80f91822014c1bc818f029d33363548bfb02e2038c8a880d100b60f5c37086e50f061e043868741190231fc177832505820b0c15d8c7c990307a460ec0ff02bd2fee104817101c645440f4805b20ea32046ac80ff17f633648b983d697f74544640807d02e2038c0f4805b224e344c83d82f521f50f5e02d9160870f45448b3817101c607a4068805b17f631ec67b807d01fe0e1c8b78bef07ae072c0e68c1d20860b048bb8ced05ee0eac8bc90eb199a08bc15590790e7145e68a88c7b19ee33b41d58c1d19ea1aac35686a908120b8c1bc836f147145de160805b22620b5c6788ccd05e200d4192806b22e328b43a043d7a2de2fbc8a88c7b22ce05c407181e901a2016c354821f22ca1c841eb83ab0efa33b43a182bb22620b041928cf0a2df454463d807d22ce05c407181e901a2016c35481cf043e459439083ab0efa33b437982bb058200c4043516581fe01f48b24bfba2a205c407181e900b60e2464280ff17f6072c8b8821e97f70e240629175005e00c401b8bfb1ac202942438d64a2cf0fc48b79166a2eb454464280ff02e2038c0f4805b00da45ce37087830e1a057a859c0d10d5208ac11890b2a2e341e438f516fa2a21aa41f38389190a03fc8b6c17103d2016c0af870d0f061b840b8916b81c645a602d8070a2cf0fc435483e707a233da8b2c1a722c741e438b5161806a01aa8aec03122b9457e2e38636a2bb073c043515b9a4e449c67551598c6e35128abc2f705da34aa65dc0e301ce32ea8aac05b006e01b28a9c2ff1a4d4546101914fa0b2453633586750a0d452e2068454a29310342294d5f99d60a0c6af51478afe12ca865d0cb194145162509040a10303048408226a2870f644095141a2622f8289fc49d18c543ee87d80c0a27b34ac1c48c54a11342a438b5083802e030484186d28e771dbc39d4cd58d5233548448d10a2770c1c31b5139a272325a893c235224d44e61d58d26a26f11e469a474f8f021d3a89ac23505c944ce0818cc48ebb1d243ae51318d520b5415d50e1a1c20302897c0c109663f6c37c512d860e1932895cd11075634aa894c43504b9449e35482d3057944965d6821ea2470eac0d3512180b6036c043806d223f28b4378511d860a0faa88dc07f0555446631486ab0d5a193288bc301057d44563549108a22714242c751118eca1d2437b510f8e761dbc37a50eb81e20b6c875510984760c2415f50fda1fa047c09189b0a1fb24cc09488d6a17312e428784dca14b1c040604bb9990a416462e4a2982d60dba40ec35506dd0c5635386a9062a20745148bb920b242946958c5d00ba32b40f690fd01a2034c1018d6f2172345415f802b220142e6074807f05da42e46bb86330c72413424e8d62a173128485c50fda0b2429462e8cad03da017469586a70d5207240e28027005204140f390fd1a2a44248878d772172125488050b985da01fc07490b8a21f19ac33a910b094e141a885c6ab0d5a42aa884c6a701aa440623c8d64a1fb1a9c3549105057e028406a84751ac942e685c904ca1db35dc85cc63f1ad142ce15f8d14a14b1aac1e88409162533a61aa83b296271aa45894bb99452207435584091452321435490fd14520f646424b1387b22a9a514c81d217242cc63f481d862a207485c8315103a))) (q (ReplayFast.packedGroup 6 0x30437d87850e6e1c5411583ab035a198e00882ab05822faa115c1cb22a20e1c88a909d1ffa07a402d87112096030437c87830ebe1b8430c80c51a3e32840e78bf321d601340528cd108f600d4256821500d906861c3911522a24274388904b1ffa07a402d80c10df61e1439b81a30c321bf43c08c190cc606840e5870f0456081c5f08be718963054607c16d02bd2f9e0e68bfd181d2f868a88387222a42740f48be117fa2f9c6508c3d19352f866288be1189a30f68218731845e1cc25fec05b02e2057a331c1cf1942326c11782c7055508ae30c87111ffa45441c39115213a07a402d904b0182068c60c81cb0df61e1439b83c701a6032c33186a70d5a19d41058cb1039a073c61e810317fa428483d90a309ce10dc23c802d091e08ac82182c10556346a851c1030cc619dc0a8815703020dea61ecc450d6e30f2850c619070e198c33b810303062ff40a7828706f541ee06980c50d4e11d40528c0097fb0e1c88a871120963ff48a8909d03d20154026907917f932c61c391150e22412c7fe9151213a07a406986a720f232dc658841508f13066140838697d745441c39115213a3ff40f4805b0e22412c06086fb0f0a1c5437c87830dc21864062828100de000c0188035034e326c60c8beaa0f3016c823505da2a2323282bd151070e445463e81e900b6081c628817122ca0f2410f504b85ee454a823c0c1208b1be43c186e100b6440a7fec7111ab3127c24b8dac8e23034c03486a70e22125c6cd8ca588f227c620a84608e2327c406980d10c6e171c8a88387222a016c3888457213a07a43ab87810dfa030460ec2f719411c4602d80d303d20e1c88a9151213a034431b85c713e232946a087570eb21e043be86fd0e22030417b8c7d1a42081c62881711839350602d8456994b016c06981e9070e44548a8909d01a218dc2e389f118ba18cc31c91471a3e0bdc63b4c5d8d4e1d8c3b287810e921d5c38184550182103417b8c5988f2346a589c57f225d27c630c9151162627c46424b13962632b430c907519512c4e06980d10c6e171c0f4805b1626156c1048c5d02e203fc62c8ffd08a931660039174962718645898d6f18ab41d46ac4b1381a6034431986390c6e171c0f4805b1626081462c80ff18a92c4e06986a71ad215fc25987630f021d5c589845498b318648a8820b20ea316262ac05b02e2411230cc38722a207a406980d100b6186463f8d411a5608141049063194a315469e863702e203fc2e38d31093a41160af8ffb08ad350630c80d301a21aac3568d41216e42ac6a24d418c3234c48a88387222a427430c8d1105ee07a402d80c10dfa1e043ab80d30d4e35048228455081a44da822c0d301a2171c2e491588c33034c06886ab0d5a42ac30c4c7780b64282368c6df08ad186630c838720c632b48238387222a418c63c861922a242740f4805b0d561aa466486d101821bf463b8ca108121e041d58aa70eae4112823c3870c32418c1e88caca08b1b44069805b0d4e187465b8479229632d26afc6b71a412c4e20691008c330e1c06980d1199a18cc83190450c320fcc8764619999a0e1c06980d10c66418c3558409208a2c4c88a8c7922a242740f4805b208e45441c39115213a07a402d8619209d2c4e06980d10c6643b418f8b1301a603443198387222a183c69382c31abd4116355838701a60344666863320c6102488a86a9208a412c5548b19054e0f6468a504ba22a0fcc8868d14a08b0e1c88a80d301a23334319906318f21aac204915103d2016c822909d0d52428c5548b190c3e44e46bb504587e635dc822849b093e362a822d151070e445484e81e900b64132820cfd91b4531766b7820718b935ce37c80c099b300140374ccd8d563246356865698f3455c1788d14989f08c4640438781a603441c38637182319cc33585e08deb412c195461187562aea1c3c387040a184430bc61705fa0bfc67b46179a1a0bec6bb461199760e1c102861122a207a4068805b0d52185c6868c97199235dc6dc904100fa030437c87830dc21bd469382bf046a2f8e675803500dd1bd68a88c9700fa07a402d904101821bec3c287370e2a03141d5823105560b0482281a70026365c8428dac8c2f32ec30886171a0a1bd424f8d8e8deb4544649807d03d2034c02d86a701821bf43c087571b3a11e46c7840d2185185e65d8387040a2f8c37a8c110c2e313c10286b72165313e25081e900b601f406086f90f061cf41028c810d6e03443548d151a560aec1608615064d30461c3820522a21adc64246f58d560e1c1028be3081212848a881e900fe1bd463d8c8518ee31fc11883f318212f8e2508cbb22a207a4069805b0d4e1bd45f1909d191a030423c86fd21e2322420687810eae11525f1d15103d2034402d913117c601ec0188c4781822fee37c87830dc201ba37accbb0de91c062e890c68deb034c3538387040a12840f4805b00fa030437a8479081a1bf43c087570e02327c8618cb48e030e1c35380d3040a12840f4805b00fa030437a847508f61be43c1875f0d6e35a42bf84ac8deb1adc6b24385870a197a1c3c611070e45440f480d100b6311c6278c6d00fa1bd489f870118a231e463a82fd17f6320407280db2282315263cc38722a2311c3088c6d01a61aa4068870118a2313c15d913f0dea01f40f4805b0c6e18cc2e38c791902) (q (ReplayFast.packedGroup 6 0x1aa43768d6307d60ff46a74c3183421aa41f78d6897df069460a84b103ee01f435b8bee981710545ffc0f109252fbe51780e71b5928be17b914500b6030437c86fd0f061e043af87571b2e45146d686ed80b61a9c2ae8453095a103423d8476896306843548c0b0962445484a8d14896306946058cb5228a07dc03e8c3109620bac18583011ac633dc69585d101ca31da258cc31034a302c65a8c1503421aa462c84b10c2e0bcc17e83eb19e20ff467a44b18d4e1aa415f802b08ee11ec15d82c10cd619cc2f2914503ee01f402d86ab0d5a030437c87830dda1d7c5ff8bef22620284329855d19a228bc2588d010ba2362a668c60f0c2a43140d189d0996b414c6bb4c31981634541c281a51a4e33b417e8d19182a1a9c06a8479081a30c2605cc0b01aa0bac65a830119a2338607290c099a306943538c1508f210548a281f700fa016c06086f90f061b8435b8ccd80b6440c6c24cb5982a1a9c60580d508f210341758d19186330c468f4c0b834a316460591151a3244548a2807d03ee016c82580c10dfa1e043ab8d271a8217246924c5981ca036c0738d1f1a7244c46024c0b834a0f1c30b8c15228a07dc03e805b01821be43c186ed0d6e302a5ffc03101152fbe5f78bff189f174463b4c0b80fa068435386a91a4e0aec15f82c1005608d423b8ceb08f63f7c01a808b1815307e2e48da0982b069460a854321f2359260ac1a51b46068435486b7183d150e35b8da2834b1a9c0d28543094a11d423c8d8f08f6103420a8d81006e30546d24c47945a1ce260ac07d00b6039c24b8c1505d60c4c6b781f5188d305624b80e70c6618dc31c85c7095e3f7422a4543834a367222ac05b08a90e160d09068834b316418982eb01aa1a9c0d28d631aca35a423c840d1861069662c8311060e0bac06a854303ee069403e805b0d4e30541c2847508f211ec2068415189e171c3168639196a34e46c58d7f01ca12748234cb583ee01f402d80e70932326e06086f90f061d7c2574c4f83ee01f46278d391b16039424e8c76989f07dc03e805b01ce12646188c4f19f50e1602d8d9b19fa039c24c82310182320437d87850e6e0abc2cd838498b3068435386ad193632d464d863318b206843548d6507d6333481f8338993731643358675094a326c2834c5983421a9c3568c59094a32d623a8479004a32d262ccc1505ee33840fb81a500fa016c6338d9b01fe039c24c80c10df21bec37e87830f0a1e04370875f0e2a1cdc3ab81a718b2357a658c38919f931666cd80e70192334465882aa982b07dc03e86a718b23054252802508f1338603281a503421a9c3568c1505ee3384252847508f232d606b8415196a124a670c1f700fa016c6cd80e70932030437e87810eae33846afc6370b8e361c684c4991a81338603e8d9b01ce07dc02d849901821bf43c087570df61e1439b87150df21e0c3af86e10192361c66882ab1962069c66cc01308a5334602d8cd89963072c35682c11962028c0548051091932c66cd8499180202142ae84ac982b07dc03e8c59189a305468c4c599b3612645fd41a5834a31641898cb11add31660d086a919620fbc6b74c1f87de35920d2c1a500fa1a9c62c84a508f2103466882eb062635a460f8d6299a31ab462c86a7094a11d423c8415092600940d080d7196b03c48854c59834a068435490ef1ac9069635386a9075606940118025019a033c15f8c5899630eac6908c4d1b39328607886569937359418990d0834b0eac0d28d191b0e3136354830d057e00ac35384a508f106961d581a5182b127403e81a10d4e1ab43548bfb094a11d423c802b081a10542498c151862347c61ec30d057d30c603e8c1f81ce421260ac6a905d60bc406b82bf01e234425fdc05b0d5232dc68d80e3222a0c3415f8cfd046a0bec6708711818200d45fd4387a22a347a0d0ccbb22a206841c38c888c330eac0d64387870e06843888209183e081c88a8d19182a358c1d58618985b348435b8d268e071c0c0604c15840e08240d09151070e445484e81e900b632d46318c1501fe05c48b14c1f983e0bdc6b14c1fa22a346260acc631a32358c07f91228e63365c24d8d8a8c33068430c9151070e445484e805b196a318c68c81710e6241cc39c4beba0962faa398c1cb196a07340e78c3117fe43ac821873119bd1c46388861922a2082c83a81a11a9d1c460d08c150e21306602d8c46982b43cc6c74711870e44540d08d19040a358c17b9151213a07a402d80c10df21e0c3af87111b1e358c5f0c6b71b2d1c460d080d301a218cc31c8d8f196a451c6c541a183422f84104871097c32f848a64beb9a2a0be46bb4be183420814388cd6522a20e1c88a909d1ffa07a402d81a10e2235dc68a82f90182034c353866388f2411420a8d6083430e1c3889151222a42747fe81e900b6412c06081a122a2034c353905d08f2411420a8c86834345441c39115213a3ff40f4805b0e22412c06086f90f061c6c0d086631a4e328482b8d5e8cc706848a88387222a42747fe81e900b61c4482580c10df61e1439b87150756198c0d3422b88f611d20d0d151070e445484e8ffd03d2016c388904b01821bec3c287370e2a03140e581a1045634245f083ab20f206b400880fb055630b41608be780a2028a5f0cca1039a307a115c1a122a20e1c88a909d1ffa07a402d87112096) (ReplayFast.packedGroup 6 0x1bb403e81f500b6030437e87810eae313c37c87830ebe15dc2bc84ad08f611d46c34c4f80b636825fdcbe1094e128c30b8cfd094e128c6c3807d03ea016c06086fd0f021d5c37d87850e2a06945fd83ab19b206b25fdc07d03ea016c0608c4f18b12f865fd8d631b6e2fec3768be09fb3016c06086f90f061b840378005190136e61a280d69b6f2fec6b18bfb19922f826c7c05101492f865f08d8e999312946c34bfb80fa016c24b8bfb0dda185c6db8d6f03ee33226dbcbfb0dda185c24b807d00b607d4664c0c10dfa1e043ab8da08c231aac2c881a50d4e1aa46dc8cc918b215fc3084da188a6115c2068c5521ea368a5fdc49700fa016c5fd8d6f19ee07dc64f8cb50c2e17443684c9f894a35925fdc49700fa016c0fa8bfb0c2e12a406086fd0f021d5c37d87850e2a1be43c1875f0dc207d424b81a500fa016c353845308ae1034003801308ee01b40d681a908f60eac2568c59042a174464f4bfb894a07d424b807d00b6360406082f717f5360602d86fb0dfa1e143c087150eae114c6bfc1f5034a01f400981ad07562fea1c2c313070935ee18283ee9aef0c4c8554d258d561ab46924d61881a31546cd4d3d81821be437e87830f021b843ab8d3d08a531d61888c749abf125c02d8c7505d60c4c1868d1519ee08c46af8453081a31546b24d5f8ea61d6c3c1876f0ebe1ccc25982790c72171c3164d598d5207ac1f78cac9a9f14842c94c75892e18cc31b8639055f171c1574be3893e016c5f1840d18aa43d422b4c558d4e11e25f1c49f18e90abe22b8fdd0965069615781a515b3156c35e474d8d52431456c47358e6201f402d8d350c7e4132398c2f305fa33c2372c05b00d2344467685d121ad0abe65d82ae8963019c18180d685ff30145f18d1e855f06940d082ff05ee0eac25884a318aa353c1578bff1b1612d635586ad093634946cb42af8d4e06942518479082a35ec0d085770af2103423a847b0ab601f467d87310c16362c118803700b601bc37086e30dca1e0c3c287810e561cd43a6876304f20abc21584b50b36179c8054d4f98aa06940d084b109460bfc35586ad093e125c6d68d4106222ffc8554d418d4e128c23c8415081a00a4012807d0342016c6808d7f046200dc03786e10f061b3c00b80fb01fe30dc6358167030235525ffc6a708f2105401284750d5a0c0c5ff80d698ab12c435381a5094611e40d0857708ea11ec20682ff05ee01f40fa805b01821be43c1875f0dfa1e043ab8c750af212b46c544b198aa12c2658ccb118cd01c60388c1f975a089a258cd8705fe0bdc258807d03ea016c06086fd0f021d5c37c87830dc2350460f84549a83016c69ec00700dd2fbe02780aa8963069435586ad09622fbc6d184a71a4b0c448554bef85fe0bdc03e81f500b6030437e87810e5e33f486385cd1b4112c617f82f700fa07d402d80c10df21e0c3af81a503421a9c25883031b46129c31985770c72366c2bc84b289630694339866b1b46129c25842ff83ea069403e8bef05fe33046268d590e61330668c84971a3d0bfe35384a308f21054206802500560f1c02d86a91982445462682bf0c2e0c0406086f90dfa1e0c3c086e10eae333463a82ff19f5330635381a1094615dc2bc8479081a11d423d8d1918ea1d4c3c1875f095a347a5f7cbef1fb23304675d1151a3533065f78cc11b0d337e1c48c6685ff1be43c1873d0dc206843548d3105fe0b0415e8027046a337c1c483d718c605a40b342ff85fe0c9c31f8d8a99830bfc03e81f500b6030437e87810e5e1d5c67e90f504f2005422c4c3180b630c25f7cbef1b4531d602d845298b31be43c186e11a4e445468681a10d52456c18083d7057e05a401180270712059c63a4bef97de31566c384971b35305617882fb19e12fbe0fa807d17f528be35586ad061a42aa380c05b0d5233ec68c830d21991bb6339866b09630c1c85d41a5834a12c45178d8f0dda2fbc60a8d6f0e0207ac66047019b721c0417c849f00fa016c1188c318ba2320260acbef00fa07d41d58db91b1e127c17c805b01821be43c186fd0f021d5c37d87850e6e1d7c6d28c1508aa17246db4c1585f21a9c206801508ee0abc23d860f095d1bb60d284b11b72363c24f807d1a42445468282fd0ba230c43768d6f03ea3052618c4b11a42039462c83011a79305663b8d8e97df039c6d24be3860244c2517c4b11b391c066828c5520c51bb60d09098896332ec25881a5182a1c045178cb505f245140fb807d00b6030437c86fd0f061e043af875717c6418c6b186ed1ad12f8e0d2914500fa07dc2588c150e0228bc65a82f900b6030437e87810eae1be43c1875f060630c2517c1f700fa2f8c1818ce10d6e28ba5f1cceb05ee1adc8a2805b01821be43c186e100ce365c63b85c704fe08cc5f14701982a06943808bef1a4a03940738d69060a34e2692c1a5182a1c045f786a701aa11e420682eb228a07dc03e805b01821bf43c0875721ee069465a805b1ac6430c67b4bef8d4e035423c840d05d645140fb807d00b62fbc0608ceb81ce334635b8dac97df1adc37e87810eae451402d84531b2d1c0665d84b1034a2fbc6688ceb228a01f40fb8cb505f2016c06086fd0f021cbc38080af19ed33ae0578d6299a306948a2807d03ee12c45f78cb505f2016c06086fd0f021d5c37c87830ebe3054618cc310342)))) (q (q (ReplayFast.packedGroup 6 0x1c0625486e5222a2fac03e805b055e358c0fa80c10df61e1438a86f90f061b840cf87008dcb18641ed86ab0d5a12a432982af034a1b92397c07d00b60f448274701a2721d32372c6730cd6365c2f286e48c330f6c1578d308953068435490ef055e0f6c2548cc91a4912a615784a903ea358a254c2af1ac60f6c35586ad0cae01f402d82af09520bc406086fb0f0a1c5437c87830dc230c415784a90e0218cc18686188e0301f402d80d5094e336467d8d6305f6030437c86fd0f061e0439e872f0e02171c317863907a20caa380ccfb00b6431c38044a987b634c2157c3db034a1a9c339866b0d561ab42548653055e418c82a85e50dca1cc467885d10c23183c5c242af87b61aac35684a90ca618440d281a100b61a9c5ff91150e6a30740fa8cd9196a15dc31f86e50af20aba60ec4a917fe44545f581a507b61aac35686530e6a184403e805b0d4e030437c87830ebe307465a863f095e08ac6b24c1d89522ffc88a8beb00fa016c06086fb0f0a1c5437c87830ebe1b840d283db0d561ab432987350c22068460e8c3187561d3260ec6a71a4e18fc25986b70af215dc6904bff87b61aac35684a90ca618440d2807d00b619cc33586170bca2aec06081f5196a1b946954abb8dfa1e043ab8c4e8dcb18fc39844a98c220f6c35586ad1aee0f6c3088d2503421a9c25481f519b215dc2bc8d5e89530f6c03e805b0952455c69e44a987b612a43728c1505de33da372c4a90c2201f402d80c10c323134186915f1951186603e805b01821bec3c287150df21e0c39e86e1034a33b468a8fd900de171c001862d035a18e41e4832a89530f6c6958d11189a12a2308c3db0c32184483186e503ea3f7c66c46e5834a0f6c30c91150c22418c35586ad0ca61cd45f5807d00b61a9c06086f90df61bf43c187850f021b8438a87570dca1d341d58cb50c7e2e2c30e84568e9b069403e805b1a251cd635386a92256351456087118c1e2b0a372cd151a4e1adc69084a31a35184606a81a10d52129c5ff80d503421aa41f784a507b601f402d8abb094a186488a86108c330f6c0d286730cd61aac35686190ca6179437281f5196a1cc431f87111a551cc63538b8b0c3a2e1a372c3db0c3202bc1ed86190e621b94150866b0ce6179435586ad0ca6307439a8d0519ee343425183ab21ea1d3260ec2a107b61cc439a8cf70d6e343239ac07d00b6030437d87850e2a1be43c186e1034a067c7ec806f0ba2000c65a913903591cc630b873120a91b9635683db01aa1aa40cf86190dca0aec15f823505d20b04015807d00b6030437c87830dc21d7c60e8c310e6a368a618c6a708ee11ec24384af0c7e3332372c66b0ce6179435586ad0ca61b946934c1d99e233546a2822d1861186606a81a10d52129c30c8bff87de336230cc7110c312f8603786e10f061d4c2294711834203548344619894a03541ed807d00b61aa45f08619057e08d42548cf71a56336c177871089530f6c03e805b182a12a25f0c4a507b601f402d8abba2ae03046c08d648c331294308c3db00fa016c6888d1505e212a66c080c087b706845f083db095212545ff8d9a8953125424b861087b72f8418181a1157612a41ed8d8a89532f8418181a10d520fbc1ed8be10606445403e805b095230745f580c10c3235a260ec05b0c6e347c2e38d691ac20bdc86a43db97c20c0c0d083db157707d46ac43db87b62f840d0830320d10f6e60e8be107b60684308cbff1b0d0f6e60e8be1222a01f40d0805b07b618445f580c10c322ffc6b246198dfa1e043ab86fb0f0a1c545f081a500fa068402d8bff08a633ac00986188c232f8430886638342016c35385770af231d2308c0690d4e32946ce43db983a2f8488a807d00b61a9c1ed8beb018218443318d648c23156c35b861087b730745f08303222a069403e805b0c6618e455d8cad0ab60f6c5894abb97c20c0c60e86370b8e18cc31c911500fa016c03486a7188a2aec0608ca51951311662e9146983b2f8418181a10d520fbc254cbe1095207d462244a997c2445460e8beb095231647ef8d6e98b32f8488a8c1d17d601f402d80c10df61e1438a86f90f061b8425481a518b20eac689c1ad000601ba62cd1151a42128c67544a9983a2f842548c45850e3522254c07d00b6030437d87850e2a1be43c186e10ab612a40d286a718b20eac83c81ab035a1adc6c281cb01ee000c07d841500da311423b816900aa10f40a84c598d6e316260ec4a7094a336460e8d8699b307d40fb8d6e983b01f402d8cd90182307468982f71a91344e5f09115183a344a1edc6ab0afe16441ed4cd9983a12946c08d48983b0a1c5f04abb983a32b21edc6a70d522aec5bb82a907b63452654c6fd0f021d5c37d87850e2a11546bf8d6497c306843548d7b17c12f8e0d083050d520fac1fe8ca897c32f846b48be117c612543768cd19b16127c6d64be399a22f8466c81f500fa016c376861701821bf43c087571b422f8c6c54da180b636846cb4cd98946366a668cbe119b21bb46684cd997c23364668ccd11b4933665f084a51b352fee2e68da897c333645fd8cf717c206940d086a71fbe15dc3768579196a358c35386730cd6313c2e885e50ea62e143c1860f0ebe12ca7efc4a31ac92fee5fd8cd9892a125c24d86ed1b2d2fee5f08bfb0dda185c66c4db78602035a66cc6a70342) (q (ReplayFast.packedGroup 6 0x1bfe0088bc68dfb00445eb46fb8c061ad2035d12500d51be603e80fb039a069a038c58100e11bd636586b48ddb181c17146e58a4e3fc2331d0ad0e6d1866303848c85ff15dc2648558834335440d08011179a0a2c67e82ff1ac9150e014845083430684115828b1aa112c60bf8502834332340d08d6489530c3431b41ab8c8212ca060c0c10c7e1bd20d0c1ab034233f42a18d9d040e337a0d0c6ab034206ac60a81f500fa1a9c67e8d35196e0fcc07486190a86367425484950961186669a8cb707e6368c35584090d5a1aa468d83ab154e183c3298aa88c2f16c45d244b180be1aa406a82bb0582413a13cc05f04f106ae25886a9061a0aec16081a1182a07d403e8cfd1a6a32dc02f83f301d206ac82744b18962034c06886330d56068464844b18342346c1d58d350d4e1aac2048cb707e612c435386a9153e1aac6ce855d15421846290858e896b1bfc06044b1894e12a66a7857687b74384045438787a2261a157c33501ad0aae19b80d6845700445e641a581e6035a0d0c011179a0a4c6a84011802243e435481a107de004600881a100b61a9c354822b034a32146958bb920b207246708027005203dc0828d6508f211dc06a8495094a128c23d82ab057e2fac65a8d6f00fe07ec25480c0834b08ac008805b0d4e0e1c157911507b6186425a80b1017a06942518c5508ea12c4206847b20b231fc6448c9708a6323c3a98fdb0dc912d63538011034219ac3548675096a185c64444b58d4e068433586a90cea198c25a86108953016c37c86fd0f061e043af870f0dca12a463546e58c7e12ba308c01100b61842331c01100b64164308cc7f213a325c072849f01821bf43c087570c22452462a4619894a3492157c3870022016c15780b1017a06942518c550962103420a9059190e322401b8be0855f004415786e519110abe11583870d4e068433586a90cea0abc30bd059096b072401484790946141a157cc15055e004402d8c9718fe31ec878849f01ca3f6436d800d04f10abe00881a100b612946268c55005210541f48c8718fe322463d8c7d006e039403786e10f061cac15790c6870f0e1c11584b5222a1bec82c8ce10cc6412c37d86a70d5206840e4810501ee4164820805b1a36319c619807f02da41f21c3c3870456349425a44b183f207bc62543dba2ae31e46884387894e453c37d422b8022068402d86a70d5208ac1c38c85177232d40e490ff00520414614816d07b601fc17c8d6508f212542518cbb1ade07ec82443db870e0aac1808d14870f068435386ad0c320f6c18183870df611d423c8c0b09610f6e30c801103421a9c35483db096a11e46448029039112d637d905919610f6e11586170c3200440d0805b0d4e1aa41ed8479005600a420683e9192e31ec878849f08b21d6c3b78733222e004402d90c718f90f6e30c86a703420f6c2bb866b0cea1bec82c85210a050f6e11586190022068435383db08f200a41f484b487b719ac33a870107b61bb2380c22b208200440d286170c32068402d80e70df60e1c1808c2d00fe2aec06043878d4e1aa41c346fb80223232376c011191d1b9682c8cfb0712318a30cc66b0456186437280cf0d4e1aa40d081c9004e19cc06a906a8dcb41648a784a31961198e0fc8c668c33004464686118946004425acc970d6e324a1edd0590a0d0abe2e68c9484570c1c00881a10d4e1aa41158c8520fe07240108105193e0aba115ccbb060e00440d086a70d520f6c1158c8f070f41fc0e48021020a0abe1c380d6845732ec1ed801103421a9c354822b055e322483f81c9096204141c342af99760f6c376422b860e32ec1ed86330c7218dc2e382af05ee01fc008805b0d4e125c3768663034a030437c86fd0f061e043af87571a1212bc1158d9c87b7004425381a5094a125415782f700fe016c06086fd0f021c3c1ed44a9981e30da1edc0110342016c35386a9191a41640e48c6701ee04146078c3285ff416466f42af860e00440d086a70d520bfc88a8c7d20fe072408282af09620e1e07881e6870b421c37042ab8022068435386a9190a0aac68a42ff8dda0c1c157c4a50022068435386a9191a346c155d0bf039106960fc81fd18da41646494011802203940738d39034a00440718be2834b004407380db01ca069469c8d6905fe0eac15582871aa90aae6c586a70ce619ac3548d0117f6178455f4011870a0aac1578d8b07b6004424a8d25055e12746cd8d411b490aae155838580220abc66842ab80220f6c66081ab892a28ba008c3db002202bc1c28011855e35a40d58011055e0f6c0d283ab0d521a9c56086ab0d5a194c3888dac835712d488a82af1a3d0046157861900fa016c25483db096a445463c80c10df61e1439b8715070e35a415783db034a01f41d581ad0356004407d81cb05560b0416282c3186e30146728d2500a6032405144b5896a0abc6c544b5855e12d41ed81a50cd619cc2f286a70d561ab468086531b5a17443088b86896b0abc25a8d8a8c3307d46b444b5896a0f6c8ab82af00fa016c6808d69046207d45fd8c80896b12a415786a91a02347c6b482fb061a0aec0fa82c10e5d12a61ed8d39055f0f6c35586ad055e125424b84b50cae125c24d8d97092a304431642af87b612a405783db0d561ab42548653055e069435386a90c321b9488a8d630e0218fc56183ab1a31) (ReplayFast.packedGroup 6 0x148c83d4c1d8082307284ec30b01ad42661db83e6a11303e407f8e04a0fb04440e44c87990e01b25e6c05d20f91c5e0f98bcd0e2e069a842c057005941fe11782c7223541ee36190168cc70bb4192866322350ab6176822f05860ab283cc49f0b92116283ac63f065541ce10083b907d541be0428484a0d717dc834c3c705420ef216ec2dd20c703c4053505d8ac6187c35c50578142079a82ac5970b69414e19d840aa0970e6c1be504987421cba821c13f06f940fe12f837a916f0e641be48af8d8a1ad20acc1050381054e0ac801b02a5224e30786ba90f710fc2de47a590f6224c3d288b70d86410c81f487b80fa22bc6c5887aa08f139c33c85bca08722bc821887aa08b0f1c20350438f4a22dc6cb85231125410626190369a1b0c2c1f648b38986139a457c6a700fe22bc6868f07116534363d288b70d021b0468686b4a07f1a2c3d29017116d40d636086b4a01701ec03f900984960b3a802c65b0b6d3ff62fe86569fef0d4c1b64ff18aba16127f6c4c309d11e963d288ae9143109424147a58f4a22827f4c4c309d93f9e1e683b084db09b41c048658142124a401c44909d91f1e36483490c9d1e963e38d551fc6219434a88030a1e1e927f1c44309dd3f7e13383829fb7143c34a4fc98d96162a6dcc6c70d6936b603c819c90731b1c2c948038f8e01e40ce8195073e0e640ad8839100636861a98d7387a20e32695c4c109d1206e22485c28f8f206c43d811700fa01ec680854b03b6219432e8d730f8d206e40d8fc91a55206e2648da11126045c03e807b03b61f1c6d6881b1b7206dc35e855b0aa93f2603f8fc89fb317b43494fc9915e3c1e30785f89b730f1c35381b7077e19a435a86cb07a220e26d6c07d21c936a636584069b4336844328da58a161a526d1c5a30b79368608b807d00f636840ed87c69b4305047ea87a49b3b06dc2aa4d9b888640226cbc07d1b1715742a44d878a52361603c84669b0301f46804d7f8d920d2420543eb86160faa6bbc6c90d6935ce0a5836f1005261e2d289869adf130c2a94d69836e359626485549ac701fc2fc4d61866636e26afc6610d69356628c858e9aab142434a4d5182960e026a4c31f0599351609481da9a83099c1bd4d39873e102a698c6830d6934ae68688b29a4f08d415c48a19a322282692c07b1a29347e1c987109a3301fc6844d1589561202689c07d00f6344610b81d89a1b01fc2fe88a1115e34262cc85fa9a0b052c2744d018972152a67ec30b0772441a67dc05f0eb6434c83390dd001a09e267bc459070b0e140374cf1806e33b6072806e99d70e140364ce59c6e11f47834ce19ce617447354cdf808a029266dc5730992154a66cc1ff0216070266ac54d1f99334606480c70c65189e31d85c90c4d333629d858c999307fc0c08166998313242b485529977059c27a819c996b0c141a74cb1a0de09e2656c4c109cd32a6081817f02cd329625c8544993f08141f64c9589321d4a649c065040a035a648c03108fa01b4647d11f0111321e375874d0965321610381669903165c2db4c7f81b600c40364c7987c6035a63ac209189d31b60a88159020e0dea635c51b18cf130481b4c638b0212b262ec40f08a5316613c801508b1313e1898fec989713d47cb4bad8b0245a45d68220988f16ec33f4c4588fa022261bc581044130ce1aa83ac85bf0b7c35a4c31800e114a616c02704e530a609b82550059307626c812e982b0c4c31a4c1184122aea607c15f211206a2605d10f010d30161d481a697ff00d40374bfd8d0e1a041d34bfb81ca45a25f5c40f08b12f8e081816697c307cc07f815e97b3009c086837d04e52f5e37090970ee12f36854815e978f072c84f4bbf988e01ba5dcca2d00dd2e9620c84170cfd2afe0fb875295770c4c1f64aa98d823f8254fc43f09191ca612787290e7128be06f803b05921e0a4c3c5a300591e16867845880e3016c038478380f642c21edc07b07b51e0602f8c808db7018436d477f8932451a3bec55b22991dee03d91208ef31a047f847778d5240123b8c1ed17f9115624b84548edf0bd4874476b8d023f8a037c05b00dd01b602d806c834f01f40d3408b80f6022a047c07b011d0ab603f82ac835301f40d441ad80fa06b2043c07b010d114e030845288b3018422c445780c2115a0afc05d02bd022603d8088811b01ec0464769895611fa372c6810dc91d963c087768eaf1e043b447298f021ca2384c7810e111d4e3c18d728d9f1e0c36747498e921dea3a8c7490ee11d363a487648e7b1d243a847378ede1dfa39ac76f0ef11c9e3be876a8e431df439046d38f0a1b4a36ec7850e4d005e36e80168db31b6400b46d78dae005a369c6d3002d1b3e367801680d7038c02d806a8df307ac37c47338d1640d2352c6810d491cc63408fe68e5f1a047f445bf8d0616fa1bfc68706fd0e06343838084ff019c13f43bf8d520efa274c68509d1155635385548aaf1a9c2ab45598d4e15622a9c6a70aa5059e03281668b7b1a0c2de45c58d0617122e0c6830b81170e34185c289df1a1427744eb8d0a13aa273c68509cd13b634284ec86fb1a1c1be43838d0e0e0a1bdc68706f51a7e340869e8d471a0435146a18d021a821e2c6a907890f0635483c0877b1aa41de472b830244ca38ac689204d1c463438ff68e1f019c7e4401180222f62380c011177d))) (q (ReplayFast.packedGroup 6 0x4914921900d001a031c15c82bb046a0d2c2efc5fd0d6201f403d85df1c5e38f43ebc3b90fad177e0778298801b48dc91f9243201a375c92285fd001a02dc03d8edd240a177c72c9249046a09cc15c8e710092015c1868dc11cd239cc67885cb1961177e03d900d240a19241808e711ce60ae42e5823f0bbe1e92924c07b00fa38bc101829900c6194491ec4a7061a035a3ebc07b1cce396471b840907e648f43eb4edda01a211c23d80a7003a011402782b906020a626ebd237247e211c921847b015a003c00080b900fa01ec03f84a308e611d4015801f083a153c9248e291dba029c0778dd700de1b8484384592497166c2fd524980fa01ec80682bd0572031c185830d014e0efc7198e2d1c4e19c4923c5d10bca1e92922c847248611ec3f2c7e50c1201ec03f82cf090617ec12184210b2a1702921c6050c02490668c88a88fc722ec30087e2a47f48dc91c88470d6234946a78896a47b092c41a523b8ce20ef2805c1b72441211e03f88470bfa180c425c8491e0e212a423d00b108e17fc45488a5247301fc783500ba01648ec3039238a47734643f152399a32212291bd237101617f44038d190ffd48de03f8f07100d48d63449164a46714a427f52318cf61782917c35d077d48b6252830d0c611b6e00286daa457129c914c2090aed489e21290be924f25444938425126948965b5842516851dee018877a8a9b044c2a64c4f80c603bc6274cdf81de337a911c047020605fc0a84a1f943e109450352218986155290fc67f174a48762d4802ca437142c34852198d92194a806c23b2019485e08985510391485602185b10855484e251854f0aed48460858cc4a3a31b1c8e8520f8d1a176a317c23304fd18b631680d50c5d48361a9865e8f371e6c285919f0f55462e2e8918aa417045c79152098a9e070a903c6672403198428350d783da480239dd11b0e76435a902c07b1c85480e03284ff019e032c7f68576a17742ec281520181d22f328ffc1ed23fb03e40af51fb83f6057a8fcc31f07f501ae0f6806aa3ef074c06e8088a3eb019c8f9c68d0bc147c6164808aa3df17f48b051ed88021ad28f5c7030ea2159a8f4c2a71f95174e30a85d2a3cf01948f2c6790cda141a8f1c61523c30f4435d51df8cfa47763388506a3b7156c86151d981ca0bbc8ebc753179a1b84001806ca3ab08c43c051d384960dca873c2f521cd471603391c4a3a3180435a51cf898213b25ebcbd707ad47363ac90d31ff24374005815ea39716842df51c9843a1e028e3c6790cda140a8e2c0630531470e34691a6a3831b248bc45e38bc619b42ef48038982200a8dfc68d232946f63038864a37708b48c651b9819e009467b51b78972136a8dac7e9101e092c4554cf78bfe11ca002c015000a33da8d9c5fd0b793a1603280631d0946c6370908708a546be30286b4a35b1a2c8b251ab80c611928d4c68b234d46968b88326a33f46943458527019e032c032919f0aed469e03284c10a05469603291a38a4e13fa8d0c6150d71467e26485029bf337e40b98dcc9d0b39ec7428dc700ca018c8cec16b1b993a160328e7b00c6377a73dce8502e205dc73d4e859d0a05b475c4ef982e23be28cdc3d10d7946660db81e08f630c5c14c478d8f621e328cbc6050b89465603391938b4217828c8c6e70eb2463e229800700d9463617787808db71b6c13c518b85fa09e25dcc4ad17721d8a8c4c0c9018e18da8c3c487230b1054238454d8a9a07228c1c4cb083a19fa8c0c05508a2139423246518ca21ac432a4c0f83e603fc0e6816b181d45fe10983f6a2fb12948bdc41d08e51eee3dd917b11a6048c4d6517b823e04a449747bb91fa25f40908a688f1b1e343cc81290f251ec68bd87b102461eea8bdc121023e1fca8bcc6a90d6945de2999036a2eb196c1b851738b3216ca8b7ced922db19642fa51678cb2135c2db5165874245028b1c1e303c2013405351618b4216f28afc5970b6545761b0813b0701456e30380a105c9456621a84470059150e00d8542a2af0f441fb51538a623fb28a8c0510155453e08b8370a29b01e414f514b8b36197a8a4c357228f0f6487651458d8a149c7f051418d8a1a7a89fc31705a144f603c819aa27317f435a51378692195a898c60b0d7544be2948500a257048c1b7512782520dba892c52d09cd448e1a99121823e0dba88fc35306dd445e08b81e4a21f1a342814f238a3234aa72bc2c70586395a71dce3b058a3c8a886c5990b69442e28690b6a20f12e4286812309b9440e1d28fe0a2030e8c7f050ff8b3643ee15385f69cff0d5c8764e359c6a39fa878c4b91db315742a24e35a1e23a1c0e88e349cff39fc76c50f98d0e1ad287bc55d0a8d43d62648558a1e717b43484e618956021473046a18d1614ac36286a09cff39fc0e98e2aa1e307340e78e12a1df187435d50ed854e0eb2875c6af0d5643a611e823f0cfd438633f823f0785435e03f82ed21493ed62e884569e1b359423c4f0b9e1615ec2c08f0c9e173ed42bf8f0aa1ab03c416a80a6a1a308041dc81c085a70c0416990cf846a0ada866ce6300723aba865c5ed0b71431e2f58692a18b03541f650c380ca13fa860c5191a0b130468250bf8b3216da85dc6790bc142de25c84dca1670c7c1fa50b18d1641ea856cceb08a5429e24b838508ad428e0298154a1431c643798088a0f7) (q (ReplayFast.packedGroup 6 0x1ad41ed808f235204ae19f8656811f434466c82c102560c0415f80270476055c5f28c070072048c094811d011d04ae8688cd905820ba432b82351e120afc06680d105d60c24016815901ee25c4095812302522f7c047c77b011e1bc48548bed197a116c5e991fb176d2fb667f8d67071231a25efcbf917be0e245f64971987630d46138bdb18863084606849901c207f431f805d19350f6e35a82c107b60c041748daf048629a485f8a6c87b7434466c82bf0046009c11d80d702ae07a46038be500720f6c0e9897107b2359c2bf8d6c87b732e465f8cab18923274070849900ba0bec1ed4daf8542195c7848dae9edb262c2a8846b08da1a9c0df82b30d6a3db488a802d0926015c609c33d05d1301e61d8c350afe304a5f2cc03180e15fc5f24f6d8cc23db24c5c19f08d611b41508081090e027c04c898b214e44548e290e5147547168e28d45237147166748aaea37333a44c4516f94fe34245415115856206f406b50a78fee1f046a2885893170b5416b80811316429c2e2819f054242ac8b791b9222a34244d68d1115d946e636491a9a20246466748f07156d45be868819f0542102488a8657131e33a46888a9c997b32f42bd8581197d44564d88d1115e1434618590d10402008406b510199d22ad2855ca691a1229b2853c2a1037e0acc01688671a12217c8f385c293170b5c2e2898aa12b479c0164e458c3a2a4a4c5c0811316391283ac4dd206319741b7498f99d23c1c4c74fdf99d226324c5c19f05423f7c6a28ce9131a34244c54fdf833e0a8415881bd01ae3f7c6a28d090f853f7e6a287c89f631a5458d4f6d80ca141a784c30d0c65391616a80810aa2067c35382a11c8a009c0df82bf061a36bc3288fb51e123c2c6888f0713053c2e7838a529e13260452882171ed9392e2848e4b0af6160478584d91d1d392e7258fb10afa3c227b6c1d913013ace2fd865b0b320ecc51e4daf8d6a194c3408dae9c8b0b541508e451d661abc3288f6d005a43a47da8fd38d161b327dac6c51b5d3db64028f0710113b767f38a3e9d671ad43298681054236be76e8eb2997b32f42bf8dae9dbb142c72b4e4585aa0b5c18690ab0d5e3912759c6951caf2a6c7838a989c971364759857d1d153926285850d1209391631b91c5005a1a348744bb981ce2ee265dc207197530a61328c28975b039c5d6407181ce01c25ecc10317b11e0e06f87829c7712947864e2d8bd21a4a713c0e72321370672b8e3a9b7f03b483a4cd581ce429a313c49f0c4d332601d91f0992f183c8b74c91893e3ed2622c0e118891c5e07f8716991b1b1c32b4c898bfe195a63ec0e119211dfe075877e8efb056c3be4c7b8406484a626c203241127c67919202908f00e48fb47e5840a42523f1c5e720a91f6e29591008faf042c664466b87263f7a0e3c07d191a322403f8c7d222a31ec6268c970ce619ac92341c58d4e1aa40e38029038a034c23c820103411dae35480cd0196009435380cf08f20fbc0d046a186ba0ef22a6c2030a99195628e91a88bbf1b0c3b540b987461a8205bc20319a902d605a807b00fe0b3c3ed40b58fb6092c43040ad8c0217fc02480ad019202a4053924d003e11da056c6010bfe012423a8473249a007c05540499bae3bbc0534001a47e48dc423847b0fc600043f28605248100062ef800100f639b4735807b00fe3934300900d240a17f491b80ad001e02e405a80b70caa38f411a82b904e60c340248ce11b8233ec22a4655a40a01ec32a8ce10bc61e9232ac5fd0c0201f403d8e2f00fe393435886490fae3f4a000d237247e1f8c423847b1dba00043f2400d88ea11cc261841509d9000691b884708f600040648473082a40c2000d237247e003476e85df108e11ec03d807f13e236fc00085df00fe01ec03e9237108e11ec006923f1dba27c46df8e2923721f8c35884750362035c19b807f0ca936fe03e807b201a36fc06a84a505720aec015823f08ee06dc2aa8e271c6638b433792469b7f11d4239802b0836367415e49f193e248dc2ef807b00fe211c23d8dbf003e00042394dbf8bbe01ec03f9237247e3b74423847b1c9200062528e4b000236fc72282930ca1000605680011eda01ba724c07b00fe01f471485fd08ea11cc2a8802b005210541398e491c72118403c8e53029e16c470684ed0f753db600780b923613bbe00e801f1bdf0ae406a847293e348dc91f8edd201a1f8c6f7830d13e137be806884708f60ae40158473094a27c603f85e324961e922efd237247e00343f1884708f627c492187e51bde1ac42c880f10fc6490c03f85fd0bbe3db47b58eef0afe346444745df818e403415c82bb046a177a927c6590a9537be3f19243108e11ec053804d008a02a40e580ad000202d403d807f249e3db46f78ea31dde05dc03686e70e4208842bf8480a49f11ec053801d201a0ae4180847b014e0114027829899e306dc2ab49f1a46e48fc423847b19e2032407789f108e533c6423847b1dba436c67880a6a49b06dc924c555248b19f41e14edda4861f8e03d807f0fc539a628d8cac9cb301f403f8ce89baf031c06482b9196300ac239400da47e48dc03d807f001a1f8e45d87e30bfa4024452400da46e48fc9228dd7001a01fc03d8e4d108e490c23d8cb101e20b7486d8cf1808a1182658c07f0d62195632a860b0bf100366eb9237247e) (ReplayFast.packedGroup 6 0x498668489cca4a3342454652418416023c92080cf08d212943728f191e25422e9258b869e3310fc5ef4f1385660a847898493013e00b4266923e9e2f085c0ee4f138d861b147898f15a11649445db4f139e322db45ac8b4f13622bc42ae82171e2e3c4c31d8f149e333c6491b8679247d3c662108f1917322e4c5cf925f8b2e179c2d94f19a4ba43c457e89b916fe2e1410b86150bce3c6292ed0f11715496e25c84dea4b30d441df5257a1e229ea92aca8314da43c453c525394de325c53352519e0e34248788b80a48f12e4906524386760e842055241811e11e420d923f8d16149c27e469988f210542498f0908f2107420d82d705aa48dc34c869b8e1e0a5a34cc6990d3613f291bc6890bb54866345867ea40b275c0948b6ca403106c014868b23e3059c2834e458c1e3912105cf03041546e619f86529f9b00b41b28fb1899a19fa741c67d1f9a3a0a781c4a5067e1942741c3ed077d392e09481231195082e19f820a9927324c5d04d738252272a105c08f08f2105420e85bd011e082c16b9204992715745c6420b811e46a423c80250836107420a8029003e055c8f886a924260ba4158809901ae47dc0f482a108f6082c1e383b5192635cc72592191a123a0c5aa8fd3137d3a0e7418e8b96963a262ae919a9d0718e42838e830e1e17643284e4b9e06392c5ac8e819fa6270a725ce4b203626c2725c63908f6141c7408e4b13b13a06740868d0e1d35ce1508d731d16480433f91b91d1226144bb8e4b9c961a52744c2a1042e34243468a7509522a242ae861d1e2d35ce5368a79130229445418e4b0aba085c2c2420b85420efc105835102b63a247d88d7324333ed490c8e4b1a121a545884fb19e0635ce0ad8d729e072bc458d8b070a163ec2744ce891ae63a2a747c50909f93a2e6848a4c9d1329e44c08a511e062a0a741ce4b1d021a544e74e818252085c7478e891d063a04745849900c20bbc0768c9aa3e30cfc8f8521995e2342457652138d82195a902c479082a124a781c55d042e0f4478150358d0240d28f8c08f08f20eec20e841b0d5247c2901cd09240648145aa8d11135948166a28d01136d480e5818d8b15f147de3638590a3e3195c357867f0ca21a3425451c58542195c36391c52156342453a90f714fd47165368a79150643de25c90f6a373342453f51a98d9244561a18656a1d7129490c408f811e312605081e31ad211ac23681b50362028462482e921d60cf46db50d1a1d60c2c86891018402078a875c023019a0afa624c2351891434615f80d7046a0d041744c4984c23122457c681115d023e0478d649e17183c35c4edd879a2b521edcd0907b532f619d82e898930afc066802c982714e42c54add986626324c5ca9721e62a2a4b8cd091e0e2eaa3bdc12909b90f6e2fc860f1519023e150819f011e164436586c70d86228c1ed897123223b743bd49718542262c1318add05d20c044b882be95bb121c2e2498b9892262c7ec8cbc931733a456e43db85420f6c7858f070542262a451c2b3037e11ac2c886c70d8611b460982a100c6228c6848f07114e3db621f84609147018c45f88a3087e22e6290845e914722e47ec88a29dbb04a42fd865b06dd304e88a802d01322abe22084929483276c0948b7093173f9c52047c18c2a1aea1d9c3432431023e0cf82a11316023c1a283b31dba46e467485fb1eda2aba1d9c2a114762a0c2fd865b07650d16236834518261fdc3e088591fa704a488f4c13856606fc016888d889a124a1a2c2b3037e11ac23682a11fa6223488a802d068a422c5ac89c30252304a1a2c3450926015c1744c139826429e1218372a11734247838b949fbf2e4c5d08fd9173d3f4e150916e9f6b34242fd8b55137e3db632d9126911b2254684888c9dbb33a4565408f93160b4c0474daf8b2a17ea6b6c66d0b79359e09483729a63085c67fc3cd07ed32f66748ad097bf098c2e24bb79a123c1c5b147c38a1643ca2d5c69315310b4e2a8819f08da1a9c15084930f862f7c2d58cbd176e19b416991a9054232fe5378f0714d932f60cf82a1215644046848ce9156116ae3e18bdf08d6124c2a8846d0d4e16ac65e8bb685a732fc32882d30b7d32fe325830d211532f63368c6984c616fa623c6590bf52ede35790eb057e0334180802d05d2044462345ab8aa21a9c5db85ab197a3f4a5e9c215123516ae5db8bdf22121abc87585ab057e0c046348bd30d9932f619f8c6985d208d415f8c0d861a19425dbcbb70d9233640cf8c0c989333a456f4193832e116c0c94c0d88420a8460688330ef5303628484fe976f0a843648fb48f87124c23682a1037e0acc6248493087e1f0a419c12909c11f0e15983b9037e124c0cf846d054211045db802d18d220cc6068c3b0f8634243e44c6988420a84032806318d2100474281930f4e34243cf4c698806018c1cf84650f1a14242704c49887e110401688671a12217a61dc129184f085c0eb4c0d8ffa342440248339066342441d4bd38d823c242f1408f9eda2f4c5ef808e980f086c4644bf9861a193a5f6c079032916ae87482bf0b56033433f811100592f7e00e801b057e03440e04bd3818e031415f80270381023e3538d31011d2ede0828156931f085c58e4971847e16fa047c46b1316124c7b6846d0d4e11ec047477b931e3f7a1edcedd14a1023e210819f0542))))) (q (q (q (ReplayFast.packedGroup 6 0x1e24747807d136d1e264c588068d3347dc169434591463592169cf1905a60d143c486e505623c54560869908d23c4a3c4c2d305421f0a3c3c4a523710d161698345011e01f403d82a11e0611e420a849305aa4714901889710fe43c4434434585a60a848d487c30d8a490a169c2b30d5211b46b281bf068a1a0c35a82d305ae121c04f90950b850b4e1698d64868b35940df846d05661aa404782a10f0e00b404f87890d6a0b4e16983448f1301ec5f288971f6a45ba3c3c7871a121e2294ac2170426250a949c61309ce13a420a813900594a462ae86bc97a72f4c4cc528f81a60fb246bc21711ad26de84589b6a5171a545cb485f820a053a105c0d302cd023e047820b0142217c945528d81424a2e4aa92750392078a93ac02700520afc06a847892ab03440698954a1a3045c40e4ad18052007c0aa4ab181420d0c36490eb21a2102242fc20b011e217c741886590ca2b4405082a1156217ec32d908b033e49d2944c3c70715494e1a9837090cb2194929928924a22d82944cfd916d9494e9288ad110ca0acc5609289251649f49298fd9129d4a2e93e925312b54a264328b7f1fb22e2a929d057027a04c4929802c9d070acc72b4ac1804a3a0a432c2b30d5221945608b6f115e49b45788e8916b149b634086c30d6949968788ba090fb132c0164865969e2e3434086b50d862ddc43e926508422192932c4e124c3045c82b5233862e0fea43ec87d0a1a24f4919923f02c2132c01684412379217e047820b05660a8472b926524da26e493c9285250e217c56e8b5490bf1a5442f8511125e48cc93091bca50f0a846845285a4ca492c8788d090d2a142494186c70b154a0e5c8850925031a3493fc4fd0cf2483a93ec123217149e6354903524f234245b25279a4ca1aa4684903521e22b745cb49b9a4ca0acc72b82a124f226e46848b4a937326e41508d0924f736945b952798d5240d493bcd09170549b6047820b24ca02841598ad124da49bc93b8add16b149de6c58ed9033e197493ac1e524e7045c1b7526fa4ca2b749375271833e3402937d26f21e21a5444a85090a1e251c8de84ff24c310542209260a4df12e435490351db22e82936d2650d5240d45a78b8d1b4a26e45bb526b867e0ba2934c6cb0b214996252847924a710548de4ad195a2494621f91bca49f06bc0f14e57814246f421c8e571d07033c23c4e578872113401681b303c52b461508ad121552b76363864c95af43c453f4ad1854226dc560c4b9014234040cf81e5022e137c51ec421237926e636391b8936f29e46848a748417023c10582a1147a26dc4dc8ac11d662b42569c68d09f92b466848f0716c6273472b8ad295830a847598ab19a123c1c5c049b9841628f415089b9156226341ec8adc95630a845584abd8a462ad634584fc95632b4455a84b90252137487885090b1a2b2a4dcc08f041626e451e49b785423acc5608d09136e2af45588ad113592af67598ac1054234244db90f322122af492585e313912af61508d090252395c25c90f1158e1b1c741858a936f2d2c4db924115792b0615089b915822ad44d88ad1834633a2560ceb3137243cc8848ac115a2272c4ec86930bd2178c4e84ad19cae2b7c56886930bd2178c56b4ac18d8243cc32649b9958226e45a7924182522072879c4a5061a2552845d24f0bf528f6047820b147a3ace74082bf01aa11e46b9c41d1ae52fe61808bf89d0308fc11a85be947b0a848558e811a123acc51e8a75034625f2740ca3f14f2260472bc1a31a01255615f802b08f10f6e532925314d9082e158820b24820f6c15089551cae3a0478390c724ae2d9a740cf0716dd395e78a82a116da492c9288b68997f149427e4955997e0ac4105808f24820f6c78a82a11cae422c7838e8124ae1a5428790c7199a2552740d25121e612e474084dd0252270c4e8925d8aba4682740c50b1d0143ce5bb8b850a1617ac348508b8d0643cc845925724b949860b0802ca4bb1a54287924b199a255a845d2572116492c8788b9aa1e71aa492e8b9f0dea43ca72bc2a11cae3c1c92acfd313b149462d0920ea40b0f1c35d4e579766492c92b8bb0997f082c1508cbf0542082c920808f1cae48149288f0724a9495e21f9160a4ab1a542878ccd120549467839257150948161508e5724aa1a542878ccd12013f7e0ff810b03853f466d289c09d07142426e4d73882a16f25dbcda514d90f6e920820b0562023c15087c307b61b2c6b989719e0e49444b892611a122edc5c0812921723f444a84d738f8643cc9028fdf24ca3f646b98b7f1d0642e4338894f0a4a13fc0b1816107da070c1df4e8396fe42e44a7852509fe13f40b18e82a4cb2e344ec84b902521374284858ca40b2a647ec8a8aa1e72a5c5b68b8b240a2ecc85c895b1fa3149427f816302c2327c0e183bf0cfa19c427e43db85421aa47e886b50cc20f6c4c58e8f9e0e0a845db82a124c204a46848e8f216e2e0278ac4a50c65262e9348fd124ca262c78a89cb0bda3a3c3484f159fa204a478a8e8f21e5262e5c689d9097204a44c552659716481478ac4b913173a3c26e43db9fa20f6c54c8e8f13151f0e9328f150f8649a65b68fdf96de3f645b047c39fbe497493489d90f86272a934c12924ce142c85b90f3a1e62dfa933d0f1171949961ed8a9915162a5c54187c314d9498e6848da5139d) (q (ReplayFast.packedGroup 6 0x342492585f916be357e30585e2914713244514b9984963fda558c1b722f2199c2aa49b79b4a26fa403c12b1bde1a64024900d0542477440389b7156227645a28ba9036e07942128555022e12dc26f4ab19a1217ec2fc89cf0b2a166c30581b71abe2e9a4dbc807025647746f78699201a0a845588d691732272c4db8e2d1d0627425ccc2a123ba498c5cc4ab195624a5e6b48980a47712dc26e4ab18bf217ec684860b0b2a25f455881b71abf17943378554900f04ac6af8def0d320a847e98806a3bb1b048d4847300562fe65fc82b8a3531b0441d4807900e431468485f90bf62ac43058595246d3ed61258085059d357e0958def0d3236940e58d5f17331a5428482a10d5235942a88fb509fa198434686b50d8e2e4c7168b989f6b3ed436386b50cc213f26afc2a11b4a403435490c51a1217e42fd8a7f1562182c2ca86c71abe17926f7c027005237ba862c9eb1516298421287c9810a120a34cceef1ae611cc7408ff4809f013c052412b8d5240d409542d386a635b2095d1dd05a61f240959299252e46a4862869916dd431616987c923ba04ac8d49299252e431434c89b4a18b0b4c3e491dd025646a494c92a125462bd4862923b16b94a8e3e49299252e1a6634c8694a4df0c5c32750c5842e49bc1fd8351062e43141b652a1948e4a7c53390950cc219943418a6920ca182c30e85db14d54a7e10b9156a53b0cfc171529b90ca2a6234cc5090d31477616987c9025646a494c91dd247742549248669037a1ed28eec12b2352477234cc69909fa0fb491d51dda51a477294cc0c701aa0ccc23982e5003e029294bc67d0aa20f0a946c33f0f854a1630e91e0a4df085c1e183bd033e0f1c68883f901020c5c17251dd82560b4c3e4926f23ba2e4c4e18b37150649e62128c48a3bb49e45cb91dd167149e693c89bf0d2a14247168e31138149e693c812906e60dbc121835105ce0f0c040819f1a8949e653f91dd14b549be16987c924de36945d48a99168a276458d8129084a11fc270857b233549be09582d30f92369493789cf23ba26a2937d26f16224774573526f842e49bc0948c2703ba067c04083c105ca0f1c92a526f951e298c8eec4250906477485f5255862e0fe28eec243238b020417350c584860b8a52fca5d14be31a630e906490cf1c54284907490c700a48ee483b894a19321a2cdaf0b8504ae16982b3107604ac1a282a11d664314431886723b9218e925886323b904ae360812a868b20ec16987c918d2471492a83450255490e1e383f4868b0b4c41d8c69068a4712901cda5138547768ac85bd0b8a1074137802c9adb090c1b6434585661b2434190951d661f246b2819f0aa20d1434a850922b235b427e51c595321a0c84a8864a3730a7c8c8ccdf05d145be0cf8d64a18b16842df85bd04de10547fa8472a12b1b1c8bc4c6998d220ea789c4a50ca531a615085fb0b2a31a2759c4d1037e1552747c6c90cad3a0e2848e3189922b4a5f2c08105d12ac6545924b151120ee15084c91076228c6848ab1247e2dba558c6950d2614242f484fd0d1a2d9a451cb6124962d7c2fd85f90d1a165430584fd246e142434a8b649077132441d82a105a61f244518d091562142427e86610d1645e43638be5084a31244ec850b138531260948c3ba062137a5f2cb450a162cda558d23f136d26e621284e0936f34244db842509c204a434a89d8936f1a545a248a3899220ec15082d30f92228c28484fd0cc21a2c34691790d8e26dc5d4850b172526de9258ba7131736945c848a3a47e228c4b8c6951751228e2fd865909b6137421081290f76228c452c52508b9228e93189be90771aa481a91f70542201c855883b10cb3694541483b8bf217ec684860b0b2a166c9078a88902b19f41df4807951e342454c47ff88ba012c23247c9836e155492484d108360acc2398ff50136078a3e1c26305c51a663e4869885bf0b4c16f80d308f2106c04787c30f93080410291dd07851f0e069847908361a661de83c10ce207fc28342df811e0b4c16f869907822aec1f683330ca11a6604782d305be070c014836508f243141de42df8d521b241a182e305ca43ac16f84790cd200a41e183bd0402070a169c08f249206f48d482d3019a1a643dac3ed07791a6692480650aa247721a2c7c9107630ec44a42d3811e11ac92481bd037e11b46b082e305ca027c129802c811f0b4c1a2808f1d063aca047c34505a64a34047834510ca0b4a047c34505a60284047807d00f61a64879895524ea2ac41f581c90f1338ac71986b71c611a661a282d3011e0a841598699137249e4942928710c11a6643f926f10d10d1662482d385a61a6475983448d330d14353808f05a61a6403e82a10f121ed43418db88f131a6403e82a10f121ed63e187b50ff246423dac07d19d21ed23c4c6831aee1e243ff8e5910291ffe3fc8e590f691fe603e807b1a891e263d987f91a261fba1a2c08f0d3201f403d82a1068a34244308d450f891a6603e807b100e1f2c6a28868868b34243ff42d38d320b4c1a2808f00fa0a843c488a321162152451c2a1011e0b4c35483450d061ad436387890f8601f403d8d4521161efa3e1cf0710151e2603e887f1a0221a234cc2d3068a1aa493682b1011e0a8434c87c30d521bd433387888f8725c445d88a51fb223023c4c6a924da0a8437a86cb0cc2) (ReplayFast.packedGroup 6 0x3612718c50914122834832861d1c62282a151c47b0c720a8c1fcc69516dd0a8e92a80b50d2a2d944378b5d1a12419410b85850546187c2c485610d6e326c18e83f8a4ab1a54508521394da29a4533821720ca18745358e830c16161435b92550ca144ee10b83faa25b44b432b4f6da276195a432c8650256046c4e8c43f13a216f42e281b7182719ec3bb4c07848616fa3bcc52b0ef12ac628487788e2b14ac38a49d1887e124c84f8f6c936f124c84f846690cb21944db89d10d8e2ac43638c072426304c4ec52138d8e0be2603c6c70b16148c4e749d1936e219408d812b180e484c954929b15622742954d2132582484c23592a90f9e267c955c6c92382199c83285550c164ad2909c6a924262ac481a86c91621484e4cc92b3139d301e4db8865023604ac60392131ad227464c0896d13b2092c36089d108423224901c493062e02041684c07936e219409592032582301c5cc92aa980f26144bd86c120ca182c30e897f0d12193c34f8317074a301c1fd52039ad2480a95fc3c70d79480e4be89bf0f8a0d4c1e8915723c20e341b783f50436188430f80f921ad26de43289b72586480a94bc3491911480e6b49202936f4a5c432812b258626dc95f92c1a50e493295fc6950a162e644b449b79ad226da94bc865252e219495f92c125871b1c3f852c18b3217ec150924d1b4a25ea95fcd6912f94af61258d66a5371b243608b1aa4271aa481a8ba890cb04ac08d8fd310c9426e1b9836f0cba137c2d8869290cb426c4328a9922271a04360917890cb1a3c909869522262192909c6c72535426e84d82f924254ad60de83390c9d4ace34091c0a427484c23587fd149a470433386690aaa06f419c864f0c1617e483486baa427049c8f0509b8d8e1b24360909b1496369452a42ab86960aaa84dd2131a1241941509249033e154484d89ef150e0f4494c509b87a2426c34a850915a5426e84d92990c3a2a0294cc2171a220b141fc5213951e45ee6d28a7ea27f2e645b04def97322842640c24b190122be26a836e8d33182c2fa411b8d32493408d88af12ee26c43fd89af1bde26b46b98473094a47726f7c9b10ff626bc832860b0bc609d43e392ad132522be08d812b115e283459380851bde35cc23984a50e524aec5b74def8256046c4578a0d164e02145368b6104960b44241831708424adc9098b6e915f046c34c812b115e35cc23984a523ba44fc3fd8b25010a1f1c41d8aef0d8e49246f78b56a27f1fec50548af823604ac94c92b5227e22bc152c2a520c922be35488af16c944fe3fd92bd2566092c832860b22f6021489f517b964a2ca491b91a922f54ace5b28b5f15da46a495952bd94124aa450852b594d24aa45385299a5324ad4591cb23010a4aee24192b988424ade34a850908b92c8e5cc8b22a56b1fec5048a0b20ca182c2f192af0f8e27d2957c275255b0d4c80352a1a0ca0b4430583170ca14a664f08a5714d2021459dd0650c1618745358483084219442f1828908c1046e34c924d0256046c94c8b3b134e25b47e889cb1ae611cc252872913b220ec36392029fa3092c2128fd113b227462db86590b2e136c4e885090e293f462dc85e90b6e274432c8e8309b52cee34c924d02362cec6b98473094a47743948fd10ff627527e8c83b0d8e1fec7e84b3b82561a64926811b25324a8494c92ad255e2cec40389cf0ff648d44e44b3b93462cec2cc824b22ce4832957d2af100e26644e787fb23522724959c4730d1210742ed92b18c164782957c9a9134646a483287fb08e6182c4d2841d246d4ab64b592ab92de4aa636082f8a543493495092a7a54a201c3fd86951d062722952c9a32547092c8e9869509b242fa950d24d12d61a5428582f90d8e25a294cc96113024a646b98473094a47743fd897ea53326044ba897d100f10946848483058e489a08dc12b02363f4c403526f8d821b92403c9eb218a35cc23984a50e52201c54c52638ff628c28eed1cb0bc60a04328411b9fa6046a59dc7fb23a6219e59f886716752cd63f881291b4a0dcc1258b348fe3444c34a411b8d3204ac08d8d7308e61fc434191c1107646a43638a6313de29549248a87010a37ba3f8c7f1100f1a0c35486b50d8e201c0428483084216f42e2917d048644fe89f8650900f369452d47f18d061fc23fdc59b0c3a17d23f8c6a90d6a1b1c6d289e485f34194093c60b0c99046e08d812b0d52049c832860b05f21094241808513de1ca6360864c85f3298c52f86c10d12178c34f82870c9d049e81a8a8e8107020c684411b8d3204ac1d4880705f21b248bc92490cd2067c1de83c7023619943308083024d0a9630587c6824f297c832860b0bb5046e03f8a5d13ce1fec15182a5010a1af40ec81db0906120435d81f101d6049c08d84230936420a17cc807075247743f88083884a419417c8483244e0214041822f0e5241fa3f8d1dd100e01fc4ef8a4505464194305861f0c9a1fc431c86c72492296c0cf850b042e16142c485611a22038464d51dd949a29744f3808522de3ed668891f714fd37be0cf8d10900f369468485f914ba279c53f860b010a1b1c93782cc8d3304ac6f78699100e3ed48ee8d69136147761508d09009226b4855c1b703c53ed6403812b1bde1a6415090ab1f6a403415091dca15704ac1508def0d32201c8554fb5941a2c9c7da8b60a3bb))) (q (ReplayFast.packedGroup 6 0x23c5a58aed1d122d524b2cb531d122d72431cc6916991e1e3008a08854717f4151471788361c5a056c6010f0d023e8fb8083011e17fc23b8475094a218c30080d500560ae400f84150052034c05689df016a117429f815503cd218e041808f0bfe11dc20a88630106023c30085fd0bfe11dc20a8abd12ca272c52b896b21e2201c59c4a579666201c50e49cb939612e44e8c5992419272e6d28b2b100e284a4d6c3ed077a268e33885da92cb4adc4b2408fa226023a38bd2010a5613f2047d1f7011e020c52b89ad1ae611dc4d192650e2e1a524d6c9ad1346272c8788ba114462744125869509b229de802836c93472e346d28b7690c7218c87892b71741218e95b8b8c811f444c047483b9ae646a423c408fa3ee023a093c80714c5023e0418127011e35cc23c84a50f8e35cc23c84a523ba034c06a89a31b4a29dc3fd8b748e2f142416fc43f08b90a9630e86b8811f049c0418ac1011e11dc0158862811f0b7c0418e57011e028412d82e6824f049c041883b15ae0a944b28599248e1b24832860b0c3a40445c491c10cc2176a152c2a5075249ec25c927d21e234043fd871717221a341a9865f071e165413a85e095af1b2417c8ad714e920ee52b808316462cd441d8b2721e22c22593cb2721e24a8c4fc4b27a1e22c0a41dc4b9164e20ec4b24b27897243c4605859921362c9c34a4c0b8d2a1fec95892829677459c32f4b35966a28745cc8964966b49ec2cc909b0d2a1354593c65f06d713641b590be96472c8c25c90f114fe20ee2cc85fb0cbe0a841a8883a964729cc6d28a7c957b2af425c8b2321e227944038a5a96473b6453f4abd94ea296440389e294ef34040cf8a5f87da0d3252ec3510779295e0418a091e0611d2504c2df011e0cfc8ad49cba1e22a0a093c12701063f4c4e549d1a3a628648788a22939729e487891f7150526c623b8415256d26b65bf90f1172507460e88482934f067c1e049a585720ef24d1c7fb173a25d68788b8892d728748788a2692cb2e5c8788b82824f3f4c09348a38a121192126c6610cca176a093c1270d920be4126483ba4e20f0a38ac35107850a8e6b9883b08f1049e0e58083049a0a8c16f8d0920ca182c09388cd0e2a2924878864d0d8e292a38ac64d0d8e228c38a48cd8ce219ec2ed48a385420f0c1de819f078e340494c8a728e2b278c87889e4824f41943fd8a7721e22a0436381268547072c23a847701aa034c0148d09054202d60e180b4849b020c1268d7308f2129441d91dd0d8e1fec53b90f1150109360e58a75097243c453f86c70b16142429287bb09b902d61f683c08107020c05a85ff0bfa18043588d69049a0a8c59389b1141a02145b0824b059e0b4415083172492067c0ed90fd23ee2d646888d3915e10a8e12680b51ad2020c15185fd135a18045cc896687f3182c32842a38e2a093405a86011ad2020c2fe86b107f22e642fe86011422342483282a30542182c91b85e30cf609d434fc3bd06a64a221fcca0916ca1fec5af86890d3e0fe457683a310cf1eec88f43f987f2228c161873e8e2b093404180b50bfe17f4591871490bb021495047158c0217f42ff871520ca0a8c30585e3255e277c4fa471596462822126c0b50c0217fc6b4808313c2295c4bb80850bfa29a453685ff1676295a041c0b50bfe17f43008d69010609344e5898112da3f444d3424d8bfe17f43008fd32189020e1268715100e02d42fe85ff1ad22174041824d0d621fec4e492a7139e1a2434f835306de0e943dd485d8e2a020c12680b50c0217fc6b480ad00022172432c7350eb5217604281291d6635140cf848103ba155492481eb01d6106c150900d1dde11cc92582cd059e055c24a91bb1c151c561268083016a35a442e85fd0bfe268c12583731346048c4668865254a1c544d4486598d2269242ec083049a02d42ff85fd0d624af409487fb166a219a126c08310ba21944b283a9084a41946848621244e120c23f824d20fe0384605496590ba219493c808290cb02d430085ff1ad2020c7e9896490bb02d43008d69010617f47e9896a810702d430085ff1ad217f4041885d10ca201c42e85ff12ea27448328a458c16277e1a4865093a317fc0008a4520ca34241e8860b0c42187c15092490bc6067c2a882752532296c4be8abd14c525f61e88695200e0fd48ab83910a1e0d6c86b486594ba25f40428865257648d45474865949a47843058fb5033e178c806924890bb2194403885c90cb17fc2fe8a5e90bb17f43fd8a88810735a405a8601075217f42ff896113ce020c4ef412b8696195a08dc50b150102d608d812b13a21aa481a8865016a35a44d689b50d2617a44d78e830d2902d608d80b5025627421fcc36d0cb60d442fd85f50542182c1de865107a70f1c81540b590ca1aa405a90350d8e162c28483f90d2a0be45b240b58d5240d405a42a3941231a450540b58256046c43280b505460f4c42e913e936f0d24202485d90ba092c83290bf0c161084901865090bb2bb43f9c6c9252d0f4e5048a0d054a27d2151c12b0236219405a846b0fe629b453492ab148d02d690980b5253e2d6205ac2a31c6214240e580b507a62d9412590bf084226da1e9c5090d261fec31c925507ee0fec1e983d5062e0c74328860b20ca1ae442e8b550bde157c3b2c76521b949561098217125a2d5412590bf0842) (q (ReplayFast.packedGroup 6 0x1c1438586cf0e6a10443fd87690bdd12fe4298b4f2296197c25f8b4c90eb21d45bb929b16920d4c34a836f06da1354121914b0cbe2dd425fc595097d07de43d8c4703ed1c562cd924b0cbe0a8438a5245a59a1a342f084fd201a491296ec67d09f912fe2e0868d097d4b6e2fe91caa5b3156c35c4c4786a60dbc42dc11724e207820d3cff7007e0d4c906859f034d215e2fe85c483ef07dc94d8ed90aba0d4c34a86bd06de142428883d1022e24cc57880790b3b0e7c0ce44bf888e10d42f0827b252d092610d83fa83ef4a6c0e585ad0752216c42b8a0716b22c841a9836f06da092412281a70cb212f425f85fb0d9e0b1c3a5842d0905069e2a2865f0a9607dc2ce80fb034d1b5e23f84830af60b1c6238544834f069c38c86d6a5af3b645b752d5a58a152c5bd52d3a59a1ddc2df52d184d217128cac5a50b464a5a593c439164d08de96686030b7a16fc21c8237252d2c9e8ca8b27252d21ee30192d1259a21ea968c603111a4aae955887a911b180c04e888ca1d743ac5b652cf86a60e2a955c1b3035e06dc2d285a31fea4aac94b52cd8cf616947da52cb877e0f041b192a2a59303341f652c782aa0782962cb7b09722d72961c06300ce0a72960c39f02a93a0674092a2a5774a0c1de42418046090415a80d6a5474a8c94b52b98fee4a5a95ac55d14f14ace2cd860d0bed4abe2f085db04fa18ca955c57723cd4aa653d8ed9152d4a9e0318460a54b17842ed841f04fa3c52951c0cd0571101e203828d08114a862a58a72a537110c7345299a5060efa94bd283005a4a260d98fb4a5070d8c1b2802c841711d41058506a4ff0074053527b86020ae293bcb9f144642cc5835265882a11ca931c6830d520d8c2d2867ea0d7166c30e906b0d75269e15089a6a4af142427752558c1e17e444985f505420f1c32c83c1033e152a90fcd6d0b81304e2de8c130b89297652e836ca4273c1c901c2a1077a48061e38892a14f045c85351dd81a208241a651a98c06495a8bbc6830c0645e276cc55d1b163b640cf86590bf61af4504c2a11411445e1b882cf0102445a8bac11703c11cc629f8730993f0efc1e1830b193d459e5cc8a22a27f0c7c89d51378c2a444e18f8646a1fb16842e050eb969e49745b350cb8d5200b41b1921e9c630b241b949cb882a11da4b5c24b2195259630185bc810702d44b589cb12ca11dc20a80831c622a64862c53308b925ae4e58965010611dc20a841b06a625ac1b741d7842a075a802c5ff20693a0e300917890c71a3490f40b59d06020c05a900508ee106c43150058d821a147e8c5ff22f13a0e04184c310c602d2634c4c322ed2ad612590be90c7147455a40b5a3ee272c4b28477083a11d42528e31016a1fec9078a94816b272c718896508ee105420e841b08ea12940419005016a218c2768fd118d20a849078d090bf6166c5d34c698c020cfc06980d507da0b940ef83c0816b272c4b28475094a401443184770052034c06a8e31016a0a848628d0924ee2e5c741855d18d143164e5896508ea1294802886301a611dc01480d50c02105420e841b0106170c12184ed022e45d4741500593962594718808308ee106c3298475083a1294802920f202216643c38f0324c626b612589aca00b483c802507f87a22c02815cb99143940463fd8b88a00b1fec5d350038a364a4a7e8c6010b7929d653a8a4d1d1229fa4d1c9a31f6b0f0c80183be9f5b1a147d2c5ff238138c64e589651c613c0e32e8ed89c6311dc20a841b1c62020a777ce5707813a0e05a8e57854217ea718cd5509cd31a632c854498170d4c4d6c371135a16da59ac117223d2cae2d28b2784ae16fa591c5a504b616fa56bc4ed084242fa55ec0851a21277e346867e9397020c261900b1d66146c2738fed00aa40640a749ad884225ae08b84ec92cb31ac041483b8a3e254a3c3c7fb17390ece2528650854703a48dd40ada23e1a5408b850909d1023e261805700a613b2041c083011e02b41d985ff0f0e0a8c41d8b6e8547020c1d985ff0f0e35cc23c89ad011e02b404183b30f0e25ac5b385ff1ae611e425280d301aa2d3c57882a30d8e2d642ae83ed07a21a4c7d285c91f591e1e1d985ff22261e1a3f8cb9914191e1e04780ad16c21e1c5368b6f141a092c1b6865b257216da3c3c7870767020c23b83b30ca717f46b943b3811e02b41d98a0d227e29b21d9c083011e02b423b841508ea129430083b315e24adc5b786c10ca60c5c39f40ad815a17fc88987f0815b020c4b280ac8e5317f439440ad810611d406a87f101a611dc1f6802b015a0ae41de86710e2d02b636080ac935b0d2487547f18fe21fcc4d649b18d9244da4d6c7f10106259623a84a513bd218e30083b28fe3023c04187f110c626b44b58964935b17f423a84a523ba25963fd8aee90c7020c3f888630d8e0a8a431c0830fe2218c4b2896b8bfa16848ee85bd094a10e423c4965811e020c3fd8b571d122d32431c5fd1ae611da3f8c7f10106218c363808f12d6259423a847701aa034c252841d1a124194150861d135a2daa4b5c8630d8e020c3f889b112cb17fc17c47f190c61b1c04787f116c9218e047808312d616644318af50ff62bbc2fa860b1395218e4b2886320ca182c34a85090ca2178c144846494af067c504c3c70781272e34686950a1249fa431c8631c5a3a245ab496b8106) (ReplayFast.packedGroup 6 0x5520fbcb1909562b9201fc03f036e07dc3b283a303ee00fc3b281b7253635a48ee82371a1a19f433883650ab2128c239801f03c20554295850303021a8a11bd29b1ad21d940db92cd0d061aa434580b9099215cc33f855906ca0c820fbc237007e0d740db922f07860c2c0fb8d6923ba0fb211bc03f036e0d747da8023105907de0db86a907c6458c0648dd705fe33c2097d0b9123100fe11b812f0d1e00fc38581f7112a1fec8df88908e1708dc097868f007e0d743858b7716f2104481c8af68e1708dc94d812f0d1e00fc1ae870b16b2214e34a850f07b6251a385c237025e1a3c01f835d25361c2c9098b5a8e1708dc097868f007e1c2c1ae92128e1712e42a286950ab634046098509033e491211bc12f0d1e00fc11b843f0c061c2c11b9177025e1a3c01f835d20721b3211bc12f0d1e00fc94d823706ba369481c8b4e846f4a6c097868f007e0d741ee823703ee008c01292a30d420f1c9488da510a508de94d812f0d1e00fc11b887b06ba183c6d28a05163e12ac889903915d121ee6d28b50846f4a6c11b812e87b70e6482142379b4a15747858236825f04bc1ed887b15062e8444a81f7235a22be5938b0690f721ec1ed88af007e22fc0fb83db115e22fc01f835d07ba46545c6855d25362dbc5a28bb30956278c58d839512ba14342c149e3968a2ecc2558a352226182c30a920f175d22be09788af256a46b40978423a33629421edc12f07b6108c53988af16f5108e43d83db084600fc5998a1d110e278c0fb8b8e93c70d7430784ab222640e45804423825e22bc52c842324de29ea211c60f095646b44f1911314910f6e1ed8423007e226c0fb835d24262e8a211d29b025e22bc53384b908450e561ca90428e17123456081f687b74a6c1ed803f21e221c464b81f716e10f6e097929b115e1c2c93783da8e17285c338867b192e4aa481391b30a121c2a50bd21324de4aa2457c35d142d07de1ae83dd232a17f40fb91b3115e16fa57dc4a308e9285e1cd8d40915f06cc894485584ce17023edc7db21ed20b61ae860325a606cc1ee91950b7a16fc21c825c8fb7067c1e3922e8e0f1c1c3aa47878eee0dea394c55d033e408a25fc02d254603341f686a087bb051c1388380864311cc00f92c685470e846bf412f86d221548d6812e846f3b645a8412f8eca04bc0db8d69233e08dc457412f85461d9459887db025e171c3c3868f0b5a3b64394860f1ac647844fb8ae3105a3c2c25586bb0ac2157c321864707ba0c8425f47299436220c5c28afe825f1f6c59882a30eca1ca476c812f0cfa285c152855b247d285e5c38afb0823183c8f0412f825e10448358b87110a285a394c603111a1ca40d7843f1b4616f4740867b232a4b241de4b8586a63fdc8f0919b200e455c12286210c3e15848e44b3185461d9494d8b310b4244dc5a790f715fa4ac490747878eca1a242d08603111a1e1a598d26f25362e148758b31226f067c5974b858c06223495587298c061ca2598d0f716622e2c5c28afd143212ac89b4b4f969e3a245784d0d878634341df521f863e1912822c4470b810a8e151876524c64b3416985be98271fec5cd4b4d8ab6466a3edd26f0ec91ca660982370872032c06683ed25950e8e8cf82378c06304c226823685471d9494d81b705461f6c90f86c5033e34041a983a30e522de43078b4c8e531b143948b4da08a1aea1d1c3a306de048c49c47298c161ca23edc6c516b20d4c3ed912b128d0a8e0db819f0eca4a6c5a682a3243d498e35886e48547340443b8af706a60f448f08ff72336455c80390ef07ea187c0f882a2a43f2d2492a926f16b52d36583926f164f0f4493b4787964e45823b2c03f10f61e1c42a8b4d15361d9454c4c47873e40425a6cb4d253600fc43d878710aa35a42ad8c46a2eb0b742054c479b4a311a808c6b1081522be8ee88ae988f29b47858a6e969b21ec01f878710aa2a143b28a82965f0d4c42847658eca35a2457d163018e297a442c31f0956183c3234787836e1e1a43ac4a308e5215601f8d690ab606dc35e83c7077e0d44428d17506dd1e1e96685fd23664b4c22384350cfa0d8c1b28ff508e615623b2c55b1e1517c615085f6807f00fc2f88a7d14e64a6c38acda514c917c601f85f115323b64543470b884246da2f8c03f253617c476c8bb68be34a6c53384b9150615142ad92a1033e1c5434a8a810a124912211ca830fee4a8492a819f150a07de2fe92d318260d8c1b29158807f21ec01f81f708462cca2cfc8af2295108e5bd929b16a6108c2848353115e2e348a5865f1712165434685e1241e403430586bb0d720f1c2ad92dd0779108e4438b8d0d061aa421184b70b3e1684346867f24c61784907836522b20c448f785c10c6609a49528ff48b3f40445c6442386a6222444285ad09b613748a5865f0842109c211811d1712167c8f786d3171e1dd4255860f0be2190a25fc7650be10ad613d85e083ef07dc25f82b50a1212e4878929b25aa15140cf87870ab6491215acba1117e43dc2ae819f259a0d4c35e83c7069a0efc1e082b506ca456490f44bf83ee46dc21084bf21e249543c391ef174512fe9338ba083ef4a6c96b8b5c807f21ec0fb88751b4a00fa208d06b15f504be8358b2e807f4a6c43a8b1f140a214442a8b4f039616b41a98fd50d260dbc1b6803f0486091425f80fd025e)))) (q (q (ReplayFast.packedGroup 6 0x2dce0db83c30eee3ed48068a23836e0f0c11f802b077e0f8c6b484c90ae615641208a19812e11ca093c73b072e0d6c511866906a219f450681a71532166409390c914f9049e0d38a991b3a156c50c812696770e7c6bf4a23872e0d6c0d38a2316761ca45c64b3b8b322dcc125835316760dc25b9c1a714fa1ca6394855d14b34afc1df4a23836e0efc1e38a231532092c52c4a23836e4a1c1e14a199f4a3c2c54d473b834e288c39d81a706b622140d3839706b6288c50c819f21ee222a50cc1a7072e0d6c5118599111612e42ae8a1894470d6c3ed839d836e19f41b28d9d0ab215cc2ba8a5f019a031c1908ae308e6007c57f435b872e0e741ad8d1f06ba1ddc0cf81a7144634045bd435b834e0e745d08599144e0d741cb8b0916e62dec962906b06b50e462ff849286b722741e8919b23c2197c82e83f507ee1594310835906b60c748c68391179a05ac0b984dc96e70d743edc1b71a1a47746b4439d834e0e5c1ce8a2316e61f6c50e4b73872e0e7451181a716e62e343edc55d0fb61af25b9c397073a0d745b98d1f0e521dda5b9c1a7072e0e74511835d15ee0d7468f82430d0e1aa49138b331f4a2e3c44386870c1e1d942f38c2917122cde26585a713bd2bde1c9837c94470d74511473b943a3a244ff439d834e0e5c1ae839d16360f4439d439d873a4a1c350439d873a0d741e38af70eee067c0d783ed06260c3c87b90ef0bc62e2257bc35d0702045c09f8af707ee1af410d8b1f8aba250257bc92322162c021cec35d036e48bc1e183c70542342439d4397834e28441cb839c94b306dc1a991170d7a0a842ad9248872f069c5ae839716a6296452dc19f1b1529662ae92bf245d0e5e1ae8397144706dc3bb9000872f069c5ae8397143f37bc538439795ea0e5c7448b52872f0d740db922f078e0e5a3d8c38b07ea09d43d84a01a22212b248bc3db127104be1ae8381022e04fc09748af8bda1d92445d02b14f922165cc8a988ecb443432282c3142d1cee58d83f704360f6c4ae473386ba1a1c57283c30cf240342f0469d84620bb439d465587b624521d1c6950a220f6c495439d973229c21cbcaf507ee086c1ed893685ff42fc26c837283ef0d2c32841a7873a07dc01f81a705fe1ccc5aa42ff834e0e5c0db8af707460bfa1cbc39d03ee00fc0d38b9316e612e41cb8a7f06a6452c91a8b90872f0e5c0d3c39d03ee00fc0d38b5514b229fc1a9836f09bf045c4fe41a7873a07dc01f8b93111e222c0e583a9163e2dcc25c8d01033e1d9453f8353034e0dba17fc6810d5206dc3458d69099202e42b9857505fe2b941b2816711090e760fb865514460e745cc8a82873b0e5c32a81f7073a251c583869d166e2c7c5bb84df203e2d6226fc4b9084a46dc26f817922ad1a7632a81f70d524014457465599e2195448b81f7007e280450f90650d3a183c3608a24943f4314210869d0d8242fc1258a7324aa2a12500c68b14b6284c5008a1f140e49548db8a250a12409a52dcb7f100e2e6452d4b7f95fa299a32ad1ad0d5240140fb8b7f19e207dc35490050caa2e64542465599e21aa4345891703ee1a0432a8b190b321044575924714952dfe4fc841114492cb6013928896332e645394afd9732281a48bc6810d5206dc3458d6909922b942b9857505fe0d741b2919f163e1b1405c891695c706dc2368ac125051cce362873294331af432f83c724b107de8d681f6942b067c0f049fd8a3a34aa48bc167110a025c06b83e1078236dc1d08404910b1a2c2398503003e147496343978d160e5c8a0488186ca3ed22c3c053185907de01f8b1f122e07dc2c38e89142a2dfc596888524de2e022c3cb0d1db22be20fbc8811d1207dc4408ed90b0d220658f81f724de220234ec68b0d39269e10d91568b0f49bc58c41f7922e2c7c67881f71d12161a395c55d257e0ef22c3cb1f122e33c40fb872b143107de4fe89a70aba1a2c31c8c9714a207dc12585870b0614245718b4f123d2b8e0bc837293fb2b8c57e8a4913ee092c85f9227084243145744917963e00fc3549005122e27f45878e89170127f648b803f163e27f4744841116fd27f65868c9715f1245e3549005163e245c4408e890d52401476c8b189103286c5c58881173229ea440c8810d161a04354835d07360dec1be906b18522e1c8c184cb174a169c20f491793fa15748cd891693fb245c58f89fd1433104450c4b858a1a048c83a49fd99e2245c58f872b88222e6453c4655898214748628d2b027219540a48437250600b48748503077a1cac35149178d162e1458f891713ee269e64b89fc922f33c458f89170aba358c4d38a51220e247a4d3cb1f19e2245c2ae8d630b32183c4d34da38a4e1a8a4d3c55d0d7e43dc2fb83c7134d358e7858c6b15e1245e48b8a49049631ac5748d4182460dca678c68b0a4e0e6c3514c138a561a2c5a74b858a562d3e1d286a2966310842db4b278c1e285a58fc1b715ee35a426485750ae61564239801f14be031c57fc0a703c52bde0db86810d1613242ac919f08da2b94941809d03c52b9635490e11f692b0609e809d03c91cce1d0873294b30d740a5904a942f16642fb4a0d84960db24f1c12323a5225680e8a0c91234074480487b922e20b6091911e8f0f0a3c230476586ba1ddc1cd87108e1710848d943a386ba0e5c3c3432183c20c2e0f18237809a) (q (ReplayFast.packedGroup 6 0x2c4409383d103ca4a445c14127801a069c01f8b11024e296c1cb412fa0d20fd2006c00d025e0d740a0916715050506006812f06ca0d8c33e814106b2142427484e7029210841ce8ab50fba1fda1cec141025e19f41ac850909d20524273800d06ba0d8c21992b886b31a540d3800d025e0d74543867d0282289c1a8879a828305045cc812f0ce21664006867b0bea1fec30585db144105062cc800d025e0d741a88a67028243245394141801a04bc1ae8127097e299c28788fb0b320e7459d85f50c1e2a12006c12f06ca0d8c33e81a7001a0d643ed850909d2139c0a081490fe2144421987a725051fc645f87f68fb71a543ed800d034e28d41ac812f0cfa2cc23edc00d025e0d740d387158d2a2a621acc00d025e0d7409384bf0a16082e3f88a6c801b04bc1b283630ce219f41ac88590fb6003438a8359041614442858b9911c228142ae88ae8fb704bc1b283630ce219f43ed885304151f6e38a8359025e0d7410585110a16278447b86d71121082e34a8358827b2bec105400d86b204bc1b186710cfa06dc6b485590ae604f400681490d2a14248d39292827b06dc597812f06b20d743ed812f06ca0d741ac81b71ad219a438a832103c204f40f185730cf619c436b87fb073e222c7d286c922ea4702445d2af15251c561ac812f0e2a0d941b186710cfa216634a88538a12469c27484e702921fde219802c8e2b04bc0f283590e2a1fdc532855d0d2a142c5a847f78e2a04bc1a88a0c8fb736944f04715825e07941ae83590e2a1a542858e89148d07961ae81e507390d663ed8359024e04bc1a8867d034e1e6c76c8a1c8fb704bc1ae81a70b321fec54a85f50c1623321acc127025e0d741b183510cfa069c80581b70ab215cc006814906b21e6c3f490028f3716644d64359901e400a0f2c36506c619f480581b70ab215d40f08a5f02920334063802d08da2bfa006c4ed03ca121c006412f86b204bc1a9851b24e634aa399c68d0cfe0e8e2d3921c86d717fc21e848c86b304bc1d19167097e0dac093812f07462bf417f835916763f6451242ff84960bfa1b5c3a3025e049c3ed84bf0b321ccc3cd84b90cbe0dac84d479b86d22c64509473387462bf409742b58b520ad225fc695024d04be1d184bf0fee04bc342888b165a1aa457b8509098234ac273814910c6286225fc12f02960df41c9888b025e052c1c08777035e2cb425f412f874604bc5418b5910a6222a1cac1b7077d04be1d1812f14ce222c57b831d8a12143c80c88fa825f222c1d18b2d0d522bdc097839507260c741bd4359940e143c472412f95ee222c1d18b2d0d5204bc1bd9043063b090c88686870bd20d64287879b063a25121acc68710b22d5c18ecb3710d504be44583a315ee245c09783810a120c661488464825f142408b813f06f229640978693027e045c2a085990bd21ccc25c90b90cbe1e741ac83d122ae0fd482e919b03e20c6418e918d12f91cce5ab868d0e6606bc3eb91c709fe42d42ed491795ee222c1d18b4902d204fc1c08777036e245a5a4ca231692143c49c4af78d2a222a097c12f15d5296647290b9140d28667168a8091d7142468248e382962bda44ac43709d9222e1d181a7150e0e8c0d381271742052c1c0824314310e8e44588e307462e2c288850b176e157452c889511d52ede76c88e2915f3c2c4574b51a33627d252cc24b0d7a0f1c1df836d033e40b2457cb3b141d224659d8a6e8daf183c45743a391160e8c5c585110a16296436b8891176d29664f0901d11b91b5e2cc888b1716144428488e30746296480e84c109ce31ac21088f50dae16da52cc88b1716142c47183a30aba1cac80682a50d72357c53548e3911629645b98b51203a13046168b8b0a12144427388e3127a108455a4c2d874629645b98b51203a23e47ea888a96a329645b9888b17161444285892b16763f645a84b8b8d2a222a4dbc6c9136d29664458a591446299480e8b8b181713045984a65973236945024a5991160e8c5118da514ca407452c4a23836e288c6b44b8b9faa238a52dd00b036e288a52ccfd511f1222e445855d14b62962598c24b16612e068cd89fe96630dcc1b681170cb62cc4276488b824e069c1d1888b16e629f450e8b8d0496166456bc4c11815222e1d181a71116049c2608685034e0f0c6868ae505424774346900b17122e3430e8a16911706dc4454a238aea34321d1ca23024e36941d144bf95ae095413284be95af13146aa84e89447052c4d14a1989822b5a4d1c51b1a5521ae12a8265005919562d385e08747049c1d183950caa3f5449946558746049c32a90010486443232ac6870d5217a42f69001072609541328d7f10d62da459b92968747268c09386950a2219541e892910745268e0db83c30eee3ed48068a230fb50d6e1f68313061e178a093c1a7007e049c5cb8ba906b619f433d83630e521cee5d481b71b3a156c15286b9174e182c4d1435b807e069c0938ba9172e0d6c394ced917050d6e09381a7007e2e5c1ad8b7316210d6e1ad83979d122e0a1adc8ab036e0efc1e18fb5005635a426491dd0ae6156450c909c824f069c0938a2706b62e64543412786b6069c1cb873b024e27bc51a85990e5219f4338867b1702491c50e4b81834e28d40db8d9d0ab61fec51892bf069a0f04186900d0bc92dfe04084828e53069c5b987291439) (ReplayFast.packedGroup 6 0x47323c2c5d10f0a462a811c1711c4e3fe43b88013000642b280fd095001938c671883faa01714a4232500386820cc406b4ff584c6472a7d8c5bd165645627d2c4b91f2f048426e4f77866a100a7b6cf6d0c993d7606880d30c653ca619b844d8c561942098c5fd089a4b4208ad283005a04c40d984cd02293c4e07780a69db3168c21d85bc9d7f17f4754c44f25a13a2e2ec867e9d03154c2ac8cdb0406035a73ed10107d539ee88485dd1bdf18ac15f4de583ce078c08290a29baf01540aa4dd395fa00b26e4c5a51889371e01681b3253136de265841e822b058408a4d638ad235926afce7b1bbe46746e34d1f8542067c1d84d0585860fd2678c2c3186531e63468fb0988b17f42df4c2da31219425dbc209077d1ca60da8728975b00f46224b8b86ba0df25b9c1ff0216059a5acc2a719d12d4620a802c96972d2c7468dc902e239f25a5cb4b1ba605dc75f4b4b82d605b46f24ab1956227ba5a4c02b004e1a9c0e4907701a62cbe62a81a08837106c2384637862618da596c46d09192b0656089fe9633133408a4afd89a206d457e8aff90ea156257ec5530aaa11cc0da8ff495f706c42aa4af79e2611d2571c03519a928ce1e88a3295832aac8a48b1a956b3ddc79482c31eb92ac652182a7153129d62df867b0b4616941c08a73826e00b2532c35f06c200b2278c4f709e219fa52fc05f23b1296e188827e94b305f45d64a3387b22aaa511c3cd0d79287e8ae838106be00b250dcadf0c3a2b6a4f6c613005a04e427449ad8142123a471c13f0705222e6f88ea902ee3bc2442c3d91539218e08381090cfd216e283810d0cfd1fde08685028fe302540f1472989a2155236bc3d9147112fe10483ec87b70f8463c420b801a069c2848a1904150bfe1d085de8417069c284800d1072069c284800d10c612fc0d3800d07b6082c3f882ff1fb228ca17fc5990e520bfc36b85090fee3c2a36bd24714350bfe7ec89ec84170f6c25f81a7001a082c17f8b99084612c62ad8ccc85ff00341058509199a156c1cb888b10b60bfc0cf8d0d14be0784560867d0ce2033494184310962117a17fc6d720460bfc53d420b91c6221410548e38a12238c28786d71732240a471c00d0b1a156c42dd19b10b51ca67ec8a0e87b700340d384bf06ba2cb4284858d0ab60e5c2b783db02ce1ca2442c50f1fb2256a394c5090e52143c7ec919b12411ca634985e90bda2da434691c7255d12fe0d384bf0e5214240068863110a1664006872b143e238c923902a91c729542088a9a911706dc4718d0d14be033444548e3801a47742c64863a08226b2394c00d0d862ac40d3469f8d1a177225fc8e306ba069c284800d097e163434f855b072e3434394919b16351ca60cf872b20461ca20d3c00d034e218c28c800d14331b2c2c94a138a06321427e4a058bd217b454949ad887a40dc26285930d6226b424648638d2a218a4d6cff30b1925f60db855890c7218c475c00d12fa20e2431c8eb135a25f40d38685001a31ac79184c1203a1cac0a4813909ce0e9c4318671027a3e5a431c421110a1aa450290bf236a092c43190e320c928169098a9a935b0034361859312fb069c28c800c92e3031c06283ec922f28c41258a94910b221451a48eb834e238e860800c917f0e4c6bf48af860a0fb20d3c695034d2246435837a90b71b5c57947f18e5600320d3c7f1034d14e629d8838834f14e40d3800d0e560d7450f8891205612e442d84dc91232a643d38a9a91170d741b2867d036e15645718320834f00343618671034d1cae2b48d688a7314e4429872a90b328dc1258a9a90a70034428c6cb1a9d1cae0068a230d3e1cac5c684b909ba045c29081e10972067c2a387f78ab61632395c72b0fe300343cdc52110711cae34f8a23001a1cac3f88a1c8e57288c34f872b001a1e6c3f8c4b909b61f7621087db8a4211723d3c60f20c91e6e5118b9914f91cee210845c8e571ca425c84dd022e0e0493887768e5341fc4498b8e8d3f2bd4006869f0e5220e45b8472988222dba34fc521001914e6858800c897f00341cd85de872f06bc8ee41e58d1241ea0d3c539202d049e1e890b2807f179c3068764801b0794284800d007e049c5c981a70cfa0d44338867b06ba29fc1b78117072e13a45aa43978a1213548a58b910bc2140c13a815b071d069e0f2800d007e049c0d38b97072e23ac53f839d898202b21cbc1e5001a00fc0938b93034e2e5c5aa850f12860f6c53f906b17221a341a9836f09aa48342ca85e104ea403434f41e5801a00fc09381a72515049e00681a7007e049c5d481e50a1614445b0901d129d079601f81a7001a25c4093c1e50ce219f4093839d0a1234ac27391a7029210cc9414127807e049c00683970d2a142c76c8b4a872f00fc0f2835d06a2049c00681b7073a142c4288a6886b3166c2fb41e583ca00fc1ac8127001a130480e839d0a2202b447e41e583ca238c1acc1e516e6049c006803f0d2a142c5a5855d20d61ae43958b5f0c1640342f141e5824e003401f83970cfa0d740f2872906b10e5e093800d007e0e5c52d84c1097e1ca60568a74897f0e5c0a58d2b0a120e7634a8126872f049c006803f14460d6634a850b1d162bb20a0c511125d049e01f800d034e049c33e867b06c61ca4006803f034e1cea093c127001a069c01f8b730e51049e00681a7007e))) (q (ReplayFast.packedGroup 6 0xf6435e512d8a121a0c340868725c645d40a0912d25c24bcc96e52e18d061a0434292f6a25b4b8435786b322594b86284917502824ba497d850902564b8406991750d5e1acc7b652e1a5ca4b8406b52e98a124b5a0a0c5090d06050428792e910724bc44a693038bd62542974c50f0a164bf42f4894282831424341868525d220e498085e902822d52980cb570a2224c21c7c16f071d4bce9798a8f0bce2a6a97fc9050496254a97ec50b0a1e251297dc6830d021a1497b86810d0e4bcc7248a86a5f326d40918984a5e34ba42f685e925e12526285850f12914bde5b292f596e2179c5b552f38d061a0496e812312be179c4a952f18a1e255a8bad2e50cca198433385db0bc2140c27e8311040e129c8ba47b186a60f447fb82430f614bbe5a6858ea5db090c68b52e98d061a1497492eb8bd617b45af52e98d061a14973cb630bd22da2095c6af0d6604aa972c6610cce019428152e38a124062970c6610d5e1acc33380c925bf3fbc27e52dd8d021a1c4ac812315294b5e35785929d9f010476740c181da030296ac3d90d754b4e7a48ed107123e3a1e9c2e307a61a82966c6850d694b2e431802ca5930acc1e152c78496345a962c263257318142df52b58892139a955c297053201e41d34bb784062eda954c57f04494a9602d80e505da12d2951c02b0046007495d5171a2e20f5a950c5ed13914a5e34292938d4e1ad2789c0451e254a2e791851925130154273527787b20d5c1d652718c1e17da7fac6051fe9499e2539246a4c7180c2e25259820a04242aa525585de49262e68cfa9f771a3415a865500592a961ec8aa49f73036c0374f538d8614bc80b4f519ea23d4c7dc85d11f793d467dd8f510b923d527ddc5cd0b963eea3c2c231093e1e12923c3130c651d0e39087429bf337e40be81711d9949161878298a47f43a415b521d8946153c8c25171a2e20c92909c2f1210147fe04288eea3fb080c0e051e78a32164a8eec07f00fa38a2060c2f30181198e11782c30cc53e7e0b58e109e631cf437b4f1d9e3a173479885b11f3d3d364e088d50436266a78ecf1d0b623d3261bc0eb186d2d060238b40a3b3011c0aa51d397222d7c2858ba699f733ec22c800f0f0300543c051cd936215642aa85c12393105443a47c78bfa1f1a8e0c05d00be0e3a8dfc6b105c5469630082e2a33f42a48fe519d8ad6162a8cac0e5234a01ba8c6c3110c5d45d606b807708c9459e4518694a26f015c1394da38d16368a4e2c399138944a603c900aa0ab051429a84ea938b17f41338b2b1fae16fc1bf841900aa04cc01649b18cf215542ac841d10e92686353903492f7128c23848e58cfa19c4280472f8e5e239428588e090b72844513850d11dd1cbe288850f140d0a8e4cb89b120aa216c4bd89c7054627144e086b10c2a44a418b872f1342180c4df85e70c891cbe23d86b1138244a419d86150c720e8430491410e5e19c433685c10d760f1c1ec898908b60ef4387829aa2530e8420283c70f8125ee42d89c1136225ec86389c492f717f471689be90b726c44cb885b0c0217f44b4897b137d216e4cb89b120aa271491a89c710b63f644df485b8d661ab42d0889b0b821a3415a920f255e456425384cd10b541564cb8243226e26fc82a89c1246a271c8948fd9138944a6300896912f735fc1c98b9912f541568949055228a271a894c3a11c5a271a82ac5e920a9445e30984e69d1f0a8461949b1932e3a3c4b491171362271489489c70d26431c2f689c1239626fa894d235074245044e086710cda40042df897b137e092c2f38f2aa22f090c88b89c1235a271c7169129137d44de121912984ce3fdc4bd5117913648d44e386930d2a14244d889c50bda26fc8b08443086a095c13489ab005a143c46881610d1a444e26685029d1f0cec88989bf222e3a3c4e35117a46a0e8436289c1080a0f1c3e0865713893a3e34985ed1d1d444e19d826305c644444e386930b7e16844e085eb1d1f3a3c4e25111a46a0e8434d510b868644063648408a1d71a9c87c50e380ae2d42870c60123810d361df866922f2181c1a650c983be070a0fdc1fb23f9426e24e8c5c9df3125c62e4ecf881e136421448299e8a0e247c643cb87960fd240ac0670bc51ff60db88148fdb1a2c84d85090ffa226c767850b1df21fb44148b3513e13be684d8509169a430a767c7fd1d9e2d3477c509b8ffa1a54767919b0d2a156c3458ef9a186146c84d4ecf8d16210a6fdc243053113767678ef91bf5040624f822d0f0903e608080f909b94316716879ea173174435c50ad888646ca3fec68b215a1ff440783530a3649cc4f847fda15a1a343fe866f01591ff644d80cf0196200485c851f218615dc45984431c5a1ff285ccfd50f2542b6856889b2172431403280632192066c6d28798a19336941cf8798a18b226c7ea90b9a15a1a2c44d806500c621c485c90c50f5614345a550c580ca018c0ca50b980ca018c010801902aa0e7c0cd50ad8d16355484dc80f10e214a441687aa9137018c232919f1aaa226a825d1f523ce156c825507782da05ac6f3506986ae0f241c5505d814a0ba2825c0670bc6182c35c50418bfa110c8b05037841230448e083ee9c4f125c7134dbf85e636fa816c16b23fd33263028bde9037180c40d4c4f8412313a06fc0df19912c8e3028b2296931aa45a4502780ba) (q (ReplayFast.packedGroup 6 0x381c1f98bfb0cc60a1470441858c4e2fec087805f0216381403e86310f01043e08581851c090056703810f1c46189c0858e0503d61d04705805f0216381403e8631004208ec00a80d701b212d438c8e1903ea384c07b802907de0ea40d6854108f1043e00a81f51c26043c085802917b618cc70c935919ee40da0c2c1eb1c0d005636884950c62061424a87411c16017c0858e0500fa18c485290dd20ce434c71d8e231c2e174400a849508b107d68b88e3b26a21c640858e05078e04340138e8b03ea03dc01483ab26bb06b42a084791c314d662aa8478a6a31b440858e0503ea1d04705805f00fa18c425a9349a6a2386a8b8c6d122e13a2e7458e0ca2e3388c0858e0503ea1d04705805f00fa18c43138781a1ba434c70b85d10f021162745c3bf057d1d0670b810f021a009c13f810b1c0a18c43a086d18da2386a3a0c7471b7a2f6c5ee8e8b1c46127c2e3807d030a31da318d3590c62388c17991708c6338ec9ac82eb0042009c11d80d726ba0afc70682ed1c1e18c43a093488c630d2c318535d85d600849ac80290036009c5ee8bdb250613349adc27f1d17175c745535985d60084013823b1c160bf417782f51c46383c70693590572358431953599c160bf4908ce231c77129470c4cc58ab63864662802924224d647078e3b1c460bf41438e0aa6b30bcc71d8e22962707c4589511b8a82159a813c0e302fa01b2648d02708a508ee11d8e168da303ac703423b9c36125c3688e0303fe381403e81e90476382c02f8e0701d6081470982fb21ba434c1038e1f01a60344589863908ae32442e386351c451b4670d8e0701d6125c11d8e0b00be07a49ac8e130402381403e935b0da208ec70582ef1c1e386c703849701d6408c88d535b84764d0c705535984764d5e1c48e0aa237446c6de5089a1d20afa60cc3891c2508ee7039357047607a40b880e31c06384410281ff040e0a0c1438e131c0a387c7048e0f05e201f401a8e17093a30625fdc0e91c0d08ee708828b04762fec84b81e9040a0804701908902bd2fee3708bfb26ad0cae179832a97f72fec8b8423b8476381a9abc7471b7945c69aa8e0e84774d540688e0f1b7a384c1f982f101c61ce4704917105820b0c706823b05714d561438e10865718f4195535381ce30629a7c4ab044e0f3c1fa5333851236fc7074747851638423a0c07f1c2e018471080d901920314063934f1b7a069470d8e071c1e125c32082ed0586413419381f10e8e387c3a68741266638729a8c4971c2d4d3e70d80350b8e335470b534d87fa3042589c49916254d2e0be9168a69338441418e08834b018c0d2534780fe0bdc86e5085974a42123a0c1ed0e814d1627a8e1ca687173471051d5806a463e073806e90cb219422c518b9c1e446e1498e10835703b40d54dbf87aa3882675c49f08ad219643285ee95c701fc8ea47859c1a41cc702474189ea380a39bc459002b00548c546278936386a2b0c3891c0506160c28e1087ab1d046df85c905e618fc076849700c2158422c875b21a61cd439b87630bde189c2598d1907aa43722b0c63f05e603b42e4849700c2003c22b90d30ec6437425983d587aa158435e47418b92125c3a090d308ad0f961f28739850638421f2ce210b922b8c70441859c0e07a40f581f103de381470f8e1316e605a40c28dbd1c2e0f948698a2d231d0f9667e8e0d16e61ce43a087851c160c3c1418287073e382470783e5045e0b0c1d4911a8f0b33f47068e1716e606146de816900ca1e147118c7518220fc41fe8e0f065618e466847858f0a32440038ceaa683462c70b533f919e234428588daa67b014c0a8533b8a1e14445aa533992ba39fc48852fb8c020cfc97d4edd9dba2c4299bca33154a38b4551c3d107b22a8a552c3d115494cd6317829e9def3bdc6ef81751d714bce5198e7987a2221428589f987b22a820bdc17502f605f473c46d581c61b524cbcc2325e6355a4b3c50b0252265a4b0caf5133e04a452a48e1a23e27ba42dc9f513f2142c4ff472f8e5e216a46ec8dd11c2259c091896091c3047c09089e091bb2384463812911b941e62079078a667125c2c084b2a66336ec6c885d11a0d4cbe0268156a5e30144341868525e14cb602a8156a5e310549784c8781ce321a67cccf90b9617346ca4cf99a16172467c532b979a409c994c01308a54c9e1e18201077925fe46a89af024625fa992c11103814c8e10d8cfe86ff21ac1bf53218982277a98fc349053d4c761e490eca637099c96d53198a5a20e298bc52d1fc54c5629684e8a6270a9c50b4e95858e0b1474a53119de205c4764530f85161782918c67124614c360e782208d471a2c351530b8c0240d20ccc13502c2147c0cc51fd8052133c2ac91fd0aa54c2698382b325754c1e01681bf25314c1617380f101494bee12f82e29b5b14a46d652e3929612ac4944a8d8d5e1acc32b4a898bd2255a502ca05151217ac546517581ce039469b512da60a44b497184d925f6048c34986810a121a0c4a9917522be256297dc5090d061a0434392fb151e45d48af8a94a5f71a1c28486830a1e4bec47e5305a5c644b43408685260a1a4c49b530582f244b46614247848e1f8a97dc6870d0224148ba8e2d11fd4bce8968d5aa5e3121c228515581ce4552972c9c702522d7296fc6af0d664b94330866725bd4ba625385daa5c3) (ReplayFast.packedGroup 6 0x4074210811713020214837858103b928fe3428db8862b260435486a7062a28fc0d18a789c27181419d87c29c23381438783bc9c1f383c5d8861d1765383e3078615175d37c69888df08bab166c30e85d495f715d457d42d1810a0b422d4c5a9057d383621f91b28ba318542e84e0b8a06040c5094e0987ce3e32703cee71d8605c46f54e05861e09fa701c20107d936b609f8dac9bf315f41fb4dbf892e12ba6dec03d08523cc4044449f80c2127a19cc339220133ee253863299ef078c104831319ee42d40db83ee99ef0c4c253879b0c65331624b9022992b07b4110406b82e201aa325c64b0c921ad263bc1791839264e08f81231325316621f926298330074013815097f7051c09b83a292ff0de4851493192fe24c4090812911fd24c6498811f14d51d9e36591788167144c3b38757210e1c7c22980bd016608825f5c179186e41b460e4bdda31e125c8d84bdb83c601340f0487d821221f21bfc399028a13a433e84c5098e0dfa5ebc4a90c6e0ef25e8c601252d2f3608281c2977301340524b19894a461a36fc56d15f5127e83c849f0dbd2b8e01e80dd039e42840d44a5f8d82440a471c39911c5296e4c385c0935b12ac32149838c02098493547859f622cac4c3915925a11e06364860122291d1e2e0867b07011d062d090448e730a841d647378b4e176a396c60705d11c6629084fe8db700a400f814e8da31b44090812313051b464d9811f14dd198e51b8a270956280a318d2fd2601043e0878e5b1c7e0b0c72946278d6210122e8c5e70c85158654885eb152d08c6033823085eb0bd457144b59bf23bda24ac4c12569116628f8d2a84db0d8409b826c87cb110c275867923650f5e30285c287ab19bc6cd430984d605341c042fd8d524b3211dc607135907e6031845b13d907d624389ca83e7041486441ad81d207d20c2c3d107b2241a087c10f1eb20b1c792410f85920b1479040f781d6325205fc05116a102ee24390da802b0054705935506110056708801505f6384c17e8e230476386c1778e0f021e380c0f98dbd1c0e05c405f80bb01b203dc704803507ae1b9c37587210e9a4d3470f857f0efe4d3c5dc40f7802a0bbc1468e0e802b4d240878e0303e636f40d68014805f0d741c04015802a03dc705802f00fe01f47068e050772442207bc10f1c0607cc6de81ad021e380c11d80d903e636f402d80f707e20f5437086e70e42381c0f686d50ea601f40ed40f7802a043c70180f7030a07e21eac23b01b207cc8b48dbc83f307e4707810f1c0607cc52f8dbc83f3005470883fd005e03de03f807d0f0900be0878e030476381c0f680d903e636f402d91d6802b043c7018e1326ae043c7018e1303f207cc6de805b047603641ea87530dc20f9470a80f7005e00d470482330476030c00a8b511c3103de0878e031c2607e40f98dbd00b608ec06c83d50ea61b8407b43e583e636f401b80f687ab384c0878e0307aa38241c487391c150f5670381f31b7a002c0878e03047603640b88bd681ef07cc6de80f7047508c61199084821f0c240878e170462421c70d84972686115a118c309021e1b8411d8e071c3603640f98dbd2696387427a8e171c3e125c0f89169046205a417d8e11198a384a118c23b01b208c2184c23b03e603d211dc23b1c2d09e601b918e8477386c13c823b1c160bbc0f98dbd17f6125c9a186da847708ec1888e2304f2386c6df8e168477386c03382790476388406b8e1707aa484213cce0f1c42043c13c85cd1c2d09e60f98dbd0612019c3688e0b1c2e38441468e09045a00d403786e1210e424c13c80bf08ad0c2608783091c4607cc6de82fd0da2385c24f86da861308ec1838e3b01ad07d617990dc83e7462c70d81f51c420c2470181f31c2e0c3617784970b9a06ac3b190d317a23162184c2ef17f6388470381ed1c2e125c924430599fa100a0f9ce070afe16049a28e1e8227125c5f540f781b201ba00ace17060a1b4407b8e0b1c2e005470186311c0e07b411840f782260c24706807f0c620c0c7078bfb002a380c02e830f1c2607e486e90a901ee381c5e687711f3e0a2c6de411383e638140898111004e2f745ed830d26b6388a186ce1b061a36f41f28e16861b4ccc70b4231a68633ea0f9c2311c2607cc010823b002a067c014801b07de4a0c58c42318462382c00a856083e707cc71182311c1600547018313183107ce3688e17093e08c470585d1002a380c0f9807d00ba18c4852870320ce1d7439b4231804e08c41868bfb1c1e0cae181827e861b08c418680151c0607cc03e8e170c620cac7118e11051638846de85c918ed0cae118802714b50c3670b8027093e296c71142319c2e08c4182c4971c3508c636885c7002a380c0f9807d1c2e18c4708828b18ee36f20fac7471c1506b60b88e06830b07b4703410fa6aa382a00ace17002a061471183111c160c3470682310c62043c9a18278821f00540c28e23021638141898e13061a38341d5810f01aa03dc01481ad0e5906160fa872d002a061470783031c160c047068231268107d60858e05002a061470783051c260c0470683ab021e035407b8029035b42449ae41859c2e061470581ad1b7a016c0858e05002a0c3c7098bfb021e01f4318849f214a1d140fa83f31c0d07d65fd832b1c4106b60858e05002a0614705830f1c260c2470683ab1c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16243d5883700ce018c02c815d1b9605b46f18ddd0b9a41da2c4c527235509de29388b480b346ac2938059235642e441b87ab02bb086c0ae4059a35601640aec521113501668d585090b1242e441b91ab00ce019403180590a4e1eac3c582771dd23adc6ee849701ce057469e83cf07ed09de41b806504ee3af41c483f684ef46ac293878b21723ae40318021092e1734748897f04ee3b047728de7006a4d4a760d1ab0a4e42e43d5806502ba3b026e5c06700ca3adc75e85cd1d81371633e84ec9aa3097c6a840cd819e0334319416f80ca018c0bd8dcb02de3712862d1db234134161e48d051f9522ae0918c3a8fc7230c45587e31169430e2f5889e8e5b028439650b98a5246aa3d1c52d23864a6c86287a29d73368c9358eb90f560194031852903353b360f882209d57430c2ad8065238e0da426980630336019c010801902aa3aac74d91f521721e8a414c8291d994a5e1ae83949d73019403180671c0e20dc06680cb252e226c10d8eb907da0e246f8529780ca018c29084b4a51b052c276928b8cfa0df2421c06700c60a6a41fc06700ca4b4a321c5fd1fad18363068642906f20fc41b85090a4e1a54421483780ca430c8e3855b23ea468441b483f907e49bc421926b9aaa46aa91fc67f077648fa823c24318b1405e2218533202e1ac48234d9b8cde14cc6cd43e58a6a0f92924d10905c148d635986af0c993e1e31d86411f0d484688482e28183126c06051fd970615745cb4c91810a0052007d32b001e3242717c07b1c5d47763008c8ca3af184c27651b1884a12128d7cb9717562ea464b8b82a34f1344267802ca31707b461b5171893618fc2594e77858a39da89cc6c30ad2162a386c1750e19445625284729fd73fac34f4abf80fa2afa881c201076e4c92880c0831add3b1602e805f1d8943ae03180472595439e0dd85751ac93f0602584509f0728dc3e08a309ee31b4446c812912053a5674a80149ceb3dc473a82c51f053e067e0863d1f0143661f392831a1943265188a370bce28aa596c431165942be7fd8be0a14b01fc17690dca1431ac42c950518c0a4144591915898ab080c25183e9005231525f3c48f17ce1232849c52d224a13bc6c284c7029d3e962868fa4a10b037c85790d8a0e3165483850798d9e1c94128507188420f5a836c42104860f5a389c3c906ae0e2c1c683f707ea1a4c0b7902d01d20bbc3898745064e17ac1d641a383464392833c33f1ff9370e0b98dc2a0a316f44c3826f0b8940de81b871e8837106c281438787b20e1a822c25304c200b2192c0e9064a1d0c1135037a1522f82812c6951209408e1e390de9f6f3edc97c8121023e29c27dbc93711b604a44824fb3959a17ac5644ab3956e17ac5594f0f9f6e3c3c2bf8fb29fc70f241d74fb986aa44aa7d8cba30a1a2dc27cfcaef0c3a2bc2583c6bd21ca0bee2ad916e85ef0bec17b8f368fdb1fb48d3442388462c1c4e18213128d263e5d1898f13b53d660e68cfe9e63098c42b4f25879a437a1d6c3af075a2f8483890e69e4319ec33886770cfa43a48848c3d0bb9050e09a814300591c560f587149e331a149904ef788da47f236ac1ed0da93a0603f92a49303009c4c0420b8b5a082a0d3c5ad034d2f6629a8ef697a3181c78c4b418d922f4257ec60721d52a661d287308e6f1a3439b4a9782fe2d02548c34323492a2e0188fb88cab1a3432a4a83894a3c220fdc16f03f529e628d8fe294db01ec8ee4a6189824a2a528c1ff20a109061b1824093d71324740499d8a6228624c0c01b15f901c60be80709203006c5ec48d78c0a4a32459d3350539201602990248e2b037498645ab829e054c02a88b287ff0ffc35a45618a9e3fca211c423042a086c4ce442391ae247a11cc71515321a544f58a830846157453c84c90e2a2a6411c85ab0a12142c5368ad315224a6c2f48a8a8847158421145ab8b561c562b08a51100a368a352c601259915864808a6d0e2a142426089eb15063c8454c8981152e31ac53084ab04722b4c54885610d493c8638a85092091240638a89eb1506142c28689009d171b241a48ffc93030d248d68a990d92260432b4715a35a1c52729c6832271385611a8c3c9203394c54c480593d62a0c1e8919b100a4084480480593d62a0c1fb857d074a1c5218ac075012a03d211cc55b13d62a0c70a8e8b12021de454c86950a12142c53682390d1a0f545488e2d151508e674589011c2a1de454c86950a1227ac541850b14da130477b8f21203a0c542608685100a466c52880790692066414f8239005a10cc6c34f21a3360e7c5284ef78286111427547798d821de2745ce8b13d62a0c8d68fd515313a2e4f58a83134e294270ace1515162a5c745868d1cb716848c98e5b0bb53a2e8d08a909cb70c4467d4e15952e46845488e150bda2a6491a84229ca702e44804e15952e4684548868d1c2a16544f58a830b6610846c3919b120229447ea92351531385697492ae93d727ac70a4e3f8866139a4f5c79b0d262a5c2f689eb1515285608b8a149c7737941744e238d1a130427e4e218d12405a352c6150c8514f629e83a50d49387e30391789c3b1a0c8d74e1b8a7a297a70cc6010de938568588a9893d71a544f58e149c2f095c52d4e15a25224024f5c50f253629b24c0c60113d617fc530879b15061a54284850b0a2229b44808e691a56) (q (ReplayFast.packedGroup 6 0xae41808c0c985b363c0788c2c9e9b0a148c949459e9a084c10b89449fdf21d40414feb809e0b927e6c5a502853eee28f84949f3b40544314f0196161fec5864ee9a2a23c4c233492f9286142c49747ab88661eaa772c6010ed6195a769c53520312bee0d8916291bb132457d46278d92189c327430b95a2054c4c081b106151eee3dd824b11b93aae3148eaa9d83404c2f14ebd888a119c02384ee862b035c3b583149c2f4604230444b85660b8a0a6c14d1c2d10de22584e909ce10dc0a1444b898a0ffc0a1844b09dd3ae601081e69d6f4a242744eab8c56035a748c33f23b93a16219802c9c2f04ec0164e0187ee05e41b74de78ad649a26f1c2b30fc5358608b89a282670e4c5c5835d200209541328d610d0e1aa443589df0e66213409d81331b95277e43589de9ba7132c3994dcb86ba40041c982651b8f1ddc5c58dc5820a05426e1c421095641ba6d2c39f04ed35861ae8393207d356610991569a9f2cd47914d3d84123432665c3d9252132ae2ad8d58993b14646564c758c024a72632c0a103c530a61ec86bd0ab60ebc0cf922097f749cc7914bbd854e2c9a5dac33b16a31b2c2044b0787b22c1a53ac6bd0ab60e2c1c686bb04ea056c3058fea832f0784528819694e73b4c70081711e01299687482bc86ff14c41bf4a5b9c62077250fc365142527c6210811724ad27b61c9905293d70ffc27445aba4b216aa114c4ed0452131c262826b04b200b219ec32f067a035a4e2cbb905c1261e31f8f9c92d70bb479b48c396e607820d2c297034a0a6a45ac20103c122c660c8380855f0d1c15748a781e202a200cc01923ad227e00c923c913700648d3480580322012448c0192089050e00c8142910f0064828487d80324362155c01905550dfe00c837e90e3006452d486b803221f21d1c01907451cce00c8732909b00645fd433980320ce205fc019017d210e00c90e2907f0064984483780324c1a411c019130d205600c8fcc855f0064157480f8032445a404c0191f75200600c92ba8ffb006480147ed803227123c2c0190f091fa600c8dd28fc700646e34115803204523f0c01913d51f6600c8a748f9f00645a843db80320f6a3d5c01913d91ea600c8a648f47006450f479f803221aa3ccc01925051e4e00c92988f1f0064865478d803245623c5c01921391dae00c8d608cd700646144613803231d2245c0191fdd097600c825c81af006406b402d803200b21ffc0190c250eb68e881a68743498488f427386761cb2111c60701420b9a0bdc357079241a434a838d0a1e0eb20b7c3570cbd033e212925e819b1ff44be40cb8cfa25f2061c0f1069d01ae1b2835d029d019e28f8fec80cb00644484063862e01661cf8402804b006470b4023803249346ce82b3234d008600c814714e5006602c8019074200648a280588033018c45180cd102a009400c822321720084011815502de1e2c0358065252e019a032c059003242e41118021004605541c9802500ca1e340318da91136033440a80cf019615dc26e855d0f32221a035c01904461e2c85c8023078e033440a80250042055403588b4804b006411180592172008401181550726210a011c05902de1e2c19d80c3003205ec0128023254e01640b7878b0ed6079c24591ec804b0094953842100b21e2c19d834921723a143d587a90f1e1e4c139896b0f3d09ce953816f0f16016419d80c3003210fc0bdc0a703cd009601192a7044601640b7878b0ed6009400c83930cd63a1422881e70f1a122c1ff406780ce01ae400869080cf208c1ec88b480470064343878b00b20cec011868304e6019c031806b07fa0a6a035c0c30f16016419d92a702de079c05d86830d0e10841a490b900c61e8c03587cf02f61eac3d4878f0f3e25ac3c947cf871232aa035c0190d0e1e2c02c833b00461a0c139816f03960fc40338063193a2ef4665803500d51e8e0328c64819b1e2c02c83490199088e73480590f460e4c28d816f0fda3f242ad878b06760064061843d014e079c27183490886470c11187cf0fb238b459887e08fb3229c862889e8f9f1e2c02c833b069246d43f147a3887a110c3c580590676019c0318019004620243c580590676006406180a702de052c0f347998f16019c032880125a51e3685c87ab176a20fa0b7d0b924d61eac02c816f072642e4031802100323a140a8851b08c905be3ec8019004242e40a780c30f16016419d80a302de1eac3e7880f023e0054042884d18d620b4438416f82de42e43c687a311611e360b790b90f1601643c987990f1a35546d28eab113610046a7416f8032008485c814f02de3c8c458416f8032008485c814f00ca018c3c68d5502de20da3ecc019004242e40a7878b00b20cec3f4878f118620dc290851b113636943ec48c38a12143c4f887d8916b1e2c02c834911861f0445a4bb5a1721e2c02c83490f520e4c03380630bda0a6c133879e9697103c08048b18a361fb241bc06500c62d2a404c2730535200613380590692202440090c3101317a42f688b0900301641a48267114d1e2e935878b101e01649618353073e1eac03184650a3644ac438478b80b2019c0318393053916262ff92cc84ef1b2c20542299b8a0e02111c809234220020bdc17102d62ed2058c2290162088a0b7c17b1b8605ba0aec6c71ca5016693591ab0a3642e48d5904b04ee) (ReplayFast.packedGroup 6 0x9140cc8119001a1a542848c67203a0a8c49787bb066e3584474492f8296270a474c92f14fe207456347bb8bd21eec474851114411eee5cc8a811faa23fa0ccc1990f7604644f2c695128718c42f486268f7709143dd82450a72003408c8b3b00f227ec34a87ed8d761fb44a189e493f72a8c4c6c5e91549259e56e8f6d094e22fe290858c854b2bbc287891c848b066412286950a120a942a2c44321950a9634a8119048a0a9445f854512ce17a43fd89fa92cf28e448e8511160915161cc8544917f0a9408c8245131a259c03c88bf14730f444a283f6931b17a442d8f0092cf04641228695054a250c45fc8bf1615250e6fc87b1150122fe08c91dd149d0a9608c8695067222fc12282a50bd224bc4df8a7f2246250a497c5110ff6253a152c339054a0cde5c8851112990a9645f82a50a22477454042a58672477447f42a3a31207da122c245054a17f43c28b2b05460d944c642a3823224bc34a82a5066e09142fe878506ca216c151906b15e10a8e28582a290b70f448f087ed8c3a172c96782388547292c7e982a2866f17f43c2863100f21fb408d83530f620dbc4b38aee854b1a54497824502320cdc2f489fb0c3a166c15286bb0bee0f1c15086a110b626fc5aa8fd314fd216e285857d22ae2bb219bc68f0c62474c03c885b02360e6419b485b8d1e2e643d8885a931b099c7da8105005d0cde1ae8b8b097a1c4402980d1066e09543bb8e11179a06fc14e807902a1046e08d8a6a910306fc44042458d2a1a3c497811925e61aec12285e90c3a172c4fd85fd0f0a4b3c1c5823906ae1fb4553890d22fe26324fdcb931bf22c32122c68f25e61aec4f2824520362d5c0bd8ac88fdb0d843f649e5960a142c7cf492f82321b2434a8349067218c42f48ffd0c4f4cec497433980f20e7c1a4829f053a18bc188830f0c4d046619c811913bb40744b149c389de436c0f3496d82964a341be8969888a10cc3d449638d1a146c260893b9c16268a473c5fd0d0635da2b6c56d0555238e2ad88b0918f1e3c13282550ee922c646e84c90e5247c219cc199067120d601484cb14251eee1cc8dac8f43238c3698381028e21ac70546d38cfa0d8450943398232003419c86d28f1f0dec1c181470f5117be34682b50bde178c1418737119a00841c0477580421ea41be45ef8e6e2334010837c8673046400683390d2a0d2436485090bde3aac32845ef88120fbe104820509fd0ce606380c501920fbc19c438788621182122c38707ee1af42be8969138645244c44199a4c21a5208cc79b048a04640cc835d0bde0e6434a85090db31a3415a8fb516e6443c05b84fe8333066439f831707a2475a0ccc24502321b4c0cc86d90d2a1af428488c683330e640cc46d9830a3f544fc46d38d1e1a5428492f30d7a1aec2ad860b250117be79484bc8a8b01e40a28535033912f61ae8711097a380c3bb44bd86ba1c4469383bc848b22fc08c422d86be22c2092c68d2175046608c92db045a17f40928245191a0a3c8224245a0821a548ed8fdb0a16495a116c11905a64b6a092ce8b02331eec08c812526321a5411689dd1bf22792116c2390d2a14241168a4b118e466a116c6951faa142434291491bf228e4479868d0982140c5ec8d8702c210cc3c7419980f21a34260819917b2361c15a8e84824b1eec34a850906920fe446386b8823304643dd812506a608b44cc869506de045c7918df9137d08b65cc89630d2a37e428489690d8e4bba092c1190f764c641f882a3024a1a54288912911a5049608c87bb173225b42cc83531c4504663dd86d906a6171c31c91dd0bde1dd439a869506de142408b811f023204941b68fed1e4612f41168245259e0f444fd44bd86a647042a280790f6220d457c8b030da6157425e46d98f764c641a483530b8e18e48ee85ef0d2a1cd41b78509022e047c08c812523820db47f6824324e6151412288e68a8b250c3d0893b0aba1b6425ec4bd0a8947761a9836d0b5e388e32f84b70159231e2ad8e228f77231c3dd91dd0d2a142441c91daa3bb1b241a4923d0811475e1fc86ba8f77231c3dd83531fee475c8ee91f48f770d247fb824306a60dbc3dd9273873e45328e1c6950a1e49aa463c8c7238549ae89488fca4c3142441c5257a25223ea91ec651078e44c2463cff7247a0d4c34a850f118e475c03c925704961ec44cc52578f62258a463cb3b11a62e64463523d82521a54284873b187547d64fa824b15d9477603c87b0a3b7291c6fc8a66a3af1eec1b751c3a2523f6c34a85090a1620e447d51938d1a464a616c4210f912f7e300833f17be098c61682e89fd73fac17151b586a64c723e3c60b0f8d37e68cd83d11bf146ae13388e2a34f050c22c519d9eba0fba8c8c729213946060a9801484031a843bb820106b545663638c8894eb0d4c53a515187a229d28a2d191053144ae21c896490c7218c0a851178c6217ac4a450d988864362874c2670e8d432e82890cb09cd438e1219050a1b314b4892905121971314263909ca18b42e428790c38ff62db285cc7fb12b52b0e4878ab724fa2b0a4a4c94916b6144449a4b8795262da45c3927d12ad42761348257005941de8e58b2b04d200b2660c5211982467423950538212375a828c5c10cf2139a3a3c5c10e8e168c2d2814ca0971e1c42b50458a421192801c13909d9400628d8502981b))) (q (ReplayFast.packedGroup 6 0xc56258919a83a302b408c8a6f22523f6c481412b8bb217ac95040ad86d604ac2f685eb062a06542968ebd02321a3c86c90931392108421e911f015a2cf425b84c316fa07442a5436b863a0c52095c417032a046418a90d90bb204ac1a9836f023e0daa20bc31512c60c540ca812b8a5a01e450c83530232436405684b71fee197c2d7812a862b0c5420b85eb0a861a5488f8509022e24c403c859d0f622bba2a1c5eb1fb6150c7e988d48a8717ac0ca853b00f222942a1911f022e16743d8899a8a8710846244417882e04643378119082e0c5434a850f12ae150c4ad441782320c5420b8fd313ae274c2a1c3530b3e1a5220bc1950232105a1e2c39f0789105e1a9853b00f20dbc08b859d0f622bca1e2c59d0462055a18ac315032a046434a8509208a1a347a691cb0d62396c2c5426984d21d0218ac3150bda44a4433431582320c540ca8119082e150c218844122521a5428490450d1a01dc15a802d099a2b4c281856f0ad215c47ef810d01ae09f42f18f09248e0f145618355224e19be49a86d1223d150e3ed8194882f4adc0ca91290a864114290868d082e3f020cac19525361ffc33785ed14fe3f5493547ff873a0652254c4210ed10c768948962832b19bc2f58195095219bc0ca85ed063a46a440a431d8ffe1a540ca866f10020c745334815a2f629a20cac66f0bda17ac08c868f032a205434a8509222e474c21f8d84902b06548d487fe832b19bc2f581190ffe20541a98695223e142488b81171b0a10844268b57135e2c94255906f032a282a426c50b224e2702233c0790a52108423348158ffe19bc7fa83530d2a200440a89ab1642281c7fb8243185a43f240ac68f0a1e44a4893933e90033fd42848ee90d1e142c288919322521194397933f124a0a2c73047ff8cde17b434a87a3a252189a216c42d0d29065603c8b230f1a05840ca466f823219bc5428fd52252240a337c39d0cdd1cf65ca85e9173514d629a8d84862b44a418a466f82321a5489489488bb3274c2f489cc8a8b045c7f4442d8a12151200bc0170e7a10b22ebd0e306d912a608d869486d70d4c4ad89510b32388a18ac9b3105a2362118c19d0206066a0fcc66f0cf24aba095c7b1161d046608c812b03f208c40a58229088a10cc12f87a284630464095823103f20cfc97d8675062a0daa184c44310ad07e6118812b02321804347833f0f0219444e1826104a60ffc0b283a7061212a4014813909da07e48c6829c89530464300833f0d1e08c43c089c3025622441d9c4331cd10c268c4801918d63fac2548c3d01a62aec0148793020a268a118c12b18d6046419f812b0d0a1804328823110020c2412f92fb11d23c846a88cde8613046419f82310c021e04095868f07661ffa118c12b13ba046419f812b0c0208c412f92fb06ba0c248ae82e9056600b466f843308c108c608c833f0c021e04095868f04620ece130825307fe05944b1401987fe05940a7802d086600620b2c53502ca13a2118d1b91da60e9a0b2c5351c7e050a095c11902ca04ac118823b067e456c18ac651076612a2118c12b02ca04648de843101420cfc3968651112208c4400412b82320c5409581650c023a44122847912cd0c5608c83150256059412292fb1e52442415f8027101111360d9802c862b04640b2812b04be4bec12286870d520d7401782b3061721344ef423183660d9440a83c2825704640b286010d1e0cfc122844d0616031c06280c9012a04ac03b81f7062a3b943c082e905ca0e9c35583ed04a60afc14e91890fc61764014846103c60eec118444d867e18047fa82630f02270a185c1191d22259c08c833f0c021e040b282450d1e0c2c3ff86950a121194142865508a21172185c119067e19443148f290c02195c3558a8d0f020594122830b0bad105e20b8a128617059408c833f0ca218a479480d7035e1134239841503c2118403c830a8baf11d406b81af0bae094c34689e5040a082445a886b0a0d27961e0881585ae078a2ebc68f255617642eb868f255609ec89483a7053e205401484cb083e116c50949c3a556260e38782e2889b24bc19f844d01ad091604d898282cb059403b916682cb059408c833f1d220914328862912cf1a5428490191285059608c824502c919d619f86010cea4bea122cff517a22f7a0b2c1191d2244a412286950a12250c22e8f290d1a10c422080d7056a00b40b291128fff4844955424582323a4412289e48ceb1c3c12f9144848b046419f86010d2a142434682451fd6259c33386750cf2132c73d87ff1029259e3468ad30a06081c44f8650925f06f449785570cfa2eda497c1bd0ab123a6908829890030cfc30082e905ca094c6f74245803a094c82e41b98052006c4008793056206e406b41998106155a08cc24503320464151c5fd215a110c75486792006208a08cc1990bfa046415186c712cd0a8e0cc82450bfa0a8c47487bb87ba11e613387d885471eec23c81990d0609142fe901f02321a3c34a872f0c620a8c3c28b2b00360af40538e8b07ce0e9c73c86bb1cba3d6c2e582c5058e3cec7ba82811e4d1eee0cc824523561eea474c67b06be0d843f6c78d23651eee0cc8683048a17f480f81190f761a5473c80790fd91eee08c833888f30664122843f1b0e38342d1866d0bfa2a7c21f904b0766194423c860b25b222c20ccc1992632) (q (ReplayFast.packedGroup 6 0x4cc7e28f850c7e3efa438c14d06f9219e1538a1090b703546c9484d86f60df40298fe48da71a34369850306f60df4266933c8cb3383c96a442d885a0e0a26dc4db0cb216ca41fc6a71c39205626187db082a1562400c72d04460c0484447ff9e4a3d6440e47c3862e1f0a3fbcff517bd112e015833f1122180422547db89862bfc91047d98842473a3e7c2a124ed1ed644c87b19a261f323d1c66f036e0c823d0cff301051d06725899312291cce0a4813910451c5e8de87cf04751a6e7fa82630c0a1a6c17147139452368236cc6710da50f762fe83dd0fb11b463438db884db09b444344b189624a545e98b028d5b03b48b845238a4644e2285c0eb0a15135607584d48d1f038c66244e389c6414a337c029130117be2d1912a8b3f01f471744c5898a225207bc1f101ed142e24b8c6289ab07c495444c78d161c5a258c99911a6086c4df44798d8e3a0a216c05518d90e763008a3e871f0544014810524b234f441f436ba64e1ed219bc2e905ce0cbc15f431980aa114216fc68d0982146c50942a587a2221212eca25173e452456641d18d4e13243994195829a1e7c1c1417ba61e1182032c3930cfa131c262806482df1114219814d07fe4c520b0c0ad0d25051619a83fd134904ce7c38f80823309f408acf5d19f647c2056c11502c2407426080ad17b241540a284330f5222da08ac161026602b408a811913ba0652099c17b02c2045409985eb0bda130428d8695066e1a3418c816e82f705840bd837f203a02b20bdc11902c204540bd8963032b0e74502417b826604640b081150bd617b44b190c1129a04ac0e88d591615058634a811502c204cc2f687a282c344a434a8115026617b442881610a1e05ec5b0416182c2253a0bdc60f23c22bb20b0c60f23c2246a08ac42d0229046e0628afa822b44a434a8161022a3fd408d8195001a1a3c397919304ea05ec12e8fd512124524499425d94ce24b41a9838f223d05ee285850f128e4524485411b822a0b6c13391cb07021ab413485a10d06464c13d89de822b10b412e8079023204cc2f58161054a065434a850902360d4c7fb911f0486045c2ce817b15de045416f8b66822b0b0459192c519921c4c2d18447022a2aca16fc5eb0232003450591b5156505ee09981190bd6058415281950a161354582865f02f616547d992b90019097608c816104b90a9608c816105be167c12ed1170d2905861b5825d026617ac152853b143211e488f811717da0584850878488f308e42088a4e854b436409985eb0d2a21442f7425d8962097413382db070204dc1ee88710f1a11e4358903905be19bc09985eb0d2a142497782a48963097416d903904ce0b7c34186950da2168413491cb0d5a12c2368c1330bd617be152873f0c7a478212ec443262e44943a3813b098a09722ecc5690b1904ce89481328b1714ec50c43c596da283c8a48ab685bf099c16d839906f504ce1e2813305be04644b1858a878b4a6c16f413382320b7c1e2813321823c8c4b18117223e28121e2d0d905bf0f1416f8133023217645b185e916d214844288af307a217bc53a8a6e8bdf1a3415a8b6d0bde1b4c3d0860b1eba097c50b835b141e0a8415383bd156d176616f81190a4217647ed854312060d4c42891511241176608c81330a420b7c50c8fdb1242150c95885ee862b08246bd42df82320c541b585d90266046429086d10d621e143a08b8705be1b648614741836a358a36cc6d10d621e1401485d9026604644c08fdb21722e1a368c11910a2148436892ef15e51b4608c88510a423f6c97789208bb304cc13382db07ba0e0409b88710f1a1764337c27b2325176608c86950da2176216dc67b06be0d843c6885484e30b6c831413384e2046409980ad0b3e19bc34a86d18a1e43145b4466f84e2176608c90b912ad09c609980ad04e2167e22190e884e302b409982670d0e168413890fd239610d435687a9096308b44ef8380826704cc08c84b112c604aa258c4b10b3e04642a18d59161e17a458a459f826602b40b784c10a361a3418cc6d31c160c641c0416f8982146c0b744b1815a04cc25881d18a5a0e4c7918a61195a04ec21981d089630464258858b8e7a3f542a1ca8912a112c6056839302661a5428484c102df1a3470586d306f904ce25880ad02320e4c34a850912921b2c2a1850f16da2d8c2f4859916d204cc3468ab70da605bc1be84b71c15150e056811912b625442f489570266243c8a489ed11d912c634a85430962046428480ad0b3e143c5078b6d16c647a42f48ab70b162da22cfc0ad023223b44ad895123d217a448789570b170d7436c454382320f1425880ad04be08b434a85431366356449a45438a12143c4a885e912ae05ec346890f005e382c435804700aa22e2258c11912423f6c57943c582320c564a4869484e309c43a041d18f520192056c0ad023207440ca8a0521b20c541e285eb11fe3f6c53543c5815a04640e88195140a43640a98239152629bc4818f710a1e1484316861d1d690c56056811903a2065450290d9114a111c1e284b10bd60c5452744b1832a02b408c81d1140a43644528447078a2a4c42d8a52878b14ec03c83c483a306541b581d0882f1084452436b8b421a0c82285210d1a464c3ed82b5050a1e348e584cd0d5a1fdc33f41d1815a07442f691c3063a29a20e8c31d03a1) (ReplayFast.packedGroup 6 0xddc0b7829e845705840e1c91106ae05840c288ef122243b44ae416f81a203141a7413d83863432095cb7322660efa032c60f17510046894839300221b2c4428065069226dc32886130c2101961c9801100ca033c1be4065827a099c12f825507260044343806504ee0084147812b09ba1d9a032c13d00220954032825f1b9600441c98277027a00440b78fc90d960c54203416f8a420042032c16f00ca449209ec01107261c44095c6cb1b5209dc6bd82090b21033e29086d880230e4c6bf839300220df41b0813d04be09943d486710cfa2e2c13386d9019e04ac11581a31af6059c1d98966834719c433e906082570e4c09e825f04ce0994008837d17161ea41b086d9019e100c14781e7070e09c2067c671228219ec33e812b019e0f1c1159231015a045670786ba819f450428482431eee0454056920f1302068c77b8b3d019e11a2095c6712282142433d867d02560f1c881822b24621a4470788e90aaa156c35f422b8fca0c3c638412ba28214247bb8115241e1a444c08e0f0c8a033e18b840280230e4c6bf801081830a9c30e85f6802304f412f80c1001a04f406081370256004420f88dd02ce08ac067904909fe156c0d2ce0f0d71033e353826504be0954435814b00420ddc13383930d0e149c4c08e0f019e43d42a981df09e6100c2058ba5078e1ac47c18491034a253c2dc8764819f383c31689810d4e460c236841509e6033c20183c71f063c3c0d2894f007e48920d2c1a51689107e0088393083e100c899885b245213fa115c0c1029604f4133812b04561a5220fc13d04ca097c12a886b01820084095801106ee099c12183930d0e149c6aa8403078e3814899885b1f063054057898109e248a4283866d083d13c62938e0f10b630548c191af09e613c42dcc5e7175e13de8a48ada89e33f1c8868c92819f2d7459c8b97019e2e7220fcdb70767116c14e412b827a0304335813704aa099408cc86b10121a3408c8736818304f412f80c10256372a16dc95916d614345ce425d9f62257a115c6271c5a18c2099c42516e104ae09e82550255030609e826504aa00441bb826704be0e4c0958151109a0ecc369841f12120544082840b0d8a24cc1f88915018215dc27f40c1a13e03440f490cf0c6a29b41158ec502661cbc12e8e75018239dc7b9413382660b6a1d9c011072604f4133825502560ddc426826502a2097c1d9841fa4b2156c95f8402876721ac499840b0d8a054420f8509022e15dc28384030d1a30541d9441f81a2439c20f862f0d1a141c1048402883f142408b835f0c6a0ece20f82db1f36261c3ba412b872604ec1d98194802304f412f812b001a004226ec3870c11004609e812b0cd60d1c19a828f08320044232441991ba23b43f04011827a099412a812b026e0a04335886b07260a3c1bb868709ee16e46d186550a0a02b4707801109ba106423044dd8cfe13c427988d31712256426e8b9c89ef04f4095866b04ca04dc147837709ee16e606981c9070e09c40f144f78a1204f41c98da305021954147826704be1a1c28284f70a861a5c4c08e0f11de254c3b2895c89ef1bf428484f723061a447078fbc8a8737f477d81711da108ae056822b0347068c4a3446988d2150c34a8a2b05a2273a2a1c5e70bda27541688a3088d31a544ed82d1146d107e20f81a30d2a251a0d1c5e70bda27545c481a315b5107e34a822a85b71a44115412b827a0a3c2328509027a0b6c3cf810502120e4c12f826712020954132887105020cd408b852706be04ac2798469084235946e58243083d11a63c3813c8457276c5b88b8f12be3e945d1412b827a0cd4140839304be099c16d879f120204241af825504ca21c42938509020a0c5c1bb82430d0e141c2ad822b078648bc15083c702560b2c7c1412b8d2204ac23485eb0bda262c5af44698a8640bc39e422b868e0cd41478117048611a4115901510c511a625180d70aea107c2108460883f107c34a84e125ea251a20fc69109c216e45b2435f8d1a178c67d850685b704f41478265005205442198463027a0994014851b02a104f61c98d7f07260dec09e835f06c20a5c48486710cfa09ae13e83c4834b2dbc5d780cf175104f6135839306f611a434383830cee19c433d835f21d6235419d833505120c5c8a082db0cfa1c4436c850908b6107c09e81a511ba264c0568981235e179c5ce89359712325c5d7426b872611a4039826a91d323a483291ae88d30e4c98f839308d20a7a3c7d2e115bd11a61c9833506f60d843c78934827b11a4237813c93271a447078645130328dc5d9914915c11e3e19a86710cfa0f1608a88cc84bb097432286931c1d097612e8949078a14344af47758d22383c32283c5216e2e3a135c37b07061b6428d8c6c84b31e3c12c826b0ee9259e33d86710cfa36dc2838c7b03c113762ae84dc929f43bc5d34947939e2e0c0d18ad48307060c283493586f60a6c1af827e8307060c27e493390b6100a498c03717b91c3607f870c827b04f40148476924b31e46e9802c809f272c0d0908d207a013a48ac29d1213381420148ed88de035a474c9d915be068c5c648718f5221c2275d28b09d52356144923091a7234c2e585cd1f25234e79f85c91e95037606e9080917300a400f8150916f31b41c1431386264672452c29d1c0a101244ac0e3044d221636590328267)))) (q (q (ReplayFast.packedGroup 6 0x1bb417081df177104ee0b08065963641ac58b403f82c2383c01f91e1163900fe03281610276478c58d803f13fd04ee58b8bb1024e28c2095cd5913a904665b98c9e80e701cc12f868d056a04ec1c08119025504ee346803b073209aa095c07304be04ac09d85210a3600ec1cc88b9027e0a1c145910924921bb4026845108c104fe01d839b00221b3434682b504be0e642f085e30cf23d746688c3d17c6141c1af90b5065e2bf44e2413b8d1a0ad401d839903f220d436c838102de0534911412b8d1a0ad4039825f0022058401d839b07321a1c1ae802f022e04ac08c81f90a12146c29086cd0276051c8f2855b176e34345e6813f085a2bf44dc837a828f1aa4346920f18f2069433f413f825605848f2855b176e1374686835b1b8a015409f850f1dc63c142d88efc827f2574785895e827705842589157162104260b08ac080e700ec0848073050600440b0803b073628cc89885e2821300ec03983750506099412a8011021104de693836a82131aa434389251d820802039c073021209ec13e803b07321a3408c83810cfa0d841e2411980760e640a3813702320082084c073246213ac1c04073802200ec1cd84bd073204ec039851b04ea14240b08a3304560e4c0848f9713b225bc4cf91e91321042632e838a80e748c41c0813b002200ec1cd84bd073204fc0398293213e178c3058f5d17c6146c03281510212058451983e70d1a141c2ad84f3142e37045c0413f80220a6409f85e2827700ec1cc86d902750b7e0398298827700ec1cc8381027609ec145816f8d1a382c231805510d504ee1c0803b073205bc2a1813b05bd150e91181f882df0e04008803b07320a640b78be303f112f629b84bc80cb058403291e1162114de008835d097600bc275c137028e202226ec9d91e16276a25ec01106ba12ec01d8399005e132c28d84bc899730647da837d9b8a01cc14c927b06fa0ef209ecd6f027905d60ba817d02e6373a0bacde102ea3aea25ec03b07320d74017812b03f112ee13e900d06d507e688784ff238e483c25381f8886b2644488917f15550e4e4da8af51ab224da1bec97119690dee1e88ae6869f03541c389a480cb01945d541a589923d7409e419792ba183c4af41958bd6236a067c537155100ee01d879b032e065401d85df019e0d745c590430256148427f855b02c206920cbc03b0bbe033c316801102c20f9c1c9413f99a20d3a067c1950d0e033c354835d0e222e2c4638265026e374a067c195019e0dec821837d04aa099409b8119118d033e346803b032a19f40cb813f019e00ea0cbc569197e22c209fc13f0a4a065a01dc03b06ba065481f800c870f035494741018996486201dc195118e13ac01d825f067e4bec8848296807713ac0808da30075040621a8642807700441f384bb0a861cdc0b084bd0076108420a86bb143616bc2cb85b30b923e8a01dc195002212ec275816112da12f41f3854300560af439b81f7081a007c01d83870ca20a3c144810109ba3c742d78a1a80770f9c25e80a70d76286c2c785af0b2e16e421285b31ec616dc7328243007516e65738a0323d22d122d7ca3122922eba2c7cb6f0c3a2daa275c54309d605846d181148a8700440b08da3146513c65b78867157113ae25d873689bb3e842d88f3482033ebc7d38f3302023d3a25ecad505b70b6c51544bb9b4612ea1a7c307069d12ee008860b02c20e0a25ac6c70d7a156c2c7442da3362bd220fc60f16e109c698282e28077058403d8a3307ce0da41bd8f2f06a216bc01d82c7045e09c43f3824f0e4a197c25d86ce870728cc35d4377a5ce2dc2195c29f06560a6a18ac1611c1e478458b4195a252065216dd149175109c620f8a10832b0654138835d0e222e2c81f826506ed09c616d85df04e2033c81f427185b61e6c0ca827104ce00441f382db0a42189c369933702c218b418a4271802210b40c2819506f622dc039838305b614841388ad911c910b60ca82db116e01cc1c1852104e212d216dcda3085a099412f819505b60d746e343779b8a1dda16dc42d04be004411584bd085a00441f382db04ce06542758377051e475a1bbcdf1109a0ddc44544bd885a097c008822b085a00440ca868d097a0a1426e44bd885a097c00883e7032a0994304837d1abe0d4491887a916e609d41c3816117de28cc71a9007133d0b6e216826504be065400882db09e2034425e450f842a084c58444698bce257a16dc011085a097c115842d00220f9c133819508d20a142a185b90c4e13ac7c78829222e0b6c3e0825c89d728cc152850f09d516e61f3850909d63e3c7c585b90c221aec31d8ae1163a263c67f46118bd217b47ea8b9a89d728cc27586908a8710b41428011032a1a3426ed2310bc61784426860b0cf2141c0b0855b14661afa234c01107ce10b4133825f0c2211a426e854309d637c2313c6d9109918462168011032a1a34304837d04d719f41b0826b246118261f38377109a0ecc6f8442d832a10b430488b68b730f9c2dc460980e611822dcc4b11de113ae551898d146506562dc851b09d60df409d8255032a10cc22e44eb86ee25a427545eb9296085c49145b986f6146c36c44f382c21e3a278c35d1716371468644dd9202059a234c0d102de22ca20fcb6f21da2ae21d9c16114650e4e51983159c1e3e4213bd33911dd09c6008884d17c6) (q (ReplayFast.packedGroup 6 0x20122c7c1e703c604148ec45438a0613fc2648ffe8577003415d45378cd20f0a296c3e703410b2e60382ca8a1f1e64686450191de0a9c48844f38d1a382a276c5691f910d9e1db836689d703b48268c9b058211ec78944dd876e41f224ed097210e127499491fa899700dc036915501c63baa0bac17514e511c68c18470898b4bfc47744bd9e7e12747a344bb87d644741724193832616f225bc4a30aed12c6971895e8927110c11585bc88c72244170435f86be46f2225c531092902a605488ee886b156c2c840a99252054c7db80a91922236a1f2c5fd215a0f9476c8fcc826317f459581310bde00b2216c55d0b05108e526821b11f90ffe4ec812916dd0f765b5812913a90f26508812912dd0f1600a8e9505923a721d6c96f023e23ba1cdc6db09890df628d837d0292111427643998676029a1c9ca9b0bce2a52084c421048604221c7c44b00590e0e722823887030acc951437d8f56203a14ac2e322120a520b2c3ff02c90d7e050905706be078a04ec09d155d0dee0d983c286eb2dcc2804361855e10221afc1051bad0d5e6eb849284773c5411d434f82060c82197c50914310c9640e8a1521bd0c564b188fe861704a41b842f584960b2a16fc4b709d10b6e1cf833b229909f61cf8349229904063408100804b007401240cf874a033a13bcd9b202d09b6260900084d700449554267a20a48fa132c0eb1625097e1f8894484ab07ac57142458b563fb2120c421193903d603a80f4845b1b2c8f3422b8cf21ccc276419d82ae0672100c61d21fd07e619d869a815f0cec05741c3985a32720d2c4430a5a41420b7c2f107e60c920a6c6c72525051e3658cc0827f0214508413d8a3e13ba09dcb97139e085c588413790461fb2099c31717c9028e00e80a2825704cc5a341098b6e42fc2cb8bae81832d942868b9680ef0f244884073805a21ac0818500807f3a54749403b8c2a487a017c40f1261004603b801100760e6c017803f00e6099c0b08a33188a19ec2ca85fd26360e643dd810904ee04ac09b917f13b203044ea4137a2fe25ba095ca1b23c104260b089ff162e2c6c0608aaa80ef00fc748807680e7004401d802f00e60e6c1d9407380ee00fc748803f00760e6c0b0812b021218e409b82db07ee083410c835707ea1aec35e82f3094241a48e0927700fe0bd4039904c826f00fc01d8011005e0f9c03b8137027617fc1cd816115be2b544f98aad100e430455c413b8d8e1b4437f82930cad04de095810900760e6c017816100220e6421a917f13b239fc4b7412b80760e641cd8161005e00440e14109805e00fc01d839b00220584555835702121ce497d4109802200ec1cd802f021101de095801100760e6c0178161146600fc03b8ba1159e39fc09d8a2680ef04ac01f8077026e04ee97d82a11f9504de095801100760e6c01781611466408401d839b0732058403b895d229223ba03bc12b002200ec1cd802f02c228cc1cc80768257004401d839b005e058401f8b1b155604ac4ff87cf25f504ae5198e7f155503461e889f880e7165c35d90691a0a01ca03bd021122101ce2e585b480cb143c068821b138d00be008806500ee00fc12f8601067e0ba4017835d0256077c039412b80ca00fc03b867518d6019412f802f007e180419f82e9009a01dc1ae803b073200446e280739a1a0efc06986370ca101961ae803f00ca01cc13383dc80e700fc03286870d520034008803b073601dc09d92610759019603b803b07320044032835d17ae0354069834f094a129c09b8027027a08b2032c03f00ee0d7401d839907360044039931902c20194095906b0846455a09dc16117522e9c9428b1080e700ec01f8073005e0a34328407380ee0d7401f803b073200441bc8c191c220d3c03940d19246143c4cf407786ba1aa401f8687027601dc12f8245027e0c2c0174077827600fc008835d0d0e12ec006901f0d8e034431586290c920dac2c88d2705320ae48098bb700ee090209dc03f002200ec1cc813b04be0cfc30092fb1d2204fc01782e9009a19441ae81190d521a1c346892510d6169c283814d176e227c1c78ffe827700fc1ae86a900760e6400884bb01a218ac314836b1a4e404c78c807281a300441ae84bb0bc501ce017835d045a3ed40398dc505560b7a039c0d105724c9a01fc03b0736004401f816100e62ecc58e813b03f22b847fa9149146d04ee09d803b073600440b0807303f22c72039c01100760e6c0398147007e004401d839b02c201cc5198ff502121aec30790b31469051e0b08a3302dd01ce0b0803b0736051c03981a503f3383c8f041a5807e099c136853682a30a849594073807e099c03984430e8d01ce039803f04ce00bc1ae803b07320e6c008822d034a38442238150827f0acc09f412b825625620d2cdc5077e0f1c0b7c7c10629054601d8399007e099c116802f06ba004434388551fae19e4336860506fa2b920a3c01102c200ec1cd8b1b02762c5c2cd860f06ba1aec1e383bd054249c209dc03f04ce3fd425e4073802200ec01f8ff506ba12ec13390fd005e0e6422184ca807f004401d839b00e60584707838300e600440b0803b0736383c01f813f054204ec5d98a17175504ee008803b073601cc01f813f05420d740b08e0f0276051c8f18a17175d051e2088ba8827f097c017835d00220dac1e180c7065e) (ReplayFast.packedGroup 6 0x1db4256847b08fa3d0479e911b23090bd603480c5145a31fc0aec16902b90b467a58ee700c23d0c168861b0efe1d8c31290d319d50b467738f4b00f63d0c132863b1e9109be07880ef0539097e0e78eda84773d0c0d58f4884533a6c111cf410396073c76d81052411069627a8e0682bb3b9c6f58e0702ee2f8c74d414b988230fc35a41438d061bea09ec13d060e08ea09ec72d1c2a456a099c3cd112504be5208a9a822b1aa44aa83e88217085c1fd81331e2d04260858b9d022a2c5c084929f13a9042e5d7810b1d222ec408a8411162d042e084810b00220f1454a410b822a2c5c518810b063e2ec418b8011152a04244ea812f174e04f40a191591f76097c52d41439462004454a8115162e042c18f8bb1025e2e9c75f85fd165604f476c810913aa2d0c0558085002a050c0ee821312b104f608489d5023e0f944ac412f80222a5408489d5122e0db41b9865b022e047c09e85b68217004454a8a31022a2c5c08489d502162d0c1688243122e2e9c1fd8217034a2e72085c115162e04244ea810b12b2084c1fd410b822a2c5c08489d5021644ec5ce410b822a2c5c1a68adb0a62112c21b8ba706c604bc17a4109869a2b6c0a58115162e04245d88a31063e042c5d38011152a245c17a83f505420f1c52e414b82162e9c08a834d15b62c5c0088a95029605745d78599084213442db83c7048611042188de3044505760ae8b9d02122ec45a184a9029704245d8815d173a09bc5a1876902162e9c7349224821705745ce81091762052c5a184ab02160d3456d800d04520a845d7847f20e217ea085c34d15b605740854229869a2b6c0ae800d00222a54114839585a6088a114c115072a2c5c9218228872b0d3456d815d001a18143e1422982ba2d0c084834d15b600345d88b9d0d420ef454a867b1fee41b43b4414b869a2b6c084815d022a1b348bb4109869a2b6c0ae800d173a13940848b6b02962e9c443866f12e9052e0ae8baf09ca2d0c0848b6b069a2b6c0069227250e090c63a4109975e05741a68adb001a180408a8b1709262e9c68482a1072a0f4c0a5810904510e561a68adb09ee2e241ca9101078e2b6227bc15d173a0d3456d929114ae362a272c34d15b60574006826f874209ba0aec15d04dd10be159820a82bb057408a83d1162d05761b4842f02ba2e9c2728bb11d22245c1b6865b0b6e4c64912415d869a2b6c354815d176213964498bae885f045458b842f176242cc51884d187ea0c5c82b90a70e5910be1b4834d15b61aa474886c71ca63f442c48ba716d614e448b92dd06e5102e68b824307ea30cc18b82a123490f768689056869b09bc08a8b17079a0c941a64395822a2c5c1ca81b70cfa2d342aa434d93aa04543ff8b16822b102c08a425b85620b9208ac011152a096c4ea912312b20e7c1a6811508050d3619d834c84b72ec408a834d04b60cc45a88b9d07ba2b6c15883c1036e24d212dc115176200441ee8adb069a18b421781af04b62e746328b430956134204ec607013a1c5a268c3dd15b604540d783c10e1e004412d8b9d077e19f47078f571f520e2476a82071b3a3f0c2ae8b88885f2ebc217811517620f7456d834d173a325c5c48395036e19f43f88d9d0ae6035a217c115176a0d3208ac3c702290f761ee8bb108171e041a643dd8c7219621c9cb7f03c50d361378393069a2754891833912b10e4e1a68393173a0f745d8842f168612ac0088a95146227545a18085090a1084205442f87ba0d344ea8011152a10f4205d1230a6a25621eec26f069a0f161ee911e87271b2c1c985250b250e4e1a689d500222a548918958869b0d3413740b1816216421a6c34d0726353c5b54393869a162c4168958869b28c45d7800d09ed04f6210813d12b10abe1688317081509be0088a9484b72d443658bdb03c603c412d8adb176a0f0405383010699096e54a90d103c1095e0b08fb6843f004411c418d831a07de2728dd6837723f42e8890283530e4c547403f878a00fa0c9cc4f19ed02c60588193073e01e46fa40b183260e7c0b481cb07e206ec0d491690dce1c840fb80b11f2a160462541bb832606ec07180e71e2106ee0dd81f783260e7c77941bb82d245a4373872103960fc436a839f03263b2a0d4c0e301ce3bd20c9c4a3055e080c19d834703c602ec0c9806908c1064e03c83f10676072c1cf84a3055e07a41048203040e2f6c1a381e3014e02ec0c98169035237340dd8ddb071237520ddd03720be37841c48ddc835337b46ff83891ba1064e23d855b02d20a041448ddf1bee37a46ec8df31b9a37f4075804301fe16c410f871f0e3a1d3c848842f194a06a2085c2630019023e2fe8d7308ee17f46b9808f222a1942047c10b09a215b463d85fd1ae64644047415984de096c016408f867e023c08584d10d4e17f46b9825703761e1c66c81590bfa1a0c2dd8011206a192c0fb828f051a064c6af81610151095e08584d10ada31ec2fe8d731d664272047c10b04ae17f46b9810b09a2023c2b68c7b005a49642218fe8821717f462285a50cda13442a8856d18f617143c6810b0a0d13462fe85af09a216fa2d7c5fd1ae619e443a855489a317f46b9847309461554268909c8adb17f43638ffd0c9a12948be91b30b7e461402b856d0a9e47da2b6c56d0aaa095c44d41bb837642722d5c0e701c63bfa2d3c103174a))) (q (ReplayFast.packedGroup 6 0x436086930312a504362f4846881ff3d2455485e311a603be0568108802f005c77340dd815a17ca06ccf3f08ae3d0458c88d28087040c0fb40379292097200bc169006e37ac06c8ec302e605ac7a28e9b08b6011c79f8f3d1e86103c24b801101d6038c76d80ff002e39040e7847d031a037412a857f1949005e06c8ec302d205ac74d80371bd6011c0b98f4508b63cf47a18f3f081e004407580e31db603fc03e849703da017400b810d01de010c5e3410d81b23b0c01b8deb02e63d1422d8f3d1e863cfc2078f49051e3c6c90a80f584ca1d2a00bcf49000611ec05382c100860a3c86a80171e363cdc2128427045e41e2021cf491e720a5c32084eb05ae25aa00bc28f21aa3c6c79b80430b6208bc00b40ef80fa3d2479c82970c8213ac25782f105da1d8479d8f37212208d416b8c05201d038e082814f02aa072c0ef84d31c82037623e8dbc81b305a45b980371bd6036474d81791e8a116c79e8edb1d3613d47a38f431e923cfc25e80610afe03ac0e681eb00fa3be43aa875921a64244390876321ba1be426a81ab079503660b48103190a05a401b8deb0006011c008810323b2053c7a380d908b610f42718f430b1a15fc27e91330ce23cec1df80d108060e640f140d9820605a401b8deb002239a48ec408d8022054a01bc06902fa3d140d284bd1e7e05dc74d8e070206038c0b4801103ee3cf401b838518b901ae0088154800703141148e4101de05741148e4101de37ac02d80f11e72000c7a38ee703e23d0c2bf806b0932023406c80c501e63cdc06e82c122d605bc37086e70dd63cec390874d09ba089c3bf8edb06362afa079c05b03e212648528a2d22d503761148e4101de37ac02d80f11e72000c7a38ee703e23d0c2bf8499011a19ec338867d01b2031c679823d056e099c1da8edb1e7601f41f9921280d7000c046867d0a82155406e81cb1e86000c7a38499011a0314088910303823cec1dd81fd1e6e01ac72080ef01e237ac79c8ee71d0215fc1f9872102ba2252035c08d01ba072c8818f3b022203140e083bb1e6e000c7a381fd1e86126406c806b1e7203cc6f5805b05ea4d1a035c08d01ba072c08880c503820eec79b807f22063cec17b80031e8e07f47a180d901ea37ac773857f02ae0fcc0e982271d3605a4023806a81eb3d0c0018f47093200c49a940dd9dce03747208f4300063d1c24c808d01b203142bf81f1021a3b0c0c68f3d0ace1db43a890a90e4640b41108e9b1c0e05cc07a8f44831b11f45008bac82af000c7a38f430e461d343bf86b70c7233447a540dd9e86000c7a38499011a03640628ee70afe0374086c10d03e2059c2b381690ea21c8c11040dd9e86000c7a38ee70afe03bc06c8ec31c0e325438f8a2d00e902f6843802f9df23cfa001c02f1e7e000c79e80ef1c8200f47a1847d1df21d543778436805f000c79e8f431bd600bc79f40039e8602f40014075a2d637aa001cf4301ba000c7a284f51d8601d46f5826f1dcd01d603a8f3f011a036406480c5018e03cc79c8ee703da003c17982ed1e963cdc11e83b5056e0fac3c0863280eb02340d2818d1dcd000e03a8deb000605f477340758a120234338867d0a060234338867d021a01d4509400381ba02347a18deb1dce16040018ec3021a32ec79f80551c4e1c84393851309a6055c0f58edb076e40ea0abcc37039600440ab40039dce000c7fc86e722d5000e77381ed011a3d0c06c877117c2000c76d909907e208ea06ecee71e76023406c81ef060e37ac0798f3908060bc406e8f4509ea3cfc761800f031b05ac74d80f58022041c0c640dd860e37ac0798f3907e60bc40f782d11c823d0c062858101ba05a40bc81731d362f8c76140dd80f6037407a8794860f07bc1688e4100f63d0c06c805b006209bc7a2823b204e1b841e7875285a33d0c07780f11bd63ce477383f303de09bc0388f4484df09bc79f423b8b0205f460f9026811b3d0c04680bd892e3cfa046c2291c820c1c7a283e91bd63b9c0be8f430b0203c479c808d05a2321a046c0bd1e7a3b9c1f48deb011a3d0c6798cf5006600d474d8f1b1e7e1a3c76184fb09f2169a05ec3071e8a0fa46f582291c823b9c0be8f430b0203c479c84cb0dce1bac390874d047602f444a83f107e625c479d42299dce0fa46f58031060e3d140468f430b02409c0be86e30dce1bbc39087151db608a479e834d08f60f12114c3e91bd60c1c7a28031204e1b8c3778f43011a031423e8bad108e08a21f4cf3f060e3d1404683e91e7a112c23d84d1a3923d02225cf43092e3b9c1838f45011a142c3b1876121a61bbc618843781de39041a68ee687d33b9c0778e411e8611f4225850a860f3d0c06c8f3f060e39041f480f31e7210dc79e847d1e9219042258dbe8953434c77c447f895a112e7ee8ef8886f116c1f4cf3f011a3b9c6f5826f1e850f4e76d83c5a43a3d021a6c0d9018a211c1148088860f3d0c0468f3f01de37ac773826f89ea1a3c7614265a10e3be2046c08d1e863d1c2bf8ee6811b3d1c79f826f1c823b9c03d80611e86126406c81f1011a099486e82f51bd603cc79c82d18c823d22046c2d11e8612641838deb01e63ce417882ed1e763cdc11d87610dde3d047a180d9018e0d3406f8f1b046a349c61e82c10772097c046434d88f611f488a84151e790c1e0f88f430932036406482f50ec6) (q (ReplayFast.packedGroup 6 0x5845ae400fa35a2baa005ca331de100261dc90bc80073d04773800300a23902001cf3f1dce002c7a1847b00263a6c0148f3d002e002476d807d01f607ac0e6800f007a00e4017800305d6035c1048f3b05ee0bc479c82d501460ae201ec01300120782007c497081e018407580410ea6437464d90830e0a1d2c869812d0856091c0894009807200bc7a184971dce03ac00480170006080c06b82eb09ea3b0c0f6800e8073002c7a180291e7a125c77380eb08f63d1c2bf847e805f002c7a184971dce03ac23d80131d36005c251846b1e8e00bc0f8857f044212b40e581cd0ebe3b6c24e8fdf1d85002e7a18ee700523cf400480131d36002c27a8f3f1d86125c62e8ffb2059002e7738f4301d600a479e80171e8e07c42bf802f0442072c66f8deb22aa002c370402f8e36002e01480bd1e79002601c8e4108ca01147a280131d36000c79f8009014a11ec2438f4300163cf2004c0431e8e3d1479f80131d36002476d80fb0072390400b81cb005e00f479e404380263a6c0048edb0086073477340438072390402a848700863cf202ac055003e21d202ac0291e7a00e47208003014a072c021cee700263a6c7a280091db603ec0f58beb1e8500a601c803d1c81002e07a8ece801300247a3800b039600a2005c0391c8200247a38ee70a9e128c8c38f3d1e863d14005847b0ac2004c74d84d9008210342148f3f0e9e1d8c285400b807239047a28f4300123d1c77385810a9e128c8c38f3d00263a6c26c801712f610340598f3e80133d0c01c8e411e8a004c74d80170af601ac77381f100aa03ac110871f0e4642a43ab874d03f63b0c0ff80091e7a121c3bf804308e50026075857b002e07c411087230e9a1c7c3ab87090e36004c74d800318ee1dfc004800b008601a407b406b807239047a184651e8a15ec24c80131d36005c0e58cdf08f6121c79e84d900d612b43b1875702c2145a035cf4301d63b9a02ac57d00263a6c00b840d082a3cf479f84d9016500e60098e9b00723b9a014c54f189a00a47f9405180263a6c01cc1d30071010e2bd8f41002e12947a5863b0d26145201ccf4300863d0402a8415007211ec0358f4900a218ec88a8f4a80a33d0c79f849700863d14070801700a101ae0ab8f4480733d0c79f80431e8a03840098e9b0072022437b874d0a163b9a021c04300ab3d0c79e8f3f175a12a4378405189661d8c3ab80ad0a2900f601e80131a56000c0288487082a11446c790db00aa07d4302872902b2208c2df4055890e472201ecf3f00a2121c0018d8f21b610540098e9b002e116c28d8deb1e863d24228803301ce125c591806d017e1b84843803d01b23b0c27a87288087116c79f8deb1e8600f476184f51e8e3b9c0098e9b03a615fc06d403d8d1e3b9a017d09b0e0e3072009cf3f00aa004c0178c9c8027004c01e8e41008601ac76140438086056c01e8e41005e3cf402a801709fe15a42b881f31db605e47a1403d9e8600bc79e801300aa15e424b817d01c211fa017cf43008611940178013011900be01784151e8100be2698f3f00863d1424b80550af2005c28987570ec63d042c68569094625ec8c3847b1c820384256401380aa00f4720801700263cf47a18ee703be3b6c0f58579039603ac110871f21a600ba009c03d1c823b9c0ef8edb03d6072c02a8579002e3d0c07582210e3e28b403a8f431e7e125c01e8e411dce077c76d81eb00aa15e400b81cb01d6088438f875708b63d140098ec3008e134c289403d80aa072c2bc803d1e7a038c6f58ee71e86036e06d801718fe06343738f470e423b32071cee71e86015401e8f3d01c6116c04081cb0af2005c2c681e304063cfc24b801319523b0a009c1ed192a004c38d403d807a038e0708f42807b03fc76181cb1e7e103c0ae803d002e038c6de8deb09a6011a0aec47d1e8503fe0e580ff0de62eb47a140ff839601542bc80170e42325477340e398fe036c647408d80f20232035c10300224cba034c2eb01ad01567a180431e8a055c07f8ee700aa011c0718ec28027421c84b84530026057a02acf431dce01ac7a380691e7a01540218deb02fe0694720815d031a066c1038222834b000c5dc84871e8105fe6f58f431dce01ac7a380691e7a072c0c6817f1c8106360758017006231fc37186e70dde1c84044871508f60f4a0bfc1cb1bd6010c7a28f4303be3b6c0f58a5880d7010c7a28f4301fe01ac0e5817f1d86011c6f58ee703e229620bfc04302b605be2ad84fe80d7010c07f806b227a02320aec0ff002e371412f88d080d701a479e80ff02060572034cee70842010c07f80691d86117c023c103008e05fc035406980d237ac071c07903da010c7a28f4301fe005c008815323b2072c0828c37206e3b6a034c15b1e86010c7a2858101d603fc00b806922aa066c3738721192a072c04640438a523d0c07f80171dce03ac0218f3d02de37ac0238f3f0022103c8ec80e302063b6c7618179a15e3be20b7c17902dd05f6001847b08fa2ee47204179802e010c79e91550dce1c8477380eb039631f472081df1db607ac110857f04de3d1a021cee702f23b0c008804282f33cfc22d868f1bd505be07f808c82bb004499640ff8a3631ac22e80ff08ca004454b84d109fd03fe09c851b0d4631ac22e843300aa20247a084731e92129405680ff1c1e3d2a0abc5811dcd) (ReplayFast.packedGroup 6 0x3b4c0ad84450866146c63584c102c202cc00584e901a204e44e580b70f320acc016836b007202f205bc3e714663e22005c1eb02c202cc76980651da6056c00881611cd211142198c6b1346053c08381050016034c8c28ef28167058473480111da6056c22284330a363fb40598245029e019405b8575020e002e43e8d0d001502ce28d8fed022e058473480111da6056c635813911ba059c40a81b707ce28cc7788ec91f1a05cc059815883df05840f781eb002239a40f9c44308423b4c08481f322be07d60bf911e83e7497c08941ef83d63b4c73484430022146c26081ef151e0d4c1b7811709d107be0f78b95218e2e420f7c6950a22043434941eb9da6146c260868b1275074e5cb8b8303a3332c56a402d805a1e64964404f8a3631ac35486a71cd2272c0d083e703a2407416d86a713960684354804f07de35ea0e8c51b0d5231ac3538e69139606841f3885b098213a42798637015d073e36486a4839b345c017419588b6444a032c065032907067db8372837f19f450f416f9846309435a404b8d1a20d201fc28905160a14387803f20220b8a01fc16100961c3c0b78289051600441429049007e1fcc69581bf1d5e3a9474f8e97058643220dfc17f01463cac7bc82c31ebd00fe025870f02de0a241458011050a41241f88f13007e07040df817e8383043c7318f791ebe433447789ef05da047c3c141bf851635fa01fc03f11c1012e025828905164044595404b8e1e05bc144828b00220a14702827f080a26dc188804b0d9646fc82481610212070405181be83832ad401b86151e5a3d841618f7a809713bc02589ea837f1cbc756416f85120a2c20183c7226605bc35e41bb82c2238205bc0b71d6e217c27441ab87b60efa0d4cd1702ad0696017881d02ad066e210811709dd0636008811282ff04340088017024635841bb92eb25ed04360868957129a05f62f6810882f31aa49854051836e01420afc7fb175105762fe8683203d055e0ac815702b21a2c8b2890d0822241a0adc011074d056648880ad0d2624420abd26f121d04ee1cd844900ea1232098c3f51a2e0c5c1218e8f05c503961e8873f07ee0c8c072407580ea3fba08ac6a7022904460888366825b168495c4025804e0092089c1611535013e353804e81834cec060410b823e075a07fc5cf071503ee121810a81eb11347da40eb8252359c61d82430842498a072c35323c2466c7fb9007094207c48dd40e38676384c131911081c30f6444940d981c2292c06c80db150903860b091ad150d036e208823881b305849378a8681a313041be40bd8666096a05cc011147602e400780db017a036434a8acf0a7e0e940688e0881b305848d68ace817302e4563816104ee2b3a05cc0111476058405c40bd959614240b08acf20920384566860f01a21aea05ccacf017a036407080b9159903860b0926f159d036e416890a817b2b2428e80bd0022412406d85e724de2b3206dc3e701a22a844858a3b06a638047d540bd874a14fc5549049159a034406d40b9817214fc1d287311fc22b2405e80db87ce179c7c740d99216448c4ee898881971b0483340bd8d8a0342059c81d005d028e47789ef0246284204cc74112e5024e121824b18b22e0a046ca7d224626f203ac01b0f4101b63448f52805f01d4017808d120609dc29988fd209223cc1e890b111f601b447a8c69252223e2017c0750d1641ec017408da4de01d60b08904805f23ec345916511e600bc1e8901b11921af42ad855d1ad223e2036c8fb095616b431c81bb062901a645f86c71ffa15bc2b882aa80af187411c40558e860ca2026c92923fe236a00dc05500361b1c00680570bfe01b40498be700aa1b1c036801b00ea0134008800d02621b1c041801f0ac21b04364801d1f6a0d442ad86bd078e0f041508161011a3424034409381260e42036c01100d90236588813b22ad013600880571fd201b4026839080db015c2ff806d0919015e220805500ae006c363800d00ea1abc2ff848f17ce03c43289189011a0d8c0e8408d803601d4218802c80af004400d80550d9211ac236806d0106007402b804b0ac2023460683c0811b08241f682ab248901d6013888080db015436480830aea11b42b0850e80c30f6c1de405580aa018435385ff21f2020c2a785370d6901a64ec8239224e2dba030c01b00aa17fc5fc823f201a11ac8f98f6c80ab17fc35386b50bfe123c333897d003617fc6508be68037018400d8069125e01b43b586ed013e01540df85ff165a2242036c01b19b5018600d8069125e02641588cdb01ad01562ac867d2592226a00dc0550bfe1a9c2a7846b0036018403686b480c319a419f8bb7077e0f0c3c5809900c101b619f801b08da17fc448806b85d246fc04f82b30059006e02a846d08d6153c013801b06ca20dc5db876b19121b2443e405580aa3acc2a984cf00d2027c1c740698bfe123a030c5ff05ca0ba41c882b310850156008808280a3032c1e140438ae635a2020cfb7230100f615883e1078100e6026810503be053a017c8f311e223dc47d802f24de240c01c91e31f9641a4208876e8073049c481402f9c924092014c0a103c60e7c19d830522b5005e50281a8802703941568035177d003e009800f0022299c1a980130052005c5ab83d115320fdc389892c80531b94009401780261b048f18b5a8027))))) (q (q (q (ReplayFast.packedGroup 6 0xb403e807f020e3c1c92581010f4a01a471088830a5e3404436410780fa21fc6808549195621a2080c07d00fe346492588790f4a34043448f5310c1030e01680010f7e01f4680800b0f7902de016800100fa02dc6c587be816f344c016813900fa362c417409d9a8a20aa016c02100020714016809d016e030c91c8897029e49b2061cd251a261ee205bc09d004200040e280b7261622ea05bc0b70042030c00081c52616071403f8d091c3a22a2061c6c10d86226205bc021000202dc36087b0816f1b94010409d805a008409c8827013a49bc420409d827200846928523106100b60108001038a04e403f9005005a20f47838840805b00040e28021200a181c936802d00021ed2016c02100020714303926d24721f2c6898896804300b409c884500021f4403e807b03b607646898117042622743d69153004100b600087d10272211403e807b1112344c44e81db022e36047918872804321cc6a28166800300044608001039e00040b3800100421fac000807d00fe230468488ad24a2422c444802b8cde221a010c00100fa01fc083815a800304e485880008013048c007400180020034004800100f601fc05b83e7047600ac3ea83d11eca399c0108821063e3df418080c2804301fc3608e531032342440f400980fa08a45a6807f00420024016881307ce0f447b4402d80fe002401083e707b23da2015c02b00fa01fc1d840098056002401681df004201f403f83e71dda3a8404e8b731d8e05ac3cb8fe702ad027603f852b1ece15f40fd402d804201ec03f802b07ce391a015c3d12285008600480010d0244140d085510d162992004c00100120aec15e80d500563c32004c07d00fe3b8403e807f1dbe07ec2bf8ed680030454000802d0042167c5288009234500860048001022a00b4010809d00f601fc5f98101200a04f2080c07f00f629b45f98220813b00041f3802d00120402010c001022a43cc01083eb03420024016807d00f61e22010c001022a2552004c115005a1a2c00480d30406081c2cf8c650a4e106a004c115000200b425b868b0d0201ec600859f20fa153433f857700f601fc72680d5094e16a47398e6b0f4a17247384001800200240d78c6480130004632800100120ee4457915a80130e040d9809d000300b403d817900fe3934159859f0012399c00081150042156c3bc822f039239b425583d1108100860bc807b005a39bc08a80211c6d040603d807f1caa394435b8e46800300b400081e6804301f403d807f1cda15fc43b908b112d00060bc86a9005a167c985807b00fe39341dc8e6703660acc1dd810100421f8c0a480011c76397c3eb82871c4a0e24721410180f601fc726801f02020e8c3d2862d19c21c3c7214179822a11d406984a303fd045601690ab0022045401686070d4e4c2c0e381b1097601ec09e81f3036a399c0bc8e72836b1a9c9858115005a071c2a8846d036907ce03e807f103e33a411c41b58d4e4c2c0e381b50d021a2c4488800838f01f403d807f0b3e38a45418e7d1c6638ac35b81c702f3183c0bc8840838f207c511883c822b1a9c985802d00fa01ec03f823b03ee04547148e7d038e38aa08ac23b022a07da0e3c1c91a4a05e61e68820822b1a9c9858222805b00b40bc802d0c02268411a81fa805b089c0fe81c7108201f403f81f3022a07f405081c70136008c33789b1117600b43fd84cf0f4a156434484a3255d071e05081c6847701f4114c07f102633a400887ee838f01fc69281c683f720c40fbc07d00fe3f9c05c411580fe0454360822903f606dc05081f6846b01f403f8d97105e3f9c40b422f80fa152443b4229822a1b04113c07f03f602840e48d971a4a220a111c1b703ed088652886810d16477c283847101a6485a0ffc4c708ed07f603f81fb912e3c1c44c41f7839201f403f8d25108207ce7f38820839301fc42541c79e0e212208ac681022a053c35a41a192aa49d40e4411580f601fc35486a7038e06845f98115180106860e38b490d4e1aa405081f300120afc0d080d508e907ce0e3905900fe314468d877d18aa348208ad275022904e609c82ff03e507160e281c68243048401741f3918204e40e7cd19115a01a491c88c4833301ec03f82cc8273066409c91ad1b2e22220ccc139113a21dc824851d1b02003a09cd1ad0271053e008800082730044408814f1182004409c87d100fa00340db803d0fe248e446290e1033219a46458bb70946035a09cc13902cf0044408413980fa01ec0b387eb1a8a21cc0ed81390a89059e3fc887300fe2d044628f071181056e6748824829f39644124139884201ec03f9009115a1f24224884e820f0b040064105986a308431f8c42817b344c3d940b78d5214b2027c9a915ce085c59c403f8fe200f420c40399e0e257a005c31d009e002c0e78e69002207ac01c816103e500e600587811cd2110c0f5851b007e00e47f680b68073002c19d80bd007e07ac7348443016e04e400580111cd211142198ed318d620543f4803901a21ac42048cfd08c5034689a82e8817b39a40f58443007e31ac008844508663b4c0a781050fb602de0b091ae807f31ac734800b03d610cc769851b028e00fc059c161021100fe4e5862d08ca00fc7a8400b809e002c1ce81eb1da6056c734851b18d60584707862d0bb2272c7cc400b9cd200440f7860103d6) (q (ReplayFast.packedGroup 6 0x17ec1508d8b2522067c1e383ab07820562010c04112a600ac0108923002200bc2618b41166223ba020c02b00821654856404192ba008449187c70be900e6635802b805600e44af80210f02248a01cc039054200ac4ae8d092566023c4a940398042248c0158937009a00e41218a910082254c19d86ed05c224a425880812361010601089231c2600aa01cc02b00720084709892280730084491802b12a60cec4ae8937002200bc913892906e6456c7db402b809a2574008802f11de00ac0208501058e00e2020c95d0022019402084c50bf617e42ca8c45032d0106008802f008206a2032c011005e01341218039048602da015c8ef12ba00ac12180650a020b3a032c24300830044017804d007300340e0402b809a2574015800d0a02010401c8011005e2574477804d001a140480489530bfe10fc03f88ee80832574026802b001a140449b894b0042248c494804100ca01f478987011a2a257c47388a112a501f6026806512ba003428080111c721314026802112463a2c2588e4e80cb003415d82bd01aa32c2020c95d009a00ac00685010022010471e8e4d098a0af46e484b11cd901064ae804d0056003428080411e3e0134015804112ba00342808011098a013401089231ed63a2c2584041801a0aec15e80c724fd00ae47780111f6e054c0208065005602a405588a70192007c2398e9905863a9a015c0111f6e01f4243802b24c61312032c011008223bc032807d0912121c03fc2cf12ba00441a284c480fb00440a98fb71d32316426240658022054c7db80a90156031c064801d003e0ae42398ea2809b0044032807d00fe021404e88ef009a033c7db81530152010406380c9015603c423a801d1d4e3a6415c82c31d45033e04e88ef00fa01fc46d81c312510276005807f11b600440178fd3126d01fe03e80650042248c365807f013a20fc33788ef0236033c2618de7239a004401788ef12ba008449181b702ae0d5487683c706c1033e008802f12ba0c840cf81b716b2055a04ec941013a24dc010892324d2156c652409da1b201fe03f824100fe0084491895d002200bc04e84c31bce1b7c067819f036e055c5ac88ef0ffa408c5a840cf9ac6027603e8929072601fc0cf89410042248c3658cab0a9101fe03f811712a601f44948937084a021492d894080ff07840cf807f001624dc0428d011281021601089230a4213b203fc021124607840cf895d12a6004401788ef16b2056419781a680fb01940108923002200bc03e827311de01fc4a9820b019d01fe010892300ca1b2c34181430c064a4c33989411036170c49b8421065e46da03ec011005e01fc88f407788421862032c01105a600ba015c01106e600ba010c011005e008403b802b00ca0e8403e4065813a257c363895d00ee254c04e895f0042180417c402b80ee254c0108011005e236c015892924f2002c49b402b813a257c03286c70056250400888390a1201fc0d290b70d52162449b407f8022045c7918fb680cb008400583f1002200bc03b88db010a01941fd82f100fa11ec4a5809d126e3edc6b390851e2d01de010807717a224a203bc02b128202744af8069129600843008077092624dc58f8ca480ef008404e895f08f61fda010c09d12be257400883f111de01dc494807f01d6236c02687c90902108408080690042252c0328ce51e2e02ac75f8fb6820323bc0088953098a2172075c07f00ee24a44ae88ef013a257c008802f001a01a44a984c50b32201c0d383730b6e27c449b407f92ba02744af8011005e055c28081011a2e492c4a9824325b6042203bc95d11de02744af8011005e17fc03f89530d0603ac80f815706aa01dc87640eb802200bc04e895f00fe254c2ff88db01d624dc09d8803022e069203fc95d11de004401785990496040410588db257a0dcc2db807f126d04064778011005e033e963815681870d4432d80bda40649c205bc15700220732015c02b12be0276208895c811f3fd4084402b813a056400883f1003624a405b8069129600ac477815d11b601340328abd03ba067c7db84c3011e1562015c09d02b2006c05b802b00361fda05bc09d02b2006c49486a7002200bc4a980b711de02f446d9279126e0e7403e40bd80361a9c008802f036e19bc03e839d064102de4a98011173200ba04ec011005e02743ff88da813b0f340088325005d0216491806507ed01f64a5892912a625740428937084a01f43b4895e810b254c4ae83690b32002c2628ad680ff045c3ec407d92a60da49138243098a180419f82e3054201ee1fc8a16805b298c4c2808513dd00060b080008043194c03a40018022000404e8115016d00060168001004200443e94021816e00b400080211a261f7a010c001016e00b403e807b00421e441098100804314f4010400180f601fc6a480010022008405e8779101502f60108001074a030c05b80bd1132033c52f90291732003c284866d10661c2c44740bd9a2602da000c0c3016e0004689879c8003030c0088001020e02f406c4107816e084c03e807b0203047c0ea40c3a162008205bc00100221ecc09c87b7005a1ebc05b8ff7063e1f3403f824304961f146228daf0f9502de000802d03321eba04ec001027201f403d87b7013a1fba016c0b7020200b40618107001e0456010807d00f6137c0ed41079b0221da080c0210d86) (ReplayFast.packedGroup 6 0x2b45d990bf1755005e00281b0800f00ac69b8bc122ea001c3738721000a005c0188035039634a401c868100561a0c3328d3f23e6043201cc02b031e060469d8c532316328a01ac03100562f040028cef0d0a1a1c0a9802b1a6e34a40c781811a76314c651838903da0fd403840318056308469b8bc122ea00c40158d37178245d400386e1212e44b40158d291a76062401a40318056308434086850d0e095c0158c21000e1b8484b8031006b314c8168ca2806300ac6948c2103c200e48968d3a802f001c37186ef0056005c61081771945005e0b4802b0d061a143438ad102a6072c00b8bf500622eb40448d2d08f60c6200bc1690d0a1a1c01582370206328c0b88c52800f00ac34186850d0e09e46968bff151601bc8b48cd317ea00cc0b48c211a520194568815301420c62002c0050056001c69b81c5002e0b0c3878d1c802f00ac00280071b4e010414186b313060212003c005006a001c38786830d021a1c00980171fee02b434386830d02005c015824b1756190431d862d1a85004e0158d3f19ce0b0c6914007800a1c3c01580050d6600d417180850026001a042c6830d0202b48644013805634fc67380130c5a36ea020c03500560a7a01ac2830466001401586690d5e1a048c68e051c2222940b0814901e1001e00382831785001e0028bd5015a1a04341802b17822f3c3208bab0d0e1acc5dd898310b100160158005000e1acc2308d5b05060212009c0350d021a1c31f811305e61a0c342919519da092c3758bab16c61d3490d86ac800b00ac043917504f6010400385c70d061a1c6d38d91049a118424b860b226e0014673803519da1b8c36e8d9f25e24034691810f002641941284087800e2f52042c2e925e2367a020c007005634fa003c0410056001c1418d28808301040158007178234dc2e38cd323aa1ba439a80dc808300ac0038bc11a6e039c2e386810d0a1acc697846108ca125c28480410506001466991d5006a1b8437190870dde1b74699845525e2104c5fa82e9201a0214128824f0116021c2f6877b027d01060158d29000f0704003863d0c8236ac230802b22ea07145ff86e31b321bbc25292f11806037c23d9264800f07042e380410506037401591750b8e1dcc3a490870dd601bc5ff8007038a115466e40418b8e07046a980410ee61d2484386eb1a9a463c0038454838b338c1418d528383228c34a8bcf0c8200ac34186810d661a1c5d58bc305062eec0e0885905d24bc45e5417d8bce05f20e1c5b1193107065dd85b117910216015808517ea2fa41618bf0837f107c5b741b5805634b46978cd3169633ba0d8c02b053106b667c933083531734084416d985e173460d4163903a2b520a4c6811c1d03c65198d7480fb1d74078402b82920a1c015807d17860a0466b80350b8e353466a8d52829319948f9802a80fb00ac332866105121782015c1490d0e1a0c340802b002e44a40fa402b8056058435786810d0a1acc3438d5b07fa35c4661828705260e7c6838bd500420e240bb8c6f0296040c5b9807c805705840a4802b0d0218b47078dba805705840a4802b0526402c5fe402b8d0204243348163115e351c519802b0369058e34080d30a0a383c6ae414982920a4c0b18d5b00f2050434a416382da052414986810212000c0d88d5a829305b43408149069206a40848163035a2ff40dac003036317346a641a9835202b40d6cce7051a356a0d4c349029205b40b1c24317fa0a6a0a4c349069614a496f816303d248d435986af0cc219a434086670a5244bc6088149176e0ecc6418bc51ad6316c2d5870c82db0a242328529050e0d2414483030cd21abc34086850d661a1c5e1827f003a009c0aa816f04ae230c62b816d00560f9c0c28d46834b181c050846d086212420d0c3cd252105ae1e6813081f703ec1b940fd8b2e48348f0911f07a236841fb873f01fa1894311816b020100ee2f3803a833b047c1b94001a3c600020ccc35506de28545ac41979fea384c0a8810882f327640b3d1230041057668b8ade82b708c40ce41598c4a04020a7c67b2589032e3c08ff50196235c19f82630e1e09aa0a4c2030915041e8f0919b09420f441a983f507ee3fdc80380e903e2041a08cc11902923fd49628aef1f3e19ec57892d520d62a720a4c011148e0d4c0b08af513ea2bc40a490b1001a0dbc60987408293291c1a98a9d054a43b208ccaed02322bd40a48fd915e504660a78aef03ca003c3448011148e149c5a7815902322a74665881d0d7a2ba4471874082331a240df8119221e471c27f84c9246e2edc85a41598d120f1c15281bf02320efc1de91c709fe150c101889f246d053e0a48af315da149c39d925e829349bc0b08af4828742c4007413d9fee29f2072c01105a629c2000c00101c904ee00084ea8273000424f411b800206b207bc00101ed045600091ea820f00048dd41018002435a078c0010e0503ae000904c819f000482740c99a2e02e205bc39f004102ae0e88b96811f002c04740a980162d4a04ecfd316a5023e8938b52810b021416382c91a1d021666782c519a501fe357840917f901f6190815280cb25fc1bc85868083171c06e403983122dca01bc10d006e250c06085e7021100ae181870f06d50086026894b0042257c01c892900561da42108e68804301344a5895d0082254c2cc80211282))) (q (ReplayFast.packedGroup 6 0x422009c025158a001c0098a1d07ba005a009c02500262b12012c007004a2e3c0198b830416004419f872d048604f2019c0030bfe494480f4025800e00945c192510c0622340198439006a1e6459580f4806b2e3450e8ac5002229f41aa914680672e343078007004a2e0c4469251143a00cc2ca867b0b46169407a90fb158900ce0128965170500c67fb8016804b009450e8031158a2ef45c64031804a082c0034025802229f4003839505422c9c5c64017802229f2003c161004a00cc00b8b8f0002001a00bc0110062005c0b0853d14f900ce0188161002e004470d8a7d002e00c470d80070066171c0834033800e005c0348161170603f40844007800e00c400b81610a7a2c02018c03102c2005c858804c806305840128011011900968588017802e49bc012402b81fa041a013c011149221ec08c4025800e0094013816116f5009e0b089bd000e41fc80d402582c22c0200bc027002e004406c80252246304c49c4027804a005c0038011004e4a7c5244027800e0d4c94f911f224e045c4fe8118802f001c008802502c229f45c7801706a6023c50e4025802225e40038995000226ea00bcb01227e2dea00ac0031c3d004e00892c714f9001e00891ad02c229f40038b832056002c0b091ad0022004c53e4007802246b40b08007011a0082003d1ad02c2001c5998015143a004453e8353137a024c7dd830b16a5001e0b091ad002a28744de801114fa001c00b8b7b224600841cf9123004212ac1a9906f084200945a9851b0bad00960948371048601e487e80250655005e8d68161137a004453e8353011a00841cf899d16a604a41b882430a7601e414f815b05360cd400e826904fd00568d6816100220234010839f03f1001e8d6800702c22e3a009c09d1379001e0b08013000e46b45c18781235a40aa009c007235a05845c791ad137a004c5a98129224600841a98371048609f2009d12307ca0082003c011235a058453e40058456168c2d2844f01e9000e0028003049a001c28486610d5e1a0434286b30cce01e4281912d008e310c617814b0282004a003c00300561abc359864f000e000c00286830cca19843408685002a36c403c80471aae30e414585dd02fd005600280170522005200bc003000a09340c386830d5e1a0434286b31ab605fc023816e802b001422d8003002e00546dd401780060014126845b030e00ac34186810d0a05fc1458047035a041460b8617185500560028d911b06339c1458b4b1a0d001e0038db1000636cc3408d8d049a172407740078a42001a009c5c90211001e002800708b6000c126802b0d661abc32780050d061a043428687002605fc00b80151afa30ac6968c5f195e35e431f849702a60bcc02e81ed0276163a00bc003000a00ac6a18dab18e635746638d9501da125c0f6828b24aa342a00ac00500560054694828b052206d200ac6810d0604340bf82f30c7a005c074801518c2172409c820f1735005e0028cb91966329c24b840f0b920a440e18864802b017431e82f3000a1a1434380e903da04e46c48c2f093604ec0194013800600ac6dd8c6f1a7e369c6c88d8319860bcc24d805d01da3be40f6807c800700140018291000a005c01586af0d66195c22d8003032200540b086830cca198434086850d0e05ec0bf8d3f19ce009c0518013245a0b242468f131811009e002801700561abc3598657002a1a0c34080030322199422d866102f605fc171922d1b3d005e0b08003000a009c1458016804f44b400a40179a0636c433286610d0236342f081a8802b000c00a8017000a009c343868502a6011c0189206804f0014001828b02c2199433086af0d021acc0a58c3908b605ec0b68108802f00140c88016802b001c0138015000a1a1c34280338b1e054a00ac6b30056009c174800702c2000c00286830cca1abc340868502960054397828b191a47cc86440278d02058400380210006001401586830cca1a14359828b006600d401b8027182e16c40608c8d23e618b2013c005008a142433086850d0e2b440a991d9004e00c40394037800a1abc34286b30296011c661817318dd00ce00286610d5e1a1435986870066052c8ec8047032900d600286851856011c657817318bd00ce00280030516142401586830cca198435786810d0a1acc32b85e10b2600da00ac02b182e308416480148063000c002802b032601fa00bc18b1871000e002802b0d061a1469480031ab6005c22d8a8d1aa635346a580ed0c82125c03c8ef90eb6434c3a287631b7e12cc23d847d124e2fdc78982c1064e0cb41789020802f001403c8d571ab6001401586830d021a143438667132e4764081910f151a00da003c0790009000e6ad802b1a52354c0038579000a1a0c340864125ae116c6a68d4b061a000c1428cd70b6202b45d54005800a001e0158a8c800b402c01c802b006245d40038005002e00cc03786e100b600d4320863f1986341c17780f70d7100d634186650d02369c8f9817e802f00d401c802b006245d400380050d061a143438017008230d4568815300ca0d7c70b40418d061abc34286b30d0e190431f8cc30296341c6dd8153214601946f2810305ae02546378d23071205c40798d710c2636d201cc02b000a37ec34086871fee044a01ac02b000a0a72018c461002e090c2108bcf000e1a0c3408bd50c82) (q (ReplayFast.packedGroup 6 0x1440b0802313b2004411c8043174200dc0cf810b0042007c00e91a680a3058401189d90022025411c4043803e1a9c019808b028d00de10f8161004600cc021803701220d044ec9123004209846238cbc806f058401b8033004627641ed922f0472448c010833b00b1010e2b98d64804700dc01981b7007a1fc4011809b249e010c06b4023806e00cc011805112fa0acc44d402382c200cc01b81b7007a01fc0118cfb0ab61fc45d984a3035646844668108806f058404480370022024c11c403782c22b7c019809d006e00cc1ee8238813b0584019807f176602244288ba116de2b7c5a284ab002208e404e8081090a46c42108cc90025027686881e6811305846148ade806705840088239146a0224009824b00660572044c16100662b7c0088239013a01a45d9808906aa0e2c3e092d504ea042430585a10d3d02760b0803315be02240b086bd21ca156c8b78c9281270ffc40e8ade806700440b08093174202744ec823900660084416911f24162dba019c6cb203a34e40198087240902a60b0820b22ee004a04ec16101262e8411c8161013a448c010899d010e369204ec1610d760f1c89180330041024e10f81610af200344ec8093012b3f4c5b7409382c20d4c2bc800d13b228d426080932242008428f80951766116408b83710496004c24a8b451b86139a04ac1610d923a2c7d68013168a092c157409382c20d4c2bc800d13b20e7c8908020811f002c5b7408d82c228dc3078a34810f05840088349006206fc88f8117024601bc01040318062044a038c729000d01be03c85290b3901160389076807f183c8b6854a806f00dc30380a1007e0694022809480cf06cc1ab40658aa6001a01bc33b0d561aa420480af0f020c4a009c013013a021c4e7808f011a023c0498066802700dc04e8b110026023c032806781620082032c03700de02ac00389cf15aa023c03290d100cd01be01b809d1622004e00981d2806f01bc008803680df02a40108011151e01bc058d123139d01be0088a8f01520084037882d06a62fec5b2406f801a2e5c0088a8f01520084037800681530274588858b000e024c8fe8ca516c90276047815f020d01be883806e80cb00440468a8e80ab38c478b4037806e273c5478167006e273c547808d02d220ec5478b351fd900de0098011151e00dc56a8edd064900de0098b110e560272012c5ff0d9200da009c05500262e5c054800d15a9004e01280110025009635380a100ca181c012803f034a100404ac0d11d7100960129057022e025201fc1a504b100960db8c6480272cfc05884c900262b540db8d9d12fa00fc43a401380262e5c03f8bab06760e7c2019011078e00940408d1481630084547800b16ca048c3d1816280ff1b2403f408780aa2c42037c00b16c9015600886cb00aa02c46d24055951e254c365882d23ce2d92009cba9002601bc5d592011769004e56a80b707e20044547835300260b04365857903962eac043860122160d0c03f83c715ee34d465b80e9071a0e2c0f682ef00aa089205bc0e1175102b66788d1681530f642bc83a921ca074c17d86bc813b00441e88b9725220f441f88007233613242ad809d0aa9028e8cc8006813b2e5c5888a8f033e4a4400381b71e4a2b5204ac163151d024e80e851f139e31ac0058a2b167e1cec3e4407f8c0201fa047c011151d02367e98b648117181c020408987b22b7a001c0031f39021e0018e18810b000c0a6407f80064a4a03ec003124901ce0018b3680e3000c63c406f800611e2036c00323a101960018fce80bb000c80f405b80064252026c0031b71011e0018ae4808b000c8f6404180061bd201cc00322f100de00186b480670e7c6d440278016003a009c0030d96181c00a90571f9e02846328b49211e101c19b4007800e149c8248013004e002c08c868b00222d3c43d8a48804f001c2939049002627dc00380130a4e41240138af900222e645244027800e149c824801304ee304c013402583c6347c17240138022009400980db14f500c63078238802700940188033006e00941e880110fea0fdc35e873f0d76086410682f3002500de01880388067004401740318ef2001a012c025006e269c01880331a9e001c5ba926f23c62de2019c031000e00cc9378b7908222dda019c06d000d00c601880328073269c01bc93d000e49bc208893e806b0f34205403386a60f4401989a71256368480383f507ee466c177855f0afa03e40804033801e20b449c4031a162001a012cc13000d004e2508114800f05840128007171e0cfc3c0865125622c02003c01114fa001c0008b00800f00c40038b830486009419d80130b6249cc0108025002229f445580a8802700940098b33000e2e0c0198425015100ce0038b8322e62e32012c01114fa004c599800717062874125836d06e6196c08b85b7084210948e78b52802f092c53b40078022001c0658b8d171e065c580800701962e3c0008a7c800f001c0088a7d143a005c56281991719005e00b8b8f004a224c5c64025800e00341e3907f1b52009433d835d06c629f40198b53105a02da019c6cb080e1704227843b0fc5009600383c720fe00346d48b51028a00741168003000e2d4400986a90dea0b740f383bf036636a400892c0802f000c00385fd203e00d2009c007004a2b140098b8324a246a45c68a1d0402) (ReplayFast.packedGroup 6 0xf60058055077a0a840b2803d0025015601c80df004e2144354806d06ba006c02a84b902320004019405582ca0d7400d801313a2007201cc165002600e41e082a1007b342400e40398d52009c03688510072082493383c71a1a0fb4338867b061e17940a286ba8073002c01381e117b600f401c88511a1a19c41ae83650306055201ec027040a1c6201cc67d07860acc01c88b517b621aa01cc67d004e2144686402782ca004c00e8599004e037c01c80551ddd00e601380df007a009c06f86cd0072059c0bd83c082cf009c06f816702f70b640f14167803a037c1e1867d0ce219ec003817718221fec18785e50165009e0138165002600740b380550b323bba0b3c01d02f602740b280130b323c0c0b3417b82ca004c3d3801c82cf197c25c800b0065009e0cf8d8b1a02009a01ec03d0fe203340b3800682f3004400d4177897e0f020b3c0e301ca035a0b2c1651992032c2e38145003a166c591878d0be201ea09ec0df027905760cf8166828f05740b78147054e048c05c850d20e905ce01886b880ef090c0088c3b084243f4009842500ed05c6027805882df030402c8fb90121059e68080de829b345c04540db80b205340dd4083a17e0072032d15700ca01441098ccd005d019602880d9042e059c07780db184e045c0b7818d00ca15747f890f70a8e142416f80e680cb020c066806482df0364028801b227e016206dc19f01b605b6066800682cf014469880d882bf150423a414f8a8211da003c555000d04f62ab800682771564003411f88d6001a085c1bd000d03ce237800681d711b400340e98ad6001a072c573000d038e2ba800681c315a400340df836e001a06ec4cf000d03362648006810b038c0af404da4de039200dc0dd0226006c01fc0dd022603bc01f8601003a015c059804d000e021406e81130f0200fc310861f01e20f34160813b01b233fc1fa821d042203aa026c0dd02261e0407880cd007e182c06e81130f02180402687372232416c597403f807e004c832801c81bb007401f87a7002500fe7fa803f003a02cc0a7906a807f00fc58380ee807f001c077803f0f0201a407880cd8342036201fc00701de044c00e8031112600fc1d585f8816b34c40774075863e17dc2ca82ca809f00748a480ee8037007406580130b3201d472b8781002601442cc80f10c0201541e083bd033e0d441e8919b0cbe156c05a80cd000e35bc00d8085009e036412191c51a2103363549291097203641ce80e680eb015403a80cd000e1e0407886a90c02013406dce8901b101d602a86a90c02013400e80cb0026166403a8083083a31ec3fd83bf016619c434c85da81a3447c08440ad80220422055c3d9011501de084824b0215015600580550c024a741e38077012b02cc877801c80ef1e041e38e9100ee090c00e80cb009e015404a924d04120d6a04ac3c71d22001c04a819f1a024a44007409580aa02541e1407b86ca0dea027c013009e489c03d40958f02068c1ad40778022006c748801d0196004c2cc809504860cfc328922b0b6e020c03b409580aa0cfc3764055867e015203dc00f0232406c021404f809e0fdc082405585420074065807b002500de3038891067a01aa00ec01d001600da00ec0ab003a038402a80dd063e0fd400e83d101c1015600e80e1012a03cc05580550a1202b494f80da80ab0254079801d01c202ac01b80d1015a036c10b8011047201542c281171fda04f2056c03700d2004c056821e81a30254079801d01c202ac01b80d101b6085c008823900aa047c28f802081a3146401b40958156025401b82a3002602ac00688eb0a1202b48608238815b092c1b9819b14ed00de06f803702ce03ca01bc0d1015600dc04ac0ad012900de068800d003a03841e880d1006e087a056c01d01c20f341fa8011015a08e2068c2c1003a0384068801104720f440b680db07ea0fdc35e86bb0002041c07482110abe1894075416d803a05b4003801104721a9c070806d0002037201bc01d01c202ac85980dd00d2004c1258d17006e02540d38509096903fe1e880fe82db037c25c801d01c20f44008823901ff4834083835301fe1aea0b3cfd3043d05967fa80b282c30584972416382c206fa009c161002503960b080e482bf05840cb402d82c200b2010c1610041013e0b0804e825f0584097415d82c22ac20adc16110b105360b083ac829705841e4414982c22902095c1610255051e0b084f0828b0584707414182c2198a09fc16112c104f60b08c9282770584406413982c22aaa08ac1611611043e0b08b1c821b0584594410b82c2280a084c16114c504160b08ae6820305845a340fd82c226a207cc161138d03de0b089da81eb05844b740f382c22762078c16114a903be0b08a4281cf058453840e182c22c6a06fc16116dd03760b08bb281b705845d040d182c222f2060c161142102de0b08a368163058451340af82c227fa055c161146902760b08ba2812b058456f409382c22ab2048c16113e5023e0b08ae08117058455c408982c2267a03fc161132101660b089ee80a305844c2404382c226d2019c16116e1008e0b0886e803b0584019801d000e21445d090f1011d007610f8161004605e401982db003a00cc021805104a60592028c1610046276400882390486067401040438046090c10f803782c22dbc6b389d8803b)))) (q (q (ReplayFast.packedGroup 6 0x90c42b801304961e6c05840ad8af200e40568091103a135c07f40ad88423fdc052c2430496215c0094045808a02940598421002202b405d8b851b0e008205dc05100ca085c2ad85850a12361472440b3814a01a400984250022105c01082570166498483a40b38d8e04240288c89042648ca056c01101b2058440e80250171029602280110086039c3ff80250115011602b80110036180405280ad008a03ec03f40ad802200d400d40a580ae004400d860102d63a4405c409f8ab605b202ac6a900aa016c3588e5280d743b400e40638486345c022837280c3490407b405d8956285c4d68647055216c45178484807b04fc40e402d80fe3f4c045401f825e494a00ac057002a042c06280d3035619f419d83e30782007415083630cf606e409d84090d620ba405f83d71a12004a00ac02d018e015c19882b10dda008c17080a5003e0f8435080d5002a0182016c01100ae00b402e833b002b015c00a83630cfa018c358803d02221022031c67d05c60eec01ec03d02750176035801f005a19f40118063013e035c05280f300ba0b8204fc0570f02334400e867b0ce21fec2ed80b280d70cec02b4063805a19f402b8607002a03ac09d83bb06760b8a00ac0150c0e0d9433e879900d6027c3fe82e7023e01761dd813a805b004402e802300ae1e04005812f0059017600e805d025a004c2cc80bc80bb007402b83f100460b04059805d0026181462c9197088e0544138405d8166166c307817d1126175430686450ba6017c17780ed092e0f7c06740578022015c009801d0046006c005805d0b3240c4906405d805604fa02bc0cb00a70044029801d001600cc208811880a7008c00d8fd3017603da012c02510a60094006805700a6017400e80ad0972152c0cf8062815b016c00285fd0319018e4498a091e0d0176029800b0022039a02bc0cd01c2037c0034053804a016c00285fd06a61ac4006800b00a604641b781170159014e00e800b00a60084208882d0065014e29292ee804b018c02b800b01d20094745801301a2014c02180c10496448c53b84670041014e02e8243049609f402940d186d2036c068402580c603a4354802481d3018c02b836900160d4c074814b027e0f44506801305a64b6c04a40e9a23e015a031c0630016015c0a4911e81bb04fc88f40bb80020222031c0bb00c6007206dc10d025203f205dc05700160da4894825680c7030c1b780578022015c05d8a4500ae02ec90286c90692102202bc057022602ec02880dd01b2036c10a8021022615fc01886bb0c8e0f1c03140dd81ba044a02bc11300ae037645f855b01b73c2c00e40578016014406c8057019a05cc2ad80db0042095c0eb819f000d036e0b9855b019a14a4569801d0ff602ca02bc0d90016039c7f891291c91014e00880da805b447c00d40199fea0a8403a400b8a3600640058a79215a0c241ea85a500a609b408181368017146c69580110016130428d910f13ba2a5c232400b83d602cc02b802d03d6004405d81eb0016004c73489a30842045c64081ba817703c405d8ad900c900b60f580570016004400c8c6b0a360ce4428802101b6037406c8051005a08540ee81171a5503760f58c0b0025015e0f5800b0022004c05985970a36130402d84e9022e447c00e805901de015c87d4019801607ac0748c9d21b2108400980190166004406e40198982146c4d184f3026a2774074837f14c21a3415a801881d3268c28d84c103de44a427940dd8b2e16dc92f815a815b05740f0407ba58e004a03ac0ad0165013e02c83a9009d01ce208801c8093067c06f8fe301dd011603f8129011501060a7803d90ea001a002c03d000a0124354801d0972016c03d80b30b4201040398044808300f4002804900aa00743548023001a010425c807500f602cc346810f1e16156c33e835d01e220b465f802080f741ac1a8914a80eb016c02a801d00da03743078075054201ec3c240dda3c21874083818c815b00740a28358800b016c0568243004616fc33d8004815b004435480ad008200e2056c2fd00b60a8c366806d1e46045c1b980ac814f2cec010405b8072016c04b80a6815b02b408940bb87a203c202dc0110026016c03680bb1732049c08940bb8d520104009806d173203c2056c12701e1029e05380ad00da008c00981a7014e092c284837314ee045c26c8d2b0219029e00e8013014e01b2054c01101e1029e68480a7058e1f7424140a78fba42fa036c0230022016403680af0072029c0098069000202da053c02300220164036802b015d025e3588023015101b6428803880bb109453b40498046030400880e700922e640094049809202cc00880e705a6472a024c05500661aa4024804123c6046202ac02300b90126007925d007b037c01e4047833e43dc06f403d804600f433c867b0cda011a01ec039007a038409e403d807200f4354804100460154003839703c62f6c02483c302ee1e6406380eb014d0126024809701d61e2c3c94055807200f4011867d01ba0f0c3bb8fb508e610bc04b801303c602ec2e1403d81d205b201cc0230019009e21287688047007401c802710a200f483980df035e067c354806d070e0fb44579247061e456c0af805500160b041d4860f0a9234047bf8f6f1eaa15942b1811900460c8c34e4055804e2144354806d02ca004c087802b02f1) (q (ReplayFast.packedGroup 6 0x443a020c0571fe23a3406684f2800b0014020803480db006488f80d90a1a136c210806c80df0044019911f0032036403780378016086c0b491f913c2466c286803680df002c0b480270d62447c00c80d900a2143427090b70842001c8b0855b07061ae2020c73f063e478c4f4400d80320032019c0110032447c06c89a7006500de7f8855b000d00960058027019a001c06f80e501c6078409d802515a20d9401b804080db015c22e4007819a015c003406b81be078a003c05506ea001a00dc00b0035017e008806b00be185402c803280d7017c0089129005e00644d380d880bf017c30a800b00a20164894882d007d017e1e883f50c464ab402f8da106a6447c1e883f703da28a48cf811a803b0a2c00e4069850e0072032c3f700a101761a781e0802b0f4402e801502420142031c21b0a1a014200ac0150131018600a842280bb00543a0405b802a0612002c1e500090166937800480af149c00240558d160012029c6890009014600a8118809f00544b9404d802a0f9a024c0151225011600a891a80870054465403f802a248201ec015123100e600a891e806b00545274033802a294a018c015149900b600a891c8053005446f40278dca001200dc01b119d009600a8d0c804700541e886d6804300541e88118803f006c4bb401d9b46001200dc0050286005494f8118803342c40024015a35a0012004c00901b1004e06f83be801f00142938124800b002c0088005001e00940b8400f82f2001600d80210032003c0488035000a022c00e833b010a004c0198b2704860a8417086ed0102024c01f91b0801f00d400f8015001e3f4c07c401580460094002801d018635b400a4023803a325c00240218582009400c801f0059006600f83690032095c40e401980420d541d48019018202ac0354019803e008492083a900320072010c01f0752018c16d801a803f001400d801f10a2008c01c80b9011600849288263007e009c21685830ab601c444340278a1a00c2010c01f004600e4045801b10a202e400280130042009c0494021803e008c01c808b00360cec3968243005235040104039803e0f74976801f0036214401180390676072c01e839f00f2404414a403d803a004c002863900360fc40108fb91a2e003c0b1805d021900e600d8005010a007200fc01b10a200e41b480050c72007c01e824318b20074021802102de051c0cc80750116048c03b4043803e00f4121801d18b2001431c803900360e7c03c829f062e0d1c0438647028200fc5ac819f22c500fe05c84ab012500f601c8032803f016c00f8033806600846a0814c8067006c1a9914f00dd007e02d8013049602440028639011a4b52002c01b000a1e0401a801f007200cc01e80c10116345c1258e8b002500f6019803f000a006c09180a6803f004400d801f007a00fe008801b000a1e04012911f02e100f61cf82568067006c0028781004a0044077800500361e04027401f800a35fc00d401981ea452403f4005806600d404e90f1007a009400c8005002a090c008801f022500f60c6808f006601840478019007a0f740c6403d807a004c04780110226056c68b403d8032023c0088113208e345a01ac851003500660808033003a00640099227006a00440ad40358022040400e80330032004c91382430256006c08988ab00630b6c0104019803a006c01880191c2500c605b91490079006e00d8031031a00fc01a801b0062052440e8053011d00fe00d8035006206340a4881d007b00940474031806a00c400880dd01e100c600d8035007e0114021803d002200c201ec03d006a0f3435f855b00220192021c01d0086183c893865b0be9010e00e813300fd00fe00d803f0116004408c803500861ffc0734045803600fe0298024800b025c0024035806a008c0124035876600fc1928034807f00d400d808f000204e201ec01101dd00d6054801b002201cc089401b802200fc022803501b2006c02a80ef1996466c024809e8037036400d8051004a02d201ac03d1a2e00f41d483b3006a00fc02290df186620741fb83f5058602c46658c0f1b4100f601f8045007a013402a808b017222ac02c404d806a009401e8069011500d601f8045007a015c01a88ab009a016405c4069989201fa02cc3b32336478488f8da1020e1cfc1fb855f023a0562026c03f00ae18041d98130806b015c01f80350115011601f8011008a013407783cd0d8e10d435e404d80360092022c03f00d200ac009403f808a01a4009801101e200fc09c803d076630cc150808300d2004c121824b18ea02ba022c03f027204541ec8ccb075e4b84066819f0ab6001a01fc057004900f6008803f01e201140578057027200f401f8045015e046451e80b30209011601f801101e2108402280550272029468b4045802200fc07882c1023202249208025027100fe2108011008a015401f808b01ce00d4060808b00f617f402685c4807f011402a8011084201b407783cd007e109402c403f8022015407783cd007e016600991ef012900fe0088055007e016407783cd1b0e008499183f501b20c5c05d406d808a01540368601147a02b4059c421084a3cc400940ad82d6024a036c045015a0154059806d017a01a406440bd8026032420b89e3004102ee3638651191200743059313012501b60368d17012102ce02280ad0842) (ReplayFast.packedGroup 4 0x3c00b8028801f014c15a80570096009c35586b100e219e433e84cd23e601f4448806901360ba2004c003002200bc4a8802b007d001e0018011000e006c7e9802e800f000c46c8043000b0044000802e800700440058007000a000c0918051003240840044007801600140018123004100160058005003a008c0b48003002a006406c8117008e0782002c01901b205a435e855b0aba001a001c0190016447c00880d9000600742868005002600cc0b48153001d004e00880d9003a143401183c702d2004c00f401d80160082009c00b01b205a410d801d014601ac0098365046d0076005805121e20362001d11f0022036400281690006013400e92910049007e7f88024803b002c0b4911f002203640a9801f0a1a00cc007c0571d19000e02b8011006e447c01a8005001600440b480270d56000c5b9805c8007002c02a801102d205d400e91d9001e000c0ca8cc8806f447c00880d9006e015c7584037801614340318064806b002c06c816902a63a1c019c21b042a013a018c05f0d7500160198011001601bc88f8169006200d402889e1063e001412480d8800b002c4f0805100760012018c03113ce0c7c01b91e3000900de01880d900c20fea01ad11f00da179c00280d9006e05a406c850d006a010410a804f247601c602b84f31186))) (q (ReplayFast.packedGroup 2 0xc008802f001600a40288fd3008600e48a4800d02ad00060018011005e00240228001173200a2000c0030002001c008802f001e0f740ab400f800e000400880a103c6002c30380a100ce079a004c009000b000c00240018022000c017800700120004005802f00a201140248425003200f425585d1005a) (q (ReplayFast.packedGroup 1 0x4401783d112b643bc0834005800a00060058001000600440178051007e001c0048353224e00e40218019007a325c012400980b63fd4018802c800f) (ReplayFast.packedGroup 0 0xb244a400180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39785 : (runProg 6 (evenMask 217) (s39785,get4 s39785 0) p39785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h37 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h110 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39785 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4294,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z5261,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1650,(R Z6080 u37 37),Z1650,Z1650⟩,⟨(R u126 Z2813 126),Z6852,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z247,Z4638,Z247,Z247⟩,⟨(R u84 Z997 84),Z5398,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),(R Z6256 u28 28),(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7069 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4795 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),Z5630,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2238 107),(R Z6432 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3388,(R Z7457 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z575,(R Z4948 u117 117),Z575,Z575⟩,⟨(R Z1339 u94 94),Z5825,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2472,Z6620,Z2472,Z2472⟩,⟨Z3854,(R Z7723 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4411,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z780,Z5293,Z780,Z780⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨(R u63 Z2840 63),(R Z6899 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z293,Z4675,Z293,Z293⟩,⟨Z1023,Z5514,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z6304 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3120,Z7109,Z3120,Z3120⟩⟩,⟨⟨Z453,Z4835,Z453,Z453⟩,⟨Z1198,Z5710,Z1198,Z1198⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6484,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3472,(R Z7510 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z606,Z5005,Z606,Z606⟩,⟨(R u84 Z1438 84),(R Z5848 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),(R (R Z6668 u37 37) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4027,Z7775,Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4459,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,Z5337,Z859,Z859⟩,⟨(R u100 Z1751 100),(R Z6164 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2897,(R Z6961 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z317 7),(R Z4715 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5562 u117 117),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6340 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3301 126),(R (R Z7200 u80 80) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z479,Z4881,Z479,Z479⟩,⟨Z1222,Z5744,Z1222,Z1222⟩,⟨Z2295,(R Z6528 u116 116),Z2295,Z2295⟩,⟨Z3547,(R (R Z7591 u28 28) u37 37),Z3547,Z3547⟩⟩,⟨⟨(R Z646 u69 69),Z5037,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1497 u94 94),Z5986,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2610 u116 116),(R Z6725 u37 37),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4094,(R Z7845 u104 104),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4567,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z5369 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R Z6206 u99 99),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨(R u121 Z2949 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4774,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),Z5584,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6380 u37 37),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3351,Z7340,Z3351,Z3351⟩⟩,⟨⟨(R u107 Z523 107),Z4921,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1271 121),(R Z5775 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2411 63),Z6572,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3690,(R Z7651 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5198,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1581,Z6036,Z1581,Z1581⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6784 u80 80),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4302,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z751 71),Z5271,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6094 u116 116),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2821 u117 117),Z6887,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z269,Z4643,Z269,Z269⟩,⟨(R u84 Z1002 84),Z5403,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1960,(R Z6268 u99 99),Z1960,Z1960⟩,⟨(R u121 Z3046 121),(R (R Z7075 u80 80) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4816,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z5636,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z6444 u116 116),Z2242,Z2242⟩,⟨Z3415,(R (R Z7463 u80 80) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z582,Z4972,Z582,Z582⟩,⟨(R u27 Z1358 27),Z5830,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z6634 u99 99) u104 104),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨(R Z3959 u117 117),(R (R Z7735 u28 28) u37 37),(R Z3959 u117 117),(R Z3959 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4430,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,(R Z5299 u117 117),Z784,Z784⟩,⟨(R Z1734 u36 36),Z6136,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2857,Z6920,Z2857,Z2857⟩⟩,⟨⟨(R Z297 u69 69),Z4683,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1038,Z5518,Z1038,Z1038⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z6312 u28 28) u80 80),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z459,Z4857,Z459,Z459⟩,⟨Z1206,Z5715,Z1206,Z1206⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z6494 u28 28),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3491,(R Z7527 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z621,Z5010,Z621,Z621⟩,⟨Z1447,(R Z5858 u117 117),Z1447,Z1447⟩,⟨(R u121 Z2548 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4038,(R Z7790 u104 104),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4539 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z881,Z5344,Z881,Z881⟩,⟨Z1755,(R Z6174 u80 80),Z1755,Z1755⟩,⟨Z2908,Z6974,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z322 71),Z4735,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5567,Z1088,Z1088⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6348 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3305 126),(R Z7248 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z484,Z4886,Z484,Z484⟩,⟨(R u84 Z1226 84),Z5761,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),(R Z6536 u28 28),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173)⟩,⟨Z3613,(R (R Z7595 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z651 u69 69),Z5042,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u27 Z1554 27),Z5998,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2619,Z6744,Z2619,Z2619⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4575 u117 117),Z141,Z141⟩,⟨(R u84 Z906 84),Z5376,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,(R Z6214 u104 104),Z1898,Z1898⟩,⟨(R u121 Z2953 121),(R Z7010 u37 37),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4779,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),Z5609,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2185 u110 110),(R Z6396 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3357,(R (R Z7416 u80 80) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z546,Z4930,Z546,Z546⟩,⟨Z1288,Z5780,Z1288,Z1288⟩,⟨(R u107 Z2428 107),(R Z6584 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3727,Z7657,Z3727,Z3727⟩⟩,⟨⟨Z705,Z5203,Z705,Z705⟩,⟨(R (R Z1602 u91 91) u127 127),Z6046,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2668,(R Z6796 u28 28),Z2668,Z2668⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4307,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z768,Z5275,Z768,Z768⟩,⟨(R u1 Z1668 1),Z6108,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2828,(R Z6891 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z285,Z4654,Z285,Z285⟩,⟨(R u84 Z1010 84),(R Z5408 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u110 110),Z6280,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R Z7080 u80 80) u116 116),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z430 65),Z4824,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5641,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,Z6452,Z2261,Z2261⟩,⟨Z3427,(R (R (R Z7474 u37 37) u80 80) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z592,Z4977,Z592,Z592⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z5838,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R Z6646 u99 99) u116 116),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3983,(R Z7740 u28 28),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4443,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1739 100),(R Z6144 u99 99),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2874 u117 117),Z6929,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4698,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,Z5545,Z1051,Z1051⟩,⟨Z2054,(R Z6320 u80 80),Z2054,Z2054⟩,⟨(R u126 Z3201 126),Z7141,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z467,Z4863,Z467,Z467⟩,⟨Z1210,(R Z5728 u117 117),Z1210,Z1210⟩,⟨Z2281,(R Z6508 u99 99),Z2281,Z2281⟩,⟨Z3503,(R Z7532 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z629,(R Z5017 u117 117),Z629,Z629⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5866,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2576,(R Z6694 u116 116),Z2576,Z2576⟩,⟨Z4058,(R Z7809 u104 104),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4557,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R Z5348 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,Z6188,Z1763,Z1763⟩,⟨(R (R Z2927 u104 104) u116 116),Z6979,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4744,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5573 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),Z6356,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R (R Z7255 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z488,Z4891,Z488,Z488⟩,⟨Z1235,Z5765,Z1235,Z1235⟩,⟨Z2339,(R (R Z6548 u28 28) u37 37),Z2339,Z2339⟩,⟨Z3641,(R (R Z7612 u37 37) u99 99),Z3641,Z3641⟩⟩,⟨⟨Z657,(R Z5047 u117 117),Z657,Z657⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z6012 u104 104),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2632,(R Z6759 u104 104),Z2632,Z2632⟩,Z4115⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4582,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z910,Z5380,Z910,Z910⟩,⟨(R Z1919 u69 69),(R Z6228 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2957 121),(R (R Z7025 u37 37) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4785,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5613 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2219 107),Z6408,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3375,(R (R Z7444 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z551,Z4938,Z551,Z551⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5786,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2434 107),(R Z6594 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3757,(R (R Z7680 u104 104) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z714 7),(R Z5231 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z6054,Z1606,Z1606⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6839 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z775,(R Z5288 u117 117),Z775,Z775⟩,⟨(R u65 Z1695 65),Z6116,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2833 63),(R Z6895 u37 37),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z289,Z4663,Z289,Z289⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5413 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z6294 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3104,(R Z7089 u37 37),Z3104,Z3104⟩⟩,⟨⟨Z446,Z4831,Z446,Z446⟩,⟨Z1184,(R Z5647 u117 117),Z1184,Z1184⟩,⟨(R u107 Z2269 107),(R Z6468 u99 99),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3446,(R (R Z7488 u80 80) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z596,Z4985,Z596,Z596⟩,⟨(R u84 Z1434 84),(R Z5843 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),(R (R Z6654 u37 37) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4010,(R (R Z7758 u28 28) u37 37),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4451,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z5327,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z6154,Z1744,Z1744⟩,⟨Z2878,Z6947,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z310 7),(R Z4710 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5549,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u57 Z2089 57),(R (R Z6330 u80 80) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7192 u28 28) u80 80),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z473,Z4876,Z473,Z473⟩,⟨Z1217,Z5736,Z1217,Z1217⟩,⟨(R u100 Z2285 100),(R Z6516 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3521,(R Z7578 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z637,(R Z5032 u117 117),Z637,Z637⟩,⟨Z1487,Z5968,Z1487,Z1487⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6708,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4079,(R (R (R Z7821 u37 37) u99 99) u116 116),Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z88,Z4562,Z88,Z88⟩,⟨Z895,Z5365,Z895,Z895⟩,⟨(R Z1791 u43 43),(R Z6196 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2945 57),(R Z6986 u37 37),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4748,Z334,Z334⟩,⟨Z1112,Z5578,Z1112,Z1112⟩,⟨Z2151,(R Z6364 u28 28),Z2151,Z2151⟩,⟨Z3325,(R Z7298 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z492,Z4896,Z492,Z492⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5770 u117 117),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2346 u110 110),(R Z6560 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3647,(R Z7641 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5052 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6028,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2657,(R Z6769 u28 28),Z2657,Z2657⟩,Z4214⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4627,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z940 u20 20),(R Z5393 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6240,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2961 121),(R Z7038 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4791,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5626,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2228 107),(R Z6422 u99 99),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3382,(R (R Z7450 u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z559,Z4944,Z559,Z559⟩,⟨Z1328,Z5820,Z1328,Z1328⟩,⟨Z2454,(R Z6602 u99 99),Z2454,Z2454⟩,⟨Z3799,(R (R Z7695 u28 28) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z722 7),Z5240,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6066,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181),(R Z6844 u28 28),(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181)⟩,Z4287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4295,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z5266,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6082 u104 104),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2815 126),Z6884,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z265,Z4639,Z265,Z265⟩,⟨(R u84 Z998 84),(R Z5399 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),Z6258,(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7071 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4796,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5632,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6434,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3390,(R Z7458 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z576,Z4949,Z576,Z576⟩,⟨(R Z1340 u94 94),Z5826,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6622 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3866,(R (R Z7725 u104 104) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4414,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z781,(R Z5294 u117 117),Z781,Z781⟩,⟨Z1717,(R Z6130 u28 28),Z1717,Z1717⟩,⟨(R u63 Z2842 63),Z6900,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4678 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1027,Z5515,Z1027,Z1027⟩,⟨(R u71 Z2018 71),(R Z6306 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u116 116),(R Z7112 u37 37),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z456,Z4836,Z456,Z456⟩,⟨Z1202,Z5711,Z1202,Z1202⟩,⟨(R u107 Z2274 107),(R Z6486 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3475,Z7513,Z3475,Z3475⟩⟩,⟨⟨Z609,Z5006,Z609,Z609⟩,⟨Z1439,Z5850,Z1439,Z1439⟩,⟨(R u121 Z2541 121),(R Z6672 u37 37),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4030,(R (R Z7776 u37 37) u99 99),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4462,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,Z5338,Z864,Z864⟩,⟨(R u100 Z1752 100),Z6166,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z6965 u37 37),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z319 71),Z4722,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5563,Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3302 126),(R Z7217 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z481,Z4883,Z481,Z481⟩,⟨Z1223,Z5745,Z1223,Z1223⟩,⟨Z2308,Z6530,Z2308,Z2308⟩,⟨Z3548,(R (R Z7592 u28 28) u104 104),Z3548,Z3548⟩⟩,⟨⟨(R Z647 u69 69),(R Z5038 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1498 u94 94),(R Z5990 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2611,Z6731,Z2611,Z2611⟩,⟨Z4098,(R Z7847 u104 104),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),Z5371,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),(R Z6208 u99 99),(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R u121 Z2950 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4776,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),Z5600,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2171,(R Z6382 u104 104),Z2171,Z2171⟩,⟨Z3352,(R Z7402 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z526 107),Z4924,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1279 121),Z5776,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2415 63),(R Z6576 u99 99),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3691,Z7652,Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5200,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1582,Z6040,Z1582,Z1582⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z6786 u80 80) u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4303,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z754 u80 80),Z5272,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6100,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2825,Z6888,Z2825,Z2825⟩⟩,⟨⟨Z270,Z4649,Z270,Z270⟩,⟨(R u84 Z1004 84),(R Z5404 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1969,(R Z6270 u37 37),Z1969,Z1969⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7077 u80 80) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4819,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5638,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6446,Z2254,Z2254⟩,⟨Z3418,(R Z7464 u80 80),Z3418,Z3418⟩⟩,⟨⟨Z586,Z4973,Z586,Z586⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z5832 u117 117),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6636 u99 99) u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3967,(R (R Z7736 u28 28) u104 104),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4431,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z5301,Z811,Z811⟩,⟨(R Z1735 u36 36),Z6138,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2858,Z6923,Z2858,Z2858⟩⟩,⟨⟨(R Z298 u69 69),Z4686,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1044,Z5519,Z1044,Z1044⟩,⟨Z2044,(R Z6314 u80 80),Z2044,Z2044⟩,⟨(R u126 Z3195 126),(R (R Z7130 u28 28) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z460,Z4860,Z460,Z460⟩,⟨(R Z1207 u20 20),Z5725,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2278 107),Z6500,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3498,(R (R Z7529 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z623,Z5014,Z623,Z623⟩,⟨Z1461,Z5860,Z1461,Z1461⟩,⟨(R Z2556 u117 117),(R Z6686 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4042,(R Z7792 u116 116),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4543,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,Z5345,Z882,Z882⟩,⟨Z1756,(R Z6176 u80 80),Z1756,Z1756⟩,⟨Z2913,(R Z6975 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z327 71),Z4738,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5568 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6350,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3306 126),(R (R Z7251 u28 28) u37 37),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z485,Z4887,Z485,Z485⟩,⟨(R u84 Z1227 84),Z5762,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R Z6538 u28 28),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173)⟩,⟨Z3632,(R Z7596 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z652,(R Z5043 u117 117),Z652,Z652⟩,⟨Z1555,(R Z6006 u37 37),Z1555,Z1555⟩,⟨Z2620,(R Z6749 u80 80),Z2620,Z2620⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4578,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z907,Z5377,Z907,Z907⟩,⟨Z1899,(R Z6216 u104 104),Z1899,Z1899⟩,⟨(R u121 Z2954 121),(R (R Z7016 u37 37) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4780 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5610,Z1129,Z1129⟩,⟨Z2186,Z6400,Z2186,Z2186⟩,⟨Z3359,(R (R Z7418 u80 80) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z547,Z4931,Z547,Z547⟩,⟨Z1296,Z5781,Z1296,Z1296⟩,⟨Z2429,Z6586,Z2429,Z2429⟩,⟨Z3729,(R (R Z7673 u37 37) u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z707 7),(R Z5204 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1603 u127 127),Z6048,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2671,(R Z6808 u28 28),Z2671,Z2671⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4371,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z770,Z5285,Z770,Z770⟩,⟨(R u1 Z1674 1),(R Z6110 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2829,Z6892,Z2829,Z2829⟩⟩,⟨⟨Z286,Z4655,Z286,Z286⟩,⟨(R u84 Z1013 84),Z5409,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6284,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z7083,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z431 65),Z4827,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5643 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6456 u28 28),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3428,(R (R Z7480 u80 80) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z593 u80 80),Z4981,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1431 84),(R Z5839 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R Z6648 u99 99) u116 116),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3986,(R (R Z7753 u28 28) u99 99),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4446,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z5307 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1740 100),(R Z6148 u37 37),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6931,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4699,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,Z5546,Z1054,Z1054⟩,⟨(R Z2055 u36 36),(R (R Z6322 u80 80) u99 99),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z3204 126),(R Z7164 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z469,(R Z4864 u117 117),Z469,Z469⟩,⟨Z1212,Z5730,Z1212,Z1212⟩,⟨(R u100 Z2282 100),(R Z6510 u37 37),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3505,(R Z7537 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z631,Z5018,Z631,Z631⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5869 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6698,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4059,(R Z7811 u104 104),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4558,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z5349,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6190,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2928 u104 104),(R Z6980 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z331 71),Z4745,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,Z5574,Z1103,Z1103⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,⟨Z3319,Z7261,Z3319,Z3319⟩⟩,⟨⟨Z489,Z4892,Z489,Z489⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5766,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2342 u110 110),(R (R Z6550 u28 28) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3642,(R (R Z7621 u37 37) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z663,Z5048,Z663,Z663⟩,⟨(R u63 Z1562 63),Z6018,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2634 u59 59) u179 179),Z6760,(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩,Z4191⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4583,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z915,Z5390,Z915,Z915⟩,⟨(R (R Z1920 u69 69) u117 117),Z6230,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2958 121),(R Z7026 u37 37),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4786,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5614,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2221 107),(R Z6410 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3376,(R (R (R Z7447 u28 28) u37 37) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z553,Z4939,Z553,Z553⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5817,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2438 107),(R Z6596 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3793,(R Z7687 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u7 Z716 7),Z5233,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z6056,Z1614,Z1614⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6840 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4403,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,Z5289,Z777,Z777⟩,⟨(R u65 Z1703 65),Z6118,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2834 63),(R Z6896 u104 104),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z290,Z4666,Z290,Z290⟩,⟨(R (R u84 Z1020 84) u116 116),Z5415,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6296 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3116,(R Z7097 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z447,Z4832,Z447,Z447⟩,⟨Z1191,(R Z5648 u117 117),Z1191,Z1191⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6472 u37 37),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3469,(R Z7491 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z597 u80 80),Z4986,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u84 Z1435 84),Z5844,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),(R (R Z6656 u37 37) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4022,(R (R (R Z7761 u28 28) u104 104) u116 116),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4454 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z5333,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6158,Z1746,Z1746⟩,⟨Z2884,Z6950,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z314 7),(R Z4711 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5559,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u57 Z2093 57),(R (R Z6332 u80 80) u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z7193 u80 80),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z476,Z4877,Z476,Z476⟩,⟨(R u84 Z1219 84),Z5738,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u100 Z2286 100),Z6518,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3524,(R Z7588 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z638,Z5033,Z638,Z638⟩,⟨Z1490,Z5974,Z1490,Z1490⟩,⟨Z2596,(R Z6710 u116 116),Z2596,Z2596⟩,⟨Z4082,(R (R Z7822 u37 37) u99 99),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4563,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z5366,Z897,Z897⟩,⟨(R u100 Z1859 100),Z6198,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2946 57),(R Z6990 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4749,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z5579,Z1114,Z1114⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6368,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z4898 u117 117),Z493,Z493⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5771,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2401,(R (R Z6562 u28 28) u116 116),Z2401,Z2401⟩,⟨Z3649,(R Z7643 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5054,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1568 63),Z6030,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6770,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4631,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),Z5394,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z6244,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z7043 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4792,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5627,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2234 107),(R Z6424 u99 99),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3384,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z561,Z4945,Z561,Z561⟩,⟨(R Z1336 u94 94),Z5821,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2459,(R Z6604 u99 99),Z2459,Z2459⟩,⟨Z3800,(R Z7696 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z723 7),Z5241,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6068,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181),(R Z6845 u28 28),(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181)⟩,Z4289⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4298 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z5269,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u94 94),(R Z6084 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2816 126),Z6885,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z267,Z4641,Z267,Z267⟩,⟨(R u84 Z999 84),Z5400,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6260,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7072 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4797,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5633,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6440,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3412,(R (R Z7459 u80 80) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z580,Z4950,Z580,Z580⟩,⟨(R u27 Z1352 27),(R Z5828 u117 117),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6628,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3868,(R Z7728 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z782,Z5295,Z782,Z782⟩,⟨Z1729,(R Z6132 u28 28),Z1729,Z1729⟩,⟨(R u63 Z2843 63),(R Z6911 u37 37),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4679 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1030,Z5516,Z1030,Z1030⟩,⟨(R u71 Z2019 71),(R Z6308 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3123 u116 116),(R Z7118 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z457,Z4849,Z457,Z457⟩,⟨(R Z1203 u20 20),Z5712,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2275 107),(R Z6488 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3488,(R Z7520 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z615,Z5007,Z615,Z615⟩,⟨(R u84 Z1440 84),Z5854,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2542 121),(R Z6680 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4031,(R Z7779 u99 99),Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4463,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z869,Z5341,Z869,Z869⟩,⟨(R u100 Z1753 100),Z6168,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6972 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z320 71),Z4723,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5564,Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3303 126),(R Z7225 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z482,Z4884,Z482,Z482⟩,⟨Z1224,(R Z5748 u117 117),Z1224,Z1224⟩,⟨(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),Z6532,(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173)⟩,⟨Z3550,(R Z7593 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z649 u69 69),Z5039,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1499,Z5994,Z1499,Z1499⟩,⟨(R Z2612 u116 116),(R Z6733 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4099,(R Z7851 u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4571,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),Z5374,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R Z6210 u37 37),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨(R u121 Z2951 121),Z7001,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4777,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),(R Z5604 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,(R Z6384 u104 104),Z2177,Z2177⟩,⟨Z3353,(R (R Z7409 u80 80) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u107 Z532 107),Z4926,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1280 121),Z5777,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2417 63),(R Z6580 u37 37),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3696,(R Z7654 u37 37),Z3696,Z3696⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5201,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1600 u91 91),(R Z6042 u80 80),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2665 u99 99),(R Z6789 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4305,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z764,(R Z5273 u117 117),Z764,Z764⟩,⟨Z1659,Z6102,Z1659,Z1659⟩,⟨Z2826,Z6889,Z2826,Z2826⟩⟩,⟨⟨Z271,Z4650,Z271,Z271⟩,⟨(R u84 Z1007 84),Z5405,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6272 u37 37),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7078 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4822 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R Z5639 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,Z6448,Z2255,Z2255⟩,⟨Z3422,(R Z7465 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z587,(R Z4975 u117 117),Z587,Z587⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z5833 u117 117),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6638 u99 99),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3974,(R Z7737 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4437,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),(R Z5303 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u36 36),Z6140,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6925 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4687,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1046,Z5540,Z1046,Z1046⟩,⟨(R Z2052 u36 36),(R Z6316 u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3197 126),(R Z7133 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z461,Z4861,Z461,Z461⟩,⟨(R Z1208 u20 20),Z5726,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u100 Z2279 100),Z6502,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3500,(R Z7530 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z625,Z5015,Z625,Z625⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5863 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2560,(R Z6688 u104 104),Z2560,Z2560⟩,⟨Z4043,Z7795,Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z884,Z5346,Z884,Z884⟩,⟨Z1757,Z6180,Z1757,Z1757⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6976 u37 37),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4740,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5569,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6352,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3315 u127 127),(R Z7253 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z486,Z4889,Z486,Z486⟩,⟨Z1228,Z5763,Z1228,Z1228⟩,⟨Z2334,(R (R Z6542 u28 28) u99 99),Z2334,Z2334⟩,⟨Z3633,Z7597,Z3633,Z3633⟩⟩,⟨⟨Z653,Z5044,Z653,Z653⟩,⟨(R u63 Z1557 63),(R Z6008 u37 37),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2623,(R Z6754 u28 28),Z2623,Z2623⟩,Z4111⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4579,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z908,(R Z5378 u117 117),Z908,Z908⟩,⟨Z1902,Z6224,Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R (R Z7022 u37 37) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4781,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5611,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u110 110),Z6404,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3372,(R Z7425 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z4933 u117 117),Z548,Z548⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5783 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2431,Z6590,Z2431,Z2431⟩,⟨Z3753,(R Z7675 u37 37),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z710 7),Z5205,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6050,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2677,(R Z6813 u104 104),Z2677,Z2677⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4383,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z771,Z5286,Z771,Z771⟩,⟨(R u65 Z1692 65),(R Z6112 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2830 63),Z6893,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z287,(R Z4658 u117 117),Z287,Z287⟩,⟨(R u84 Z1017 84),Z5410,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,(R Z6288 u116 116),Z1977,Z1977⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z7084,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z436,Z4828,Z436,Z436⟩,⟨Z1177,Z5644,Z1177,Z1177⟩,⟨(R (R Z2267 u36 36) u43 43),Z6460,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3443,(R (R Z7486 u80 80) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z594 u80 80),Z4983,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1432,Z5840,Z1432,Z1432⟩,⟨Z2507,(R Z6650 u99 99),Z2507,Z2507⟩,⟨Z3997,(R (R (R Z7754 u28 28) u37 37) u104 104),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4447,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z5308 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1741 100),(R Z6150 u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2876 u127 127),(R Z6937 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4702,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1060,(R Z5547 u117 117),Z1060,Z1060⟩,⟨(R Z2056 u36 36),(R (R Z6324 u80 80) u99 99),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7169,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z470,Z4865,Z470,Z470⟩,⟨(R u84 Z1213 84),Z5732,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u100 Z2283 100),(R Z6512 u37 37),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3517,Z7538,Z3517,Z3517⟩⟩,⟨⟨Z632,Z5019,Z632,Z632⟩,⟨Z1484,Z5958,Z1484,Z1484⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6702 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4067,Z7812,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),Z5350,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1788 u36 36),Z6192,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6981,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4746,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,Z5575,Z1105,Z1105⟩,⟨Z2140,Z6360,Z2140,Z2140⟩,⟨Z3322,(R Z7286 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z490,(R Z4894 u117 117),Z490,Z490⟩,⟨(R u57 Z1242 57),Z5768,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u110 110),(R (R Z6552 u28 28) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3644,(R Z7622 u37 37),Z3644,Z3644⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5049,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u63 Z1563 63),(R Z6022 u116 116),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2635 u59 59) u179 179),Z6766,(R (R Z2635 u59 59) u179 179),(R (R Z2635 u59 59) u179 179)⟩,Z4199⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4622,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z917,Z5391,Z917,Z917⟩,⟨(R (R Z1921 u69 69) u117 117),Z6232,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z7029 u104 104) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4788,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u7 Z1141 7),Z5615,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2222 107),(R Z6412 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3378,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z555,Z4941,Z555,Z555⟩,⟨Z1316,Z5818,Z1316,Z1316⟩,⟨(R u107 Z2440 107),Z6598,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3794,(R Z7688 u28 28),Z3794,Z3794⟩⟩,⟨⟨(R u7 Z719 7),Z5237,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6058,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181),(R (R Z6842 u28 28) u37 37),(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181),(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181)⟩,Z4281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4405 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z778,Z5290,Z778,Z778⟩,⟨(R u65 Z1704 65),Z6120,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2836 63),Z6897,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z291,Z4667,Z291,Z291⟩,⟨(R (R u84 Z1021 84) u116 116),Z5511,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z6298 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3118 u116 116),Z7107,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z450,Z4833,Z450,Z450⟩,⟨Z1196,Z5650,Z1196,Z1196⟩,⟨(R u107 Z2271 107),(R Z6474 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3470,Z7492,Z3470,Z3470⟩⟩,⟨⟨(R Z598 u80 80),(R Z4987 u117 117),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1436,Z5845,Z1436,Z1436⟩,⟨(R u57 Z2524 57),(R Z6664 u37 37),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4023,(R (R Z7768 u28 28) u116 116),Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4455 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z5334,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1749 100),Z6160,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2885,(R Z6953 u37 37),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z315 7),(R Z4713 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5560,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u57 Z2100 57),(R Z6334 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7195 u80 80) u99 99),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z477,(R Z4879 u117 117),Z477,Z477⟩,⟨(R u84 Z1220 84),Z5740,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2287,Z6524,Z2287,Z2287⟩,⟨Z3545,(R Z7589 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z641,Z5034,Z641,Z641⟩,⟨(R Z1495 u94 94),Z5978,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2607 u116 116),Z6713,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4083,(R (R Z7842 u37 37) u116 116),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4565,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z5367,Z899,Z899⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),Z6200,(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨(R u57 Z2947 57),(R Z6992 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4768,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1118,(R Z5581 u117 117),Z1118,Z1118⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6374 u99 99),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3327,(R Z7336 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u27 Z499 27),(R Z4899 u117 117),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u121 Z1268 121),Z5772,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2404 63),(R Z6566 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3651,(R Z7648 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5195,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z6032,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R Z2661 u116 116),(R Z6780 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4226⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4634 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),Z5395,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,Z6248,Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z7049,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4793,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R Z5628 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6428 u37 37),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3385,(R Z7453 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z564,Z4946,Z564,Z564⟩,⟨(R Z1337 u94 94),Z5823,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2461,(R Z6610 u104 104),Z2461,Z2461⟩,⟨Z3823,(R Z7699 u37 37),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z725 7),(R Z5243 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z6072,Z1637,Z1637⟩,⟨(R u126 Z2809 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4299 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z5270,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6090,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 Z2818 126),(R Z6886 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z268,Z4642,Z268,Z268⟩,⟨(R u84 Z1001 84),Z5401,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,Z6264,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4813,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z5634 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6442 u116 116),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3413,(R (R Z7462 u37 37) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z581,Z4966,Z581,Z581⟩,⟨(R u27 Z1353 27),Z5829,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z6632 u37 37) u99 99),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3951,Z7729,Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,Z5296,Z783,Z783⟩,⟨Z1730,Z6134,Z1730,Z1730⟩,⟨Z2848,Z6919,Z2848,Z2848⟩⟩,⟨⟨(R Z296 u69 69),Z4682,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1032,(R Z5517 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R (R Z6310 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7122 u37 37),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z458,Z4856,Z458,Z458⟩,⟨(R Z1205 u20 20),(R Z5713 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6492,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3489,(R Z7522 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z620,(R Z5008 u117 117),Z620,Z620⟩,⟨(R Z1443 u91 91),Z5855,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u121 Z2547 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4034 u117 117),(R (R Z7780 u99 99) u116 116),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z873,Z5342,Z873,Z873⟩,⟨(R u100 Z1754 100),Z6172,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6973,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z321 71),Z4734,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5566,Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z6346 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3304 126),Z7229,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z483,(R Z4885 u117 117),Z483,Z483⟩,⟨(R u84 Z1225 84),Z5750,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6534 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3551,(R Z7594 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z650 u69 69),Z5040,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨Z2613,(R Z6738 u28 28),Z2613,Z2613⟩,⟨Z4103,(R Z7852 u116 116),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4574 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),Z5375,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6212 u37 37),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u121 Z2952 121),(R Z7003 u37 37),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4778,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1127 u94 94),Z5606,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2183 u110 110),(R Z6394 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3355,(R (R Z7413 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z540 u91 91),Z4927,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1282 u91 91),(R Z5779 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2423 u43 43),(R Z6582 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3725,Z7656,Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5202,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6044 u80 80),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2667,(R (R Z6791 u80 80) u116 116),Z2667,Z2667⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4306,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z765,Z5274,Z765,Z765⟩,⟨(R u1 Z1663 1),Z6104,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2827 63),Z6890,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z272,Z4651,Z272,Z272⟩,⟨(R u84 Z1008 84),Z5406,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6276 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3071,(R Z7079 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),Z4823,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5640,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z6450,Z2258,Z2258⟩,⟨Z3425,(R Z7467 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z588,Z4976,Z588,Z588⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z5835,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6644 u99 99),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3982,(R (R Z7739 u28 28) u116 116),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z35,Z4439,Z35,Z35⟩,⟨(R u1 Z817 1),Z5304,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1738 u36 36),(R Z6142 u99 99),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6926 u37 37),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4695 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1049,Z5544,Z1049,Z1049⟩,⟨(R Z2053 u36 36),(R Z6318 u80 80),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z3200 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z462,Z4862,Z462,Z462⟩,⟨(R u84 Z1209 84),Z5727,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2280,(R Z6506 u99 99),Z2280,Z2280⟩,⟨Z3501,Z7531,Z3501,Z3501⟩⟩,⟨⟨Z628,Z5016,Z628,Z628⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5864 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2564,Z6690,Z2564,Z2564⟩,⟨Z4055,(R Z7796 u116 116),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),Z5347,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1758,Z6184,Z1758,Z1758⟩,⟨(R Z2926 u116 116),(R Z6977 u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4741,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5570,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),Z6354,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7254 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z487,(R Z4890 u117 117),Z487,Z487⟩,⟨Z1232,(R Z5764 u117 117),Z1232,Z1232⟩,⟨Z2336,(R (R Z6544 u28 28) u99 99),Z2336,Z2336⟩,⟨Z3635,(R Z7603 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨(R u27 Z1558 27),(R Z6010 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,Z6755,Z2626,Z2626⟩,Z4114⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4581,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z909,Z5379,Z909,Z909⟩,⟨Z1908,(R Z6226 u116 116),Z1908,Z1908⟩,⟨(R u121 Z2956 121),(R Z7024 u37 37),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4782,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5612,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u110 110),Z6406,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3373,(R (R Z7428 u37 37) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z550,Z4935,Z550,Z550⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5784 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2432 107),Z6592,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3756,(R Z7677 u37 37),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z713 7),Z5206,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6052,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6823 u37 37),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4391,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,Z5287,Z774,Z774⟩,⟨(R u65 Z1694 65),Z6114,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2831,(R Z6894 u99 99),Z2831,Z2831⟩⟩,⟨⟨Z288,(R Z4659 u117 117),Z288,Z288⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5412 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6292,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7085 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z440,Z4830,Z440,Z440⟩,⟨Z1182,Z5645,Z1182,Z1182⟩,⟨(R Z2268 u36 36),Z6464,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3445,(R Z7487 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z595 u80 80),Z4984,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1433,Z5841,Z1433,Z1433⟩,⟨(R u57 Z2509 57),(R Z6652 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3999,(R (R Z7755 u28 28) u37 37),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4450,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),Z5310,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R Z6152 u104 104),Z1743,Z1743⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6940 u37 37) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4703,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1070 u69 69),Z5548,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2083,(R (R Z6328 u37 37) u80 80),Z2083,Z2083⟩,⟨(R u63 Z3231 63),(R Z7189 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z472,Z4866,Z472,Z472⟩,⟨(R u84 Z1215 84),(R Z5734 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2284,(R Z6514 u104 104),Z2284,Z2284⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z635,Z5030,Z635,Z635⟩,⟨Z1485,Z5962,Z1485,Z1485⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6704 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4071,Z7816,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4561,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z5363,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6194 u28 28),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6983,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4747 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1108,(R Z5577 u117 117),Z1108,Z1108⟩,⟨Z2145,(R Z6362 u28 28),Z2145,Z2145⟩,⟨Z3323,(R Z7295 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z491,Z4895,Z491,Z491⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5769,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2345 u110 110),(R Z6554 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3645,(R Z7626 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5051 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u27 Z1564 27),(R Z6024 u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2652,Z6767,Z2652,Z2652⟩,Z4203⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4623,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u27 Z935 27),Z5392,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6236 u80 80),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2960 121),(R Z7036 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,Z4789,Z387,Z387⟩,⟨(R u7 Z1143 7),Z5625,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2225 107),Z6416,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3380,(R (R Z7449 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z557,Z4942,Z557,Z557⟩,⟨Z1322,(R Z5819 u117 117),Z1322,Z1322⟩,⟨(R Z2451 u127 127),Z6600,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3795,(R Z7693 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z720 7),Z5239,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6062 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z6843 u28 28) u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4407 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z779,Z5292,Z779,Z779⟩,⟨(R Z1706 u99 99),Z6124,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u63 Z2839 63),Z6898,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z292,Z4674,Z292,Z292⟩,⟨(R (R u84 Z1022 84) u116 116),Z5513,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z6300 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u116 116),(R Z7108 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z452,(R Z4834 u117 117),Z452,Z452⟩,⟨Z1197,Z5709,Z1197,Z1197⟩,⟨(R u107 Z2272 107),(R Z6476 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3471,(R Z7506 u37 37),Z3471,Z3471⟩⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨(R u84 Z1437 84),(R Z5847 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2525 57),(R (R Z6666 u37 37) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z4026,(R Z7769 u99 99),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z5336 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1750 100),(R Z6162 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2888,(R Z6957 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),(R Z4714 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5561,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u57 Z2102 57),(R Z6338 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7198 u80 80),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z478,Z4880,Z478,Z478⟩,⟨(R u84 Z1221 84),Z5741,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u100 Z2288 100),(R Z6526 u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3546,(R (R Z7590 u28 28) u99 99),Z3546,Z3546⟩⟩,⟨⟨Z644,Z5036,Z644,Z644⟩,⟨(R Z1496 u94 94),Z5984,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2608 u116 116),Z6719,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4091,(R (R Z7844 u104 104) u116 116),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z5368,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),Z6202,(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R Z6995 u28 28) u37 37),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z337 7),Z4771,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,(R Z5582 u117 117),Z1121,Z1121⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6376 u99 99),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3328,(R Z7338 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z515 u43 43),Z4901,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1270 121),Z5774,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2409 63),(R Z6568 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3689,(R (R Z7650 u28 28) u116 116),Z3689,Z3689⟩⟩,⟨⟨Z683,Z5197,Z683,Z683⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6034,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6783 u28 28) u80 80),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4635 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z969 u91 91),Z5397,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),Z6252,(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2964 121),Z7059,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4794,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5629,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6430 u104 104),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3386,(R (R Z7456 u80 80) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z574,Z4947,Z574,Z574⟩,⟨Z1338,(R Z5824 u117 117),Z1338,Z1338⟩,⟨Z2463,(R Z6612 u104 104),Z2463,Z2463⟩,⟨Z3824,(R Z7722 u37 37),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z742 71),Z5245,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,(R Z6076 u99 99),Z1641,Z1641⟩,⟨(R u126 Z2812 126),(R Z6851 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39785 ok39785)
