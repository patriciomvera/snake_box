import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918844285615964188) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 1008911876090445888) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 138004682096672) (lf 117111478853765) (lf 117111478853765)) (node (lf 60480320782378) (lf 999903577860980798) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 80999653353768227677749252) (lf 954857684774584364) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 13690912844) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 1130514570432561222) (lf 121509793849485) (lf 121509793849485)) (lf 7986667575)) (node (node (lf 12147925139) (lf 126455917625396) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 1026943867054456922) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470535) (lf 882806691430170636) (lf 52232641470535) (lf 52232641470535)) (lf 3277079)) (node (node (lf 17594132414476) (lf 136351656640566) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244535) (lf 1130496974353940492) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589668568) (lf 101166210482214) (lf 140752589668568) (lf 140752589668568)) (lf 3228009))) (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 1080976074177642572) (lf 12282290339) (lf 12282290339)) (node (lf 1468229559387799623) (lf 1130507971215212582) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16108085454)) (node (node (lf 385055) (lf 125355869110316) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 136353133035596) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 6051162634893771505672) (lf 7449862223) (lf 7449862223)) (lf 2105595)) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 125359358771296) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 999900282278887444) (lf 136904298930389) (lf 136904298930389)) (lf 3162407)) (node (node (lf 6375596059) (lf 1638458) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 138001058529300) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139264549) (lf 8191210146121038413866) (lf 57731139264549) (lf 57731139264549)) (lf 100064618528822))) (node (node (node (lf 9463472261) (lf 8855464061865049227292) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275492) (lf 136352864600150) (lf 101166882275492) (lf 101166882275492)) (node (lf 110514207752328) (lf 1130522265135022122) (lf 110514207752328) (lf 110514207752328)) (lf 17181843632)) (node (node (lf 3288473609) (lf 864790088797077556) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 8855473099850629562452) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078771728) (lf 909828288926007304) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3195139)) (node (node (lf 12416360585) (lf 954863182332723254) (lf 12416360585) (lf 12416360585)) (node (lf 12416639157) (lf 15435907174) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 101165404782618) (lf 15101305037) (lf 15101305037)) (lf 3244351)) (node (node (lf 10625756950164884652048) (lf 131948912263226) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 1130512368188047382) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 972886383511928902) (lf 61029808365607) (lf 61029808365607)) (lf 136348502523990))) (node (node (node (lf 145136608681988) (lf 94564040261676) (lf 145136608681988) (lf 145136608681988)) (node (lf 11544125602) (lf 126457259835494) (lf 11544125602) (lf 11544125602)) (node (lf 113813212455107) (lf 16845832272) (lf 113813212455107) (lf 113813212455107)) (lf 2056403)) (node (node (lf 12013707411) (lf 8265096207105371308084) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1026943867054456918) (lf 12282388643) (lf 12282388643)) (node (lf 48384216547396) (lf 828743704692031500) (lf 48384216547396) (lf 48384216547396)) (lf 3195149)) (node (node (lf 50031738707987) (lf 8412724203990356328502) (lf 50031738707987) (lf 50031738707987)) (node (lf 2039993) (lf 138001058430984) (lf 2039993) (lf 2039993)) (node (lf 14966964382) (lf 828753601907441700) (lf 14966964382) (lf 14966964382)) (lf 3178833)) (node (node (lf 15235113123) (lf 1035937878343729216) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 137999044706330) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071983720075411622) (lf 130854232637544) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 7527091322972686172188)))) (node (node (node (node (lf 155659) (lf 1026930676673052700) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 9150611986836148224064) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 138001058660388) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929871) (lf 8781650096957661364312) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552868493) (lf 116559775957036) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 8412724216084984234060) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960038027404) (lf 1130534361642156102) (lf 120960038027404) (lf 120960038027404)) (lf 136356019617974)) (node (node (lf 117110136283283) (lf 864791188308705334) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1035953265466703962) (lf 34638307581975) (lf 34638307581975)) (node (lf 4353854988144777773126) (lf 999900281742016524) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3195163)) (node (node (lf 990878240020267148) (lf 1080969471201902650) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34638576148527) (lf 1130512367516958732) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 1071957877524906022) (lf 7181475939) (lf 7181475939)) (lf 3244399))) (node (node (node (lf 873787397950718084) (lf 1035913683047989276) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035927981061849222) (lf 1008922878186094676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007486189767) (lf 137999850012710) (lf 127007486189767) (lf 127007486189767)) (lf 62129856913489)) (node (node (lf 1302673) (lf 9150666019036560490540) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 14227783764) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 828739306377019400) (lf 14966972615) (lf 14966972615)) (lf 2105533)) (node (node (lf 10256777044239291965458) (lf 1026930678417883190) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 100617327796375) (lf 9150666047623862812768) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 7453178242589612261398) (lf 136904298930377) (lf 136904298930377)) (lf 3309863)) (node (node (lf 10671579287) (lf 13690830906) (lf 10671579287) (lf 10671579287)) (node (lf 4362469408) (lf 137998642053140) (lf 4362469408) (lf 4362469408)) (node (lf 55531914428452) (lf 1071950177185366058) (lf 55531914428452) (lf 55531914428452)) (lf 13422878778))) (node (node (node (lf 10000375941) (lf 8855473069064303984668) (lf 10000375941) (lf 10000375941)) (node (lf 101166882259080) (lf 1638490) (lf 101166882259080) (lf 101166882259080)) (node (lf 1663051) (lf 138001058758704) (lf 1663051) (lf 1663051)) (lf 811091)) (node (node (lf 5436219409) (lf 954873084245606452) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1117009263874359380) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 101164197412872) (lf 6107603027) (lf 6107603027)) (lf 3260675)) (node (node (lf 101165137297544) (lf 8855392018564662329398) (lf 101165137297544) (lf 101165137297544)) (node (lf 136902151184567) (lf 16107044970) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 972878684917268506) (lf 14832738461) (lf 14832738461)) (lf 3195205)) (node (node (lf 10625756967207516209168) (lf 15033172026) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13356277955) (lf 137998776467478) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 111063023091786) (lf 61029808136231) (lf 61029808136231)) (lf 737291))) (node (node (node (lf 1122437) (lf 105564659515436) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 131954818023530) (lf 1417261) (lf 1417261)) (node (lf 13691871426) (lf 138004682702958) (lf 13691871426) (lf 13691871426)) (lf 1728691)) (node (node (lf 14161207443) (lf 116560312827956) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 125351439925334) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 7453151215494289850380) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 85232590957989897410068490) (lf 123157516910646) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 137997836746760) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 101166076461092) (lf 53332689952801) (lf 53332689952801)) (lf 3293521)) (node (node (lf 55528894275619) (lf 8265060184905422045248) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953868503918561476612) (lf 1130534358689366042) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243941) (lf 882809987549134910) (lf 62129454243941) (lf 62129454243941)) (lf 8486322014807327686684)))) (node (node (node (node (lf 548883) (lf 13423050780) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 12885770304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 137999715794980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 110620845065368920025317422)) (node (node (lf 918820095555379332) (lf 11543429164) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228259887) (lf 9150611993433217990732) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1130534361910591562) (lf 5436465223) (lf 5436465223)) (lf 8121139304)) (node (node (lf 12147925125) (lf 1035927976698921014) (lf 12147925125) (lf 12147925125)) (node (lf 531458844581576726) (lf 15435874394) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332287348821) (lf 855760900383555596) (lf 53332287348821) (lf 53332287348821)) (lf 3178785)) (node (node (lf 990895282651824268) (lf 116561655005242) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11732412989545260630046) (lf 1130534357749841932) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 909828291207708714) (lf 15504023779) (lf 15504023779)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 1035913683048022044) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 1080980472224153684) (lf 12416589991) (lf 12416589991)) (node (lf 1035937878814244998) (lf 1130534359494672422) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129789796432)) (node (node (lf 1695903) (lf 7822239241346715402292) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 1008922871877861460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 74772159660040) (lf 62128917192783) (lf 62128917192783)) (lf 17249018081)) (node (node (lf 100615985488019) (lf 13423263798) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 9150621013826612281444) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454554312) (lf 1071939182068498454) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244331)) (node (node (lf 14966579351) (lf 6040502330) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 137998775877654) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134155788370084) (lf 999903583229689918) (lf 134155788370084) (lf 134155788370084)) (lf 116557292945492))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (node (lf 58826892337187) (lf 1080987069293920352) (lf 58826892337187) (lf 58826892337187)) (node (lf 58829979623499) (lf 138000521101360) (lf 58829979623499) (lf 58829979623499)) (lf 2056437)) (node (node (lf 96766755176584) (lf 1035937877538422836) (lf 96766755176584) (lf 96766755176584)) (node (lf 3691421747) (lf 136353669906516) (lf 3691421747) (lf 3691421747)) (node (lf 102157552558725185994768402) (lf 8781650052977196253192) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3350935)) (node (node (lf 118759605059720) (lf 1008906378532274230) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953526453) (lf 1130484879457419272) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393756454942) (lf 101166210138144) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211591)) (node (node (lf 2886000675) (lf 1080990361923141690) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1130494776270176282) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 1071967774337515594) (lf 131407143526567) (lf 131407143526567)) (lf 16644104312))) (node (node (node (lf 13490069641) (lf 1008916279237279788) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 16644636792) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 138001460625470) (lf 44535388921869) (lf 44535388921869)) (lf 2007253)) (node (node (lf 1220629) (lf 12080300084) (lf 1220629) (lf 1220629)) (node (lf 3557064724) (lf 1117019159478976598) (lf 3557064724) (lf 3557064724)) (node (lf 9003002018649834406084) (lf 666609717644263436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260687)) (node (node (lf 10604478619) (lf 125356540198966) (lf 10604478619) (lf 10604478619)) (node (lf 12953559221) (lf 1130534357481406472) (lf 12953559221) (lf 12953559221)) (node (lf 53332622835744) (lf 8781650068370359042084) (lf 53332622835744) (lf 53332622835744)) (lf 3211609)) (node (node (lf 10773132750418740527108) (lf 8265096213702441074752) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571876035) (lf 138000520839200) (lf 125907571876035) (lf 125907571876035)) (node (lf 1621357445551800420) (lf 891817186803892286) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 8265096193911231774748) (lf 1335429) (lf 1335429)) (node (lf 1324114368627269666) (lf 112163608510540) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1630279) (lf 1130496976098770982) (lf 1630279) (lf 1630279)) (lf 132507192058063)) (node (node (lf 253969) (lf 9150593961442522431532) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 9150621000632472748108) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 138003608305758) (lf 6375989323) (lf 6375989323)) (lf 1153058410315284664)) (node (node (lf 117110136348821) (lf 12214288438) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 16643981402) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346977364) (lf 101165002129428) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3326241)) (node (node (lf 4228128799) (lf 125357748158522) (lf 4228128799) (lf 4228128799)) (node (lf 12886466718) (lf 1130493676355878932) (lf 12886466718) (lf 12886466718)) (node (lf 15504007331) (lf 101166479114282) (lf 15504007331) (lf 15504007331)) (lf 1116991672695062580))) (node (node (node (lf 4630618117) (lf 8486511165991677591580) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 125357748158550) (lf 11879620745) (lf 11879620745)) (node (lf 110514274869385) (lf 1130511270018580522) (lf 110514274869385) (lf 110514274869385)) (lf 17181843694)) (node (node (lf 2214731789) (lf 8486322028001467220020) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 8486529211176512684116) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473473078771788) (lf 6494019600652427411464) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 17248821441)) (node (node (lf 14563860629) (lf 8412634131997808754742) (lf 14563860629) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 131956697071716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51683154083914) (lf 972878684648833046) (lf 51683154083914) (lf 51683154083914)) (lf 3244337)) (node (node (lf 35736342732817) (lf 136347495612474) (lf 35736342732817) (lf 35736342732817)) (node (lf 1153027620231119024) (lf 1130500273559961622) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616135) (lf 107764488405060) (lf 61029942616135) (lf 61029942616135)) (lf 123151745466379))) (node (node (node (lf 1368199) (lf 8264961094718503436332) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 125357748207716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1130534360165761072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023651)) (node (node (lf 5570207763) (lf 7822338320538517733428) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 7114276950) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 6051198665889813790732) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 50029725442067) (lf 1116992771199778870) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622837) (lf 1130493675550572552) (lf 16711622837) (lf 16711622837)) (node (lf 123160269275294) (lf 12348686368) (lf 123160269275294) (lf 123160269275294)) (lf 3342663)) (node (node (lf 12013838499) (lf 16107044922) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1130507970409906202) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 118759604682840) (lf 131407143297191) (lf 131407143297191)) (lf 6715425576528734748700))) (node (node (node (lf 352267) (lf 13423181868) (lf 352267) (lf 352267)) (node (lf 26391299260428) (lf 9150539935839179931724) (lf 26391299260428) (lf 26391299260428)) (node (lf 42336164282380) (lf 1130512371275055172) (lf 42336164282380) (lf 42336164282380)) (lf 8121147479)) (node (node (lf 46732801187861) (lf 8486511179185817124916) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 868438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 738667311682322444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195157)) (node (node (lf 18143888236565) (lf 126456051843126) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058205) (lf 1130488178260787212) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 855785095410728998) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3318163)) (node (node (lf 15369281699) (lf 1008911876090413120) (lf 15369281699) (lf 15369281699)) (node (lf 117111747322053) (lf 138002265882656) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076604459) (lf 999903577189777470) (lf 61030076604459) (lf 61030076604459)) (lf 10469457948))))) (node (node (node (node (node (lf 155653) (lf 954873082634993692) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 12885639232) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 1130494776941264932) (lf 125907571875973) (lf 125907571875973)) (node (lf 58830449360938) (lf 8781650082664010203198) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 81000833945388945089052676) (lf 8265096202707324796972) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 1008918473160212556) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 138001997496390) (lf 121509793800333) (lf 121509793800333)) (lf 16712130791)) (node (node (lf 14295408787) (lf 12080463924) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 123152416637018) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 909828289194442764) (lf 47834326425623) (lf 47834326425623)) (lf 3293463)) (node (node (lf 17594132365324) (lf 109964048203834) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356244527) (lf 1130500272888872972) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589652184) (lf 972878685722574886) (lf 140752589652184) (lf 140752589652184)) (lf 3309929))) (node (node (node (lf 1335443) (lf 85767947468828) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 1117004871196672076) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504854511682) (lf 1130511269750145062) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 131957436235982)) (node (node (lf 647199) (lf 126455380754476) (lf 647199) (lf 647199)) (node (lf 35737416622125) (lf 1035944469373567060) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893198023) (lf 6124949611188743929864) (lf 13893198023) (lf 13893198023)) (lf 2056413)) (node (node (lf 1252030385236402194) (lf 954873084379824182) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 135802102669463) (lf 8855473106447699329120) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 101165002719252) (lf 15101272277) (lf 15101272277)) (lf 3211559)) (node (node (lf 4228112407) (lf 112156226453562) (lf 4228112407) (lf 4228112407)) (node (lf 35738289045536) (lf 1130507970007253012) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731139018789) (lf 855777394668585002) (lf 57731139018789) (lf 57731139018789)) (lf 1035927978913873974))) (node (node (node (lf 10000343173) (lf 9150611967044938924060) (lf 10000343173) (lf 10000343173)) (node (lf 96768164659336) (lf 1638486) (lf 96768164659336) (lf 96768164659336)) (node (lf 972888033719779464) (lf 1130525563669954602) (lf 972888033719779464) (lf 972888033719779464)) (lf 974947)) (node (node (lf 5435957257) (lf 1116991671687921716) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 9150621005030519259220) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716473473078755344) (lf 101164197216264) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3219847)) (node (node (lf 14563844233) (lf 8412670160794827784246) (lf 14563844233) (lf 14563844233)) (node (lf 12416639157) (lf 131956831289446) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 828753601236353050) (lf 15101304989) (lf 15101304989)) (lf 3277119)) (node (node (lf 10625756967207516225564) (lf 737338) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5570601027) (lf 1130514567211335702) (lf 5570601027) (lf 5570601027)) (node (lf 56631493189671) (lf 999907981276201030) (lf 56631493189671) (lf 56631493189671)) (lf 1106006))) (node (node (node (lf 145136608681988) (lf 1116987273641410604) (lf 145136608681988) (lf 145136608681988)) (node (lf 1409195) (lf 1080990367828803686) (lf 1409195) (lf 1409195)) (node (lf 113263389532354) (lf 134704671424600) (lf 113263389532354) (lf 113263389532354)) (lf 2056371)) (node (node (lf 14161191059) (lf 8412670159695316156468) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1035951066443415638) (lf 12282388627) (lf 12282388627)) (node (lf 48384216547348) (lf 7010429357724455305228) (lf 48384216547348) (lf 48384216547348)) (lf 3244301)) (node (node (lf 85231410240267290920763402) (lf 8486511180285328752694) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115755) (lf 1130507969201946632) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 7010510435711887654948) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 8338730055520019054755) (lf 1080973874617516096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1130522264061280282) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 7305793463174249873470) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 7822239228152575868956)))) (node (node (node (node (lf 286731) (lf 1035937875927810076) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 125357211287616) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 1130507971080994852) (lf 125908377182341) (lf 125908377182341)) (lf 62129856929839)) (node (node (lf 112710479093893) (lf 94564040491052) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580074636) (lf 123158993305676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120960037978252) (lf 138002265931850) (lf 120960037978252) (lf 120960037978252)) (lf 2039929)) (node (node (lf 10537312389) (lf 109963377066038) (lf 10537312389) (lf 10537312389)) (node (lf 65425170161703) (lf 15301640282) (lf 65425170161703) (lf 65425170161703)) (node (lf 4353854988144777773078) (lf 101164465848332) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3244315)) (node (node (lf 990895282651873428) (lf 1116998268757737530) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96111964126363120197550110) (lf 1130514566540247052) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778806307) (lf 7231979452087373643814) (lf 6778806307) (lf 6778806307)) (lf 3285391))) (node (node (node (lf 1089541) (lf 1080949679992782876) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 1026937276695609428) (lf 11879637157) (lf 11879637157)) (node (lf 127007486173379) (lf 1130522264866586662) (lf 127007486173379) (lf 127007486173379)) (lf 62129856913457)) (node (node (lf 1695889) (lf 131952938975276) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 1117009263874228308) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 8781280757807751200776) (lf 16040714439) (lf 16040714439)) (lf 1810621)) (node (node (lf 10671546515) (lf 1035937877672640566) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 131956428636256) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 891795194289324054) (lf 15101272265) (lf 15101272265)) (lf 3326247)) (node (node (lf 12819095707) (lf 1080980466318344250) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 1130525562193559572) (lf 106115691421873) (lf 106115691421873)) (node (lf 57181383196708) (lf 972878686393663536) (lf 57181383196708) (lf 57181383196708)) (lf 136348502523962))) (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1026943873765376096) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 1130507971886301232) (lf 50033081294923) (lf 50033081294923)) (lf 811059)) (node (node (lf 9731940489) (lf 109963243077684) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 14227947604) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 1071957875511640072) (lf 6107619411) (lf 6107619411)) (lf 3293443)) (node (node (lf 118757323341960) (lf 9150539923744552026166) (lf 118757323341960) (lf 118757323341960)) (node (lf 1515703) (lf 16643981418) (lf 1515703) (lf 1515703)) (node (lf 1826911) (lf 999900282681540634) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 1335331) (lf 1117018059967332410) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1130534358420930582) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 972888582535184458) (lf 65427854647335) (lf 65427854647335)) (lf 15033491552))) (node (node (node (lf 13490004101) (lf 918844286689706028) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 1638506) (lf 26941055131685) (lf 26941055131685)) (node (lf 13826089154) (lf 1130511271360757822) (lf 13826089154) (lf 13826089154)) (lf 9224480056518695862450)) (node (node (lf 12013756563) (lf 98962087002164) (lf 12013756563) (lf 12013756563)) (node (lf 3557179428) (lf 1080989262411497558) (lf 3557179428) (lf 3557179428)) (node (lf 117112149942421) (lf 666609716033650700) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 87421711769747) (lf 8486529194683838267446) (lf 87421711769747) (lf 87421711769747)) (node (lf 34088820293674) (lf 1130522262853320712) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332287299617) (lf 7305766427282834440228) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 29140078338053) (lf 9150503900445091135552) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940561512599404548) (lf 137999715434528) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500755045) (lf 8781532989073698357310) (lf 66527500755045) (lf 66527500755045)) (lf 819740901202378780)))) (node (node (node (node (lf 548899) (lf 7822338307344378200092) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 9150666030031676768320) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1130525563267301412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13503521126143666798638)) (node (node (lf 918828891648401540) (lf 94565114265644) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485359) (lf 125358016593996) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 138003608223824) (lf 6376005711) (lf 6376005711)) (lf 8121139288)) (node (node (lf 14295408773) (lf 100062672142390) (lf 14295408773) (lf 14295408773)) (node (lf 531454995955236886) (lf 131948912394330) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 66526426882133) (lf 8191210129628363997196) (lf 66526426882133) (lf 66526426882133)) (lf 3211553)) (node (node (lf 1302559) (lf 13422477370) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 1130485979774369812) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 101166478917674) (lf 15369789635) (lf 15369789635)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 1116978477548650524) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 1117009269243183188) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177416278150) (lf 1130500274902138922) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129789796400)) (node (node (lf 113260302041222) (lf 819754093999734836) (lf 113260302041222) (lf 113260302041222)) (node (lf 91882494649641645491191824) (lf 8855446078252865290324) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192781) (lf 6272631650169745866760) (lf 62128917192781) (lf 62128917192781)) (lf 17249018049)) (node (node (lf 819742003734659206) (lf 7822338321638029361206) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 126459138850916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 828753600967917590) (lf 52232909905947) (lf 52232909905947)) (lf 3309867)) (node (node (lf 14966841503) (lf 123151745466426) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 1130493676490096662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099004218327990436) (lf 1071961177267748926) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1008922871206674443))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 1117015866312949856) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174300739) (lf 1130522265537675312) (lf 58829174300739) (lf 58829174300739)) (lf 2007267)) (node (node (lf 1204243) (lf 1080973873812209716) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 123151745499222) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 5534689831825006821388) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 118759605043336) (lf 1026920777310191670) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953526453) (lf 1130485978969063432) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393488019486) (lf 104465953177632) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227975)) (node (node (lf 3422871587) (lf 15435874362) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1130496975293464602) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 118759604551760) (lf 127008828350631) (lf 127008828350631)) (lf 6715389547731715719196))) (node (node (node (lf 1646729) (lf 1026930677746794540) (lf 1646729) (lf 1646729)) (node (lf 26391299309604) (lf 954875276960628812) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336231399437) (lf 1130525565012131902) (lf 42336231399437) (lf 42336231399437)) (lf 2007221)) (node (node (lf 29139004465171) (lf 1026919677798596660) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 15435874390) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 8781316788803793485836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293455)) (node (node (lf 10470252690) (lf 1035927976967716918) (lf 10470252690) (lf 10470252690)) (node (lf 12953559213) (lf 1103463281961631756) (lf 12953559213) (lf 12953559213)) (node (lf 53332220182560) (lf 828755801064947750) (lf 53332220182560) (lf 53332220182560)) (lf 3227993)) (node (node (lf 10773348923200854310916) (lf 8855392024062220468288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 16845832224) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361844068098150) (lf 909831583702794302) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 918820090991296540)))) (node (node (node (node (lf 1597573) (lf 8412670146501176623132) (lf 1597573) (lf 1597573)) (node (lf 1324114369164140578) (lf 1008918480139583564) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1468220762757849154) (lf 1130500274633703462) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 131957436235982)) (node (node (lf 647185) (lf 123156845821996) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 126457528238156) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1130534363252768862) (lf 7449731147) (lf 7449731147)) (lf 9445854497302812229816)) (node (node (lf 117110136283269) (lf 900825490804703286) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 8486529217773582450784) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248956297302) (lf 828753600833699860) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3178789)) (node (node (lf 6375612447) (lf 126457259802682) (lf 6375612447) (lf 6375612447)) (node (lf 105565935550622) (lf 1130494775867523092) (lf 105565935550622) (lf 105565935550622)) (node (lf 1035953273856082082) (lf 7231979454286396899370) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 864791188308672523))) (node (node (node (lf 2483200005) (lf 9150593952646429409308) (lf 2483200005) (lf 2483200005)) (node (lf 12416491657) (lf 126457259802710) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125705) (lf 1130512369530224682) (lf 119310502125705) (lf 119310502125705)) (lf 140753663541424)) (node (node (lf 3288473613) (lf 819754095341912116) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 8855464092651374805076) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 828755799051681800) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1157561459784024256)) (node (node (lf 12416376969) (lf 8486421108292781178934) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 136354743648356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51683154083866) (lf 999900282413105174) (lf 51683154083866) (lf 51683154083866)) (lf 3260721)) (node (node (lf 53330676293661) (lf 704570) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620096901296) (lf 138001058545686) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029942616103) (lf 1071964475802632260) (lf 61029942616103) (lf 61029942616103)) (lf 126452897726550))) (node (node (node (lf 1630343) (lf 8412535047308448284716) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 1080989268317175908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 138001461477438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023635)) (node (node (lf 1812127763) (lf 918833285802065972) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 131948912263254) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369429) (lf 6124985642184786214924) (lf 48933972369429) (lf 48933972369429)) (lf 3293449)) (node (node (lf 50031738724379) (lf 12214517814) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581241) (lf 1130494775062216712) (lf 1581241) (lf 1581241)) (node (lf 15034212510) (lf 122058139484192) (lf 15034212510) (lf 15034212510)) (lf 3162443)) (node (node (lf 15235063971) (lf 16643981370) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1130511268944838682) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1071975470918910040) (lf 135805189808295) (lf 135805189808295)) (lf 7527082315773431414812))) (node (node (node (lf 614411) (lf 8265060173910305767468) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 112156226535500) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633050636) (lf 138001863278660) (lf 43985633050636) (lf 43985633050636)) (lf 8121147447)) (node (node (lf 10182836931262867980292) (lf 8855446060660679245876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 1117024657037197398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 828753600296828940) (lf 52232775721031) (lf 52232775721031)) (lf 3227925)) (node (node (lf 18143888236557) (lf 1080963973644107830) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 137998104789004) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 882806693175001126) (lf 123709958095064) (lf 123709958095064)) (lf 3342687)) (node (node (lf 99517413499043) (lf 1026926274868330560) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 16844980256) (lf 125907840344261) (lf 125907840344261)) (node (lf 58830516477995) (lf 104460584615998) (lf 58830516477995) (lf 58830516477995)) (lf 864776896402423836))))) (node (node (node (node (node (lf 286725) (lf 109961632464924) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 123158187999296) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 1130496975964553252) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 1071961172301643838) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 8855392013067104190508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580123812) (lf 1117004865827717196) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960038027460) (lf 1130525565549002822) (lf 120960038027460) (lf 120960038027460)) (lf 16712130743)) (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307680295) (lf 1080987063388209242) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907527) (lf 101164465651724) (lf 65427317907527) (lf 65427317907527)) (lf 3326231)) (node (node (lf 86322065875085) (lf 105559156588602) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244511) (lf 138001058463756) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859683) (lf 999900283486847014) (lf 1859683) (lf 1859683)) (lf 3342697))) (node (node (node (lf 1597587) (lf 1008892084881113116) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 13691846732) (lf 15503646887) (lf 15503646887)) (node (lf 113812943986883) (lf 1130512369261789222) (lf 113812943986883) (lf 113812943986883)) (lf 16040902862)) (node (node (lf 647215) (lf 1116987273641803820) (lf 647215) (lf 647215)) (node (lf 62126769446959) (lf 1080980466318360660) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972619) (lf 6272523563778688778248) (lf 14966972619) (lf 14966972619)) (lf 2056381)) (node (node (lf 1252047977422446610) (lf 109963377295414) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105015642841255) (lf 126458870415456) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 8191210134026410508308) (lf 14564368585) (lf 14564368585)) (lf 3227943)) (node (node (lf 6375596055) (lf 1008918473160097850) (lf 6375596055) (lf 6375596055)) (node (lf 4362584112) (lf 1130512368053829652) (lf 4362584112) (lf 4362584112)) (node (lf 57181383442500) (lf 8781505956480817807402) (lf 57181383442500) (lf 57181383442500)) (lf 1116992772206690358))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (node (lf 101166211170440) (lf 123158724870234) (lf 101166211170440) (lf 101166211170440)) (node (lf 118760746303624) (lf 138000118644778) (lf 118760746303624) (lf 118760746303624)) (lf 974931)) (node (node (lf 3288604689) (lf 9150449850652492824628) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 126458065109076) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 972878683709308936) (lf 1728595) (lf 1728595)) (lf 3227907)) (node (node (lf 14564139157) (lf 8486457137089800208438) (lf 14564139157) (lf 14564139157)) (node (lf 12953526455) (lf 136354877866086) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 8191120065332397817882) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 87046201075363972919820304) (lf 1026943867054456890) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 137998776270870) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 108864000032838) (lf 65428391780423) (lf 65428391780423)) (lf 704523))) (node (node (node (lf 17716813828) (lf 11543199788) (lf 17716813828) (lf 17716813828)) (node (lf 11544125602) (lf 1117019164847833190) (lf 11544125602) (lf 11544125602)) (node (lf 113263389532354) (lf 138003206307928) (lf 113263389532354) (lf 113263389532354)) (lf 1859795)) (node (node (lf 10403111059) (lf 8486457135990288580660) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 1080987063388209238) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 46734747664404) (lf 7231790286609372577804) (lf 46734747664404) (lf 46734747664404)) (lf 3260685)) (node (node (lf 85232590831888008332066826) (lf 8855446061760190873654) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 1130512367248523272) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 101166076264484) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 1351717) (lf 1117002671636545600) (lf 1351717) (lf 1351717)) (node (lf 55530505150469) (lf 1130525562596212762) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720617126) (lf 882809985938522174) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 819740899860201500)))) (node (node (node (node (lf 548875) (lf 1080973872201596956) (lf 548875) (lf 548875)) (node (lf 99517413499013) (lf 9150620994035402981440) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 1130512369127571492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856897071)) (node (node (lf 112711552966797) (lf 1026915279752052780) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 8486529206778466173004) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1130525565817438282) (lf 1695823) (lf 1695823)) (lf 66528440295513)) (node (node (lf 12147990677) (lf 918834384642457654) (lf 12147990677) (lf 12147990677)) (node (lf 65425170161687) (lf 126450951569498) (lf 65425170161687) (lf 65425170161687)) (node (lf 4353827965996922093590) (lf 1071957875780075532) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3277083)) (node (node (lf 990895282651873420) (lf 12885426234) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11732417495893935505438) (lf 137998105182220) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 855775195645329446) (lf 7181492323) (lf 7181492323)) (lf 3309935))) (node (node (node (lf 872488965) (lf 1116978477548617756) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 1035944475950366804) (lf 12416508069) (lf 12416508069)) (node (lf 927851487757353094) (lf 1130525563401519142) (lf 927851487757353094) (lf 927851487757353094)) (lf 62129856716849)) (node (node (lf 1302663) (lf 136350985551916) (lf 1302663) (lf 1302663)) (node (lf 62126769446929) (lf 14227816532) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 828744803935240200) (lf 16040845519) (lf 16040845519)) (lf 1153058959936684220)) (node (node (lf 12282159251) (lf 1080973873946427446) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 136354475212896) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 909809593067241494) (lf 16711950553) (lf 16711950553)) (lf 3162411)) (node (node (lf 14966579355) (lf 1117009263874179130) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 1130534358286712852) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 972874282441506864) (lf 125909316706469) (lf 125909316706469)) (lf 12885426187))) (node (node (node (lf 13221601413) (lf 1080949679992946716) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 1035951073020133472) (lf 32438747504683) (lf 32438747504683)) (node (lf 50032947060803) (lf 1130512369932877872) (lf 50032947060803) (lf 50032947060803)) (lf 679987)) (node (node (lf 11879456909) (lf 1008916279774150708) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564863632) (lf 9150666041026793046100) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5839151123) (lf 8191210127429340741640) (lf 5839151123) (lf 5839151123)) (lf 3318163)) (node (node (lf 118759605059732) (lf 116560447045686) (lf 118759605059732) (lf 118759605059732)) (node (lf 16711622839) (lf 136355548954736) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 8191210137324945391642) (lf 53332690034775) (lf 53332690034775)) (lf 3342661)) (node (node (lf 2617548835) (lf 15301640250) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 137999044313114) (lf 14161584323) (lf 14161584323)) (node (lf 4353927054535982596134) (lf 999910180299456586) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 15301640203))) (node (node (node (lf 1187977) (lf 954873083708735532) (lf 1187977) (lf 1187977)) (node (lf 26941055131661) (lf 1117024662405972080) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1130512370872401982) (lf 1679437) (lf 1679437)) (lf 2040053)) (node (node (lf 14161240211) (lf 1026919677798563892) (lf 14161240211) (lf 14161240211)) (node (lf 3557179412) (lf 15301640278) (lf 3557179412) (lf 3557179412)) (node (lf 119311307415701) (lf 7969660049559096819724) (lf 119311307415701) (lf 119311307415701)) (lf 3211535)) (node (node (lf 86871888846994) (lf 8855464076158700388406) (lf 86871888846994) (lf 86871888846994)) (node (lf 34088820293658) (lf 1130525561388253192) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332622901328) (lf 855774096133701668) (lf 53332622901328) (lf 53332622901328)) (lf 3342675)) (node (node (lf 55528894341157) (lf 112163071557696) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 137999849668640) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642343) (lf 7453376422963449479230) (lf 66528037642343) (lf 66528037642343)) (lf 8855256896282189807644)))) (node (node (node (node (lf 9518817198302440800260) (lf 8486421093999130017820) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 56628540203047) (lf 131954281152576) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 137999715991588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13503521126143398363182)) (node (node (lf 918828892453732493) (lf 11543461932) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3154468903) (lf 1035940071595622476) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 16845176912) (lf 7449747535) (lf 7449747535)) (lf 8121024600)) (node (node (lf 14295670933) (lf 1080963973643714614) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091763) (lf 868442) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769431) (lf 972854491232206860) (lf 66526963769431) (lf 66526963769431)) (lf 3244321)) (node (node (lf 2214846491) (lf 13422510138) (lf 2214846491) (lf 2214846491)) (node (lf 105565935550622) (lf 1130488178797658132) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789603) (lf 972878685991010346) (lf 15369789603) (lf 15369789603)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 10469720092) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 14228717652) (lf 12416508041) (lf 12416508041)) (node (lf 1035941177349128326) (lf 138001058709546) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129789599792)) (node (node (lf 1187857) (lf 8264961099116549947444) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 9150593983432754987092) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750395921) (lf 6493992579054663139336) (lf 53331750395921) (lf 53331750395921)) (lf 17248952545)) (node (node (lf 10134659209) (lf 918834385313693750) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 1117018059967381604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 7453250300183650320406) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 999903581552459926) (lf 125351037157434) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 1130494776001740822) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134155788124324) (lf 909834889216999492) (lf 134155788124324) (lf 134155788124324)) (lf 1080980466318344203))) (node (node (node (lf 1122439) (lf 6715425585324827770924) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 15034024032) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 1130525564072607792) (lf 58829979639883) (lf 58829979639883)) (lf 2007219)) (node (node (lf 1543675923) (lf 1117002670831239220) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 125351037190230) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 5682263784414951669772) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 1269787) (lf 1035927976699150390) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 1130488177992351752) (lf 1515701) (lf 1515701)) (node (lf 12913148743045081579550) (lf 108863999754272) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260743)) (node (node (lf 11208532131) (lf 131948912394298) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1130500273828397082) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 130854232637520) (lf 135805726941383) (lf 135805726941383)) (lf 7822194192156302082076))) (node (node (node (lf 106507) (lf 1035937877001551916) (lf 106507) (lf 106507)) (node (lf 26391299309580) (lf 8265096220299510841420) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535388872717) (lf 138001460822078) (lf 44535388872717) (lf 44535388872717)) (lf 2023543)) (node (node (lf 46732801122323) (lf 12080332852) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 131948912394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 828747003226963980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223)) (node (node (lf 10604470418) (lf 8855473083357955145782) (lf 10604470418) (lf 10604470418)) (node (lf 12953559197) (lf 1130484879725854732) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212121) (lf 7453250308979743342630) (lf 123710025212121) (lf 123710025212121)) (lf 3277145)) (node (node (lf 11611185315) (lf 9150539929242110165056) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 138001460477984) (lf 125907840311491) (lf 125907840311491)) (node (lf 1621361844068098148) (lf 8191264200311683235902) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 85767947239452)))) (node (node (node (node (lf 1204359) (lf 8855392004271011168284) (lf 1204359) (lf 1204359)) (node (lf 1324114369164197927) (lf 1035940077903855692) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1468229558850871362) (lf 134702523793446) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 16108085478)) (node (node (lf 385035) (lf 1026915280154820652) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 1117004865827848268) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 138004682096744) (lf 6375989319) (lf 6375989319)) (lf 1121531563521802424)) (node (node (lf 7822230220957683957892) (lf 7822284278442500816950) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 1026943867457142880) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248956297300) (lf 855785094202769428) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3195173)) (node (node (lf 2080595991) (lf 131954818023482) (lf 2080595991) (lf 2080595991)) (node (lf 12819284126) (lf 1130496974890811412) (lf 12819284126) (lf 12819284126)) (node (lf 1876069) (lf 7305766430581369323562) (lf 1876069) (lf 1876069)) (lf 109963377696822))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (node (lf 12416589961) (lf 13422641238) (lf 12416589961) (lf 12416589961)) (node (lf 119310502109321) (lf 1130514568553513002) (lf 119310502109321) (lf 119310502109321)) (lf 16175186096)) (node (node (lf 5435957261) (lf 8855256909476329340980) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 125358553464916) (lf 16174686381) (lf 16174686381)) (node (lf 12396716465226540220432) (lf 855785093397463048) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3162371)) (node (node (lf 14563860617) (lf 9150503894947532996662) (lf 14563860617) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 1080990361923174502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033282596890) (lf 101165136936982) (lf 50033282596890) (lf 50033282596890)) (lf 3309873)) (node (node (lf 53330676293649) (lf 123151745499194) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 1130507970141470742) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 909835988728627270) (lf 57731273252903) (lf 57731273252903)) (lf 126450683002891))) (node (node (node (lf 1122313) (lf 100067101294636) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1117018065336205412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 138001998348358) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023603)) (node (node (lf 10134659219) (lf 8412634130898297126964) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 136347495645270) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 6272559594774731063308) (lf 46734814781461) (lf 46734814781461)) (lf 3326217)) (node (node (lf 50029859659795) (lf 1035927976699183158) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711688377) (lf 1130496974085505032) (lf 16711688377) (lf 16711688377)) (node (lf 123160269275294) (lf 12348882976) (lf 123160269275294) (lf 123160269275294)) (lf 3195211)) (node (node (lf 11476983971) (lf 954873085050912832) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1130512368456482842) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 122058139566174) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9150395794262824747036))) (node (node (node (lf 1155085) (lf 9150503889449974857772) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1026932871938097228) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 1130525565414785092) (lf 121509793849541) (lf 121509793849541)) (lf 7986798679)) (node (node (lf 10182981046450943836164) (lf 123157382692916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002839869819446395028) (lf 16107044950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 7453250294686092181516) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 15944730714125) (lf 12214681654) (lf 15944730714125) (lf 15944730714125)) (node (lf 864795044384964764) (lf 1130493675819008012) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214564942040) (lf 891813892429758502) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178857)) (node (node (lf 125905692565667) (lf 1080969471202082880) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342661) (lf 138003608223776) (lf 112713432342661) (lf 112713432342661)) (node (lf 60480320979018) (lf 1071961172301447230) (lf 60480320979018) (lf 60480320979018)) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 548869) (lf 1008916278163537948) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 1026926275271098432) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 1130500274499485732) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 1071975465952673872) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017453136398098442) (lf 9150539918246993887276) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 846773498580123788) (lf 13690945612) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713499443340) (lf 138001997692998) (lf 112713499443340) (lf 112713499443340)) (lf 16577781943)) (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680279) (lf 15033172058) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641372183) (lf 972878683977744396) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 846763051944411276) (lf 105560230330426) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356211759) (lf 1130507969470382092) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 101166210678822) (lf 6913040483) (lf 6913040483)) (lf 3162479))) (node (node (node (lf 1597603) (lf 1026906483659030556) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 116561655021652) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007083520195) (lf 1130514568285077542) (lf 127007083520195) (lf 127007083520195)) (lf 1974385)) (node (node (lf 9961593105864873607178) (lf 11543593004) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 35737416605713) (lf 1117009263874195540) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 6493884492663606050824) (lf 16040714443) (lf 16040714443)) (lf 2105565)) (node (node (lf 1252047979033116695) (lf 1008916279908368438) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 105015642841239) (lf 15033253984) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 909808493958610964) (lf 16711885013) (lf 16711885013)) (lf 3260711)) (node (node (lf 6375858207) (lf 1117004865827602490) (lf 6375858207) (lf 6375858207)) (node (lf 4362584096) (lf 1130514567077117972) (lf 4362584096) (lf 4362584096)) (node (lf 57181383442468) (lf 8781650071668893925418) (lf 57181383442468) (lf 57181383442468)) (lf 12214255627))) (node (node (node (lf 13221568645) (lf 1035913683316555804) (lf 13221568645) (lf 13221568645)) (node (lf 101166882275464) (lf 126457259802714) (lf 101166882275464) (lf 101166882275464)) (node (lf 118760746287240) (lf 1130534359763107882) (lf 118760746287240) (lf 118760746287240)) (lf 974899)) (node (node (lf 5436088337) (lf 105565196386356) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 1080980466318524500) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 999900281473581064) (lf 5839167571) (lf 5839167571)) (lf 3252619)) (node (node (lf 14564139145) (lf 954863183674900534) (lf 14564139145) (lf 14564139145)) (node (lf 12953526455) (lf 1117024657037197418) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 855785094605422618) (lf 14832803997) (lf 14832803997)) (lf 3178821)) (node (node (lf 10625756967207516225552) (lf 1117015860944044090) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6644359235) (lf 1130525562327777302) (lf 6644359235) (lf 6644359235)) (node (lf 65428391780391) (lf 1071965575314260038) (lf 65428391780391) (lf 65428391780391)) (lf 1106010))) (node (node (node (lf 17716871177) (lf 9150449846254446313516) (lf 17716871177) (lf 17716871177)) (node (lf 1400994) (lf 15436677222) (lf 1400994) (lf 1400994)) (node (lf 13826097355) (lf 138003608961118) (lf 13826097355) (lf 13826097355)) (lf 1859763)) (node (node (lf 12013723795) (lf 8855392017465150701620) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 15033172054) (lf 1482805) (lf 1482805)) (node (lf 48384216432660) (lf 7305577262904345001996) (lf 48384216432660) (lf 48384216432660)) (lf 3293453)) (node (node (lf 85232590957989897477251082) (lf 9150593966940080570422) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 1130514566271811592) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 972878685588357156) (lf 53332690018337) (lf 53332690018337)) (lf 3260753)) (node (node (lf 29140078338083) (lf 13423345728) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021381) (lf 137999044902938) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 8191237178713918963774) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 8412535038512355262492)))) (node (node (node (node (lf 286739) (lf 1117002669220626460) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 126456722931776) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 1130514568150859812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61030076833871)) (node (node (lf 774704907479523460) (lf 1116987273641639980) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719399) (lf 8855464088253328293964) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 138002266128458) (lf 5436465227) (lf 5436465227)) (lf 66528373178456)) (node (node (lf 14295474325) (lf 100061598400566) (lf 14295474325) (lf 14295474325)) (node (lf 531458844581576742) (lf 1080990361923141722) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1777753) (lf 7305766414088694906892) (lf 1777753) (lf 1777753)) (lf 3326235)) (node (node (lf 8117414155484147122316) (lf 112163608428602) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732417495893667069982) (lf 1130525561656688652) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181459523) (lf 8781505954281794551846) (lf 7181459523) (lf 7181459523)) (lf 3342703))) (node (node (node (lf 1409359877) (lf 10469687324) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 116561655185492) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 137999850209318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129454063665)) (node (node (lf 1695879) (lf 7527091336166825705524) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 8486511196778003169364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1071978770998051014) (lf 101164196823048) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17249018097)) (node (node (lf 12282224791) (lf 1117002670965456950) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322647) (lf 1035953265735155812) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 82468741054486) (lf 16711885001) (lf 16711885001)) (lf 3195179)) (node (node (lf 12819095703) (lf 14227767354) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 1130488178931875862) (lf 141300197744817) (lf 141300197744817)) (node (lf 134155788370116) (lf 909831590682116158) (lf 134155788370116) (lf 134155788370116)) (lf 1638535))) (node (node (node (lf 11074183301) (lf 10469851164) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 123158724952160) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829040083011) (lf 1130514568956166192) (lf 58829040083011) (lf 58829040083011)) (lf 64877763379250)) (node (node (lf 11879456905) (lf 1026930678283665460) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 8781505937789120135176) (lf 6107586627) (lf 6107586627)) (lf 3326211)) (node (node (lf 972878684649324680) (lf 100061598629942) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622839) (lf 1130480481410842632) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 8781650062872800903194) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439)) (node (node (lf 2885984291) (lf 126450951569466) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1130493676758532122) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 111063023288394) (lf 131407143526599) (lf 131407143526599)) (lf 15435874315))) (node (node (node (lf 13490069641) (lf 109962706206764) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 16107765872) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 1130514569895690302) (lf 44535388921925) (lf 44535388921925)) (lf 2007269)) (node (node (lf 7748434236364146507923) (lf 1080962874132316212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140413874196) (lf 1080990361923141718) (lf 29140413874196) (lf 29140413874196)) (node (lf 121510330671253) (lf 8191020978444014092300) (lf 121510330671253) (lf 121510330671253)) (lf 3244303)) (node (node (lf 86871888846994) (lf 9150611981338590085174) (lf 86871888846994) (lf 86871888846994)) (node (lf 32438948806682) (lf 137997836943368) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332622901280) (lf 8781505953182282924068) (lf 53332622901280) (lf 53332622901280)) (lf 3178841)) (node (node (lf 55528894275589) (lf 954868679890862144) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111478853827) (lf 138000118136864) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642341) (lf 8191246185913173721150) (lf 66528037642341) (lf 66528037642341)) (lf 9150404801462079504412)))) (node (node (node (node (lf 1204357) (lf 954848888681562140) (lf 1204357) (lf 1204357)) (node (lf 1324087980348203042) (lf 136352327729216) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8412670172896167501956) (lf 1130534359360454692) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13503516619794991923246)) (node (node (lf 918828892453707908) (lf 8412724198492798189612) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243499) (lf 8855473095452583051340) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 138004682096720) (lf 5302214727) (lf 5302214727)) (lf 1153058410315284696)) (node (node (lf 99516339626117) (lf 1116992771199549494) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 16107044954) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 828747003763834900) (lf 66526963769429) (lf 66526963769429)) (lf 3277089)) (node (node (lf 2214846487) (lf 123158724870202) (lf 2214846487) (lf 2214846487)) (node (lf 12886466742) (lf 137998641659924) (lf 12886466742) (lf 12886466742)) (node (lf 15504007363) (lf 999900283755282474) (lf 15504007363) (lf 15504007363)) (lf 109963243479092))) (node (node (node (lf 2483134469) (lf 8412724189696705167388) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 123158724870230) (lf 12416589989) (lf 12416589989)) (node (lf 119310502125765) (lf 1130507971483648042) (lf 119310502125765) (lf 119310502125765)) (lf 62129386946608)) (node (node (lf 1140957193) (lf 8412535051706494795828) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 123159530176596) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843418129) (lf 828753600028393480) (lf 62127843418129) (lf 62127843418129)) (lf 17248952513)) (node (node (lf 12416376981) (lf 918834385582129206) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 15301689444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 909828289865531414) (lf 50033349713947) (lf 50033349713947)) (lf 3211569)) (node (node (lf 53330676293663) (lf 131948912230458) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231151792) (lf 1130496975025029142) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 107764488208452) (lf 1892455) (lf 1892455)) (lf 1117009264881107028))) (node (node (node (lf 1237127) (lf 7822239236948668891180) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1035953272043389028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 138000521297968) (lf 58829979607107) (lf 58829979607107)) (lf 2056439)) (node (node (lf 1812111379) (lf 13423247412) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 126450683035734) (lf 3557187603) (lf 3557187603)) (node (lf 116562394103954) (lf 666609712812425228) (lf 116562394103954) (lf 116562394103954)) (lf 3227913)) (node (node (lf 32437539397651) (lf 1080963973643943990) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622837) (lf 137997836353544) (lf 16711622837) (lf 16711622837)) (node (lf 15034212558) (lf 111063023042592) (lf 15034212558) (lf 15034212558)) (lf 3293511)) (node (node (lf 11476967587) (lf 868410) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 138001058578458) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 999917876880851032) (lf 135805726941351) (lf 135805726941351)) (lf 94568469331996))) (node (node (node (lf 221195) (lf 1080973873275338796) (lf 221195) (lf 221195)) (node (lf 24741830492172) (lf 8855392030659290234956) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633099844) (lf 1130534361105285182) (lf 43985633099844) (lf 43985633099844)) (lf 8121147495)) (node (node (lf 29139004465157) (lf 8412724202890844700724) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996881045) (lf 136347495776342) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 101164465258508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 1286173) (lf 9150620988537844842550) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 1130485979237498892) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 828759099599880230) (lf 141302345490649) (lf 141302345490649)) (lf 3277151)) (node (node (lf 12148056227) (lf 116561118134336) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182403) (lf 138001997414432) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801067) (lf 909831585313407038) (lf 61030076801067) (lf 61030076801067)) (lf 1116978477548388380)))) (node (node (node (node (lf 1335431) (lf 9150539909450900865052) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109418018) (lf 112163608674380) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1468229559387742274) (lf 138001058676774) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 131957436235982)) (node (node (lf 647179) (lf 9150611975841031946284) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 9150666036628746534988) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (lf 1153058410180837560)) (node (node (lf 1237015) (lf 8412580088802280210486) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 8855464099248444571744) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622493385) (lf 101165002522644) (lf 123709622493385) (lf 123709622493385)) (lf 3227941)) (node (node (lf 4228112411) (lf 136352864600122) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 1130500273425743892) (lf 1581121) (lf 1581121)) (node (lf 57731139264581) (lf 7453340383171314171946) (lf 57731139264581) (lf 57731139264581)) (lf 954863182198259723))) (node (node (node (lf 4630814725) (lf 8486529180390187106332) (lf 4630814725) (lf 4630814725)) (node (lf 828759099600830600) (lf 131954818023510) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 118760746303684) (lf 138000118448170) (lf 118760746303684) (lf 118760746303684)) (lf 140753663541424)) (node (node (lf 2214731785) (lf 100067638165556) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 1035944469642133588) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298487312) (lf 891813890416492552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3187075)) (node (node (lf 14564139159) (lf 112162400469046) (lf 14564139159) (lf 14564139159)) (node (lf 106115288719541) (lf 1117019159479009382) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1071957876451164182) (lf 15101305045) (lf 15101305045)) (lf 3326257)) (node (node (lf 10625612834976808796176) (lf 7114276922) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 1130511268676403222) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365639) (lf 108863999836230) (lf 61029808365639) (lf 61029808365639)) (lf 131948912230411))) (node (node (node (lf 145136608681988) (lf 864785690750566444) (lf 145136608681988) (lf 145136608681988)) (node (lf 11544125602) (lf 15302459492) (lf 11544125602) (lf 11544125602)) (node (lf 99740291233317385788735498) (lf 138002266783818) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056419)) (node (node (lf 10403094675) (lf 112162266251316) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 737366) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 6493920523659648335884) (lf 48933972254741) (lf 48933972254741)) (lf 3178765)) (node (node (lf 50031738740763) (lf 12214550582) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 1130500272620437512) (lf 16711688377) (lf 16711688377)) (node (lf 123160269275294) (lf 130854232637472) (lf 123160269275294) (lf 123160269275294)) (lf 3342667)) (node (node (lf 12013887651) (lf 1008916280579457088) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150531) (lf 1130514567479771162) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720846502) (lf 1071978769453793374) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 900819991501651996))) (node (node (node (lf 42334217805837) (lf 112161729380396) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1080976068271849548) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1130534361507938372) (lf 112713566560397) (lf 112713566560397)) (lf 7986798647)) (node (node (lf 10537312403) (lf 125356405981236) (lf 10537312403) (lf 10537312403)) (node (lf 9002857884217955877012) (lf 16643981398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 765688907835981836) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 18143888187405) (lf 131953610063926) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1130494775330652172) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 909828290939273254) (lf 140752589668572) (lf 140752589668572)) (lf 3211625)) (node (node (lf 125906229436579) (lf 12885606464) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377215173) (lf 16845176864) (lf 125908377215173) (lf 125908377215173)) (node (lf 60480320978986) (lf 8781623061066245931070) (lf 60480320978986) (lf 60480320978986)) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p38217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f0c5e3826b0bf214d4449424d9dd217e445385f9093609341358bcf1826305429a862b162509365f88bd516be315405f824c9d173a2c5db4f0d8d4a1a840548e8e9dd30a6403c8c4f181e2fe4646826b018a12847534e8b97de30cc5e98c43187a0314149807701b6128429a8ee891171a944458e8b01123c341428f0f83ba099a786c0891d9231a2784c5b708453b261d68eb586360e5a044ceb501113ab6181839f1e0102267458c1718620734756808911163c2462c827d188e01e414a8f0d1d920e741cc8303075a085c39287911d261bbc059848d014d3b264458ead04fa311c14a80790366326c74b80a70dde1b1c3928eb106063b22786c88b1e12316460080bf16e23c2c0d78f0d1d933b241cb4f0d8cc6195c11e83389e170ae41cc4f099d16305c61881cd111609a435282a1050a099c0118edb17d201dc7848efb018a3002784c267003e02242468e97016606cc64d4efb851e029c75386ef073e1b1c1cb87250606085a745cead111609a413f8281188e316403c828d1df6064c0d98c9b18023a5c06280a70dde1b1c3928e8b18623a9c7588f07873e0c0c1cb4e8b9df6064c756888b04fe311c03c828118b20a340d98c9b1d2e300406280a70dd61afc39a8269055e0e7c74583969d873b0c3904f05833a048a781c05f005e2eb2780c2af1caa085a77fc7930e413bee756888b05021a94350839d07320d141dd4ead9722222c15f8c01017201d43528efb188e0a2477f81b3035e06ac64d8bcb17d205ec74b8ead1dba029c14a822b18613bfe44582bf1d920e6277ec7950e113bee5c8888b057e300405c8ead00ea09a413d8267182e008c01380371db62fa40bd80810dbe1afc3838efb073202c40d981af08d6326c5e58c9101b614d40b24efb91163b2415fc6a51df5022644586a501520e6415f80891df70a1c77cc28b1def075c1334089911602a41cc82bf18b20e7c74880ab04d21a94350808908ce325c60083bb19223ab418d807b18620a3c74f4ef588da396c23f8c8918fe325c1df8eef19363bce25285609de31e4c3a74eef8922068405386eb0dde1afc36387610ea612ec2a6841a9ddb1c24775c7950dd93ba60b287090d863b9e37680a69117222c634424d80f23b74053824d049e275a772c71103813b7606d8edc9d7f3afc3794ee3873202cc1cf848d1dc306fc0538ea10e213a4e331865700ae016419c8e929117098c6238c01111631641d6839706060c6c61881d1052a08dc11e8217182e2dc43908031017e1afc76cc6d300bd222e1318c47111609ac60b826d1722012c1468c011d5a08ec5b88ed902ee023c0548e9102e20c0c18e831b17d22f2c61880db1da307447684ed9818a3ab414680791db206cc0d781ab19362f2c5f48e971dbf036c0538edd8dd61bb437786bf0d861b1c38887090dfe07040b2854d02493b661cc839f1db13b6e0d581749db303147568ed7837e1c5476ac6c70dae019a769c00300bd3b460918ecf842e3b36380878b0e4d3b2e0918ec780be3b1637e8ec38f261b4a74ec7130df31e5437c488b9d8a222c761839891173ad41318c47015206cc0d781ab19362f2c5f480db1d3a324472d8c890a0e222a762cec7073206cc0d781ab19362f2c5f485351922396c7628c889d8f3b1c764c3ad18d13b1e1cf8263188e2194453825500f23ad47548c589d8b141c4484ec3873a0d146344ec18e06074475fc2171d7b1b343944ebb8b1217f275cc0c7037d3ade39480a70d9a1bca75acc011d5b064c0ca81971d593ace0508eb183a2085a757c56119353ab65e58be91d5703940ba4ea99d3e325a753c2af1d4b029c751c7351d431e4c3754e9f81920abc39a86bf0dd6029c24784911d293a765f48c011d363a5c03b85351126218412a81650e121b0c37680a7018e325a74dc17702f205ec5d68b911d3301240474e97893a126474acc891cb63242749c0ad07393a46054839c9d1f0eec1cc4e8d89521582745c31b18d13a2632f86570bbd3a1e31280b107313a1616386409cfb19cc73e4e8385420e92740c5150d2539fe26384e29cfb0b6c17d4e7b8cda1abc34c4e798cda1abc34b4e778cda0d3c34e4e7583b200a2739c10f031539c6265853a9cdf14544464e6d83760e9a735c073088939a607680eb0cd5399e336869685970b2c0594e658a8a10142424e638cde16ba730c4c709c1397e00b8025081d39760eb82609c5f0f447174e5b894639661e8846a952f19cc1a8837105f12a3e5478a970bd217bc54c4a97953e17ac54b4a8f95222a3c2f68a8c8d3f1ac434f4e578562395639087930e69394e02d842c9ca31d54727c78b0e013936057802883b307640ed866a9c97016c251842c9c9312942354e478c72391625680b29c8715042444e418d661a7a71fc6830d3938f624784be85e700941e683cf023a0bcc3354e3b8a82122a71cc5290d3d38de336869e9c6b12ec719c74f1c631e4c3b04e2f8946118a716cb670a6a2db22adc673041216d22abc55b0162155a715c20f03fe00a2714c5490d59389e22885388c0311443004e258a821ab2711c6690cb606a40d583369c43114429e4e1f9c3e2acc2898ae49c3f145428b8aa49c3b19ec3494e1b89a613540144e198d26385e32382ea9c2b14944694e138c12182c0534e1185b20e041b54e0f83ba08a2706c54d099614e2705c2a904e5) (ReplayFast.packedGroup 6 0xafc5e885bb17cd0afe44582bf035e185c1268ee90bf21afc6168e8d184a17142df85f90d8d3ba644582bf0bf2185c2e385c10d8f2c5429b864f06d2275a361cc831d1a324a35fc53516290afe0d78eab1e46185c44582bf0526093460c8bd30b9230ec72d8e8d1eea30f4621849b034214d405386eb0dda1bbc35f86c30d8e1cd43ae87251dd2085c1818397073e0ad47bec60716293ba62e48c3b1cb630f424d86a10026117c303863f162d3a46025808e8c2f06bc755888b057e0a4c1268ee91cb63a3430b8f5d1832310c5e98c3d094201ec7ba81af1d1a310c0d08e91014e3a9c377839f0d8e0e5c392830304393dd60628bee9d2306bc7468c430a6a068403d8eab04d23a4405380b5018202ec5ae8b811ee73dac7b64e9184d201ec37686ef0d861b1c384875d0e4a087410c8303001e004c748816508b205dc236807f012a2e027aec1af04c6099c1ce81f51eb9185e0d78ee91d1a3aac44582bf0526093430b8f730bf23dec5e88f7518593dee03c81d11eaa09643918f778f2a1cba7bac88b049a0afc77481af0c2e3dcc2fc865f0cae14d42ef8b0c9ee701e40d78e8d1cb63aac5ef8c27191a06840e884a11ee63bea30bc0791d1a396c75582931eea18ac155861717be309c64681a11eaa128475b4f359e6a1c9230bc49b0bf2185c36387251eaa30ba30bc7890c2d3dd67468eab05263dd424d85f90c221e2436387251eee3de67aa8c2c9eef1a8431d8b131eaa14d45e84f7580f23a3472d8eab05262f7c6138c8d1eaa12840d087250d8e1bbc0538f738192322a774c24d0cae197c2f3888b057e1a8431f8ee916853dc637587930dbd3dbe02680929edb01040474f6b8d4a1a8c09a818a9ed300b4366806304321b4c00986bf0e9e10727b3c49b093e32027b2c7590da3029c36886f48d9b1c8439486bf0d9a1b4c3ab8f289ec71b1c587c6ef014d274679082931e462f4c61d8c3f16ba127c3168b0f13a2057c7b0c0a70dd61bbc35f86c70da61d4c794cf2900c53d7e3c887529ebb0c741204f5b8e521de43ab4b3d80f20a4c7ad84950c5a2cf458789d104a60ac439a86bf0dd61c840538f5502be2f427adcc2919063d5424f87290d9a1d5c20e83c51de6322a7acc2191eaf072c1334f5583a208627a9c0c717e13d4610b80db1e633cc439342bf857e2fc40638c509e9b1a9435086630cae0ce4786c3bb072d30561e2850708450afe4458f45049a306c14e82bf032606ac5ea8077014e1bbc363872518ae16ec10c81cb03a2305215fc24d1836222c15f8f51186607447a68f45053a198c32f865707320e741a283031d263c3419c821701663aac3928bd50d8e1bbc05381a118aa12a425285e7189a313c2e485f9139e057c5864f5184c609fc1cc839d068a09027a7c5c908393d3603b807917aa30cc7a5c1751e93008c1334f47842e3ac40e58c1584ce30ca15fc88b1e8a093460d829d057e2e0c1318c33182a3d247a3839c9e93074414e86ef0d8e1c9410c85bb18ad30561268c1511153d1e03a8193014e02e45f84c15982a31427a2c49b093e3c9e6278e5b18993a2e2fc83c50a6a117a60acc1b057e098c61981d1053a0c0c10b87250d8e1bbc5c18075017a12540538193182a3aac5ea81a118aa01d424a829d0e4a1b1c37780bd014e064c39186c30eba158425284a9189e31342fc8471078a116a60acbb9032e2fc2126c88b049a0afc60a8e8b03260e641ce834518922e1413686a10c7e22ac774c62d0c563252745c88b182a093435286a11dd20eec1cc81b318920a6403c8b8504da02ec63384a1014e1bac35f87351d153ba614c8079045a0c6c11a8397073a0e7c0d98ee91e8a3c9c5bd8b7d1e2e2d3a7a2cbf1180e3c5c5af4f2780f209b405d8f269dd3126c250849f1dd23d0e72d8c84982b093415f8263111630d418d8c1507393d0637f81229e7f034c06d8edb17a53cbe5ee8e5b17bd3cb602f800302453c4e79680a68e6f1e5439b424d849a08b41268f0f11161a943508f2f032606cc0d781ab07760e5c181822f17763c4c6244f3d9e6e029a789cf231e253cce79980a69e771e4437f4f398a0e2eea79bc6ff1e6b1e443774f1396c20a4c0608bd71e26036c799c6f11e63393c0914f2f8d4a1a847474f2d8de60acc39ec6cd0e793cae0ce81a1178d3ca6003841c9e4f0a4c7534f258bf22f0a791c07700f22f4a790c0c901822da2126c6a50d4209341cc8f1f873a0c6c1dd4f1d981209ac61a4f1b8f261bf2126c6a51e1e0a1444580a9032606cc0d781ab182a01e414c824d180e2ecc5e78beb182603142508edf1e3305dc0bc808f00922e62126c88b1e1e305414c80790366064c1268bf118aa128478b8b5f046a312278bc031017e3c4602f8ea1814e1cb675086d2849b222c787824d182a073c14c80790366064c02c865f0cae09ac78b8f1106360e5c114839f055e177439a8e5b0d7e1cb412c85f91dd13c467888f17818a03245fd4f158a0e04a2788c29900f23c4439a86bf0dd63c4e63384a1014d3c4614c8e8b856218b46304c15835606cc0c98c3317a6310c5f7829300ee128406280a70dd61afc39a8c3505260c6c1cb839f056a224e3158c448e1b1e2c386424d80463b6c01380190d4a3c3c142888b0d4208841cb8e91073a0e7c04780b1032606cc0d7817708d60eec11a863b1d1609345dc8bb3175e)) (q (ReplayFast.packedGroup 6 0xc0c8198bc30bf23ca45e55033816202b472d846b1782009c1de82290b6e1072814ceab035a2f1c81781ab177a1e6c5da8f0f176e0a5c5d880bf032601e405386f10f161d0c1c783a1177608c45dc4f29816218942ec85b71e522f02768c56909811e6e0d681ab1d56064c8148ed117622ef45e380bf053640bc3cd9033014e1bbc3c887251eaf3ac410b8f57176d1e6e75581ab1da22ef414d8bb1017e40a4331865704260cf40aa88bb0d4a1a841db8bb907421e6c81b4ed180ba3b4481e80bf1e422fc281ed029032640f4823c29b1d9541167588217207f3d5c5f74ecb9e5a1de43948217001e00147654ed1a05206b40c9903d05363b4481f8f2d0ef21ca4758821720873d5c6214f2d8db61c0c7964ed1a07a0a6c8148193017e02dc5bd8fc520362e5c5f780d51da140fe81e829b2052064c058903f0f161bc43938217043a002c2db80a70c4a41062508e96a07f40f414d90291d5606ac331865704260cf40aa88bb032602c481f90390f4e410415e862112fe30043038e131e6b3cd410e50419232098c42e825317dd40fe8148eab0356198c32b8213067a257a81ed0291d5606ac331865704260cf40d68fc717ea31cc05f805f0db21e2c81c895ea0772fe472d8bf6a0731c5c38081930246049c069854d02e605dc0e0503597de09ec5f5502d8326048c0df80d3205940a68148155117606ac75586a50d422ec45de80bf053640d41db902507421eb481bceab176206ac5de83a1035a2f1c81781931d4e09a41318bb704a6263281aceab206a2ddc01681ad178e40bc0d58bbd05362ec405f819320663c4281aceab035a2f1c81781ab177a0a6c5d880bf032640cc05386eb0f261b4c7e28f5d172540ce03c8075176e40c680d8b76a05f126424e8bc31cb62f02814c1ab06123f1c5fa80bf00be1b4c36a87930f2a1bac37e86e1205202741478295189630dc131901b04ce09a45c38023010240b60bb8172a05306ac5fa80bf035a31cc0c9902917460354092850718da396c637807b20571264053502983562fd405f81ad18e6064c7e28b8700ea029c813c499092612747e6502598960c245dc50239fb2261a775c015014e3bac36047338ef21cca810cc071dee30ca80fd01f17d109ee0eb827aa03f0d9c623501d88d6313a3a5c7910e951d663a28758a03709f413150199ee2029a776c367014e3bb40b14e31814e130471886eaa02f02fc5f6501581ae03545e88eab1769404e6198367189540460bb817b1d222e1213dc27b04c9403e7cb81be9faf197c32b8fd6a01b0d9c0b1500b816e402a5ccc02d005e2e645ba8e91173d402e040900980c2401e7ca86e2a00b036c091453b8996153429d500383560e62546cb0908a22a32800ceab0cc6195c0a48fb1066d3ffe05f8197037e048c7fecf3b0e293fee3b587450dd13a4606682811d211b46368876a9ff31de4365472d8e5a01820a0c6a50d4205041da4ff78d4a1a8409b83b49feb0eb41cb4ff38de6029a7f8cbd91d562ef27f7ceab17ad3fb616982ec9fcf3f9c63b4feb88d631ba7f4c6a11e193f9e3158c749fcb099c61b4fd9873e3f644eb4fe38c5a27527f0cfd9130d3f7e1a583349fbb3ac410b8f5717a53f6e1d68bd69fb325f41c08a109faf177c2f18fd58956188245dc8bb13ad3f4e313861c9fa3316c1168231181609ac6254fcd9f0a31ba7e5cc6f093631da7e4c1ab073922ee7e488ba969318b45a44fc99f923f2c7e64fcf8066018a7e6c97d06962f5a7e5cfc9070228441ad8bd69f930dfc7e4838114221a94350835b07693f26755837f0ca2198c32f865712fa0cdc19e834d045a08945a585b1168219dc59b8e878bd61a4245dc6a50ca2198c32b836d05b20b4c4be890306820bec17c88bb1f623aac19b48bb8cc6195c5ec88bb073206bc19c8e8704560932755c1a91d553f1e016802f170e2e8c7e2c0df030a05ca45dcbd7068a0d4445d4fc385a60db27e0cbd30bf22f7a716ce2d16a93ee635084ad1e1b19043104e8f9dd20a8435286a11e1a3ba47dc82a10d4a198c32b86a1067206bc7474fbf8bc618927dec28d051e30627ddc4ad0ab93ee615082bf0d4a1a841dd8e869e7f310c61d8f3f1e2b069478a4fb7878a0052743c397044a3a1a7c7c49d09323e3a7dac1af063a0e727d9c0cb1ed93ec606f8eda9f5f02a474c4fad9f5a3ebc5ba817916f13ebe0bf817b17293eb65cb8bcd02fa2dea789c61d0c4a189c2468f129f572fe40cb8bc29f530b4c1754f839f062ebc0ca8bb09f4f064c5f78195032e2f4c7558bb69f3309640538eeb0e5d3dfe7cc8f7f17013e96016805e9f4730f472d8c3a9df7098c133826903963bea7d0c0a71f3f3cd47584f9d8f221c927cdc123176d3e66138826d18093e5e38a8f958f221b5a7c9c5f9184d3e4624d849f1f1f309c72d8c249f1b029c79b81289f17141c2b08c2c857f0afc1268f4d9dd23d327c4c0c9014d3e1e058839c9f0b396c6414ee986b63ba27c1c197033a2f3239bc72f0e6e0ac27bfc26b16f93d76017805e9dd30d2c1cb42bf849a3d7415f4617984e172464042bf8c2e093415f8ee91efe309a7c0c7950dc13a9675282b09eff09344458e5b1eeb30942dc8c2e9dd3222c30b82bf0b763ba472d8c8e9dd3222c643c5c90b76321a363c3031d611afe5e88bdf0b92396c5ee42bf835e3aac30b824d1116) (q (ReplayFast.packedGroup 6 0x5ec0df905b0e2e0d9c3c58c190dca098c134802d0101416e06d8077202e058a615c0bf03261a94350830918b630ac0bb905b037e0edc38a87910dae01840188237181530ae090830917b201dc7f280bf023e064c0548c7120d200ac016803100662e1c6058c6b011e0244748826908fe4094637828f091e3a9a20fc0bf023e04840c980a9073e107c181839718560c245ec807720b63f946389069005600b40188033170e302c63580911d2211fc8128c6f051e123c835cea100cd41a60908bd901b601dc08f81b5017e02c405686a30d42018436987930d7a00541de846b0aae31bc2c183c1078a31ac636843708593f960e581d11fc9416e05f819302ee416c833c1c10e2a418e3c886d7209d416e0908303072e047c79481b4a09f02fc03350178e121e543898f3d83823ca62b1855698570e7c20f8303072e02fc09081930d4a1a8c5e88c2100ee036c1c08c1f1e5205dc0c58163021e05143858709135e30ac3c887950dfe1c4c092851103813ca60908bd10d461a843fc817903762e6c4e481450b05107e05f811f0242064c20f879b17a201dc80286fd0e021e4c3c586d30de23ca40538f3d202b300c7c8c03100bd3cf605f80a900be00ac0168b7f1d22023c60d827f1f793cb601690149e5302c4331865f0cae3e447c78c31185a18940d9833d1842257c7ec8455184e396c2f1479b817e04840c990390f362f547968bcf04f63ca45e94f2d817e04840c980b1039a3b2c796829d0ef22fa439490168f37064c81c879b017e401437e87930da63cf47d28b82a07302fc1478eca9e7b064c80287010f161c9c37e87930da602fc0588f3d1d96017c14e800500623d0480bc21b0b6e189280ac17b01013d06623827b182d3cf60c980bf1e530a547654c238c4a316220fc41f0d4a1a8c090818d0f37064c3cd90050dfa1e4c36987010f161c9c05f819301623b2c02f828f052a0a7400280312042086c80d85b70c4a311a3cdc0bf0242064c765828f052a2f5480d8bd2883f1a943518121031a05dc05f811f032602c45e8807701b6401437e87010dfe1e4c3c587910da61bc4385816302ca107c613846708fe3f3c611441f80ee064c33186570a6a30b40d9833d18423f641c18455014d04860c980b10cc6195c75581ab035a1e6c7948121083e0cf480b8c21185a2fb482c905b1832098c13382690046009c0b9846b02ee309c03d8f3d0742257c60d903920361e2c5bf86e501013cf682c9017037e3ffc38b90150f162e6c3728fc501022dfa20fcf29035a02c4787841f0f72413c79e47b98d461a8403c807b17de3e8c283857f187e15a43dc4f3d883e3c3c0908f29035a06ac0c98f3d186e2fbc05f9067014e1bbc831879100063d02833cf0f17de02c435186a1053e311c31285d90afe30fc61d85690a0e2b9a831cf0f17de02fc3964f3da05a048479481ab0326418c0018fc702460a5c79e5065852e0a346255063883e3ca40aa88bb035a06ac0c980b10d461a84816872d014e0a5c14c825517ea31dc31285d90afe31c463689b38ad2141c4d9506196f63f145cb502d817e3c260618bfa883f3c3c0908f29035a06ac0c98c7317fa310c05f8079052e107c05386eb0dde1e4c3c887110dfe40b41d08c670462315220fc1ad20be323472d8c850922324a090cf290f3606b40d58193016202b41818f09185a31cc5fe8f0f017e310c6338079052e08b46098031039e3c5c02f86d30f261d3c35e905f191a396c2358c85004e0ef411480150b6e048420f505f8162125c24d8c85193641762ec86249e131e6c0d5819301623c2480b8c2117da3e3c82c905b1832098c13382690046009c0b9846b02ee309c03d905d0f2a1b840408b7f2036306c1d082911d4d41763768713014e0e1c0df505b8f3641647c781ab1842405c0c98079052e3c4282cc02d005e2dfc7e28b9a9e1302c4784904f8942124c24e8e97207b18942ec8c829e1306ac784874f0f261b4c81e8031209e415c5fa504fa07a00c4784874f0f261b4c787904f17de415e05f805ea0a70a7c623504f9e121d4c3c886ef0326017403c829720b2029c05f8f2104622fc281ecf090ea61e4437781ab032640f4116904f18162fac03c829720ad40f678487530f221bbc78781ab032630d481e807920b2302a81ecf0f186a0c0c0aa88bb016202b435081d5045208ac8298c5f0bf23c3481e5059852e2fcc82bc0bf014d41561d082b4a0a702c432f86571cb63fa42ee50298d421902784c3031e5202c405690291e1241340ea822d0452317c2db8e5b08d63174828c3bd083941360588c0f1cb611ac8268c0ca09f3c3c61a822d18093c2679481ab060640a47848f0f0162413c61e8fa3209a11aa784c0b1015a31bc72d846b18da009c1de85071e1208a2827c07920523ca40c980b1052e3c5c5fc8e5b08d62fdc826c3bd2097141c20d50498a0e26ea814cf0f02aa22ec0d5819300f640a42fc8c3717de0a7c61a822d20673c5c602502986063ca481490330b6e305481e85d9181a08b462e503d982e08b46345033816202b4114862503aa305a814c07b1e1e3ca40d58193016240cc312807b1e1e16dc60a85d918da2fdc8148c3aa06731dc6008c4720530a5c78b4f298f36055445d81ad03563aac0c98bb517622ef45e38f0f017e40bc5db8079052e029c37586ef0f261e4436987532052) (ReplayFast.packedGroup 6 0x4840c98bd117b22f345ea8bd30742099c3d681cb207d1d0635086a505ea06bc79683b7094204840c980790e822f445ec8bcd17aa07441d0903e9e5b12848168121032602c479688bb20223c8c5e98fc1014e17e472d846b0dde1afc5ee83bd0f221d4c20e50118242064c80d8b7900ea00b47884f2d894240b40c98077014e1bac3c986d30e823cb47c890349e5b1284816819300ee029c37787910ea61d0475b86f10f161ddc37587930da61b7c8088535187a098c80d82691e5a2e2a808d02d032615442b48c3f02421a94351901b04f6063441a817b1f222df27abc5050a0314043274eb7816211242358027077a099c60c8f4f1f451d06250902d032601dc05386f10f161d0c17a81af0cbe195c3a08e5b0bce3ada7a6c5c91ea93ade05882f5035e12840c98077014e1bc43c587430e8211ac1de8e5b0dde1e443a98eb717da3d3c5fb4eb787160bd435086a30afe02c40d784a1032601dc05386f10f161d0c3a0846708da1bac3c987611d6e0d9c4e989c90ad23e142e48c289d6f31c42b484ba8e83064c3a08f4d18dd1d061b389c30722275c29a85330bee309c185c30b060b0c1432746e78dce2fd2393c5f9137d1b9e5fc83670bf214d44df42f587160bd40908193175e2ed45e380770dce40bc3a08bb704ce009c3938bcb053a3adc3cd80c1016e40c45dc4eb7816202b42db85c9086a2f02393c2f502422ebc1c58bc701621d045db8bb504c640bc37380770326189431085b70e4e1e6c14782bd17711e6e75b82188e830bd41c58bc7205e2ed43738121175e01dc0c980b1052a1e6c5e586250b6e086439487790de61d023cdc2f5176a0a541c58bc7205e04845d7879b17863d3629a8e138bf22c523cdc121175e01dc0c980b11cb611ac5e083bd0b9210743a987910dde1d060538727817e2ec2307cbcb0cbe195c12e89cf0e5e179c3ca8e5b0dda2f0c24d80a687170bd40d88bb50dce04845d7807703662ef414d8bb1017e198c32b833d032602c432f838b1fb21bf43078bcb0c4a16dc10c85e3178a1ca472d877917861bcc24780a68c1f1b9c0908baf00ee0a6c05f81930c1e1ca43bc86f3014e115424a849f1f0a2f0a307c29b043216ec5e4438b85ea06c45da86e702422ebc03b81b3177a0a6c5d880bf0cc6195c19e819301620e2c10c85b70c1e18945dc8bcb0b922f0472d8bc30936029c37586ed0f261e5436f872f0e4e2edc1b385f904b9183e3738121175e01dc5d880bf177a064c35286a105420edc7f090111796183c81f46e7839607441338bb687170bd40d881b3177a04845d78bb5176202fc1c580770536198c32b833d032602c435286a10e521c843bc87930de61cd43739025076e0ad47f086271c2618845e546e783620bd40908baf176a06cc5de829b03261ca43bc87250f221d043738727176e0d9c1c64727824206c45d78077176202fc131901b04d23cb45bb438b80ee0a6c0c980b11eae1ca439287790f221bcc3a080a707160d9c5db8267004e11ac5e1848f17890e8e1849046871f126c24f903a85eb0bd43cd83a30e4e0c247a6838ea0db09a4131438f853604840c98fdd0e4a1e443a0838e8e4f1c9c17a8bf4a07f0a7406080a70dd61bbc3c987910e6a1c9415a82190c0e2842808c28f0162189431085b70c4e086472a82b48e4f0bd41d1879b024202c45e6872720220a3c14a829d17e22fbc600826305821882808c0b117e60eb45f880c12022300431286210b6e189c15a87390f221c9410c8f55207d40e61338beea023181415f43a385ea04848088f5107462f327a8c1b317e90e8e08f82f520222ff41cf879b01621c9c7a883a3051e0a5414e903920490e8e7f2906d04321ca43bc875720e231bc24c83a2a0e302c472d846b18da0ef4283849d084541b605885b70c4a31dc2dd8c74874701dc0c986f3014e03041d14f519fca064c7a880b1051e0a5414e8c4b207330dc81c8c768e4f1e6c17a80b1072e0c0c393828f052a0a745f88bef180240e613182bd0c4140463cd82f502422f347a6c30905361c9e0c9872720093b760e88367173709a412b47278e021e2c39390448f370bd45f646fd92be107e1c089c285eb107c17a879b17361bf41818ff5183d1bf620f82f50f3606cc616812117a202fc0c990050dfa1e4c38881c70ad230a25cdc2f5023e3d323cdc6a10f360c0c1cb86a517363ba41dd4c2b84d23eba5cdc79b060606cc05f81931fea319c5cd8c091f221b5c3c88715038e15a46304b9b82422f5c03b80bf032609ec8088c351dba0a540538493093212747c28c5e85eb107c05f812103260bd45cd903918562f6462580db200a3ffc37e817702f61e4c5c386d300c23a440188c0a9857064c17a8b9b017e411a5cdc2f5023e04840da841f017e064c5e88c2101b640148368fff0dfe2dfc0bb81790f222e6c3a08faf20e2306414b873b86ce0e2a17ac11f024206d420f80bf18562f446108077060e41b45bf873b02ee05e45cd8faf04d241c460c829706ce0bd47488c0320e700c40e782570e6223063c886d700c10bd60908bd1184230641b38b9b183e1a9435083b7050a0bd417688c0a0e309a480d827f1836300c148906f80620abc02f8f950e711cee8368b7f02422f4420f80bf032606fc82d871707120d9c3c58c190e76098c80d8269055e306a836c12117a201dc20f80bf0326)))) (q (q (ReplayFast.packedGroup 6 0x64c2d79053014e1bb43ca872f061a0a840ad90852116423c0028031173230145be8c2b04ad424623684baa11f048417a8f0f1e4621940c985af20a63c42846cbb716ee2ecc7d78b9b839e2e6a845c17b17de2fac0e7826f04ad42262b489c8a10f0f2c235508584560bd2841c5050c9d3c6609082f51e1e3c8c43281930b5e414c05386ed0f2a1c2437587930da60c34054822b00c6000c016803102c62fac78c8b7ca10300ac031507f938626ec29a907d8a0e2f0a83dc2f51e1e048483cc8bb1f822fa283bc5f908bd41c609082f51e1e2f4c0c99070a0eb0bd47878bef02422f4c0c986a50d462e040c6817b106a310c838c1b1176e401482d9069870206fa41ac5351069414e14b9052a0a3029c786c6eb0f261b4c7e74c7b9f9e2f6a432c5af093e124464b45af88320c3417a8f0f0242064c058805d0d46194432f8865093a125c2488c93187e2f8464a8c8b036606c4233846b17f631c45e283cb06ce11042d78c7b0916416c4cc81770b463a4460848659e1a02c431285b702420bd4787886520a210741de83c508d62fe2828cf2303261d4c3c886ef014e411e14b8bee90cb02c40c982f51e1e048479186250b6e3c3482186210c4e414482384c10ac621943a987910dde029c14b85571885219620e83c50aae2192823cf0d016218942db812105ea3c3c7918193208d4146058819305ea3c3c0908f230c4a16dc78690430c42189c7689047987e0a5c7b050438eca1dac3c887450ea61bd420e80a7077a0f1414b903b88d630f280ec5691c613c3618682f502423c345ec8ec917ad3c367868bf5061a0bd47648bf29e1b02c431086270c4a16dc786854b03663e3c638901d083a1d3c3c987611e52130280ec007002641a2786c30d05ea3c346398feb9d92319a786c0b10c42189c31285b703263fac0d7901d01b63c327f5c0b118e215a426087650f221d4c20e83bd078a3faa80ec30d05ea04840da8fe79d922eea304cf950ec90c3617a8121032602c41868bd50c12312c0d781b3049a2ee462a862520ba036c2db8c4d093a3c3628381251ca21082304c30d01621a843048f451e1a3162304c2f51e1e0c34619812117aa0d9c0588609189a396c627905d18b23f462fc89d698470a5c1b38011002605a422b825c8c13048417a8f0f1e460c3461982970326029c37787910ea602c462b8609083a0ef41e2901c8c1302c42db85b918450c3605886a11e1a048417a8609049a3c3c5fa8bef061a2f32432c0b1191a396c235905119090c361b3860905ea3c3c3528bf3045a2fac142826b10c90c1e18683070c9d3f3672d8c8c9d53141c7c6489385ea3c3c61b81211e4602c401881cf002a09641de85f91fd5182617a80b1205218841268fcd0c120e847f34609a0520bd40588621049a1a8435283b71f9a224c787838b02423c8c0c98ea902420bd47878f2303263a9c3048a10912702c43108fe705522844154898d0162188409082f51e1e407c12988929f9b1a8435282f5016240a4310824d076e3f3450a8f0f07423f4461b4fcd85ea3c3c05890290c4209341c586a10d4a0edc50a83a118ee40ec24a849b093e3f3281dc12105ea3c3c79181931d493d9e7b38c89092e32427c7cc7303622ef2784c6eb014d217e00280628e830e841b3885e871741941488c3685eb3c245f680bf02422f4403b82f503260e2c6168f8f014e1bac3c9876101621d0431086271da230a2784c2f501621d0431285b7071604847848be517fa01dc05f903b207f02c4312865f0cae178c6498e5b091e323281dc193014e1bbc3c887250f363d548214f0985ea02c43a086250b6e04840c98f09179a02fc797903904ce009c0e5846b0f3601ec5ef50399e462f4c818c1d10f353cbe24c849d1e5d3c2617a80b10e8218942db819300ee40c481a8f090f36126424e903aa06b072c0e89038a06301dc17a80b10e8218942db81930cbe195c05f85e30832396c81881cb000a07441338fa309323c42818c79b09263f9624c8c8a9d47029c1d08ea305693d3e1b389bc85eb02c43a0862105ea06bc7a7829b051e0a5461b8e9718953d3e05887410c420bd40d78c21052e0a4460c8c1b1d2f0af4131474185ea06bc3a087ad8f5a0a7414f8c208f5b30c414d8c768e8340b417a81af071604840c9874118622fa46008c7719363a5c03b80a70dd61e4c36987ad188e3d0e13381d71d6f3e4460b47ad82422fa403b81931d2e029c37687950e5e1c2405880a906ce074412b82691d36058c0b380110a6a324472d8467191211b47778c968e8340b417a81af071604843a08c2d18e62f943d68c4306ce3adc24d849f1e5b3d0c6464eb78f5a310c0e8812117ca01dc0c980b1014e1bb437787950f221cbc3a9825d0bf2323472d846b190a0ef47a747ad82422f9403b81930162099c01381d708d6304c646803109363c423a0d02d05ea06bc0c986a50d42128479683b70e821eb403b80a70dde1e443a98eb71fca2fb46108c27205e306a808c3a114053f9680886a10d4a06bc1db81cb039a3f94133902117de30f4817c3a10a6a280a808c4a1032601dc05386ef0f221c9435086a5035e0edc3cd82170b920c0c8189011205e2fe429a86fca06316dc05880ad18da30dc13380270869404681783a120221bf2817c0770942280c81f90118a6a313a3d6c6a10d4a0bd40d783b70942) (q (ReplayFast.packedGroup 6 0x2f0a783c1b10366055c09082f51e1e3c8c0c98bf7202e3c1a7a8cf0f187641743984f3d9e7a0a5c14c8c6d20ba31da79ecf0f186e30ec82e90529e4b0c1c1c681b10366055c09082f51e1e3c8c0c980b1014e1bb43ca87090e5e3c1c72d905d1e323cf40b1800f01b609747928bca9e7b0e341838f190dd61e4c38881b303260d9c79e8bf49e331bbc3c886ff0dd61e4c38881b305ea3c3c61b907117dd3c1e5e08c3b18da036c806430782b60c1c05286e71e0e3c361c78c009e0f0bd478781570e6202940ad8177061a0484791817902f63c1c24a849b1f0a2e9c5c58e911f5e303c13490729e0f3a5476fc48f192d3a2e3c886c48e633e8c24d8c468dcf055c186812105ea3c3c79180b120ba30ec5cd8ed50e610c1e1c681b305ea3c3c3738307180b414c84f4307871a06cc373815b02ee055c186812105ea3c3c79181930152029c37586ed0dde1e4c3ca87910da61c44384872f0eba1bfc5df8b9b1cb60c1c6008f5117f2308c2fc845b04b611b403f8269012a2dea183c15902b605dc0d881b302ae0c3409082f51e1e3c8c0c9817902f6301409290050996155c2b181c71d163b7c2fb85f9060e31ba76fc12105ea3c3c791885f04b93a2e1818c771d2a3f642fd8306980b2e4c5bb8e9121192e6e0bb8bf702f205ec5d28b891d223ebc5cd8c0c977f048417a8f0f1e46064c05386ef0f221bfc37587930e22055c1868c371f462fbc83a8e9120651b9e0bb8157061a048417a8f0f1e46064c058905d17ee30ec636817b052e2e247488f1718190e360ab812105ea3c3c79181930b5e2e841c681b51756222c14c80a70dd61bbc3c987910e221bfc3738bbf178e3c1c5fe4bbf8dce0bd478781570b5e04841c681b51756222c14c8ba11e46064c29a8bbf1cb62fe476f8bc2977f055c09082f51e1e3c8c0c98bf71dbe2f02373c12105ea3c3c79181571742064c2d7838d036a2eac4458299014e1bb43ca872f02ee056c5df86e719092efe0ad817702420bd47878f23061a055c5d081930b5e0e340da8bab11160a6405386ef0f221bfc3a986ed0f2a1cbc29a8bbf1cb62fe45e1817902f62e9c5c58e911f5e09a48264bbf82b2056c0c986a30d422f04092854d0afe27225d5c30d05ea04840da8ec902ae02c482e8c5c871b0bd40ab8ba11e1e16bc0908f23032606bc4328367052e029c1c686ed0f2a1c240b1800302420bd47878f2303263c425d0c0b117424104642905f1f992e8682e8c850926320a1c6c17705ea3c3c0ab85af035e219414b836702423c8c0c980a70dd61bb437887930f2a1e2c3b0872f0e86224c1c68c8519361b9e5fe8e5b02f205ec6468bab171e17e47d7826904b50e36432829706ce14d474a838d17422fdc72d86e697431a8c3508179037627242be813f02722e82449c15705ea02c4310905d0c4e32145fb8ed1190521966368c731cb614d463745af9f4614d4621415782420bd47878f23032616bc432815717d22f4c78c8299014d055e0ab89c302ae3a2c602819311262efc0d98f5120b62ef25dfce8b10ca16bc09082f51e1e3c8c0c981b511162efc05382991f1e036c5db4bbf977e224e74588650b5e056444981b31f1e42520abc1571d16301443285af02420bd47878f2303263c347f380a7214206d484d888a9fcf3a2c602830d02420bd47878f2303261bb43ca870902ca036c7f38bbc9e1b055c7458c0510ca16bc09082f51e1e3c8c0c981611e1a029c7c790a18366427e61b829918ed3e3e17a8f0f0242064c05881b511160a645db8c430a0e14d40928c3d0e0211ac3c583bd0eaa106a786cc0503261bac3c98711177e3cf47a84bbf8dde1e4437f86eb0f261c44745830d05ea04840c981b51d922fcc5df8f07837e3c1c8024bbf9d1602c45e38535178611ac78683cb177d3a2e60288650b5e048417a8f0f1e46064c08f81af1f1e30dc63b8299014e1bb43ca875d213e3a2c637509f82420bd47878f2310ca064c60285af18ee30dc14c80a7016242762358f0d079631aa0abc15b02ae224c0d985af1126222c0d782f51e1e425484dc29921332edc62190978a0e2b7a84ac893035e0c3417a8ec910ca04847878f230326029c37787910dfe2eec092850718cd224e0bb8c0510ca16bc186812105ea3c3c7918193186e31dc5fa829902f205ec0538ba3170e1bb47488faf0f2a302c13486c10e5e224a602c8650b5e048417a8f0f1e46064c82980a7180a3c62849c9c306ce2edc62185070aa9423e05880a90d46023c04a801b009a11ac2425087a10e1222826c12105ea3c3c791825704b6073c60b8c130bf2413278cc5af024202c483d846b1e1a0f2c5ed4c0582420bd47878f2310ca064c2d79053014e1bc43c587770dde1e4437f86eb0f261c446028f19187e2fbc8479071188615a42a84f19980a048417a8f0f1e4621940c985af20a6029c37687950e5e1c241b38f1902c5423e602812105ea3c3c7918865032616bc82980a70dde1e4437f86eb0f261d8438880b1187e2fbc8388c430a6a15a461e84bb211711b42335085809a023a615cbef02f22e72602cc2b02420bd47878f2310ca064c2d79053014e1bb43ca872f0e1230141b381691e33003c12b82691e3130160bb812105ea3c3c7918865032616bc82980a70dd61e4c369830d17de05ec5c08e911f223012615c17702420bd47878f2310ca) (ReplayFast.packedGroup 6 0x217e1b38c8b0d461a842bf908917f10c2e14c8121184e0c2c63786c78d8e0e72185cc2703a20a640d0807706ce09741c885f706151b9e7878267184e075c14e86e682bb217c0ae8e5b094e119c2358c8508da0ef464984910186188431286270b6e12f4719841ca0bf16f464c4b9b8182125c7b0415d90be324c0ae8b9b1886417c83ac19517f9395615a8e551d61417e31285b710be323424780c300ee04847bc8c73073a417c81d8c8520ba30b414a9030a077123c1e2841c9ef318942db848f018601dc14b80a70dda1bbc3ca87910e121cbc3a9872518461074642905d1ef12e6e31081210d42098c133801f01660b0c320415d90be323464980ab095632141e2903b18e605746218b9b206740cc79550739d621c843668c7d8f2616dc39a8ff70c392e6e0908399073a217c64683c5091e030c5cd807720be10742db861d0c4e31f41468c5520e30eb46334c7d891e029c37586ed0f261e543b0872f18f9417e1818c8d091e030c03b87530eaa1e443c586ef0e02029c14a8c2d209b0cac8028f0c82bb04841ce83030732324c06180771e1e099c61681cb03ae304c01880630da61e4c35e801502ba3e8281dc85f095632141e280ab091e030c5cd8077033e40346218297014e1bac37686ef0f261e543c887610e5e1d4c20e85b70c3a189c63ec4bd08da1144237847104b631f45c7902984d23dba806cf0f04ce30b40eb829b060e304a783c0a70dd61e4c449c7610979217e09086a31e0e224c783862110be14d40908c6f073240a47dbc2cb075a3a4a783cb9b10be14d425584a719023c1c83f485f82421a8c42f84a71127119c23580212075217e4498297209a14d40d08b9b00ee3c3464580db0186124c05386eb0dda1bbc3c987950f221b4c3b087090e5e1d4c392816310be188431286270b6e416c640905d184e0c240e8821e90bf322c06180ab10be403412b48938a6a068403b8fb71126129c010846a8e8309b43a0504d80ae2e6c09086a311260a5c82684a708ce11ac81dc0b3079640ec245504d8a6a068403b8c8b0186124c05386eb0dde1e4c3c887610ea61c9482686210c4a189c2db905b190241747aa8c26a0b7124c06184c10a9a1082826c0770a6a322c06181a10926029c37687950e5e1c2437587930da602ac42f8257201a3b4c0b1500d82ee1a8c134900d011e02540268484a01b1a8c2448b8b00fe26a2449c535034201dc7db8f8f11263e8a7dbcc8b09261cc25cdc15f02b605848068b9b178e04847db8c73073a0e64181839f1ffe2ff27fbc62705692e6e5cd84a708ce1a8c23583cb091600847fb503b819a3fa25cdcb9b0a6a40340b0815b02423c34637839d07320c0c1cf8fff17f12e6e29a83671736007c01080af04ce40ea806c16102be40347db8c7320673ed46334fa1992601dc247903318860a547d050339926123c03b82631df60ae462a4fb780ee0d9c6218f0f1f1e099c6168c8d0396075c14d8c130062324c061848f0f36029c2db86ed0c4a1e5425586c11f6e3212806c057173614d478384a708ce1a8c23583cb0916015c7fbc1210d42188405980cd0c813c1e7838c6e9d7f3afc0534f079f6a317a5cdc53502be01dc1b38b9b0b5e3c3c13381cb1e0e3e3e13380271e33129c2354f079902322c61384ab0186124c14d8eef8c4a2efe2db879a97370d9c0af8893893a14d403b81210d461cc4253846708d611b401383bd0796122c4498b9b1743099c61f4b9b80ee030c7774893852202cc13380cd18651cc65fc8c3d017e3c3c1338c2703ae0a6c373cc0f060f029c018872c85eb3c3c61f41579936141c5e54121a05a0bd409080b102ae0c1c5ee8e5b20ba41ea186ce1318dd0c1e183815702420bd47878f23032602c444981b303623cf4373830d1e0e396c3988b9b0e121e543768bbf014d2e6e0b2816701b60d9c5de473181620bd40ab81b31e7a04847878f2303261cc478c80a6861b1b9c44981b3060e055c0bb8ba1061a2e6c72d8bbf9f5e3f2a5cdcc891ece12547c2430d82ee2e8437380b105ea055c44981b31e7a06c4183830d02423c3c79181930152029c37586ed0f261e5436987090e5e1d747c78b9b1cb62efc06d816906ce31bc80b9076977f2ef45e18c2320ed2e6e636836717352e8637380b105ea055c44981b31e7a3c3c3988bbe8dcf02c417a8157112606cc79e8f0f20ba30ec7838c6d06ce1b9a449c2f51e1e2e8444980b102ae3cf44458299061a2eae7648c349743224c17a830d02ae2e8418381211e1e3c8c0c980a717563b24445900d1fee396c09082f51e1e3c8c0c980a70dda1e543ae86eb0f261b4c183901720ee317a80bc00700c540360ab8c5c9fef0bd47f3cf0f18692eae378878b0eee1bb43ca875d0e5e1c247918193036a2eac0b3816500223f9c1b38c6d18ee396c83b8c6e9fcf1bc43c5877717de310c2a88569187d2eae0c980a902ee2eac7c78faf18da2fd472d817902f631bc5d18b870bf2012422e846d01213ebe1b389c29f1f300463b8e9b06ce09a40b4800f04ad2eae5f78c2b188615440dd8ff71405224e17a8157174204847878f23032602c44498bab0ed606bc3a28f3d1ea31bd40534f2586ce3f42786cbc70a6a2f0a1c6cc9b0a6a3a52183c15705ea064c058838d036606c41838f3d1e4a3d447838e5b20ba3f2c1b38f8f20b63c327c7cbcb0936))) (q (ReplayFast.packedGroup 6 0x5740909033217642e414f819f02ba01dc09080a70dde1e443a9871b1e1e30f471990bea02b04842b04e339e1e30fc850903a8e3742e40ae81212182405438d8c0d9d1a320238dc15d033e01dc60685370e3530360908e8d18491c6e14f80a70242098c13382690396075c74686ef0f221c9437587930e360a7c606803103e2086410b82d11c65405614f819f16fb01dc0538b7d0dd61e4c369826703ae40525bec5c904ce0d960e5879a82b301dc053815d024209ec80d826304ce09a40e581591d1a320437687950d821bac3c986df00ee30345c4803106c9056603b80a70dda1e5436086eb0f261b7c5be80312122309c5bf83c502b12df637687950d821bac3c986df00ee303c5be83c5005a05660ac8080a1830a7c03b819f014e1bbc3c88753024230f460c90bd217f3a3461d50bd8b9240ec61f50b982ba40cc09090b921773a347b350b9988e3c3c1bf87ad033e01dc05386eb0f261b4c7a150b78dd61e4c3698f911e8142d61848ecaa15742ac640848f190542ae24b849119154226148829b18353d666128f59187540ce0908533895a15821c8c0db06170c247c6415d82ba0c2c1c88e5b190a14cc8448ef518e640cc7f5cc9b1fd60a6424f8077214f0744848c5c90f353bd61b38ef493b31a84316863f13b13bd68528c9a8a6705741858c9b0722396c642849f00ee310c7878c2d053a172477a853318e6067c72d8f6119090e4618583912113030c649507f8b72273a838c5e70b8f17244e74391861632341c885c718e53fae6168feb0499171e0ae830b057e17060909071073114ce03b81211e1e30b4133839d053a072c18182170e521de43799075014d0e460ae830b19360e447878f2518850e460ae830b1936126c03b819f053e029c37687950e5e30b41c88c430bf20d9c0e8825c87230c2c616815d1936126c03b819f053e029c29b839118aa0c16182862b19310f1e340864e860b0a7c05386ef0f221c94752826904ca072c3cd82170b8e170418243918dda1e5436086eb0f261b7c18580772036098c1338b8f04d2072c0168365a1460204226815982b20052185d02d06ca057418583c7072231dc14c9041034201dc05386eb0dde1bcc3c987910ef21d843a9878d0a660934625886518e2184e3168f630c2514ce0ae904100ee06841b2830b078e0e4463b8299014e1bbc3c887530dd61e4c3b085332122396c35186a113ae42247b1cf4d0c0e3d8a299c07703420a64299815b06d241fc848cc71211b3b24630507f814e1bac3c987111cb604848538f610b7f17142df864e9ec7130425e854d08da106c1de84688723068403b83671cb60e440618c971ec6030c72d8c830b7232527b1c65f0cae41fa1c8c29707213d3620e8421077a153484884689d6f18bc64e4391a082029c37987790f1a396c350839113ae3adc303863913b13ade30a862721190e4682080a70de21e2c3a186eb0f261b4c02c8e5b19120e441818f610b6e08a40ea8eb6878f40b41b2815d1ec60c2c72d83c72156410403b81a118ee0a6405386ef0f221c947a682bf184142ae15f8c6c878f0574820807703420d947b18c770532029c37787910e4a1bac3c987610cae0c2c72d865f0bce1a8c35090ab078e274c4eb8607216a42265fb857f211142d62e48ed117d90f1e03b81a10532029c299815b06d20f1c85750b398da0e641d68c5ca15742ac64143c78dd61e4c3888121078e429e85390b18ad22fda857c1212137308484d8398878f1bbc3c887530b920f1a856c303073942ae14c8121185231c40e885c9073a0c0c10f50a798da0e641cf81c517ed3d8e0ae830b06ca0d9c8538f62a1530f2c066848aa14f275c32b8e5b0cbe179c4e9860713b21a8431c4f639862195c72d865f0bce396c64489d3182f16f464e436582420d9460b8f0f0b5e30dc1ce839906060cac1cf8bb717de036c2838fff02b626ea60bcf6302ba0d9463b830b02423bd460b87ad05260a741cc8c1b21370eb460f4c1784ce009c234846d04c609a432b8e5b0cbe179c82081a100ee029c37587930dbe428c84d847f2036305a63bc88b18ed3d8e1b2830b1cb6057482081a100ee311c60c8c37053a3bd47b186ff02420e741818f3f176e3ed461a4c178d461a84245863f011a427c0ad89d713a6181c4ec43658616057477a8c171e1e16bc2998f0f188e0d94852ce5b0d4218e484643659e1e410403b81a120a6029c37787910ea6311c1b283c7214316e46224ef5818202dc0618c3f18a2406c5c64c1782ba0dfc3d686570616396c32f85e72082068403b86a1014e1bac3c986df182e3bd4131826704d2009c234846d2142056c4eb89d30c0e276431f901b2136428e0168084a14311b413480a70dd61e4c36f86570cbe179c35080872136406c046863f213f214442786071095426e5bf8b89210717247b04ef582ba410403b81a106fe1eb405386ef0f221d4c32b830b1cb6197c2f385330b5e30642e489d306ca0f1e20e8421078e420a60bc0770242311c131826704d2009c0eb8469182e11b477a8031010a2e4284ac5b9191d42364eb865f0cae2764303907f8bba274a83dcc910cbe195c2f3904d8c2e274a719c5c70b82193a185c5351916030c0ae8c910a6641040d0807702421b9c61e8299014e1bb437786f10f2a1e443c5872f0dfe1c943a1830b10be31bc1ce83032099) (q (ReplayFast.packedGroup 6 0x42f61b38ed39da605a261cce5b00b61bc43c587770dda1e543ae819f02b201dc09090b7217a1544524856518721b9c63f845909662c5a61ccfa31882116421b846f18711f1e32f86571912179c58889c3162a1f1c3038367162e31fc61d50d382b204847df86210c4a016c2db8c7f21a63ebc60c50d3833e01dc14d8e13814e1bac3c986d300c600143cd4c7f84c60b0c0594c238e62056403b848d184631cc63681a11cb612ac63787ad18ee029c37586ed0f261e5436f875d18f2001c63f8e13186d31fe80d8263170e09a4238808498f341dc22c8c3708e2406c5c34c23891a1cc40ac8077033e308c3d680a718fe31e285ecc8d1886116480d8471171d31fe0ac86a11dba31fc58a8a4908522c443038639162d31fe37687950eba1c240cf848d0156056403b8e95216e11641b3846d08de11c40b38c7f172242ce0bb90af809a024276ec6eb0f261b4c80b4c7982b2197c32b8c890bce270c58a8b1106ce181c61d8e97162d308e0cf848d00ee129c2558c81184a0a6c05386eb0dda1e4c3ca86df0e121cbc3ae8c2b08b2001c6118c3b2036098c5c48269010930ae14d80ab00ee11b4237847118f22e2480d804d18763b74049473182b2197c32b84190e623efc2f38c2b1842403463b4c2b88321cc47df87ad092201dc0cf8c2b014d3df683b84711e9f306480d8b7e9857124420c8fbf0dde1e443a986ed0f2a1d7437587930ec21b4c0ac8c2b1e9e119c235846d077a12f47be841c9e9f124420c815900ee405c20e86170b92117c6168bed0c0e3b42615c6a10d4615fc0ac8c9b180242dc2b48f4e8e6310640ac865f0cae1cc46398c21034230ac63b90938bce40362e48b10985712440ac8077094e31bc1e28c2b207632662de8c7498571d443a987950f221d743778459014e11c414a8b99970e406c61b473189220a8403b819f0e621eb405386eb0dda1e4c3ca86d30e12326480680af02b2055409086a50d46198c32b8c2b02660cd409b8061031600c45cc500d80ee067c05386f10f161ddc0ac909302ae40341338507039642445da4c998dde1e443a986eb0f261b4c2488b4895071bb437787950f221c243a9904d08351cc6253819f0922056403b86a30d4215fc64c80a7052e0a6c3988c2d18322fb480d856909122dfc2388a829933129c248841902b2048402e86ed0dde1e543c887090ea6413420d841d1792426c2228a4897932f242de8c2d0a0e2ed25e4cc990a0e2f2284dc0af0cc6195c6158133027e0cd2615c19f00ee008c06980dd04ce05a40b28367185541360cf815900ee00441e2816906ce1cc20acd02d02b105760538f37024905660ae812102b215825a4d01708352cf60aa81951f062fd412dc32b0739056612d815d095212b40ac8c6d057e048412d815d095242cc0acc25b02ba12b40ac8c71057e048412d815918e216fe1cc83ad18c1056612d815d095a31dc25286a102b216fc31f8b3d049a31bc62585f916912cf60ae84ad0d4216fc31f825b18ee056414c84a50952123403b81550cbe195c2f38b3d0bf24134053815f13ad2cf60908c4f0c2e2cf2826c6ef0f221d4c37587930ec240ec2e48c1b0aae18b485c45bf84b60574252904d0b7e31bc7648c5e8b7f16fc12d815d095a31dc7e881588b7f41340ae84a504b604840ad81610b7e31bc1ce839906060cac1cf8bf91ffe2f0a2dfc48d00ee096c0ae84ad18ee056414c815f014e1bbc3c8875306d214dc2df903aa09b096c0ae8159094a0484826909b18de0e641d68c5ea137057425686570952197c2f3825b18ee04842fc89cf0b92426a826c25b02ba12b463b81590532129424680770242057c05386ef0f221d4c39290af03a2172481d821f215a31ba0acc15d095a096c0ac904d1e1e093461b504d82ba12b435081590c7e096c63b84a9091a055432f86570bce1b845be815f13a617244ec8c1a96fb27445be4bab8c5a3a924e8c293053a306a370c05d186630642e489d082b3096c0ac8f0f175630da0acc25b02ba12b463b84a50952123403b865f0cae179c370904d1352056480d8c19053a42f47d38f6482b305640ca8b7a93531a8c03e8471091226a2370c25b02ba123403b812102be056c86986e102b2406c61b8399075a30d20acc25b02ba12b463b84a5091a2e040ac8b7ea1a7096c0ae84ad18ee12942468c3d184e056614e81588dc300b423880830dc21e543b18e32a1a30c24867c5f9122543362a586c2a19712a4641425ba05a096a864c059016541c66458c970bf241c2863cb8d203630fa84acc4720362e427dfc65f0cae3efa838c4190cbe195c8388c2884b705740908ef304b5303623583cb0042119c05980cd1c75096e0ae812104b612342b049878742261a38dc65f0cae189474685e284b71c6c0ae8121212a096c7928c0ca18b42fc2b050c3824215742b190c1a07a188431384c08723067c03b8390a17f12a42568c88a12b1c6c14b825b1e4a01dc0cf80a70dde1e443a986eb0f261b4c80b9095083942ee30b903084b71c6c14b8077033e029c37587930ec20574090825b192212b4310855d0c4e322c85cc5630981096e38d829700ee067c05386ed0f2a1cbc37587930ec21b4c1b3815d024242e4719846d08a211c4840825b0ac209a405584ad01262e4285cc1210ac242862568c969c673ca425d471b82ba1c6c0908ef28e37) (ReplayFast.packedGroup 6 0x31cc14d905f1c250c1e253830d00ee2e1c541826703ae31ac6108c4b18160a3c1834c6b861a01dc35090890b83029c2e08c418b6e3036320861c970f129c055830d00ee419405386eb0b821e4c2db87610c3a189c25e883508da31bc625847108de3a945c3902918d52a0e253830d02b201dc0908c33186e0a4405386ed15061e5428384fb0e122edc2dfd09b18810c3609085bf1e1e0c342468ef51e6a40f48208f3d18ee126c6064f3da082056409090cd0e4d3cd677a848d092e1274606cc93191630342ae4ef5891a124424a848f1dba3a542ae905d181a3202764cc9715a712ac641430d861a16fc8468ad2967b12b46494ad3861a31c40ac8faf061a0bd42df473198e23ebc61f430d8b7e0484186819f16791b9e2b08f7c861b0c342df8121073a0cac18183991d920dfc3988f0f1fce31dc2a8cfb70c410c3639885bf00ee04843738f3d014e1bac3c98761061a15445698c731d1a31b2569cf0f02b204842b08727990a310c64d8e5b06ce1c9c6464551a0ba430c642430d80ee1cc42df86e71e7a029c37587930ec23c3c0ac8ad30aa20c32569c7310b7e417485890c08dcf1cc42df8f0f02b201dc09086e715a6301405386ed0f2a1d7477a8c3718ee31cc826855d181a31ba77ac6ed0f2a1d742df8f0f024215840ac80771936310c77a904d19192b4e20c85bf1e1e4054639815900ba310c7bc83671fd63232373c7310b7e3c3c0ac80770dce301405386ed0f2a1d742a88c3718ee413484e8c6e8aa31bc43c587770b7e3c3c0ac85508dcf05643738bf50a963cd2373c5bf0e6218942db86210c4e3c3c20c815900ee017456986e717de029c1b385c11fd72654233846b07da1102569d0431da11cc62df8f0f02421cc41bf839d1d922cf4181832b15a631744458fe780ee30d414c80a70dde1e4437f9005177531762558c5c9e733ff40e34ad38e6216fc090839d06560e641cf837f167a3b24787815900ee2b4c4458f391fd612947f38299014e1bac37687930f2a1c443ae85570ac641340e38bf8a09b0f1483b5017883600441e2812917853f9e2df8ec91fcd3fae7f58c429e73056479c8ade95a71cc42df8ec9095a319c39885bf02420e7419584ad06fe2cf4787815900ee2b4c80b80a71386095458a5017894e1cc42df8121073a0cac1bf8b3d0dde1e4437f90171786036c823c5070249405e37787910ea61bb43ca875d0dd61e4c36987310b7e04841ce832b073202ac0ac8077078a40ec20d84590b6e141c23684710c3a42045bb82c101252b4e35086a30afe2fbc5db85690a0e2b4a186cc3718da31dc72d830c9fcb3c3c2a8c9c30aa20d9c2b48bee9f9b31b47d78c3a9efb067c0d08c729e6b1a8c3508c958ad215fc58347318e6216fc7878c3518b620d60ac8fae8e6308c42df46e7a08e2fd22e0c6ef0f221d4c37687950e1240ec20e904d18dd16fe09086e70b7e12342e087311f7e3a3441a47319116410424f86c28b83123424885611db916fe2df87310dce04842b085c08e631cc42dfc6e7024216fa398c7310dce04841cc83ad0b823a3462e45c19c661a8c350857f192a1702719c12107320eb45f94c9582b231e62b48b068e631b9c0908399075a1cc40ca8bf28e631cc4373888b02420e641d68c1f02421b9c1ce830300ee0a742e48c388e6304843738399075a1cc46304c399e6a029a398c6e7095a2e14255812107320eb43988c5c970b068483a47318dce04841cc83ad183e12b4373812107320eb43988c668f8f0a5475847318dce129c0908399075a01dc3988295170a317c1e287c720752e162db85bd0c3a0b041318c448f8f04841cc83ad02b201dc3a887950eba11642388c3520362e12398c121073a0c0c05386eb0dde1e4c3c887610ea61c94398841d0026087a398c5b70b7a18745ff86271da11b9e3988c710e62056409086e7091a158424688352082326c24f849b1f9a1f1a41ac48d1f7e396c7f28c928dcf1b9c398901502b2197c32b84a9095a4284865909318511b9e3988c29033e01dc3988c39192a1eb4053815918f2325c7d78e5b0832067c03b8c93106a1b9c7d1483580b6048405981550d4a1a8c06690c717f606340bd883498f30564090865f0cae179c3e3900d18f132560908fbf0c42016c63f8c29187e0a6c0e88eee9873067c398815900ee30e43d680a70dd61e4c36989c306ce30fc13d8f91182131e60ac8faf216d30e60cf873100ee129c2558c8b1852320c1e2829b014e1bbc3c88753083a308e2de8c948e631cc4611848d2029308e6118c210e6204842b0815900ee12a425684a518da31dc63785c9078a40ec63c875118571e543ae4c238e620484611848d09221254247871b1d29308e39881210ac2067c398815900ee12a425684a50f5a029c37586ed0f261e543b0875d184630946138c31078a3df47194c2380ee067c05386ed0f2a1d7439786eb0f261b4c25684a9094a05646118c811856405c22c4c2380ee067c05386ed0f2a1c2437587930da6056485e8077033e029c84190b68e63056403b873118463b7461c8c73184231b40d0805b1cb631bc86987ad18ee029c37586ed0f261e54369875d202e31e2869c1210c42189463f85b7186e0a547094edd8926123c7964c3998461cc40ac812121a61eb43e38077033e029c37687950e121bac3c986d3033e056403b8edd1872))))) (q (q (q (ReplayFast.packedGroup 6 0x40ea0acc2b50182030c6288159056a02fc71949d1984231dc32f86570bce31b42e48b0c906b30c460b8c8882b3056415a80c1016e030c6288c711f5e431a3aec3a113090c362b08c72856f1bf450142b5861a0ad415b8c97093e126c2e0cc831cb6322a20fcf4518b10c3615a830d05eb12347f442b5861a0bd415f82f50b820adc1868121073a107c14682b5060601dc614832b1fd22f145698b3d01b6067475442b58b82107c146812105ea0e741818399073e0adc03b8eb10e521c843bc87930de61cd405382b50342189c59e8620883f0bd42e082b702420e741818399073e30fc787826304ce30a413481cb051e3c0217ac2b718e220d417a85c1061a107c78781590d42311c31d8c450e4f18ac58b42f5856e1c9c03b85c1061a107c787838b014e1bb43ca872f0e120bd463882b7061a056403b836702d2059c00780d702ee095c134826d04d62ea45c68c111fd2013c30dc0ab011d107e15b872700ee186c3d680a70dd61bb43c987950da61c2420f875d18e127067c98c308ebb0adc3938b868dcf09941348ea48c370adc3938077061a107c83280a70dde1e4439286eb0f261cd43738ad30b8205646148c7103a23ac45df83030c361bf47fb4727833e31c2373c41f061a419415b8077185231c40e8819f18461e6a20fc5c1056e30a461f8c710536099c131819f039609a420f45c1856e0c3462842b7856e124424a848f1dba40cc74a430786ce0c2448742b7861a0c1c15f830d0d420c1c31f81590eba117c18385c11e1e301403b8159056e0c34350863f0eba27040cf80a70dda1e5438486eb0f261b4c0aa8a828b831c9c09086e70b811c9e3ae830d0d420c1c31f82b702b227447878c051382067c39349c198ee31b461b862d1cb62b62393c077014e1bc43c587771e1e0c3435083070c7e0adc0ac89c109523f9439349c1991230ec3168367138127463ae830d0d420c1c31f82b702b227442548f7d0b83056415b8307061a1a8431f875d13a2396c3d680770b8231dc637862d16263a942fc826916fb098c61b45c182b20c1c18686a10c7e17041338263039609a420f845f1861107e03b80a70dde1e4439281591d4e107c10b45c180ee029c37687950e121bac3c986d3061a1a84183863f02b21702541d01f1505274622f8c888ebb0c3435083070c7e05646258c5913a20c347878c1b053e067c0ac807704ce072c3cd8b150c0e2c5a183c2b7061a04843ae839d060e3fa418d8c5c860f0c341838fe902420e741818077095a12ac6128c85051e068477d80a71f3e30ea3aec2b7061a05643ae8f0f1fd212ac7e6475d861a1a8432082b70eba18840ac8077095a12ac7be8c2518da0a6c05386eb0dde1e4c3c887350e4a2df42db861d0c4e3a9415a82690dfa098c1818eb118752df66128f551eb11d761868307989a12ac7f442b7861a056432f86570d421064183863f056e093404485e708be403460d42b7856e0484373830716fa3c3c6028159061a274415b8077014e1bac37687930f2a1d843ae8c5318ee30dc316904d097a422c6374c53860e2df47878c0500ee029c37687950e121bac3c986d302b20c34350863f13a217062e08b8786ce2a0a5bec30d0d420c1c31f815900ee1eb45be80a7033e31dc22f8c4a96fb1bac3c989b18da6019a183c30d1fd20ade18681590d420adc7878307049a18fc4e889b1033e3df463b8c37094a18b456ccc6f0bf22c4a4d8c159061a0adc7878307049a1a8431f89d1180a01dc05386eb0dda1e4c3ca86d30e1226c4541836708be31da541c15900ee3b4a4e8d013138526c6350863f18661706623845f8c5a2c5a183c2b7024212b41838f7d04b63caa183c4a7095a0adc787830d02b204841838399073a0e7c181831b0656170422f828d0dc22b6412a89b088bf0c3403b80a70dde1e443a986ff202e1b84633845f20f91b8662a85071771170620c8c43187a2edc1e28f3f0a0e1c143ac841a860f129c18680770d420c1c83285c0860f129c15b8f0f061a01dc3508c3718660a442e042b7861a056435082b70c7e1b5c183819f18ee2c5c3168c4b18362e1c2e486cc860f0c3415b82bf061a0adc36b830704960c3436b81590dc23ebc61046e180ee029c37687950e121bac3c986d302b2055470980630b92000c63b901f02d11b5e3d689d101110c1e1868155056e0c1c03b80a70dd61e4c3698b7d1e850c1e20c86570cbe179c350863f0dc2311a15bc30d024212b415b80a103423df46168c5507320e741cf8303060e41cc621430784ce098c0e582691e010ade256830d00ee0484183839d06060adc6168c55051e029c7cf8c6a856f0c3415b824b0dae1d3e7de829518351b5e15b8121060e0e741818399073e129c1868077014e1bbc3c887530e4a1b5c22f8eb1184d117e03b80a70dde1e443a986ed0f2a1d740ac83c52076117c2db8f1304a6270a36bcc4f078a106c62485071f6a2ee215bc121060e0e641cf84a7061a01dc541826704c6072c0eb826918d6314c1478c27180600c403186d30dae1e4c3c8874f0e7240ec15b85b71fa5314e1868077189e40841e2803100c61b4c3c9874f0d7a106c00a850709f6035c5dc8c5302722e7a635c12107320e7c541826304d2029c37787910e4a3a9c5c3c121073a0c0c7a38c1a950730cc60c828f014e384c63e86ea860f12b403b8307185a) (ReplayFast.packedGroup 6 0x2f7c2e482b48bef1a943518b0c8b83056483c436382b222ec1b185f71e1e314c7648c3f0bf21702629c0af05962e84755812102ea008c629865f0cae10642ee4ea9976e3ffc5f74ba182b22f822fbc15906c62c4c54182cb02421eb42fb8be11d5605d401180d304ce3e148168ad89627056445d8121214212945f08c8b02ea17e40118ba08bef195c165865f0832179c1b18159192e2f846148c930b923aac5e2850715e512be32b865f0832179c44985f686c702bc16581590242197c32b836316262a0c77a8f0f20a63aa475581750046037c62984af1cb61772257c5b71e1e414c0ac8a830186123445d84af08523c0403c80a70dd61bcc3c987790da61e3478985f9191e18a430a4f1381863c0a780c6a10c72311c622862914dd3bd60ac836316262a0c16587ad1de92c4e0ac88bb024242fc74684a5162617e46404ef5818612340908ea91d5605d401180d304ce2b642248e5b1f4630945e0807906123cca56cc48d02b222ec56c8079014e1bbc3c886ff1da617e46138ad317853b4e5e58ad318612b662468ad918322edc03d8309014e3cdc7cd4ea9818612340ac88bb17ba2fa472d8fc117be09ec80d826300f62f3c5bc8269014e00c42388f71010931ae061848d056a2b6462ecba7182f01e438dc02f1e210d8e32b82cb06c63aac18580af024205d4011865f08321774629430b824205d4011826701a63aac0ac88bb0cc6195c19e830b094a1c6c5e4c1a317962f0c4e0c5f9176d1c6e82980c3091a056445d871b112601e405386ef0f221bfc4e085c917962b4e18481228e37106432b865f0bce030c24682b5184e15545e1430b9d56198c32b833d0832197c2f3812102ea008c133905301a60094061848d02b222ec54184af08d211b438d830b213201e405386eb0f261d8425e84bb0ad22c443038c008e37106432b865f0bce326c6168bc70b921552185d0530186056445d871b112601e405386eb0dde1e4c3c887610ea612ec7b1854d17960c2c6184893988e172460c471b8832195c32f85e720a6030c2fb80790e3517de60c8bb70aab0c244bc4363818612340ac88bb17d20a7c4498f0f1e462f4c7e085f7094a2a0c5f280a70dd61bbc37887930f221e2c3b087530eee3d8c852855506c63d5a449c15917d20a7c20c80c3091a22ec32f86570bce2f442e48ad31f8212944498b1095a7056480d8f6916f1224e0ac8be917a2172420c86570cbe179c14f80c3091a2a0c2578be50f9e1c6e05386eb0dde1e4c3c887610ea63d32165c15902421a94351902d05962f640b88175003a037c56981591fe22f647e3848d094e12b42558c6f18e631b41e28c168597056409086a50d46224c62e8893024231ac38d8fbf05963a3476e471b97921882165c8930c4218942db871b205a056409086630cae3efc02d8e8d18fe0b2c54182b7067a3aac5e88e33853640e2635c62108323efc5e4c12105924322449c71b02b22f244498be1167a3aac84b8bc4979305642568a83095612348168b1300f20a5c05386eb0f261b4c719489382b212b4253871b11262f7c6468eab212e2f0a449cbc91e1e05642568a83091a02bc816812111263aac0ba802301a6314c2db903b056a1d5414b878b18862edc380904698a7198c32b822904620cda449cbc91e1e05642568a83091a02ac8168bd3052e224c15a846d08de11c42db8bdb16f2187402682bd01252f260ac84ad1506129c246902d02422f246138ad917be323414d807918a52f260ac84ad150612340908c6b1d5605d4011826717920a5c63ec29b18312f261e2807b205a0ad405386ef0f221d4c5e4841a98d705642568a83091a40b45e8829b056a308e2de8be68e3740b40ac81210d4a1a8c38d8bd902e205d400e80df15a605647f88bd91f8e22ec24684a7095a12ac6378c73184631b238dd02d02b2048435286a318d61c6c62ecbe1161b05c40ba801d01be2b4e62e80b28e3740b4635815902421a943518ad30e3641745ee817102ea432406f8c5c8e3740b46358fbf1cb62b4c31086250b6e2c3414b807902b2048438d8a831dba029c37587930ec231f47098c2698fb189c81681591176114425e4ad3a05a31ac31086270c4a16dc586829700f2056424890151506029c56986eb0dde1e4c3c887610ea6416c25e908b191931ae0ac84ad150612ac253848d161a0a5c03c8121014e1bac37787930f221b4c37f8e3318fa2f8459e8eab02ea31ac5e24e3382b204845ee817501be3d745d24c7d82b204845698bdf191a3aac0ba8bc318d7034c8234c539d5605d45e180d3177f0c247544b0d82b2048435286a3177e2c347878c3f17a63bd40b8817501be314c8648c5d819a0642629c15917a63aac5db812102ea037c5ce802f1176129c25684ab15b2310c5898c2388ae305e283806180c2106c608cef10da52e1e0ac812117b23d2c61b4b0d977e05640908b0d1f7e1894310805b083216dc63f8fa3187e306403d848f05363a345418e12961b2efc0ac84a7095a12ac5868b1315b22a0c14d8b86977f02dc06190c6970f01ec2468159014e1bbc3c8875315a62f8459e8c231d5630545e24b1382b204845ee8f4b18752c360ac812117a23d2c60c4ad982b204845ef8f4b18792b4e0ac88bb08a2224a541c1a3034e2f1c7558be4912701ec15a80a70b6e1bac30e87930c4e224a15ac07b1eca)) (q (ReplayFast.packedGroup 6 0x99c6028c7718e601e40d28701014d0c2e0ac82b51fe22f6415d87cf1f8e22ec03d830b18423c3c61b838b0bf231dc1868f11034a3ee4639430d891a125c82e8c6c8617056415a8ff10616065c5fa430b85760ad4625815917b204840ba80df17461f3c7ae86d30f261bac147807b014e123424c830c856b0aec0ac8121056a0c2c787838b0d7e0d8c72d844902b2048435086131d2a3c9c5ee8fa3018205d403c802508d611a424684a508da029c641863f1e5a1bac316845f0f262bf43b0854d097d184e09086e70c2605c40ba87cf004a034c06f846b08d21234252846d0dc21bf438080a700f22edc3dc8c428e031bac37787930f221d8437f8701178a411c64947018c5a12f237ecc47182e2eb2370c17702b222ec62a8bb90dc22e7c6199049005e01e4129900b112202345c1461382b204845ea8baf1e462fa4060849f014e1bac37786f30f261e443bc87610ea61e34309846b077a106c283856117c91b9e0ac8eab17aa3c8c5f480c1093e029c37586ef0de61e4c3c887790da61d843a9878d0c2611ac1e58c7a8c2705645f4849f17aa030435084a517c218fc5f2861308bd1afe2538fe886170ad40ac812106160d8e7798a8286170aec84482b51cb611240ac830b1e4e2f7461280c11d562f8a185c2bb056a422403181210cc6195c1b18eab02ea0cf4012846b061612945e28c2919260c24257c50712b50d8e8448063089205645f48bd517a21afc24f80c11c261b34165c00b0431018e72d81590242129c7c7846b004a0f2c0ba8bdb17aa2f745e88bd30066030403186d30f261c846118f54856b056445d82b506c63c3c2e08eab17920ad41b18f0f0b8204840ba80df05761f3c82982cb174e30f401780790e5a029c24690410ac23232165c2b506c63c3c2e0812102ea037c15d87cf20a601ec16580a7091a126424d8eae8597056445d8f0f0dd61e4c36984af0bf20b2a257c6eb0f261b4c781436386c60ad415d815902421eb42578eab0dce068c5418e8d17811b9e15d82b506c61eb425787cf1d562e9415a87ad05760d8c2578eab0cc6195c19e86e70dfa126c76f46fd84c601ec090817501a61f3c75580a70dd61bbc3c987910da61bfc76987010dfa416402f46fd80f6029c37787910e4a1bac3c987350dbe09a40ac88bb05623a9c30386fd0f3608742288005039a0c240428bb304fe2dda380cbb915a6306a373c12102ea034c7558701174112be0ac812117d217045ea8bdf17ba2f4403d849b095e3a3454144af8182056445d80a70dd61bbc3c987910da61c942578baf061230e410b860703961b9a257c0c102b212bc06e8f5d172912be02d81591f22017c5e7802b0066075c01483c917b50d8e15a82bb02b222ec2578f0f0b823aac3e7871b17921704090817501be414c20c8f6706c6317461e4363a0a601ec05386eb0f261c443698159117604840ba80df02e205dc1b185f9180227061d081be8f7b27045e5471b989e30cc2fc8c58895f0ad415d8159181a12bc5418b9b06162c4a257c2bb056a1eb4606812102ea034c0118eab0f9e2b642b082b50f5a0aec6068eab0f9e04840ba802301a62b6420c8f670f7a029c37787910dfe2e4c15a82bb0f5a303475587bd024205d406986630cae0cf43e784191ece12bc38d826304d22c323dec6570832197c2f3807b19222f0c64686170a0e1ef2586c4190cae197c2f38ec91d4e17244e9838118711c6e627902517721b8403d8f8c895f303475587cf024205d401180d315b210647b3871b095e2c3403c90ba95b3099c56c4c0d8832195c32f85e702b21a845f48bd517a2172431f8be10c5a2d0a15ac2bb056a3fa25f1d0b517812e9661390b517852e6e0ac81210ac22a0a3e7c0bf01822fc238dc3c5092e01ec844812102ea034c75580a70dd61bb437787930f2a1e4436986c10dfe1c9438d87cf17272ed47c581248f9f04840ba80df01a63aac0e88015005e2e4c1848eb08e3704840ba80df05950ad615d81590242123425684ab205a2a0c15a81750046037c133838b0f9e32045d2807b0e351f3e15d8121056a05d401182670716037c0ac84ad15061f3c2db8b9a871741941c58c32973731ac61f8c8b18a201e45cd47cf8d4230321b1d02d05973d745ce42b582b212b4541902d095612345ea8bdf17c22f945ee829100f60ad41e280a70b6e1bac377861d0f261e4431387610ea6130420d85650a0e2f8c5d7813f17ad0aee0ac88bb02420b2c15d8bd91fe231dc0ba8fc7004a0d8c03c82990bf231bc235848d094a40b463981a51e210d8e5c382bb85960484351836305763c3c2fb85c108ce11ac85490c885770d8c0ac81210f9e0aec72d846b17ba00940ba42bb8f9e0b2c1b181210bee0aea5d0cbcb188e30c40d183091d823b4a380c12102ea034c7558159117601ec24d85f918322edc18481230e021e2c37880a7017e2fba586c159150604840ba80d31d56311c64d8ed300f24104380878b0de2314c05342bb82b204845ee85c100b6098c15d80b28f9f0d8c09085610cae0b2c32f84190bce1eb41b1815902422a0c586844908d600941de817517d21afc24f841d0f9e1d4c3c886ef205a029a586c36302422c342fb8ba09d9304840ba80d31d5605645418bcb02ae30c41848f8d18a702fc6004b0d8596056454187ad06c604842fb80c308323d9c0ac8be917a2) (q (ReplayFast.packedGroup 6 0x3df46378c21186e31dc74685f90bce31b44e885c902be273a15ac4af17b20ad454144af9efa0ad6746830a8243018c09082b520f212bc30786c70cc6195c19e83670dae309c5e1830912311b5e1b384190cc6195c19e86d70dfa1cb44df87bd0bf20c24618472d88321b5c2b086e68e0308f45dd46fd89523ebc373c5351e1a0c2461646d786ce243c48985350bf2431464d460f80c6183c363c6c716c5183e32b82b50cbe179c25790790cc6048419e83670c1e309c5e18c910c2e0c24488460f895e0ad483c86630cae048419e81591e46183a2e3c30917822f2c3de85c68c1f0d9c36b860f0dc33c94618460f83a20c245e08bb1178a2f2c3de85c9018e183a36bc6570cbe179c48989110bf220d2361c06316b62d4c8688b70895f0ad483c86630cae048419e8c3718322edc184830708323a342d7895e860f197c32b8c3b0bce224c4bc42b58cc6195c090833d00c60ad45ec8b5500aa033c35f8bd1175e0c241858bdd095e2f9215ac121056a1b0c02d84ab1d1a170418346c382b23c8c18583070d861b1e11e8c5a8d870c2c7df8367091a270c78686c301b6309c6408c8d0b7e2efa361c48d0a6a3c346168bfd167a036c18480c71e650c1e3318657067a018c5ad8b5316c638b418342b58cc6195c19e806316ba30dc61e8c19176e01540678309056a1afe25580b2856b2edc1858c3b1886141c29a894e82430ad409090790d861afc0678057016515461b38fd10aa2326a361c2b5024212340ac8f230d8e3a343618c27190216fc8538c908d87195c090865f1e460ad435f86c71d1a179c2a581590d8630846368c770b9217e44e889cf02b63dac42346c386ce1b5c83886c28daf0d9c792848d015630c460081d1018e029c37687950e121cbc12b82691d36058c06b813517591b1e3638c6f10be3232363c6a10d4615fc3638c731e4a326a363c5350e623ebc5fa8c770ad217e458146bf80c6197c32b8b5b16c62d9c5b883670bf226fc7168e8d0bce171c5b245f78bc618721b1c23d0669048602b815900c60d8c5aa8be1179a033c063812101650d8e15a83630bee3efa309c0c70f3517de746805700c617dc2e08e2c8bef015c03189c306ce2d8c2e0c0cf01650d8e15a8159095a04841b185bf0aa22ff40638b3c8b7f322c0638bf88aa30d9c2a7c53513850d8e63880c717e90c360318b57018e2da215ac06316ba08f461a415982b20a5c14a8c2082b331f461b4121895612b42468f2300c6029c09082b502b20c3418dcb55047a2f5a186c48d0956029c37787910e4a12b415f8c2118da32647aa42bf8606018c15b8e2d047a317c15dc53518cd056624680a70dde1e4439281591fba2f420acc48d014e1bbc3c88725095a198c32b8159066a3ac46108c27185a14d415b4159891a029c37787910e4a1bb43ca8709095a018c0ac8367057608f410b8b5a8577003c0e88169184e14d461642b5858e09567eb861c82b3018c11e8b6282431bc43c587770dda1e54384848d186e30f45e98c3b187e310c5f785350ad2153c27d85be80c7048415a825500c60e641ce839f06060cac0ac82bb1f060d8c25285f685770564031831b0569056603182b502b204841cc86a10d4a3c7a0acc2bb056a018c090839d06560c0c1cc839f1e1e17dc0ac8363095a222a15dc2b50c26018e15a81210576018c0ba802508d612941cc839d073e0c0c1b1406380c60aee18682bb056a154415f415984aa056445d8fa70bf23eaa2a8c2b502420e641ce839f060614cc1b1c12102ea034c0b881771d5609541b18fff034a2ff21b1cbb103362f1a186c2bb04aa026405082b502b204845e88bd5061a098c133826907320e740e58eac861b05645ef82550132028415a81210b822f4c1cc839d073e0c0c72a8eb30c4e1ca4310861d0ef212ac2db875717c240ec5ee430b895a3efa12ac2b504aa40b4185830d06371afc126430d856a0954816830b02420e74195830307320e7c787830d02e205d437085f702ee034c2538ea90532222a186c121056a40b41b1830b84aa048415d830b02ea0094235848d094e1b5c186430b84aa018e15d82b502b22f445ea828f00c60afa12ad02d056a0c2c090839d06560c6c78786c704aa048415a839d00ba400212ac2b502420e640ac88bb0b822f4c146825517aa15445f08bcd175e1a8c35084ad09562f942bf89b317b91b1e15a830b02420e7418d83990d4a1a8436383bb0dc304840ba80d302e205dc15a8fb1073a0cac1818399073e3c3c02c85f71d5202ac24680791dc6029c5cb802f0e591b1e15a830b0c2704841b1c39d063605645eb430b856a198c32b830b06c63aac3e7845fa0063f241d6833886c702fc0ac8bcc86170ad409086630cae0c2c1cc839d073e0c0c1b18eab02e205d419c81770046034c1d682670e9e3aa21b1c2b502420e640ac8bd1051e3f6c5ea430b85760ad415f830b091a0aec7f4430b86160c36090817501a6008c0b881771d560ad41cc839d04ce0e7c1818ea900f2029c37586ef0f261e4438886ff037e048c5d8430b857605645ea8bdf17a20c2c2478be0861705645ef807b056a04840538efb0dde2f4c3c887250d8d0aee15a81590242198c32b8399073a0eb47f78338856b056409082bb056a2f646258ff11d5605d43e78023004a034c1858c6f1cb611ac2348c6d091a129c252846d170e) (ReplayFast.packedGroup 6 0x41e45f4827b2036098c24d8bcf16f209a401b82bf095e02e45e642bf88e22f820abcbd105362f7c03d8193016218945f085b7091e0afc80d826716f2072c0ab42bf97be2f8424780b10c4a16dc5e881931c66031c5e6414182820c6a0abc0bd0f3505060a0806316ce08f462f41418242055c133802704c609a435286a32036063413d824b0cc6195c15f833d071a0c1c03b8193016202b4328865f0d420e4424486390bbe16c4217843b0d2e0d8c36b81410d860c2461489a91e9d050635286a3031a427c0ad8fad02820ada1b1c6a10c72325c5c88c9d08e22a3a0abc1210cc6195c15f833d071a1eb4183815706c60d9c7e886a318622f2c1848555090a10e44854363988e306439885bb18890afe09081b1071a0c1c20c86a50d461a842df83630aa2406c244818d047a0ed415f842c8aa315442d743638cc6195c1b145bf8d421a8c2bf80631c5a2db45b48c7916ad0e3618380770242064c05886250c4216dc313838d184e0a6c2df8bc301b60c2430781d11e62087a307ce97187916fe6458419032606c45fc85bf191a3b7480e438d824202c43108e97071910b615b855502b61fc21c6c6630cae0e3419e8121016218942db8621060e01dc0c981590c1e1cc41b3842d176a30a45f680db091e031c05386ed0f2a1c240b18177057a423a216c063085a0c243808b52885b074405886250b6e064c05686a30aaa244c487821f090a115439483c90ef21bcc053830d087210b2398c077032630fc5f78c19176e123c06386fd861230e2309c52b0b05183e35286a30912063430983670aaa1b0c1848c2917da183c5bf46c397622f143078b768c2730fc5f78c1917022edc238817b06121f821c6c1210162188474b812103620c1c20c807702b20e342d783670b8e1b0c61681d10c251b0e35286a10a6a0adc11e83b48c2706c405886250b6e064c81f8bfd0c26324a2d7c6a10d4615fc61f8bef0b5e31e46214617971e2ff4649860f82f611c43f945c78d421a8c2bf80631c5a2db45b48b570ad226f22aac913121e1144486438d824206c43318657066a08f40318e2d1f5e2d72183c3070637018c363430782420c1c0588fbf1922185c32b865f0bce1a94351907b16220d9c0ad8c3d1096406c0c64307824202c47df87ad0cae197c2f38f6700ee064c35286a30cc60e3419e8555060e092c13d901b04c6099c0c6826903960c6c2e38c25176a2fb47a78c03078a036c0bd8037017200543a780808b8f0c245e08bb116ee172405c879a86370c6c7ba8c87063724444ae815b0fd10c1e32b865f0bce0c1c18d8c25183230bc1b385f920fd155632b865f0bce1a943518c31179632241848c9d0b7a24444ae901f02b6406c0c687e8871b195c09080b11f7e1a9433186a103621ee411e8335076a0aec15b431b8612171c1b38bb6860f0c1c15ac367219d055e0318b5d06ce1b0a090c12100c60c6a090c2b50d42055c63b812108323a344328c710c7231d43148b16824304841258157173209ec6058037056a3f2c63780770f5a099c0e58c6d078a0e345de80db033a005436087950dda029c05e8c70871b018c5b181210dfa099a0abc077056a04841318269203609ec12586630cae1a840cf815708323a343078555067a3a2431c838d191e309c6488c8b0c521b9e2dd8b42871b1a8431c86a309121cc41c686d70dce0c2458b8c290c5230ba36bc75312fa181c4bf438d98620c2464b9095071a11c449b460f80c60e445b345558242055c746901b0d4a1a8c33186570d4208f419a8135031e0ed47d682bf0fe10e460318b710936183a0abc19f00ee0ad43d6812120361a8c331865f0cae3d9c2f386d7067a055c2a584890aaa309c5e18c910c2e322c5c5830912ba25cc49d80bd07221cb62658e268aab1a8c80d848904f6098c134826700ee067c39686570cbe179c0e5824b0aaa1f3c41a823d183d20d6351848906122f145bb8bc108e2172454d47cfa036092c3a988351e9e1f3c61447538ea6257241ac5c919062e243e7c471127d1d4e4b984511275155603b8bcb192e42547a08c8901b61d4a0abc6630cae01dc0cf86d7067a0ad432f85e702ae309c5e18c910c2e15520abc12104c60ad403b819f0cae1b5c331833d02ae1b9c3e741578cae197c2f38157186230946168c2f0a6a16e44ae4157906a25744a78c8702ae322241ac5351936321c4bc472d9ece1cb236bc657056a3d9c09082670046007c1318269203609ec33186d70e591ee632b865f0bce018c5ad8b7116ca38b480642b58242099c80d80630d46198c32b84890f7212b425582b517ca2f745ec8bdf16aa2f445f08b790dfa11c419e8baf0612141c49a42b582421ee425584ad0d46406c24482670496018c15a8b6318de31c45cc8c7318da1bf42388535177a141c53d47b984ce007c63f8620856b01dc15a812104c609a4133901b04f60c2c855872d0dfa1ee46138bc31902322c5c58c8d05360c2406d8507017a3e323dcc30b0cae198c19e80772036099c0e5826304d209ec39880db0f7214d43e7c2b9056d1ee66498c8518262e3c3a9c3c5006e11c405e8085002a1d3e74586e28e631a8c2448f0d178a2ddc2388a868e5b018c3078b668dfb008c00f86630cae1b5e11e83350265183e0318b5b16d22d645a7829b006e11c405e84afa0320212090c65f0cae048415a9079033e)))) (q (q (ReplayFast.packedGroup 6 0x2d9c5ab8b53053601ec0cc830902ae2dc424d85f916ba098c13d901b04d22d645a780b9006e12bc228895e82af01ec0318b69061a123c05386ef0f221c940ab821f039607441338b5c82af018c2db862509562dbc2de8b648243018c090815716aa08d45eb41578242018c1b281211e1e1a94350838f07220d9c0ab8235045e0a1462f82b50c823ee420f8c6913b2318220fcc570e363164628862913a90ad61b38c4918ce14d4430826b1811055e1c88367071e04847878063056a107c0ab822d16c1055e0318b5f0d4a2d641428156883f018c7dc8e2c856b018c5af8b670d422dc431f82b487230484787806316ba08d461a438f824208cc031823116c10d965b1823518b50c1609680ee85eb031405c8b82828305045fd80bd16f5050606380b9171904860a08bd117be01ec0908bd921122f5445d86a50d420edc5e681990742031417a830520f22fa424d80a70dd61e4c39a8ea720aa09a4303836504c90c165ec88bb060a0e3622a9010860b01ec18280c503323a8a17ac12102822f6435086a5076e42245ea8bcd018a2f7c03d819917ca3cbc05386eb0f261d841d08be5179a03145ef88bb0d461a845f0857f0ad228042288e3d0c5e2f9a12bc1cd0192123c1478eee828305040908c6f05ea31dc6258c210cbe195c350863b0bbe095c63a42f598b6312c5fa80c518420a3c0318b6305ea12b411d8c0b039a0c1c31386250b6e086439087930e6a0ac4134826b16f90c1e2568620860b12b4313862085eb2fd463985350d421a8c64a8c70857f14dc32742b580c62d745b483670bf23f8a12bc62b0dcd059e3038b1082af09ac43041418282048484486a50cc6195c35083b704ae055c6138c4f17f20e8406282bf191a06c419e83051785055e12b86a10d4a04841db81410cc6195c0ab854b03620cf415b816704c6097417a8bed17620c244908fd908a20ad217ac2690cc6195c19e82b72112067c03b82f5074203147f084551d4d0bd63318657067a0adc29b8c1b204a24847ec8e27056b246415b815b0fe2023449f41678cc6195c19e86a10d4a0edc844816705ea2fb45f78c0117620c2415a42f5856e067c03b83a1018a3f8422a87bd014e1bc43c5874305ea17e460c83058612248217ac19f1862311c184873a82cf1c6c809902282af1a843528121076e018c0b381570aaa2d7a12bc6a10d4a04841db81412112067c03b8257189e2fe41d080c50b7e0afc6468561091a0c1215fcbf9033e01dc82080a714062634375815b0f261c440df425782420504844819f00ee095c15f815705ea30041c7826317f609a40648baa85eb422406283a1033e01dc17a849b060b098c1348ea685eb0e840cf80770ac2428413182691d3d055e35086a502420edc0a082f5060e0c140ab8c2c860f1a846008bfd0a6a18ec3938bfe860b1a8435283b707420c1c50180c50d421a941db81570a6e126c0cf807706090c1e8178c9a85eb018c5ab8e2d20210afe35086a5076e42240cf807700c62d7c60d841f18b2055c62a856117e212a41338c51189a072c063909084bb1a9477c826282af198c32b815684af1a843528121076e0504844819f00ee0afc0b382f500aa095c06580b3095218fc1838367071a0e4437687950e5e09740e886e084bb09742fc8c0107423adc4c44307988e2fbc61f83a10c5a285212bc12102821a8435283b7057e1a8c143818d060e183c09081410d421a941db82bf0d46063418381670ac207441b39089033e01dc25482570f2a1bb41b1838da0e2320a12bc36700ee1cbc792825704da2e42183cbef17020e840bd87fe85eb018c5b88b5d16ae17e41b3898682cf048435086a5076e0c1c2a8854f2112059c21642bf8e36404c4eb41418282098c13481212112067c03b82bf189e2fe41d080c505ea3a9a15fc12102820afc0588fe8857f1a94131826703ae0a2c0e5801f04d242240cf807700c60bd415f84ad0166032c30b8b5e857f1a8435283b70d46171c2bf838d18522fb415f8c2c871b01dc0cf9089071a1bbc3c887250d42310410c461780c62d5c79083a11d4d171e35186a117e2315429a857f18f231420a0c1410162171c310460f97da1d045bf45c78d42048432043078d421a9409083b7060d050609081410b7f30f41b38c4f0d4a1a841db8bf9074226322d7c6f1014d1556331865718aa055e29a8157056e04ec19e45518d4a1a8c143818d0aa20d9c2aa85af0a6a2ff43a08b8e8b5f261443083a104da2dea2aacbf1170631540bd85350fe915466198b8117de310c0bd83a10a6a1fea2a7c06316ba2d7c5ab8e2d06ce1d72216c3670a9e30b20a0c14118320d9c0908c1b0d4a1a841db8bed0742261429a853318590e462478f8882af1a9433186570d420cd41d982b6828304840a090890d4a1a841db81570a66059e065819f00ee0c1c1b381d1071a1bb43ca87090e5e095c1348f6d063605dc0b3816301b63c321c6c36318a22fec64980c520550d8e24780a701923d4a18dc0cb1ee50c1e35086a30afe30cc5f78c43187e0afe1d085350ad228020abc6a10d4a04841db86a30912063429986a5050e1a8c350857f02ae0d9c30b85350fea268c4de898510c201fc0dd8b7a82af1a84351857f18662e045f78c43187e11c41d0856913d105060318b5d06ce14cc2e341218242064c0a08bd917be2f4403d829b02ae) (q (ReplayFast.packedGroup 6 0x96237ac76109751bce3e38ecd08ad1bc61e484128ddf0f3c1e6866a8ddb017c76284568dd70b44175433b8d5e38da199c3330cba0cea373c21d0dc33d6c20e42f380a20bca36bc1971e2d1b3e06184ba8d97124c76846c985224152363c49918291b1603a900a8d87065c09246c18922107235ec07521451a8e14a8f7a8d3f19b471c416380ee058a042c0750109096603c825882cb01dc0b2416980ee05a2040c0750101116e03d845a88b301ec22c445d80f61172041c0750105021e03a80868d3b12cc23b44f18f2213c234dc7910f011a663c887728d2f1e4438f46518f221bea30bc7931e11117e3c9845e8c1f1e4c3c345e78f261d6a268c74509a1171e3a2878e8b7f1d143c245b58e8a1dea2d9c7450ed516c63a2874c8aab1de43c645518ef21e0a2a7c78b0eed152e3c587748a6f1e2c38b44af8f2a12ba27cc7950e9113de3ca871c89a31db426840158d9e005227ac6cb002913ce364801489e31b1400a44af8d82005222fc6bd00290abe05f82ae88af036c78244558a8e39ca12ec19504b9114e336869e886b19b471f44338cda3902218c66f0b610bf633982fc85ff19cc17f422980b208a2217c67109e510b602d842e8267015c099441f8cde16d21dcc66f0b650ec633884f8872319c427a438f8ce213c21c6c67109ed0bee33982fa860319cc18042f98ce60be21c5c66d0d310d96336869c86c719b434d433d80b610c218dc05b086502262248088861b1a0c73c430b87a2392a17ac0591c1d018e0318b6a8577018c5b342b780c62d7a15ac06316c50abe807805e84bb01dc06b817902c5062635a8640830f0624355818684af0ddc142425580b610d20b3c6a70d560eca0a0c3b90d520ec2053cd7f061234da044c1210cc6195c0448eab08bd02260a08b15028222ec0908089014d050609080891fea2f5c0908089073a02c41cb865f0cae0504163862102cd050609080a7873a06cc7fa82ba81130484331865704ae0ce40d7839901120ae4131408984ba095c35286a3014e063404488bb162a275c0ad884e814f195c3318339063604840d78f0a8113048432b866304ae0ce40d786a50d46197c0c680891d1a0c2c2f3888b20f217e460c8bef170230ec0bd85c910621144244881481131a8c09086570cc6095c19c81af07321a840448bcd17ca2f4c5bc848917c215fc2b48471134a094c15c887a811304845c2825d019e195c3318257067206bc749807b0166123412a8bed17fa2fbc5bd82950a6a17e404484ab02822fec5fb80a708e20f1437a8459050f1d143af42558242195c3318257067206bc1cc83030cbe0a1c163825502cf177c4458167162d0a1e5c283990a6a30b45c780b91f4109760ac82579dd204820abc7930e0d048612b8c5f04ae316c090815704ae056403d81550cc6195c755833711761a8435283b3056e115412e8f0f045e0e2c143838b18922fcc0d180c507423c74753428780f60e3212ec12102aa198c32b8eab04ae0cdc45d86a102ae1a941d982b708aa01ec15a9089061a09741438193055e312417a8bf31dee03141d08ea7014e242437782530f222e7437f838e85eb04843518fc509110abe7558bb11772031481b42879d56055445d9089056a0adc22a817501a62eec0d181231e6e0d8a12bc12102ae095c0318b67046a309c11d8c0f039a31bc8448eab17860c2410b87210f261cd43318657067a313c0aa88bb0d4a1a841db8bf9018a0e8448482af04a609a41318c3c84af0a1c11a823b00f6055412e8ff118422fd46258c751816065c14780c5039a095c0ba80b1035a31cc813879b0b6e16ec3128c7684af0734147807b02aa22ec06980df174600ec12b879b0432114c216425780f616ec2de8c7718da12ac12b8c7084bb1a8435283b71d56198c32b833d050e01ec0aa88bb21120adc22a845708a20e340d1841f015209745f88bed17d60c2481a90450e521de437986cb014e02ec83080d506c909760d190891d5609747e28391018a0e840538ea70dd609a43c98f6d0e2205dc0df425d85ea097425783a11efe3a9a257cb83180e30cc1378037095d107e844838d02ea034c06f841f17da2fac5cb8309039a00ec10b842d802a3fe4394441f82ea037c0b88177034642247558391018a0e84770439198362e7c6039025039a3b3c1c7438d9d562ec45dc8bb3033203141d08ea704d209ac1318bb6850f01ec0aa88bb1d56018c35286a116c62d7c5a9829103460edc7908b57050e0e841318269071a3a9a143c07b1d56018c5af8f2116a62d5c0d183a1050e2d4406a8391035a2db424c80a70dd61bbc3c987910e221bfc0e38123024a0c0c2a682b68723018c03d817102ee06fc38b878b0de2029c24684990ac22db2143c06316ba2d7c3528fc5169e0a1c136886886c701ec1b180a718a203145fd438f81aa048a0abc06302ae08c41198b6086cb00ec00a42b5856a2eea0acc06316c1055e03186c70242055475586630cae0cf445d86a50d42055c11e83b502b2406c351848906c90c3618682b682b3048475586630cae0cf40ab823d0d4a1a841da81211d56198c32b833d02b2317c15b8eab02aa22ec351807b08aa114461a8bbb03460ad449f84891f8a307c75887290ef21bcc38180a7024603545cb80c717510d9615b8c5f061b11445dd893f056b0c2460f415782aa22ec755806316b6) (ReplayFast.packedGroup 6 0x314e533860714d520264678a2b01f2202254ccac307c62a62532c5e90bde299252dca5d14b6295a362c02d0d8931462b584c08ff7032c3fd4c4f8b3200a2626c3c108de1162625c03f0b460faa2aec4a50ab90d661ac838a937f150c1bd89be989307541144c478c5e38c2622c27d2109310e33b869098830b443274bfd8b922ff261fc54507191d6e01a875a987b1c8c10c4c3b9bbe37342fc8d96986f06948234c35846e10c2619c4d9081d0abe0cb82ae9183230438a4c2f82fe30ba618c07903a212ba617c0b901051d6e0bf875a8e8300d405c8740985b19941c64c298a8a1014613ca7b0719021613880848da31b4425f4c2584a63842611c1bb0ae530860f682f098370a547aa42bb832e071a044c0890575306632382ec982f1d547af8e4f161e00240924c058b2210c22f2c673180917862f286590bc1305600684228e8305fc3a04c13811a122a600c1cd18012e4e0ce8b92981f1324270474181061d0407e4b6f96de017a418c013000a20c2430c86101050d263428349177d303602d80550889302e27c83e88f770d846038c0b00ae016c02c8dd71b8634ec6c284ff06ca1a0c3dd85bd1bb9302e05780ad0abd302610f8ecd0251301e29787ae96b70dec5ad4c0586f238a24eac9d505f1300e2c885e296931b643aa8b4898030a3c3cd46cd8d9a086241bc6650cd2078a413c8270a2a20da5ffc1cd17fb0a7410c4bfb89762fe6460876497ef02ac3124bf588fe118e1e5846282d314d40b44bf3834a3fca5f8c3d90cd51a8e0ee82608c2303a409942ab8b9201ec2fc81d10f360864351872b0556171c3084bef894e0f642324bed889217f25f5c5890b492fa632284e297cf150c2bf4be586862d82324c5a70c861a4226ec64909ba16a25f1c18d031601240494be18b22398a5efc5870b4927662188e6300a627625eec6070b1a17f25edc3f1080600a25ecc35500e6053a5ebc04d012d2f56262864e97a703c41774bd184020c025e7c6b30a4e0d8a3c7c78f00bd2f360398248979714b41ae4bc98cfe16343274bc786e20be25e2c68307152f0e1ad8bbe978312cc2b64bbf8d660e2a5dec52d06c52eee0398150977311446c84bb787c613825dac4511c192ece2a48488976308242184baf9a32345c0bd8ce0975b147c1c74bab8cf61a425d4c2d105d92e9e30a85551fe51136225844d1dd52e962c485a69747199c17f4ba18a2e25725cfc25308a2367c69a83091ae92e76016885f892e217a35ec02d00be401c35e4b9b8a2e38725ccc4c909c52e5e129836a83bf077c0f0866a972b17242104b9381b605725c8c07b0932185a5c7c29b034e2c3a5c6c1cd03e12e2e0888300971315942a94b87819a09f40494b858bde298a52dc5ed0bd6296a5c1c5890b512e06238846f19c92056248881508411bee2fc86fa96ff00b4238808296fb14d422c4b7b8bb208a25bcc5f908b52dde0ce80db02c51c7601e871c96e3035406d8cd496df12bc36a4b6d80a600a25b5c6870cd52da6055862096cf0a340e7826b04b12d9624f85b908392d8e0d480e5026528562518a1496c30b6c1bc82fa872b06ac1ca4b5f80fe11ea5aec0cd01252d6e2a4808d03212d66237856c96af14b42294b558a7e160a5a9c4c70a22138a5a8c5870c9d2d3e2c385a6967b0d5c17d435d86ba10ca589c359161b043417d4b0384020be256cc11506a60bea569c53f0d592a1e29f838e9507037c0b64a7b8cca398a50ac3d10859280635786ac882f07b413b440d881a006c20b49e9809a11fc4ecc3cb081d275e73386590861275633383b8921701ec03a890b0721274635b82c70c75273e28b869293870ffc1d849bf8d6a1ab24dec6b50b0526ce33284311cc6014c1e6840e93530b6c17e49a5880a0ee24d1c51309c526262ca8028930f1aa431c498580e6111a4b9c6b7058e0eea4aec4e30c8a1a4a4a7c6430b4924de2ca8593005124d61ad8140922719e434945798a4615e2488c50f0d25243e08c82fe921b043c217490b87ba11e2484c5130d250dbe169836e91770d4418048938b12180a165c7571ebe3af41658b0e912301ec24d861691171aac242487b879210dc729486588ce11ac1e58e3a90c33e043a8485f878a20c2363c5070d8e394409448478182017a41ac543032120c620e88159822017a3fdc04101211606295857b8b021a9c2bd41d98cd60764014859304211fd61a581328fe7068c56946fb84d6073c37d47cf80ee0a6c0cf8ebe8f8f009407080e304aa1ef62e785d50cd51ee61fc84848f5b0f541e9866a8f2b01e414b8eec8f270de417c47918a8212123c7cec30431029e0538dae8f1b1bbc207478b839a3e4476182168f0f19641c5478585b60be23c1c4930c2d1e0602b81af01651dee016847500be1de680380828eef02dc7d2477585322c3a3b9c1b31c891db62b584ba8ed70efc20d475f81ba04ca3aec0251ca51d6e0e080830ea73e04389474f8dde104a3a6c4ad0c451d2619783270cd51d1625482548e8712a418d47418ca21b8a39dc0670c1212ea39bc56b20cd1cc62548e528e5f11d404147298ad60702279ce4f09e51c9e169836a85070a0c35647258792103a1b6c2d906d91c8614785bb0c56395c10c471f8c2e3b9238ec4df01f91c6e1e482548e2f09a404947098b6e0952383c1d904211c062de86ff877e107237dc28d0e6e))) (q (ReplayFast.packedGroup 6 0x3c4217502f8a1e3872627c597189d40b60f685a6a05719ec6204fd78b323f5a814c0730489409e1f9838ca04b244c57350238b661c6279fc6b71e7d220628a8517110140867138adea03f07dc1038028a0371a1c1128597084e178a80cc1e5152d405e28a8aa898430d6c4b94bf198422fc470c50159ff612ea321c6430b4d404e5d2863304d640027edcfdb165540462888ec8a01f15245004f1d8d5e3c72806c35706c9402e1b08364a00f1a141a78365200b14bc5244ea3821e3a8a800c5890bfd04de09b818a940f0fe47dc46bf80b61afa44ec89d0552281a1e3c2d109960f1a7ffc641047211027fec7ad04a93fe61f18c0e9fef0f8c5f54ff586aa2c327f8c4a508cd3fbe10483b89fd72f845334fe98df21d427f3cbdb1cc53f9632e838a9fc70aa43194fe188060ee27eec26f08f13cc679886ea9fb7181c5924fd9894a1192786cf0d17913f5e11185e29fa70d6c0a94fd19c3a25327e6c4c91c413f2e00c8027081d3f26349864509c12dae337859116d53cb6105841e8557372c6ed849b055534d633d86771289022e2a4808b1a69320e33b89009483233464188c89453015402b8150944f28a45208a27146528a65148f2d14a50aae6eb8ddb1a7237046c18dab1b2a372c0d282aa9f8f19ec33b89789f8b14544654fc18c4217727dfc0fd1d3a07027dec51514853ee62a3810f0a4a0ec27dbc10f03213ed634382250b22177a7d8c50f07613c5e3438f169f5f178c2ef8fad8956394a7d5c4df0d293e9e29784349f4707941dc4fa18b220ee27cfc52716953e6e13882f09f270f2c234497d8cf625f27c7c6790d213e2e28a8a3c9f1308cc2f04f858d0e16643354f83809203340474f7f8b2a398a7bece1d12e13dee33c8ade984f043c6134f798cee19e45794f758a1e1a3a7b9c48b1f6611027b8c0f117513db62ca81f908613dae4f6807f10d13da61ee8b829ecf14945384f658a4a10ba7b1cba91c3a03c4287842e955f1abc6344aa395462aba7adc1e108d12a8e28a8aa29eb3132c5534f5789922b762638adc943f0f8c50f459f8b3e193a7aac5411c513d4e0f68e189e9f144c5734f4d8a9a2bb27a5c17d08f13d1e28b88fc9e8b197433385dc9e87141c677464d8c9a0bba7a0c2c90c8123e628b88f89313107c218840913113cfe16383b29e7b1adc7424f3783760ea279acee10dd5201e28b88069e6307942184f2f8a22290a796c513146d3b963438ee49e570b2431e4f2783da3272792c6af1e3d3c8e17882ed0c9a191c27285a30d213c8616480b29e3b1a1c78e4f1f8d0a3c761a6838a9e2f08947ef4f1383da0baa743c67f1d0d3c3626d82ec9e17144c4a94f098096025a782c1ed0dd52fc626f8b8287af0f5c5f84f03980a1784115863c9e03129c4c34efb8d5e18e277cc2a10c813bd60f68c5884ef01fc13b4ef380fe11e2777c2d11da53bb615e82849dd319dc3494ee5844a178a771c6b519193b860f2841e9d830af47604edf81f2322276ec67913fd3b4e0f282ea9da301cc1214c8999121392767c0f912b93b262638bb69d87129c3124ec1840a0a12501ca031c1a27fa75fc51310493ade3478eb38cf219ec4ad4eb18bde234a757c52514d539de3428e769d5b02c41cd4ea9894e18f2751c527085d3a7e0788fec9d37144c28b8ae09d2f0af41454e95916e2e6c47b4e93844a1782745c6b50c713a261ee8bce9cf3131c56d4e7382b60dba71ec0f91fd9075e0eb826683c30f6471e41d783c2075a72bc5131479395628b8a4e9c97145c5284e4187f62f8271fc1a901ca05ba71ec3cb1cc538ee2538620983330643484e3987f6326a0c1c1bb030538ce2c385e90b4938c634185dc944f14545134e2d81923c1a6ccc4c71b3128063368a009c531ad42bf42c18d6e0b0432049a3898e268a366c6cd02a1389e33c8e809c1f19f43274dcd8cf223c26e1c0f91741075e0eb84309b3f144c4894d9981f2268a6cbce1d0fcd364607c8ba89aeb03e42714d3b87f6110269ac4090915345e07c82ec993b03e41784c9b840a107a64cc80f192f17bc4064c958a2e203a649c20508613246039814a9483145c2888a40991f03e42734c8d857a1902645c4e3191319341764c878cf622fa642ce1d117d320e28b88d497f7030c5fd42ab851a0aaa640c1b102651e560cf87948e6f030c39b4c7f818631423adc0b90eb52d260618b4898fb02fc0e04b8989262e2240ac0c310291b1e0d286c68f8f12ac3e3450d8cf21432042c037010905a60d08168971b00c45c64b95893e2e525c2c5eb17091cbe05e872e8ef702f43bd46cb818e1b2a364c0c50d912eb629f8bac989b123c626455d835a1572622c1ad02dd2c361bc8b0c985f03346224c13806a30ba5e7c54918250d7e1af8bce84b706bc12d4ad986e22b62589c379162531ee2f48b4e98f306cc1cd469f8d621a7a63bc173004a05c4058846b035604825f2c10d17c931d6025821098e701cc2204c718b920aca301c58d0c0531be254887a98db19e43474c6b86c238da634c3610715319e1ee844098c31a0c5e148319062086a38bc6670bc51b363af8152856720c436641b78eca18b41498b0f098212f40db846d0e2e0aca62fc04f023931766e78de10bf2366262dc5ef0bda2cba62cc3e31705143628984c70a19315e29f842e952b2d3c2d385891529315606682810599) (q (ReplayFast.packedGroup 6 0x34c2368177055614c451385570d6e1b146ca8dd71b96352424c81a10a6a0594387828708b211741e285f91b823eb46ed46c5846e190235bc0ff01ca414a155cf0108d5078601081d71eda0fd401480ff0862099479e85490a62289c2ab81e10d6e0d2c09681f9029e0cf4117823920ea0aaa35bd0a314e119d632d865d01dd078607f89e903c2063c11c823701ca053a0ebc4091e590086010837b03ae3b02274c59103f31a1c1128fae820f032c04940ad8b260fdc73140a7883e10c42c9840e8043041c60281e500422f841fb8591015e3db4053907d00b2016c8698796814f041c33a861921862f8401084ed09d2143c05386b707ee02bc7b681d90b22151c337818b02aa400c09080ad01d607e43354675814e18f2083c0a71eda041c0ecc6a90c81041e33780210a8e029c3d786410d4202bc70d8675083e398c1c686670cb2041c0ec467580421ebc05783f720fa029c0108547015e1b14276819083f319d434989e4815f102c79640a78042029c5f08c050b220fdc11580af0a8e41647d740af814e2f8401084ed180a08dc115823905923dbc1fb85911f5e1a1c6d540a7858e029c057841f1cc608ac11b90ca815f029c1318021015e261c087879c815f102c1fb82c7015e02c4844839903f20fdc2058e4d069604b45cf49878c4a261a5cfc333045610c43338659066d1e7616482e483f316540fc822103c50b962a38f6f0321029e0108547184e00841fb8b9f03ca1e5c0fc820b014e143c83e40a780420fdc19e82c9173e082c0498237045608e413180a709d23d6c3ce40a78cde0b1c5cf81f9047208dc0ac85ad0d1208ac1cb866b05ca039c7ad908d014d2e7e010854708621994087842f0a1e0b1c218859504520b2420f8f6f00420e5c131810f1eb6061c5b1908d173d1b1675480928043008486886410cde26cc7bf8f2d083e398c2c986c50cbe1adc32c8667069641dc86b80ff0051435e1a590770d521a9c0c581d9025a05ac1cc83368d8b07940c486c4a0a7414c0a650d59dfa1b52868c021083e08dc11582c71cc61964333908100423cb41648093083e08dc11c8e630b2607947bf8be10d8a1ad46d580ff1c9a427e31286388d8b43443624dab830e090e5b181488043090c35a80210c81279684989e49a0f144c5214cc58bae19aa010c24320ba00845ce909e80430b2416382431cbe26cc3378cc5041616b40fc8239045608dc20789d905ca022401083c90cd6417433a83970a861a242f08619016638a40d88693014d33161648f6f0cde3014218865f0cce19643c6804700a2061c5b1814b0a1e427a362ca711c323212121c243173a1b1475482430d8a3dbc66281f904ce0d2c51385311b5621e2662c6410d4219bc21886670cb21e34023834b04911b1612182c91ede098c3624b9d980a164411290d304161c92362c6c5041616b411c822b046e103c4ec83c90a62289c3cecdd91b8236546838cc51b96360c24b85bd016e0a5415946c582ee19bc218865f0cce19643c680470d89090e72f89b30cde2e7435b8397048616b40fc89d905ca04843358675144e1e72121c66f180a10c432f86670cb216543c680470452090a35bc6b70c812e7672f866f05923dbc86a81e5041616b40fc8239046e434420789d905ca05641e486ef0d1216dc2988d071b9637046628dd3017a2e7286acc05144e427a869c6870bc51b16298834b144e341c3628d9504de359a868ca410dd6429a3cec69314e11e5e3cb86eb0f39433e8468a70a19b13540ba50cb8cce19648404f599eb2285a864c467024102b60ba80ad0051431e13382889d1f0b3c17d42b79d1e0ada862c3f709a60e326d5cd951b5609b46834ea997ee18f20f0c1e11d5211aa861c1e108c943065fb863a8e5f00e4397427384a609ca85fc25306dd42f61e580289323265c28b8990a17703540924b9f973e22b285bc5f904b142c62358120a08302a482050ab895210b2849d093115942a62838b929eb3276c1c0898095bb3d6456e8aaaa14f248c4938517125d2e7e4c089db16962a845cf8b18a14b1a1c844866a814f26045a58aa11632114405350a39c3a24c2850c4e715a1427e5338ee914e142761e4908e990332040a4509b86724266074866aa12f422419a509584a62682849cb4b04a6276a848c4310cce0be2082c105005121b6438851710d9423e16e82df005142367e38692a1130b84844507780b241da845c1b102a141d631280b11c9a04b483a508985c600a2841cdd50ad2357a840c335067206bc1cc507f95161144583507d8a8e386c0148107085d41ee4d78fa911d127964ed836f120d1b1666286c51a0d277e086830093bb27944ee851713bd41e60d8833281c30384071866aa0ef015c056907587320cca839cf790d214176287905ca0e33e3c5544e439c8621942308e489caf395c51750658a861ae42c150618d2625fe33d897ea0bf2d8c0c5505d8d6a150c2c146d18c5a1b4282dc4850125416632d890ca0ab0f2419e50538476052a73cc4c91cf125ce1a88972a05719e45404f538b1240aa321c6430d1d22ae4828f531155413680f82f8a09319e457e504587c6288a821c52b13792bde57b8ec91539399e039852b088d14a634186b10a52399a820c0ab0ac13d662648f58a07f17a43039012a07b151c21750398b1a17fa81bce1d12a540d67138aeca067) (ReplayFast.packedGroup 6 0x44de064862f098144d60038cf0a2670c8467051319ffa339a818c079206141b60a38ce08e4318ac2dd913100f2002c66e906d0e4144c6147879b1d4a072c0e8826904be3372897c23b19c144ae2aa87688f1f0004005878ea16b123c3c4c30b19d11cd62368e2e8c1f019c64f4013a16a334a003c5b9052618b42488007083a1d5c2aa8614800f18b414985b90922001c3c48614800f004c003862d0526032430782b104d216e47ca8f9d00be086464f8cdb045e3364351c26b0d463372307c5b9052618b424887350c1e18524caccdf052603244ca8cdb225644b61168ce0a257337c67885b90c5a12440648cd90062017c40a86db0dba15442d985f31c4e1302883c49119d533d609d8ce0975f0af48834a0f99ea2eba4e9ca0f13a60e044bc49cd92e2282c1c089cc98933124124512993ee281428b8a16a24f22b4440c88111351ff64fa87fd01f22312892c5490909349e8928d2708e633aa892c47508de33a2891c0c317f242f2598c3bf16c92a6654c8b30824f065c27f812698a3124462846bd816e1af2890c0490239447e028811ca17b11bc85e511d81862fe42604ffb9ff612f245ac0110835216645a885903da25820b6c0eb02d927fe4a689af070227da4ddc9bb12b60e044ff4c6b8d5e31aa143c287134141a680f82fc82c7036c37186df0dca3cec0ab853708ae41a40b1511b8a5a155a23ec47d1879410e2a190428feb054c3fa814a9da73b4c6025119844a091a888c0732221445e1a189a8a22b0e045cb5113844a0912888c52507fe111a4dec51f13792eb61ff8a7b1759270e29f851f1385443e28f8c56996b163430382530bfd329e354838a994b3294650ccb5194209ac6534cb584da09bc65a47178cba1c5a886ccd90b46339265cc17b038132ce11285e30cce0cd2652cca5196609c465c510b8d523232884ca15091130b610089de934b15142028c2d134907f62ca81fd1349441e1bb820105090b5e16b80f305d9074e0e681d305d544160e6821a9823304474b510398220192880cef10e8d218605e8e9708e2218287fc0c31f9d43f641d80f9156943ee51585ef146143d60f28fa8958317ac5604c27807a309a5a4c2a1169119260f68648a1d71514202838e9963030406280c9196107162b481c49f7f03540cb8fbe820f01040834cf5a1ea43ac67a50f98a8e0e3287bc3410f0943d60bf8cf4a1e70a6c10e4c718b7a43524cac49f18e1263e129898f08a22652878c199018e3d42877c345044a0902876c545076133de1a2814099eb33dc0bc8cf4a1d705f46a04753817205fc60987530391230601688c0a1d3036c09250e781b60592872d0410165438e1ba818ca1c31e040a850df89fe146286ec3c5092e107279cc67b0cf224926c5c0171b15378e39e86c88b5b16b41084d8b804a10426b5c1971e72048a2d8c5b10dd1358e6b185bd1ad6168c6f14d639ac6168c6c550db8d62160a394c0c70e512ae658d8ab90a2e2cc286cc4a307a2095286bc5bb17fe1cac2df85f0a1ab0b2c20e800d801a4346009879a987b0f2c7ec4c31986230f2279c4f3061d433e08a8300a1970d1419a8339048e0b143c050c386ea308285ec48f097908460298210a17718642ef478786ae082485d82f90d521e1c21850bb8cce10c25b0c35516c141f6847802902020bea83bce1b20e9190e2f78642a0eb0454292839096c308247b6855b08620bf41e78051020200a2189c11916c10c3e18783130346049282cc3930281414e1b890529d7f3afc40c433f867e39f2829c33f0f092d262c48b490b4d3e6e02990bc9eff00bc06b8179017e059486a805e9ecb11bc6254f01834a13f485d4ec1893a1daa751c49109fe1daa74bc497078a106a72ac0d7032a05922b3c567033631f26ebc19d0249309e1df8c0789be0fa23ddcc270fa2301c3dd4c278f86389c3e547bb94521f0c3dd836112261f423ddc7cb00b6015c28a87d10f7613f427d85671a55142e06483a8899b0354266850a8dc3127c0e686e0921b151c4864bbd82b614ea5d8c547021e3d925cfc05700aa03c40a44b9386b605425aac2d907020c3a5a4d00103ca092c1424b0387fe2f820efc1df04cd277e1bc89de92e70dc44b947b98a8e3a8a39cc5450f7102ee35c8be6810b02ec042434f8d0a1ac41a78bbc836f1ce40db444d80f61132517c6b916a91b862e486e117f91b0e0cb90ba80c32d2472786c30022000c03049e980ee2e4a4f2c0451ce9261e7cd83a88f3b423c5894797857a0804124470f840a3012362c37716051ade7318f6d17b519d61bb86ac88b3014420741e18a46315a0ebc591176105ae72a8a2e825702c43104021804203be1bc820906aa4242010c02101de0dec04682051d2d03be010854901de05ac3d7812a82d71ad431c8be11d861212095c0210a9203bc0eb8f6d07ea00a435a8641059218e407f8e291c8e12b40b5812b0cea1894602859104563eba077c0210a9203bc2028c2681df1ebc0f08e630b26199c3328f6d0042075c01480ff144e1164077812d17c2433a22ecaf9164e153458a445981fe107c072853120a5078651381e0855704b419c41e1804207842d683f5131203fc2c886670cca0aac077812d219d0aae01081e10b5a0fd44c485910cb2199c79e80e5219e0d2c8018336850f0e041d241e18042075c7b683f5005210c413281e10d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e41358ea4842b33c439883d119d20f2467283bd19d6121c693848f20da33ac18d8cd719da15ac50d84bb0eca1d2c6258cd90472337c31781891441007e67a8cd2801333ac18d8009092633bc00f9047193d007e6758009091e33a43118ce7003e33b404ec43b0615007e00f8cdb19d600242498cef0366338c0d88cd30612335c0d68b71063615ac1d08d6a801333ac0c9809d19c606bc0d581b319a62dc4677800919da13f409287050b6a2e22004c00920da327a04ecceb063608540048c9f013a335c00f8cdb03260a6c2d78537043e334c0d88cef0ad2071c1d0c3a12275087e00f8cdb19d60c6c04e819305361bf204ecceb0636188c673801f19b602c403d8077013a33a466a83d1035206ac0d68cd319c633bc10f84fd1ca610ec676400999d60c6c00f8cdb0e0201dc000800919aa06a40d58cd319c63b1c3f9470199ae33ac18d8215003e336c0c990471c2633bc14d828f0ad2019c36c8537074a071a18dc0c719ad08562db862319ce33ac10a8c9f19ae0c6c21c843b19e23394676856b0e02188c67390d919d6007c66d819319d2349c1e084bb0eca1d843a586171eca0a541478cd919ba09ec66f431b8c46339c058831a842b16dc3118ce7032602c410a89e9085a28541e48ce919ca01ec8284215803e336c14d821519c6375c83749e98b6e27a46768b8f00022dea4f4c62319ce064c21b8ce500663c44380c07b13d1188e00f8cdb225a334c0d78ce3053633ac66b80c70c46327c24882b30b9233cc675912d19a6335c06381a919aa01dc0c9801f19b606bc671829b036233bc80e862701623b12311d12d19a6188c09e8ceb225a334c66b81b119de15a4676857b09f628da311cceb092244b466981a919aa01dc0c9801f19b6335c06381af19c60a6c5878f5f036233bc058901d0c4e1c0467684fb08422e542db862319e544b66758491003e336c0c98cd7018e44b42838cef036606b46718cd516e20a6c18480771e651c0621e8cf10e023392896cceb19ae031c24881932272338c0d58cd500ee45148968b0f1ebe1082896c01f19b60a3c66f8ceb19ae124406380612259451600f914319b544e66758cd70922031c00f8cdb0536450c10f512da272327a762c5b70c45375e7628066971f007c66d904719de019c3698f951e362e3c67181af0356334c66a84fd16e2375a5bdc01f19b6064c788807719aa06a40d58b7aa08f007c66d8193036206cc66983a38746338a5bdc01319c527a686c8ce88d47031466b401f99c208d435191451e3644b40c981af0356411c6698b7119ce27a40928cf3003e2dea823c193035e06ac0d98cd316e2411c67751458da644d485c80c18182019a896d12d19b242e436b8c9f00620c0c060805f0da63c6c351906f835e06ac8378cd2a21b141c21049e9a21a27a466b51358dae327a886c6d70d471a8c66b50b9a17a337a4f4c6d7036633bc25081ab19aa01dc0c980b1193e02fc85c89e88d4742f4351506f88ae3352351ccdf193e338c1d08291017e44b466c906f04d21a8a85ec23119c127a685489e919cd42e614f829319c6337c0d78231029127a603b89e91e2213f40198ced10f6339276cc617000a3b6284cc05b01653d0e14e848d0c290c960618f10803f077466e81d519b2007c19285d905623d0c673432583ba33740ea8cd9004e007c63f8ce70a0e33bc3b9832501a138b62ec8c7f8956095263cc1af026520c62de8830981312cc0e38815870e0e9226bc059065219ac37780e91c36135a22dc48f0782116a3c5c4ab0c3d1cfe119913519bd1b5e11a8ce08d8318bc85e45d787823d9210fc1a30612175c5878f8d1f3a003c10f45d78012002c60445518c5a38b2196ccd30656338a158c0790bb2339c67880b5015602a41968c9f027e33ac66b8cdf092218bc146826b1d4a0ac439f85b3228a3144676432d816a00c402f86d319d60cb4248849519ce1764679432d99ae33ac05a80ab01523c6c77880310b6e01e45ba8b73065a339c40a86c1227a004436c85370aa2028414b829919c633cc2e885d70dae334c283812319de0c0c63c855f073e158c0e346d7865604cc07390988aa31b5c30b8cd3032a066466a8ce306562d8a196ccd719d602ac018913d0b6e079436986db0dba3bfc2a885b3065a336c2ec8cf319e218a42f88c7f221a21ec676432d839e0a5410c432599d6452c05a80cf193e33ac66b878b19b601e40558b7516e642e4673914d04521b5c14b8ce3064a0cb47fe50b999ae033c64f819700f233ac05a80ab015201842838f9119de1b4c36e86170b660a64679874d0c4e42e42af514d804e02ac12a514b891e124467490d919cd1e2e03c8197052a1e2c36b83a30606124c6708ce319de45261d68c78a1e7066c66b501d8926407284bc49519d51706670822d19b10c868978cd8827f01542e0413b80f20a5c587406b80d60c84037c13f19c101ae675813b00ae1244247849519ce33a467983d121b20c2c03786870bb201ac84b432182a60c8466d8c9f0606026c2468b7516e6054c1918319063a338c675849119ce019c7fe86d30b6e3bfc879406f891a1244249849519ce33bc67983d11ca601bc3b94b6d8dde2db28a3cce10642334a8a2c197027a334a8a1c5bd19e1217e018885ea28312546794f438ee63d0a89fc00f042d44f6061805ea277337c89cc23d19c1) (ReplayFast.packedGroup 6 0x96c8a182cb001a108a04dc00519ce05a4669825b00ee067404d8cdb042e337c0d086a30b6e03b46778507093a3d443ac874c81db085c66f801d00121a8c07690e4842f026c66d816919a6067403b800519ce096c069885f19d6124467090a91e6633bc18183092292338a076c0ed19e605a4669819d00ee0014673825b091a129c2568f5119d233bc3ac823c834303b4679816919a6067403b800519ce096c66f86a3042e3d443ac81a1094e12b46748cef047b0f1482541a1801203b4679801d0341085e0768cf3003a002424681a197ee02ca076c85f000a339c24f809b19b605a4669819d00ee096c7f98ebd01da337c0d08bfd1db2327a076c16919a6026c66d8ce1000a339c24f819d04b601dc7f98ebd0b9208dc5ff8cd88137217c03b816919a6067412d809b01da16bc72780d3004608a4181812281db0014673801d0012123424e90e519dd026e0028ce7220e217c2db816919a6067403b800519ce096c67082351ec2327a002c16919a6096c5ba8b73013616dc10b800519b617646798cf101da335403b819d10be3fcc2aa90bd19be18ac30a40ed81d603b42e9400582d2334c2e5816919a600141848ce306060024670823d19be0eb41cd423d847a327c10b809b0b6e096c351878f1c2508f6280809b042e05a46698cd7032e33ac18d85b716ea2dcc670823d0476337c66c8cf118021c8403b8cf319aa17542e78e688a031b5c66d4217842e327c246801d001202cc038821519d6124c677421780ba1234002830302d2334c675849319de085c66d83090a02338c670914901a1140600e82b1801202ca04dc025013609520aec25b05ea337403c8f10813705a4669825b01a6123425484a319de33a467581a500f60c6c0ae8ceb063605a4669848d095233bc0d2825b094633a403d86170da6009427e833d19da10dc21d8ce51f9e327a002c005095233bc0b48cd3091a0694675831b01a6096c2518ce900f63cca002c0251ca6170c72786d90bb6327c0028cdb0136337c3518066842f1254158409b8a02425c15840058bb6327c2e18e4f0db21c0c75e825b042e001466f809b0a01176e2e187050b6610e421d8cd719d63394676856b0dfa1c0466f85010c464502002c25b000a017a10bc847000b001410b45c382d2334c2e185cb832e335a2e1c16919a6034c09145c18f1e30e2280c16919a6096c069801d001202cc09f80b5193e335c0cb81231e66393c00086d900bd0c8685e8cda85630ac467941a18d461724600832082d305a40d08ce9004a11aa0d0c50119ce170c679849b003a00240b480b3016a176c67185c119b6039466a825b004a09542db81a1144114062e18cf30b82336c2e485008b8705a407480e7004a2dd45b986250b6e1ef46738b8f0a0300740048169016602d42e08cdb01ca335412d84970c3e43520d0c077034242b461c4369863a33820b4c5c119b6217c7a48cdd03a212340728cd500ee096c0b48ce7095212ac6778cf303421b1c3cd41698b82336c42f8f4919ba074424680e519aa01dc12d80d3142a33cc25684a719de33a40d085af161e1e6c3868f5f0b86172c0b48e9706d2140250ac1d1091a039466a825b17fa172439590310eb2068450a8cef078a12946744a15891a10722edc0e519aa034c01185db16e21c3450a84ad094e2dec6774a158bb6217c0728cd50b82336c07480e700462dd45b98b890b6e1ef46738a15033e096c0129031092e2e3e2358ce8971318942ed4b7b99d205a41b38a1496e3176c42f80e519aa067c03b80e901ce096c5ba8b730b5e33ac248848f19ce33a43de90d8946f124c67545db90be176a50ac26719b9176e2ed8cf28e9b434421145db8b82336c2ed86c78b7633c22edc0e519aa067c2e08cdb04b6008c1338cdd212e40c22e0d13301d2039c0118b7516e608a42e08ce70ba7174c2ed866a8b832dcc5ba80e901ce008c11485d119e6039466a825b08321b1c36b8c9f10be1d340d08cef094a33a467585c11329217e18d8cea8e9b2dcc5ba85d10dae327c679849f0b6e01dc7b046c796e62dd407480e7004608a42e88cf30d8e327c39f8cea8d8f007400480b3016a2dcc5ba80e901ce008c11485d119e6127c2db80e519aa01dc12d8f610c3f065466b45c199ce08a411585b71f12336442f8c9e85630094716425b942a096c6798293217104a630f812884b728540698023056212ac25684a719ce33bc674825b04520c0c2e08cd30a0e3c5430fce511d2d17060118a1504b608a45ba8b7301d20cc41958ce303be1d3212dc2b10b6e129c67484ad19de12ac6738a1501a6008c004826719ba0a5c671839d04b60c0c3638cd28563285400e8023001202cc1338cdd051a337c30f82b10b81187e164861e8ba317446624a218ac233ba50accdb052a3d2466e49e9833640722e3c5bb053a086439585c71e851e2677f86d31f211d3614b8cdc8e87125414f8b0e8e031d64672831b0986339c2488c51077e1dac313862d083a13ec67985b70e9a33ba261c56b063633c4317873509851bf618d8ce91a4e123c25d46238956002409f442d851e335c06284ab032e10ec31185b7085a28543a183bd079233a46778ce517222e043a38c4b19e1188e14780c5039a08643918ebd09f2188c677849317e601ec3c4462389560c2c6378e5319d233941de8f6519e10e8614c90b6843f)) (q (ReplayFast.packedGroup 6 0xda63d68e528687008c0138fcb1312104a19fc0510e9d0cf623a84731be50cb61c089e68647159c7cb905686431ca474e871c863f12645be431d86aa14fc08a842f0cd2134c26a9068862b012404842ff85fe0c542938afe86373f9417d431585fe151418a852715410c663d6833c862b0c5417f853f0632149c5da8b188633149c59643159f3e0bfe757854505fe0c548158910862b114429f8545204241fa17fc53f0a1e40942928a491c1a290a165c02704c90ace1aa89de85630f64234428f8d6a389213dc6b515a5097e26981f884b71adc7b6893717b63cb211ec407187d08d61b888ba843f16447f0421785b60d0c08882fc842b0dec0c5420d86ee080487b41dda10e122a0eac8a9113212cc43e41d18a9a2bf20d0c6ab076905a635c8375076905763398674828f0fe4876412986aa1e5a076c379121d034632880fc8147144c764409ba0be0522038c20d02360bfa037c6a7090901ae33386590669007e062801e80b30dd41db4013818e1e0a005c371067d00261e08b78800f296c5c28a6514d900160028cdb217a002c004400599c2001414d8ce3000e33ac1478cdf0026334c0058c9f19ae029405080b5075a016466c80311f221b6436e85370b6601ac8a4839519de33542b486cb0dda30245fd406b800a33c40058c9f000e02d402c8cd91f221b4c77f829b19c602940558b7516e60c0c18f8315220a20c42db913080b30014147823719bd0016005800500130344003400580b20014051801319a6001c05a800b193e33ac249800919de336c67091490745016600280a30026334c00380b50016327c18180591d96336a02ccceb0013441c673800b193e124c24a8cef19e61764076400580b20014004807702ea335202cc01319a6001c66b8197016a002c8358c9e805715a42a94013800a0024099801306d2338a009c01319ce0014004813300d60c0c0158cdb2286001c05a800b193e0a6c66b81990b8100ae0028009226604ca009c06f000a0024099806b0606001c05a80ab0016327c5ba8b730026337c66b815304620c74191831919b6338c7fe829b033216dc2e0401d8a2a145c4f740138016001c15080d0800f00ac6738007002612a48798cee802700ac673805b0561001e009802b19ce016c00e800719b60a3c351800900b22c3c03d8ce9094602ca02cc00b193e026c00e401399d628dc677801d000e336c14786a30016327c02c801319c600ac673805b092a1dcc6794059800a00240358132805733ac00e800719b60a3c0058c9f0d4612448a182b2800f33ac02c801d0542002c64f800919e202cc015816919ce001c67981a1095a129c1148cef19d20c0c0ae91470a0e04a474b80030eb21b7489e402b8016327c678801d0d460014004807119ce176425484a319e633bc6748225044604cc0a3802a80e316dc00e86a3000e33cc2538070828f0694669409f8066448a00eccdf19e20c8400e80090b7616f467986bf19cd00760058c9f013e015c02c805b19a6217c66d8ce7003a051c3d1830919c6338411b8cd9039a00c402f86d31de23bfc10c80a5229244346774147813e002c64f805919b6217c181814719b208dc670401d8016327c04f805b00b2336c02b885f0e2e00741818687067208dc66c81478f12441200ecce1013e051c02d800b193e339c02b8cd3229233bc24e801d2219051e0058c9f00b2336c02b885f19c60a6c009409f8642027c6798009016633ac31485c703a2337413d81cd19b1027e0048ceb01660c6c25584a719ce01c6674903b0eb21b74005860e803f0a4c587400ba27633ac280801f051e1a8c6788cd7032e002c673849118e1002e0a38cd7032e33c4351800b19da10ec85a8ce10e4208ec679842d19b1002e0058cd7032e0a3c678862f0d46015480e8cef042a01c404f8495091e33cc67487730986338c6f18768813f0a3c623400b851e33c403d809f001633a41e884a3226e1d947ce87090431051e8978cd70ad633b410982a1028e090209fc4a7027d068e24886fe834333cc2538ce9095a33bc1e2807b0636123410981d503ba336466e828d21e6087c7f98b0f0c5e1ccc7af8b67083610742fd85050b9905a666f862f0d4612ac2518cf319d205a40ea81dd19b21bec66e4169894633a42548cef095633cc351800504520574015913482bb06940d3832c805701ec149848d0aa23c445c0802b07923932076d0bd0952337c12a83c919ca00cc1e88ce9224618bc678409b8d463b52009ccd30346004a00ec7550eb2393c36e8c3700060192006c19b172100160028ce7220e217c0b48cd30b9600340ae8cdb003a0c0c0768ce3000a339c8a1815d19b6026c66a825b004640c43cd8cdd039a097c1ca8cd904f609a41cf8ea719bd00760028ce702ba007466d40ed800a339c0b48cd302ba336c184801d803a33cc076914304b6057461c8cda803b057466d800519ce096c2e48c39001b0034677801d001201ec67484a521c905760068cef003a00240ae8cf3095a43920aecceb02ba327c0028ce7217a26520aec0050e7e339a006c85f000a339c069816919a600340d2850704b61f147c6400d801a336c0b48cd3034a0014673850704b60c0c85e8cdf19c21a8c11a822d193e3364018805f0dba057478887590b6e3052006c85f001903b6012807b1e3233a2006c16919a606940028ce70a0e) (q (ReplayFast.packedGroup 6 0x297602a9088947b015480f498980aa2622514c05517b51dce02a8772937b0154723499980aa38aa059c055016500a602a8028932f015470d4993975203c45ad447788a211dc5f549919c4e28f2438c8711c4e21ba4a7ce27143121ce4c8899e8fa30554125836e8f9726642f7899c8f8702341444633969218ca1b5c94f0d210c4616c83810cf62d546cf836b06211f062898a3888ef3aec31484768f77310c51647b787c638ca3d8d01114851ebe519904514b91eae531869d14391ea602a904c8b5f0fcc2d742558d0e0952082c055022e04123d2c3bf07d11e861a983710d720ed20e4c6b906ea0eea076c11901da19a421741c3995e331c2b48cc28133072404c81c28f3319a462b469f8922106a2f1c07b00ee34a2216c119170901562f1834b0f5e015434f87a1085a1edc33d8911181910b62928c0c80af1494216890c80ab178c1aa87c30d3e1eec2f1836100ae0154295814b01e2367c5d487988d3f1ea434f47a186c2178a34fc7a10f96178c1b08e270f49167e2cf84e08bc71a7c2f187ab0f961f0471387b08f831ebc02b80550a4a05423d5c7af0f5314ac60645e38bc61f4234fcb9f0d3d1bfe0cd81c08d3f178c3d78a290a1e25743e0852b16a61f2a308c11906f243e433482fa8bc71ebc34f87ba8bbb14fc4de416782ce14942ee89730bc617de53785ef14bd17762ee85e382ce149c7b345dd86b6059c29283711cfa3ce47ba816687670d6c1db435f8b9638120b3c11506a6059c02a8057029d059e08a823515b219a41c8805300b610bc353835305be078437f865d06be0dc45c4861100520fdc0b38e850bba1bd41ee81e50cce19742fb83b30456178c52580070b5517de167837f149e2e5c43845dd86a60dc411a865d0d4e014c02d8e850cce0b3c37a85f7076a0dfc2ee87a88bef199c32e87ab045617da3d5c6a707751ea60038dd90a2a3e2c3d4886f147640fc51f47a994b22e5c439416786e230841a9865d046a079416f805300b60f7433383711cfa1ea400385e3045608bc0b38c79029d1ea62d58a5c8dff1bec56c865d06be19a437f9075133e045411a820915b219a437f907506e21ea44cc85ef171d1ea63349075022a19a41c8850f18da264a37fc115046a014c1a98ad90cba0b7c331866917121ea437f83ef07ee26623d4c99706a60dc456c865d06be19a45c487a90f5618444cf47a9822a08d4029835315b20b7c32e86630cd22e2437f83ef172214544c946ff8ce200a437f80570f5214940a74b91822a0dc411a81e507de190c5c7cc211339265e5c4835315b219a43e58371132e1846308907d07de41da5c4c2dd15b12e162a383b093cb181c4f28630970338146fb85f91b452df63c887fa96f714c45138dd896f330142094b75879210e40558e5296e701e403b8d44801b15a40064a5b9ab634240bd8d4a8c2b296c8958614893f127c2104615892a0a4c3168614836f12540db4b7180f201d403d8cfc96cf147c5acc53f07612ca670d838c95f7109c7a24ad382060e4210ac543042929961a9814094b7125431684c0946f317c88f83b8945f120c8574a219c3e2ca457d85111599285602f8777005e001237ac37717a1119625384648d830324360400d891e031c00686f482db06ac0b649ef8a9a290a4f2c46f0bf92656478851311d118ae703862b1b59243e5a28b4d0bd22cea45dcedb030d22a672885c690bf01e41468b0e839b376c6b38dd31b8207346c1476b8ed600cc88148478d6a15043208489019a20c2420c66909a6135480f80ec907b197433385de9063122484284849043129c23147f38a463a7c62b47bd8a3e26123d1c2e306091e6e29281468f2f0dec429478f86fe39b20eec6ab03b91e2e41e85171041159e14680c50acd1e26012801b02391e0e7bd86908ed307d410180288eb3397c88f474f9d62235232ac29b052e35ca0efc65d0caa198c33481de8e9b325c420436b86da0dac2e38ecd1835039e0738c7881d703ac0b941038206044c01445c9832a172239fc1951efd1cce01983228e57031c628445b88de116a307c53f0c1d184629286108633194c18c472189221daa386c5d90f1501c61bb80708e13151481345ad86aa30b20edc1db0b591c1627d8ec08e0705e472a4701868e41620dbc0c5036d1bfe02a89e48dfb0b8c84d46fb8a4628ba309c5410c250b861708f8487a70f241e9838c8ddb0c2c24446e79892091a2f9c04f1ce9172605c8cb88b8f067487445bf9e763e7489f87f2839b07345fe872b0b7e1d642e4849f0842376431489130be50eae1d583af0d590a7614e85c6834f069c5d346d78c3210a478143198cb2199c32f83188d8f144c73046b78bd62982351c4c9181e2d6429c46758d0630141168c028c47111c38d84448c3f14bc6354611822610041c8460f8a4210ba2fdc6110ebe10ba2edc3ef071d1756291890c8ba70c2c24245cf8a5a0d8422945cd973a2f8213dc67104f5172e5a28b4d0c0e2d2a2e3c49f0b921b9a2e1c9f701f21ffa2e0c07f04f116c61fd8e628b5f15141c7456780f23e622aac2f90cba0d8a2a9c4b30c6d154608681528a0b124425e450180720fa42d88082898729c424dcfbd14a910b68668186884717bc53843b7858a0eea1d6c1b30a65018624880608747065c0e0439b8cce0b8c1708fe6872b0fec20f405b80b64272004c49b0011) (ReplayFast.packedGroup 6 0x389c59245c39ef21a4a2e0c5251cd5167e1ba8fb68b333e2c52741fb908a228403f8a9280e301c40fd450d81120ada261c671132e2d6a211c401088e010c1d844078832143208dc3350f020ce2084c11b02110f4e1e48fac85ff151417f842f071e0fcc08142ff8a8a134c4cb8103080e0ec2171c5990cca165c081842e8227042c0a4406d8d6a3be41d2404580ae01b41e9804505fd01b602b804507a6279c0368057008a0b8c1e9850f18020d2c11286870556044a036c3d300ae011417186b5044a1a1c1a585f306fe170c2cf8523027a01b419c883d0ee628d44ae80f917ce20421e9c057008a0b8c1a5852b0be601cc735911908520b248704045868a0b1c88c90ef008a089434382ab0e0201b42fb42ff8baa235a171c2ff13ce015c2f9834b05c6089480d80732232091415082bd03ca108c4fb8a050ffe21a42e089ed0e72112450142ff80ae1a2c37984c30de617cc1bf834b0d161a1c11285c30b3e14c40a1813d00d20ce438b8a5d05fe0f4a379c5f306fe0d2c039859e8ca723c471388fc85c70894343805706960aac2f982e307260b1c88c806d00d217de0598b8921750b8e171868b09b214c451380570be6170c4f345f3869608943438fdf19660ccc41e84ab025e02cc5c7806d223117561a5825f844a1a1c12f45c38696318c1128d8318ca1a1c155830306fe167c0368069171207e4869842b0f5a1e040ef90031a7236543798d4885c70b8c02b459f9d064462171c4d920360894343834b00e60aac88c8245059228f4171837f0846317c2cf850f02a5167e150859f1d06231a2cfc3a509b2170c4ae44238d0e0e6409783390292042c52e42e3869608943438cb3066610a460d40bb836602ca02bcc4f0bde015c2f58b4280af02ec02b8c4f0d16108c1a582250d0e0b8c3a7825f85b642020edc0df02e502ee05d8c5100ad02ee02b8c4f0bde02ec1718a3e817702ec62785ef00ae0894343834b05560b8c6cc8a310a46044e12f81e1150e044c5c481f90792434a05dc1db00ae313c2f7868b0ca628fc64c90650a1e2f943a780570d72313c2f790490d1602ec52587cb0b3e43ea0edc057189e17bc0ed882b189228fa0edc05703b631242ea8d9f21f5076e02b8c4f0bde0b8c3a64057989e17ac2f7805715de389c59140578bee015c343822520360d2c03982ab2232091451e876903b60b3405480ab11de22ac33885250fea261427585f29157313c2f788ab15ca23ec6cc8ab291df0e6485841dba0361a1c1a58225055601cc1228769147a30fc33381db219610a422048ab989e17bc4558aa51b8623ba455cc4f0bde1a2c51089128b3f0b4c263859e90a323ec71388ee8e0f132c5824057989e17bc4288687044a0d2c155901b00e609143b491190e0e315416680a91156043c02b47078d0e08941a582ab203601cc1228a3d0e0d22ae6278687044a406c34585ef14420d2c1558073048a1da451e88aa96db01cc1a582ab048a2db401487ad088504260848028989f2ce42f68c4f16651d1629589851cd616043a284250e35313e6278c4718a31a2c211c4230ca71a1c11283450556406c61f852b00e6199432f8653048a17cc0a94c4f8d16108c62382e3a0360894343834b00e60aac88c82450ed20b34820858085570b8c15540bb86ea0d1435c83b5072602ec1dd45d584be175205dc2c5016610a405d87731d2531261a582250a5601cc0a98151021603fc0978b8921a610a405990410af5311e81a8b20917701cc08785251fa51c1e1128687068e01cc88c8245057230fc332865f0cce194c2cc806b06721c1c63a812d021622ea61fc225185930e628a8aea937f0b6c00589bf01ba0ce2616c6870bbe434c2148620983704bc0594c09844207dc1224a2b840e085a4dfca3d20a526861ee84b316bd20d61ad8c0c900f0c74538436d85be20d218ec93118120c7452f836d02ce235c1608f0510f10db652f8a351486131c4b988d71ea629aa18ec9bf065a306c49889a11022279c18e8e6d14a90c764f388111c3a143c1d3836d063a05e45d488d69007201c40147c18f8228aa60ac6b51829306e60090a2982b15042c149bf982a430c60448358a8620d44df828f020e32047144c15981224c460d8c1509863872611ca271c3930861bd8eec983724c44d08a5f146a279c7438310982b1ad45254841908210ba606c6b9077530265388bd188462f42600cd071469108e52f842314dd246e2a1818b1d560532402c80510050cb6600832d1235260e7598692865b30041968982980326841c0893097fb2344782887497f7233471388ca947729347138a3a97e7148c18e4bdb87ba03c47d84167822a059a5e8cf390d212ed60dd8c230c5e0ea25d3c115222d2e865d08ba708e211bc6804ba79b6a11d46814ba19a0a37242398db6973f0f745c245718a9a15c20fdc1fb132d2e767138a3e8f571eac52647c386f61f0a3e5c7cb133d097e332825e9497151c29185829013292c4048ba0972b0b140594805901e144c4024b29819a025202ac05516512e4602a8e4495a7015456945f380aa17ca420c05510811da602a8768820701540814b8f80aa3c8218ec05506390e6e02a839a868701541a14b8980aa313a5b6c05516d92d8602a8f9a96b70154852493780aa24da5a4c05516c11e7602a879c95b3015483e425b80aa096a531c055211d)))) (q (q (ReplayFast.packedGroup 6 0x11402b81f90fb21f9c3f58bf10fa507e602b804503f20f7418e8903170622da18ec0451d9e143c2898517182a25420fcc015008a05ac7d984470a1e3b3c48988b280af011402b885b10aa1f4c2d18ede80af011402b87d903da1f9a02bc04500ae168c4b840579dbe240c45b858900ae216428b88ee82d7121c72d8c7282630fe40988738802b005405689f8815f1a4c33c867b12a902b610484310cce2d2200ac40b002a13a40b580450d162f440568205083e10141ee8c930cca200c05785ed173a0c7452840af94c228747b1853f0f56114452340ad82d60054056840b09d2151c40180450d1607e45e840ad82d602b429f840b002a13a440184c30bda134453440ad881600544018a3b0bda234a00ac01502d6102c46885eb119e02bc7b68997015a170c5fd801582d6102c34580150a8e008423484d705a2299c2c6871689af011449485eb125513461688bc9098a3d8a00ac16b0816005426b89f888d3102c35b8a58802b1f2c0b580150a7e1f7c0fccf630cca3cc200ac0151322293a00ac1f90fbe0b440b587cb015a130c26c8e1d05da2f2428780f101b21314375839103ca00ec23483dd17ae10c42ca826116e21fd443881e7002a3f74301401588a2113c52280151c4e13423fac94f14351f7e0b587cb015a02bc7b689970b86011449241f983f21f2e26185eb14bd130e0b5840b008a298443a880b0fbe1f2c50e87f50a1e291c261845107ba3bca3fac40b008a387449547cb808a102c0fc87de89af135c3d6c2bd2216326c10287cb0515135e2028c9a863b14fc7b141f983f205ae0b5831d0bda29ba18ec40b14cd05ae0b580450d16008418e416b82d6011434584d71246323435a8c2289af05ac771816b08161a2c26b85eb1012326c1ee8a270f591f7e4958bfd14ad136e70e897482d705ac48484db1192144c46544db8a1e102c26d880310da0b444e88d170fbe419440685ed0fea29a449389e2901b298443a892713c11f7e40585ed1019136e34680450d160c740108a350fbe079420f843107ba161464484db05d2193a436c99d0bda266a401c045125617b4496416b88160114345890910da2904853887302d6200c49389dd2186274472585170bda2932493c2d12229200e129868b1482011485382d11006135c5cb8d170bda16341c08a310bfe249c4ee49d1945a17b451849278c0a2742492c9271c4e2492501c54702324314076842f09aa2662469ca511c3a145451f440b93f2301410488d313f230140f28a050816280a502c0451261280e3758bfa93f30114345831c93e3389c4ab49ed808a41824c4c209219d25767a68b0a88172f8420580ad1eda0e6a475ce1903ca23aa488ceef18091f7e64e86eb0fbd242602290a28c9b03e43268d7491d723ac7d048ef89c2139c26380f9116523ae1ee8fc891a73004463436d86aa19cc7fa8379021a198c1b648c7808a260a455c973072d21de70e896c908f05141da47f58bda21da274c8d30bda2342031c41f108e0e3a022c7f5008a444403185ed0fea011445583f709d2299a455c04500c617b47f540638fea01148888062908f134c26a85f2907b01cc292844680c7018c53747f5908e1fd42f6883d1589211e3fa85ed107a3de44848af2907b018c02288059f6a1a1c1128fd518051fd60318acf00c6367c57e461b888243647fe91250c36121a36bcc050be73db410580288737265c2e141319cb610fa044ce7d0d560152031c04500c602240c4839b0e360b2412d8687180a1b5c1128237026202ca2e1c10303c102260228063011202b40578f6d132e13a47bc81031222315a044c0630d6a323404442278cb20aac49b4089808a018c345802101121d342f981e5044e170c3fa88d7193a28d23fac68b1009170e02280890b8504c609883388be70114031868b004202243a682270d16008435a909f0162107c05380470eb2397c2e1850f0fe904be0978148825b1ad474240898d0e2f842c882250b9a0fd47d7406380c6011412d812d069601cc04481510a1e170a044c063008a096c00b8f6d0be60e6c3378be10d0e301436b82250f02118c601843701122db2414c3ff1f71208e63f86388f9742bc0668ea88f5b303c73088eb1d9e208a199c347072604bc19940898d4202243204781887208bc60146f3a02e2ada00ec01d13f2144c4f840e181c2053a2f9c25b0b62164c32c839500e60d2c69d82ab045638b431e42279eda0d0416d82090ab610c417e859302121162031c0451eda0d2c11380ad015e040c014812d029a143c03185c2844f1a2c11344d7949a202c5168dc311a1085e1078216898702b473186650b2a2b4a18bc40514f643aa182c3f51cc50bce20f83f51311089e0318a270b8507e605684051852398c2ca810280c71a2c022802117c230140fc80530b221a1c03180ad1f5e297411384c30052265c0818c770609018e02985910d0e19bc7e5840f136614c451383c9180608bc0318b6b05e6135c18b814e83f301145f0859107ea07e202bce8b0de6211a022c7810be6011402b871b14bd1e0602b80450be617ac38d8a668e9f2f5c08384468e371ad42958e6b130a1c6c25586388e9b3a2c76188468e2f19dc774864f05da143c26290328e0343647b946f38c0a2fb2338ca8d165d17de6cf88288be717dc59085f70be619dc7408aec8bef17ac2f9c04515e6) (q (ReplayFast.packedGroup 6 0x5ae2a8816a8c8b39bc44b44e987fe3cd4274461b808a321230ac7e30a261f92301ce1d0b62244c4a0458f9e8e23821f2c01d008a0f942c788bc87cb007402283e51c3e38722edc04512da17ac4ba45d9830238722e1c045129a1fc407c85b11346145c4a845b191de03e432683dd134607947d089548b1f239c5cd88fa87cb25941f289488aa3387428785508adf134443b45519ee2051a1b9c373057220d2274c9650a2a255a234c01d03b2135c2f780451c3a11a226bc01d03b20afa159c2b30bd6134220bc5ef008a105a268cc39163d130e785894289432aec2898aea88d325844a188b71b861f9a20bc6930cf6258448f8bb50fcd0f966e187ec87bf007402281d9057e17bc7be42bf803a27b2159caef0a2a2c8a153c15301ba0542101c2ed1fda0b4448a41f5803a231c0fa8acf0bde2af20fdc045129217bc4a141f5808a144c4ca895b1b2220ba0ecce1f0bde0f9200ec20303b2007400a8045057a442c32081fb0d4e07d2101c01d057a18f432086a7002a076415381f5840607d44cb826b8a4a09ac21742a79da217642e0426b8a4a176c08141fb9da20bd414241d9803a231c77181818de6145c7a741319a8e36bc65e8db11aa6347429a873e822f111422384270829022e34986450cf619dc69a893b176e25aa00ec0150302045c045801d008a128412d801701fe024c846850f192203940c3408b802a060408b866f003a0fec2d8808b0cbe199c32c80730c35045e00a801d0942130c0c081fb0a8e0acc2878131022e07642f58b3709a223fa0ecc1d91145045e1bc8119022d07ee0c0801d002a0acc821841683f30fb40fc912483b32ccc7828900830300740c0871b0029060600a82a722220054153830f003a130c0ec8015054e11a40228fc707be17ac0fd8b371142282c590884511fe16340dd82d1075206043758b0b04d60afc30143df803a130c0ec8015054e11a45998a9b10960f7c48044c3808a25c42f5897889432fdc79544698a8a0fe43808738882f0e042f583e59d362af21c0cac50a2e2c9218ec8f911c90b964b1851712890a9e022868b03b20acc3c581a7224e44a41538e6d164e30944e441d9803a0054022807306b60762159c045003a42320ecc2c70dcd05b60b681ab15060bea02bc1191081007600a8057118e143c00e804500e63ee40878bb10802265c0a9822304c620dc0a5823716c6076422a411785ca2e12082c11906f2184417d80c988020fbc531406d822e081c0fb810480af007402b905d118d015e0368057180a0794104868d008a032483d86eb1e8d015e00a801d00da015c287807306aa15420d3c9690a2e2532064c969139e2532036c04500da2f841ee8fc91fa101b603680450191045e1bc87930602045c53140c98d26387432280c912e104161bc810514c60bea064c93f176e2532036c01d002a01b40398ff505660b7416f82070052028e1f68427088101b600a8e4100af011402b868b1c3a449c4ca86f31e0a3a6a02bc8bf12320c747d4401d80ae075c051801d008a1ffc3eb87f1109e30943fc401d803a028c02b80c900da01145f989ff1b3e26ea064c0a3002a00742b185b704c6069c2878c150e9e2634505886914223dac2c4825304ea33fc2ff80c90c29069e00a801d04c6028c02b898d10d2284412983550a56365200ec01d00ae0c3c00a401d803a028c2db8627008a069c70e85b7054e39b455b831113910a9e1c089ff0a2e27220d3c04507ca069c1538e6d12d10a9e4ff851712d1069e349864712fa1e9c4b8885d123225a415182a704a62e5c0dd856f200212840d343e5808a3cdc4b4401d8146015c00a8045003a0c3e1aa830e803b248433d801d0d250c3e03981150a4a054a051c97300af011400a80571606028c45f82518cf608b64ca86928147015c60281e5008a028c37587f08147005402b8c0503ca2c0c37581e5008a32744a64057802a028c02b85dd0ca5015e02b822d108a3c143eb4057845a028c02b825105a216dc313801507ca17c43bf877d05da3c6c07980f705d6177418781e711410c3e16882eb0cf62c8459b87cd15262c2c71384af08a20c3c2c790d70bf90f96782887f07bf3c14168867b1c3a0bb428780f101e603dc17581e90b42193c2628c57121621a444d88a7112a389c7368451099e13cc1c38c311125094600a82c7045a0b4423482ea845b01144b8804510ba011400a80a303da0bc417580f10c9616a41ee8b6712d2389c4ad416b92c2389c4a940a3814623a4051804502d61f8c40d8f050fa905ae0518abd0146015c2db8015008a05ac1168f05111108b616b8857126624744a3879f03da01fc20b82791c320a8c1538b8304960944150850f07ca0f7c3a78b6f186201cc6518ca9045a32920b5c0a3002a0b1c23486eb02d511a60f2840b86b62f32051c40b00ae011405184691c3a144c476446988d2015c205890318b2237a234c40b132a23fc2d18fc8814722bc45b80a31165102e2058057008a11a4375840b0fae07b442244698fc21f9c3f58ef50fa5102e6c880f9008a3b3c2898f2312a50c7642e81ed12e1015e00a80570a8a0fe439c848b1f6607e672d844080af015c0b58e1d0a1e3054379416b808a253202bc05707ba07e47e4850f0a26145c60a882480af05ac02b41f980ae36440b583dd0d8e23c20b5c01502d63ecc817844680af) (ReplayFast.packedGroup 6 0x7ac00e85ed0bde086458d82230bbe181410942198a2a2ba410c8a7c842723dc58e8a8916021bac30081e5049620da0adc67b0d26026c00a81150f36018c0f5801d0bde0d5408286f5104e0f9458e8ae115122c042658e2102b627120f5c09b002a011428f853f17e608d404b409b80c600742f78abd1c3a018c00e85130bde2bb2045c37506b6026a031c08b002a2c0c031408b8116176204ac3751b5605240498b6307661a9c0c54063802a022c118809503d60ffc2a3902f00c507ae00e85ed01160e0470e408b802a08c404b8bad008a04dc078808a83b32b2c4d789f7184a2222045c67b175208b200ec01d008a022c10981d9049e07ac33d808b003a005410f8bb1098a21441688e1d09a2193c2d082ea83b3093c0f5808b003a00541aa810503b1093e00a81eb1052087a0f5c08b002a025c18781ea82d72b6401187a881170074022824f011625246cf89568117011400e808b002a025c1278251117a043c5b383dd02d509460458097008a0074127801512ae01141288d9f1291094608789c2849f005429580450116025c2a1821f046b043c64885fb036215ea10fc01d159e007470e851315f904de03985430a5632440a98b63026e07be3548582811700542958045011604342a1837903162d8c5ec408b8462087c00a852b003a01145f9807306aa036404589851cd6188c1fe805b01561b1416686e68117036400e81ef008a022c6cf8ac1094108c600a82038412080c1aa82fd0202096a10fc0150a5601143d0835300e6053a109c9f112c9080e33382dd05be28a47f741fb85022d720f7caeb0bd62bba06cc09703ae03620a7c151054e31e206cc09703de036400a852b0bde011403981f50b6e2af42f7801500e60d54022814f0986144c4fd83111369053e0a7903681b300740f780150a5601144bf809700e603640fac3550f421b340d78b9281b300540398355003a03640fa81fb158e27cc1018885184a26aa101c355040209144d5821316a907d62db801d008a144c4ab89fd062226da06cc01d002a01140fa80d9029f268c73080f107ba053c221811f080d07d670e895683df025c0eb83de83d7007470f82be83cf081c0888234812f005404a81e7012e2eb40228e6707ba094445886c71165079e04b81e70bde23fa0f3c097003a241204bc1eb03ce17bc2f68097012a005429f801d008a1a2c5d687bd18b620fc4b583dd07f22ea47b18a8f098a2c243388f4b1c4107ae04a8015012e147c0f385ef175a14fc21180450b8210a44b880150a3e14fc171801d1ec6196c4cb82230c42177a0f3c097002a02545d6801d0f7a0f74022816b05a2011400e8015175a25fc29f8f63098a1bac32785a1167105ae4bf897b12da16245c1820301e20ba45ea910e812f025c0b585ed158a17b404a80151cce17dc1ee8ede82d7011400e897f012e05ac0f38d91109a21241688f0d0d25079e00e8ace82d7005404a8e6707ba011400e89491dbe1fb204bc21f0a1e07bc0fa870f002a39040b58097012a01140f389110c29079e00a8e6707ba39ac0398e410e1e16dc76f8911003a01143cf89471266215c03f8ef316be113c314862f096e09e413a82d703d6079c1278c3116de328c3868caa843f005404a80451cce0f7410f8e1d0565087e0fa80450b6e180a0f7c1f50e1e0054720859d0b6e025400e80450be21dfc73383dd03de20746cf882a83df0b5c76f8949158e1ed453b888517521bac77980f703ce113c257416b8416087a06cce1d03f5025600a81ef222202540f780d90bde005447b883d11da0fe428a88dd17821534479409583de00548888045002a07bc06c85ef02d603642f78095104e02542878045002a03642f7823106390f9628a850f130a19144d08a7c863b25845448b1d17522c044c2845115c20f74265847902fa14f2118c0950a1e145406c85ef002a26145748a7d07ba086634e845115a90256022801503de03642f78d97082e086415c82c5012a38744b0885b127201fc25985251a2908662f7801d002a011470e8961127212cc29285c100e60d6c315870d048d07be06c85ed008a07bc10c88b90cf60c74349421981b207bc2f78015008a08c47208218846307bc1ef861b03de036400a83e50b1d086674a88e283df03642f785ed002a1a2c10c823103de19ec349850f15720fec4c24231843200547208468843303642f6804508d20864118867b05a21a4c55185171a2e20e2118c9450fd20b942d8421988d203642f680150e1e07bc1688e1d0a1e1d3c1f284cf156220643d98a75110601fc3758ba903ca00ec0f380f31f420f740398ef316be113c31784b709ea09d45b78ebd049e32a465082190462328a267cd171d7d0f9638785150a2e143c440881714e626844c242b38fc639843f241ef81b211a42f685c283b3076470e40d9802a03641f283ff056600740f7801485670acc00a80d907ca0ffc26784da856703641f2801507fe3e840f2801d008a13a470c41ef9c2a261206cc01d10a2036400e85db0566387206cc01509ae03641fc81ee899f143c4c241ef907a005206cc5510ade007470e82d10cf62ea437581ef03d2168432784f301b20b4433d85b7003a133a279c5150e0d133e57a8a7f0f7e2b6c22884cf11263aec2798299186115be00e804512ca007402289f08aa30074022856e89b7011400e8ee909b5))) (q (ReplayFast.packedGroup 6 0x35346928d1302fa214a1a8c527085e1a9c1b1434984124242111c0970c3a088a192c441048a109c114431b835e1b9a13acac9172e26b211fcf590447172c6d941eb8d6215520f3c79905f506be05482cc82830dc4005835100e60504295831b0f4205440d783fd0e89059e2d58b3a82833cf40a0834902ce07d42ab835103ce18742e58dde83cf002c1a88687044a406c4df41678282059c06c80451ef208fa0b6cba50b562a545a783e3157d05060f5800b02820d740b3820300e6079c1b880af02da07941118275052f2d345a58b3b073a2e9213ac0151d6608fe0c0868e8447109c06c844316963da459d416d8282079c1b880af004e002c0398351080a05b4114823f075e053a0b6c223001601cc0f581e706e202bc0a0840506ba059c101838102da08b600a890e82db155c01382650c3a00940b9822d144206040fa85cb16e635c40b686311b4e380c6a78cd1091e0a5c0cf8031064908b62ab861d04ea0f920a0c00b0a5e143c0a08201045a260c1ff422d83ce002c03983510459076e8498da68283002c2ab81eb03ce0dc4057802700e60d4454b81411f0e188457d81b5845209120a0c35113be0dc418081db01e2059c005852f0a1e079c0578073036a10940a080d918ce4282202c42708890c9e19381d087ff2c6457f8b2d10a62ef44ed41b5827229940da8b9487fb02cc214844487eb0f2c22043f396962a845688c5916750f960fa83df8b9638220e4c1c915390ee63038b32876f0f8c56643b38d4e438a1cec5e90bde2d12193c327072617a44ae4393962215345794327964a17a459041f5965a2c642a68afe83932b2459f87b7166905b65a58ebb167505065e3824505ba08a2005c32703ea0d44193816d0016072411c89de801705b41ce810d06a20c9c1b8800b06020bec11c82df028231e40a6432782da0e4c359832682b7056c3084393872605b41ce86b9064d0e760b3853080af0d6402b840c872705b41c0c10d1fa50db65368a230966294a1acc5470a921032193c10d064d05b60b3816c86a70c9478880b71a090cd619a85bb0b7a371a19acd7d0b7236220b6c97302d90c9e1a98371064e0ed20fac35306e210cc5df81430cba2cf20b6c16d14d5053e0a783b482db05b40fa835306e20cd41808785028600543458dd9144e1e841b6839c866b0d4c00a868b06e208e46068b7a85030fd44ea41f582da0d4c1b883350f0a0d640fa850f05010d661a983710f0a00543458a271d6d0cd6104816d03ca0d4c00a83351bb22e943e04335840207dc103816d002a0d4c34583710a621ae460687a11d220c9c72e8101066a10341ac85410afe0c1c62e433586e20d4c34585310636084c1b883530d1614c43d0850f07260cd42438ad908c202ca0b6c39f02d90db60d9857a86b32d841e581ff08250d0e52489ef14a90cd651a8a5f144a3fe4524432785f6039c0a44005805e00b4002431d98a629ba18dc6b9076d056e27683f302b50c466ea8dc90bf2364a0e8c1d116550c1633383da82db05b41828a70861f3d5c271430586e20d4c60686b9069e14b42aa823903e905b6538835308661acc78f881118c205b20e8c1d1162d05b630e816d1fb61acc1a98371177e197454b82fb028604e41dd8d5f199634fc74880bf032e343446081c682db1acc1a9837114de0c3c182861d0d660d4c1b8816d177e197454b83bb1d22296c6299082860b1acc1a98371060a0c3e423831a860b06cc1ce41fd8d060d6202ac9a5080a1514862848b009601540fe808f015611ac73242e997d21a3a0efc1df0122431a172c2f90d52184a171c3dd08f50b5e03981f885872af42898aec857f0b7c16e83b907ea102401442b38e1e1eb2094c0730251056e0ad82fa812b19e404a41df8586077c142428181b2423213cc405083d09d67e3868e82b719a40ad425b97ca0db212bc3411811094635a863e8057124c0154231818e08c20e2c0c70389018605f806082cf0dc40b34171835605c2076c54701d9093e2c9830481cf0c9c073423d89a61c220b1c19f02c508d600c83428027066c009402b833600aa118c4910ed907160cd81c4845b043400e416786a226240b3422386aa1b1410082b903be095a10fc0730a56109c1f684428433099c3e140d981b2083404b40d983ae03644b985d5012d07ae1aa837111563cfa09bc66909aa134c51e82fc81b3005409b835504321a1c16d82250672087c005816702723764250905303ca089400a81eb01b230b210fc5d5043107ae00a84a1174a395a09bc13704321a1c16d822506820cd41bf85d520a6059c0f28c0103d5086609b82138d162f420f5c0150c861a3c3238679136a22345cb8ae8834f081c028830082d719a4384815a8213042451e830082b70b74084823d14c504de04b8687044a406c1a0807314560aac604802881b3161433390190b4d02be1aa8a6302d5026e2308fc0812f00547598690812b00543484063840a0ae4124401d8116152404a4015808a00742f6806302b600544a28d9f12a9005600a809b012e056c06c8045026e03fc12d409b82b600742f68063008a026c17280ae813701140ad8063012e07ac0d3809a83d70054101809682b7025c8888014813701143498913190e23ac4a0409780c6007402285ef12e1018e33d8693013600540ad80971f7210045d889970cca196c1ee8063140e) (q (ReplayFast.packedGroup 6 0x8bc10f8141006202bc0758425022e0e5c132810916722c8454984b302da027c22381071bca0cf4688416d9702227431b410982820e5c05183d507923fbc013822f043e00c405780eb084a045c308809702da04240aec15d013f10ec18d855f064e37d46fc8e03199a379c314809e85130a2417c416d8282025c30880eb072e37a46fb8e050b960a3c806865d0f2607940b6428f887606d46fd81e508de2a5208bc0310282025c7ac81eb022d0a2632e81b50876403208bc9d3137619f430889ff098e273408b8b51048703c4747421f845e028c1ea83c91fde00c43088141004e02bc12185ad04ca087a121c141065908be05183d507923fbc01880af084e201c1ea81fd0d061a9c2ef810d13be062c11782428147028c0188289051e0ad40ae80a3051200c4147852f056b00940138a29020a050404b85ad02110a3e0518031015e069a051c03101de00c40a083970146048414483cd0ce60d6420686ad0f721aea144c0a300622c343348304843f0e5c18e821f1bfa37ac6d28a3514be287c237898f10d5028e1e58c7301450a066f585a31add099e7028df11ada1b846c642298bd218ca051c0af07b2028c718878700620f2c30881410892087e1968397063a28d452f8ebb143e37aa051c03107960f640a08097015e0e5c7ac80a31fde069c2e5822d1c0904267ac8301021107ae287815d82ba0d920d3cafb1619028e3088fef0a62028a057c03100da02bc25581a703d639ec341862483d7009c1338baf0282025c1cb8228834f3f5405740eb87a201b2057c141072e00c4075854903d604840578a01224a01b41f6824f100d056e27384dd09c102be0f580eb0062087c3c3861d0d0610d40ad9125034e02bc0328412815f00c407581eb043e1874341912502820e5c1e783ed1f8212b4057421f82820e5c0f58121006203ac35d85e483d703ac0188e3b03d6403c32b8e7a83d700c403680eb01de0b5c40341d99cf6057632e8b1281d707643c3815d006203ac58686690cba199c3dc8065081a0f6c3ce41df81e2045a0ecc15d00622c3407786690cce077c735805703b1077e0a080310b5a057404b80ef13be079428781df00e61494140844107ba087a0efcb0d0cce16b4334810d01de0764206835908aa2d8c0ef81488147015c05141df820e06420ecc3db00d905760188b0d0cba057473d84a717de187432e8fc082bb00c4077806d0796028c018806d07961844298807307e904a60ec894c822f27fc73f89ba814710fc403405b87262c9201fc50f09ce138c2638a1907c628e2018c05b0d8a199c649805b0d8a1974018836500b61b1401f805b0d8a080401880a3028219740328397086a446c057c32d068636c2051c52d03d50196297900c807f0b7437a8201028606d2018c05b0d8a198c0a0839701d619cc01f8031051e02bc04b8f590146172c30e806507da399a032c0071c0900fe02d803f0252201a01fc0eb00b600c405786c505ba199c3318669040209a40a0839705ce1aec0ae880700e60fb404b81171eb22bec2e58d6f1bd6333c01f8064839f001c1af41178c3a099c14484810c4210ac1ed403180b6080436282dd04d205041cb80eb05ce025c0ef8f59100e01cc05185cb0c3a35bc667803100cb019436a84f703e22e340e78d8f05ea3692051c05b0dea080486780970d8a0b74075880700e603c40578405064a143c1ee90a080b7016c5ab8349022e016c0a0839701d619cc051828f015e048404b846110ca3d647d982b48147016c08b80a30e36201a140c0971eb204220f3c1e71b35087e5c182ce83cf025c849411781d6045c0f38209050202ba0f3c05b03ce2d5c0a080970b9622b41168b4d1fc6285a0f3c05b16ae045c02d80eb100e087c057411782820e5c08b878704120be416e809704ca3d646028350822f016c5ab82d903ce2cec1168bab12e1028e02d80a301d6201c039852b022d0b6602d80a305b2079c2298301812e2d2c568822d1fee2a820f3c2d901d6016c051843503ce201a16cc05b0a5614b440340a38a46028a0f3c073022d028e08a81e680b70504051837100b60cec73d865d05f2397488d8397065a0d0c5358da1212a21e202dc14101460dc43c38a5f014605041b882d900b610d418e835d03ca29ac5c18ebb07ba11240378e3681d7081c5c5409b87722cda02dc0eb014605041b882d900b618741cb8557065a0d0c18e8e0280b71e1c34181fd0d4e016c0fb820715b2165c04d806f0de238c45b488308137165c72d809a80b7050418082f90222050c33382491f060b340558fc100b6122a1b8c0731f4e14bc635831b0d990b66051878714be0b640f280eb14d6289462c8a3485b3028c17c865d06ca028c28782f90cba39ec16c4363969e299a1aec2f90cba0d9216cca6f14aa0d0c5e08a24814705041cb80a303ee025c13282299eb208a2167caf7159109d65968aff15424044568422983ea155c8498da08213272c4b78b3505b209d2051c0eb06020be408882dd02120b3c039824504520d740518ad886bb0be416e8073048a08a433384310602044408b43518b96187416fd0931b490b3e17c86670862201a084c2f9060203c4075850f059e260c0a08f59061e042213ac9cb172e227a084c275110d03ae0a08397022a433c17d81f70cd2197416f809706a23d64084823d1e1203ac0bec1f50aae) (ReplayFast.packedGroup 6 0x2b4078874d022e01bc04d830f011102b60138007007e08341a08e7d1352081c35586a90c722fdc0478831094e0772035c03f041a009c003834102b9001e06c80eb015a00fc06c85cb0c3a08340a082db0682009c0358265000e0b942ab81f503b5001e2e5861d000e424c6d440eb83ca082414b40a79d22190204dc81f105a2d4c41d4089954e2aac5de8ab480df26b44dc8b53138d01b6077806e80b700640474027804e00261aa8be50011009e1aa8009004e1a1403283550012009c342836500b607dc1aa8009004e3c94036834f0aae0404515820d05b61a14131861d0ce6050c09c8339066e08ac15b802907ae0d0c61d8a6a80b70d54004802702fa43da013c0d90112009c0f2820907e5009e06c8089014e2cec53880270e3609d2013c14101b20d54004820d00da03c404480a7167643dc30e85cb004e026c6dd817502e6016c0b5850f0251026e59d83dd045a026a053c203011201b4053855a81130454036c355001239f43548f1f06aa002410689a90412079406c8137011201b438d827501d501b60f287af00d902261aa800913520364104820703ee079404483dd00db01b459d413786aa00244d4820903ca036409b816d167504de06c8355001226a4104820703ee079473e86ab011204dc13583dd000e059a0bec6a91e3d05d61db8a9e82e72a6454785e9076d03ae5488843113e03ac13b416d80da2a6463d8b47153e316456640eb81d62cd2013c0271425016e02d85e9061e2b0a036c5a91706161c59f405b8392162402d8a9900da279453c405b9c66016a0b5c6311fc60752013ca09004e27d2053c051014d057608a8e7d0d521514189863917ee3b0c41841178a1e289c5158073130a095c31183ed054e3932082c2c90209036606c811682b72be42898aca82531aac0f7406b844209040d78263073201ac0f14117807e0114839409f809a027a082cbf704a101b65cc84e707c62a1201fc3550011009e50687b713d50026004802702820412013c0ad004e2d5c4034027804e002435481171cf6197401f82fd021a002408b878706f201b435481fd004e39ec32e803f05fa079419d850f0d561b9c748812909160f7452f815b146904a652a8a3514be1ec4512403f80120de41bb86a9022e07f43c3806d004e0cec35580f105ee04440a18f41036a023c11a848b007e28d208bc0ad100d042604b8f5880db009c03680af8a4e0cea036c06d0012045401386a9015e05ac08682fc815f002408a810900da08f43528673015e1a2409b816b05fa19ac0fb859a815f002408a806d004e0de435286a90ce604dc0b582fd0c7218642e882471d220772036c11502120024355837706f20504036813717e610bc2938d8b17ae0e5c04b8f59015d01b608a806c821b08e43204109841210c433382fc804f009c0a08009020b0ddc1b8814100120ddc04b88ad012e2d2c4ed8a17184a2602077c3d7005100c64cb81e0804f00c401380090d5214b471b40a3a1161b32013c0a30062009c0eb880680db04dc1c6403182820024354803103ca082407781fd065a01b41cb861d043103be0188209100d03ae4e58253113d01b65378c7b14cd00c601880eb05fa199c15f800901d60bf4036861d0cba050404b83970d520cb41c581ce81d705041cb80eb022a025c30e80ef0f0e289c29885cb1eb237fa077c0eb00120454078814106ee03bc1ee812909ca13242638e7915ae38cc56a40ef801203ac018888b08920c745358ebb14bd03ae004806d8d5207f4036403180121aa401880eb00121aa401881fd0c3a0ddc3c38141072e0454206832d14de29ac43c8a5f063a0a0480940eb9fca0bf2057c17302f900c60a08397012e3d64018806d980a201a018c0970c3a172c1b68dfc801300c4004825b00d9027e04f819080db01b40048031021a14b448d406d80da028e30e8141012e0e5c11f409f812602a40ba406d8012009c018854301de04340c58b63029201cc40340278d6207f2004c03100da00240138201057a2ebc7878240804f002404f80a3004e14bc19d40a387e2156a013c03102820e5c057809f0012009c13280a3034e025c7958b3b01d60f741e583c907da3dbc0828b450b0e16942d485b91bda367468785f904de2292082c39705bd03ae0188141015e002404f8097020a2cec1cb80a3004e09940d383bd01d607e431e9125047208cc1e882671ac62d12075c3971676276c56880eb07c6079a075c9eb127a21f46128a9c814700c4004809f0282025c0828f59067639ec287865d03be0bea04fc03100120764010880681372f7c02dcbeb167d00260578141013e028c00483ed065a0c740b64009815e027c12780a30282045c10f800901362ce2004c141015e027c01880270212093c1cb82cb022e028c0f5821f012e172c00480eb084a0a240f2815d17022d3c5a0400988da155c02d8def1c02379c6d08b310b721d446158b1115e62c940048e0c80b7074402d860708b9087e12783971c0a0c9c2ab8e0284332ce404d8db283d70c740a0816d872e36ca08bc0310c22027c12780a30282025c7ac89d3139a27fc2c389bb0cfa07ac2638e7f0486193a084c2010431028e0578031034e02bc04f81d70062201c2cb85491c6203ac1e48484813f009c0a0839701460f241ea8fef045e087c08b809f04020a24111409f804e028c1e483d51fde))))) (q (q (q (ReplayFast.packedGroup 6 0x53e00a81328223001c0888097026503be102841f0cde07f4356848301de07e42048c930cb23234236826902d231a40a74169802a025c1a58227046605d20a7c20504f21c3c71c81f5144e14c42ab81d682671e5c46a8a331c7a267a089c199033e3502077c6ad09060a2a050d0c90d59026674f818a80f301e43ba4069817e3b5a033c06900ce0d6c1638caf1ab201cc5378d5d0c520c1c6af406980ce0d6c034809901de32fa04cc06906b60b1c0398a6f01320eb40b4409986b60b1404c84a902d206cc84c40999b7e37143148dc680d301a4033835b02ee0b1c1cf8419078a0c1c09990dd01421d543ab85371d7a02640898eb90332065c0a78cbc82671064099823304720cd46b48d870dc23782099cccb0b723322050c1b3058e0d6c0348307078a1064033817705720e7c86e87550eae14dc75e80990142044c75c8197029e04cc656414f8ad601cc119823914de07340a7813d1a7d044e6618dd5046608e46c08bff1ac9028604c830301423ae46618dd504660a746c040a1860602840cb821d022601cc1198a6f1b1236040a7c56b0c5208a2089ccad065632da077c22f06b60dd415c82c509522e540d981ad03620ed40a881130d4e0ecc637905a80d301a4117835b1b7a12a4116406980ce08bc0a7839f02ee026438c85b30e2a3d7c1ad82b91982372403980690466031c24884bb1b9e35fc23685bd020e10740778ba1077a103a0a7c067045e0d6c0bb82c5058e0e7c11a8d37198237240cb80730466031c0df8a6f1b9e35fc38a8629029e37443b98dae846b019c117835b1982372409e856b1b95019e1ad823500ce1b6429b839f02ee08f47948098847b0d6c1178d57047a090412184ad1729090e1ad8d5e84830d6c11e8235048235542548b948483019c3698ef106b60f145b28d5c826704cc3af8017003908fe31484bc847b0174117835b06ea05dc15c82c5073e02c40c981b3035a06c41da815102260ecc049912518de08d403386d90a6e06fc6a9839f00ce1b6429b81bf0da63bc47ca82c7047a34b42f18d2f1a561d0c86e8ec51a6108f61cf80670db214dc0df86d302ae3c6c7ca8d551aae3504104845707122dda11ac0bf01863562117c35b094a08b65ca81b302d305a42ab41c3996e32bc6608cc71986070c65d807b0336031c14a871e845334f409e8dd8844712b42bf42218d2219e4521421f80fe08660f282139c2e1a42108c683155d07261b081c8807f1e2c01f420d818e13040e382a50749082603d8497161d00262a3903d170a1354004414b86d6052c34a42079832240a101c823088108061fd802083fb197c64941fb8c0e08a20e8c1d10bf907e63378e2483ef11d471a81a283df123c23786ce83d73c6c7788507093a22d461b414194be050451241e78aae187418e83431bbd023e29f85230736265c1fb838e8097023c00b804b05e503ae0758cf70d4a1d220f1c77320f226f20f0cfb316523c2412441df9696424c81c8b4483bb19e447641db8d0a0e2c5f08c050d421644336822518061bf41e485f283b3388c86641d78c3a0f7a0e8c449090906be03980070d0e08940d7911902020ccc5ca84291fae084422041cf90f207b446b41a18d4e06820e4c527086906d62938e76835f1a1c11282ab20361da408041a7816218920bec60900cd05d666486bd1a1505ce1ba835b077505b61fc883c80ff04a403f8097008a3e3c576412d88020ec203fc00700fe04b45458e27150104b603f812d0a7e025c022816d0d2a0dac5ed8c1882db01147c788da825b001c03f8097008a0dac096816d183203e4348867914e505b646c8d9f11b504b63ed88131f56306203fc007025a025c03f804506d630641ee80f102da1a4434a86790a1e0ec41c8853f0cd22b9c7bc882f0f1e3c5a0b6c04506d60f8c838412d812e01146e6869080ff01fc04b80451dba1a42056c587205901fe0568129188e005409680ad02ea01fc15c840b02f901fe0b9816d015a001c1ad817d081640a41508b29044a069c5d5885d00fe1fc20d3c9050aa623f20bec0ad093604b20baca8b0a2a2a020b9c12d02e614546218af282e702b46218b2482db0b04056812d02da0b1c0ba851506b62f344378bab03da24c40b9836282eb192444d416d858e001c20588d6825b1a5402285ef1e7a4182056c12d20a604a40b686fb015905b6096837320a61bec022816d132a1a520b9c2c721dd04b60968129042603661ad86b900e614ac06c416d8c92306444480f90fad01fe0f6807f19f1053e184814e815f0d84057416b89a616ba0b3c39901620e5c1128625049a08cc75a8158803b0d6c00e415d818e27a20a7c29b0b7d052e2878b9e815b211447f8045157a0b0c056414187c628d209bc2930da104a6602801520e5045e3ac814a82230d2c6ec410180e6444a077c5470b3d03ae1a38c0c81b3053c05186ab0af902b607c82e8813f3f14466409b802a1a52044c101022200a2037c04b03f501b6443888f0a222262032c94b00ca2562035c06b12b219f44bb406b8cfe1a0457840658a22259a01fc83b103e144441640278a9a14e2004c191013e062a003c00702820d5412f803e800f001c1ab8787004e19cc01f82db0d0a002408a8a2b00ca040478f83650d42050c19f825700d90026003803f0d0a0d5c6538e7c800f00240358007007e08341a080d9004e) (ReplayFast.packedGroup 6 0x11c467d4003847e01cc001402b9de23c6c20d80110249000e6c08d51000636140158d7b002632dc03480db19f602940a881b102e9036e0638001062a02ae236847f1afe123c39d4069996e36046a880031b0a00ac6bd8177014a01a467d40a5818e00b43bb86d51f02020c5bf846d026501a60bb8cb70026360c6c081851a86065439b40038026360c6c0806902ee000c6998135196e35440cd8736800701a40bb8d810026360c0d284fd015632dc0528f1b024a35440018322815701a40bb8d81005635ec11f84391afa09346a840a5818626c2034c013047e2eec0158d7b027e037411a4061818e05f2015c0131b0636042ab8d850aca124c6a8802b1a6604d465b90ff0e661b740bb85b3048e1b3a015c4930aca13f401580c70a9e16d43b38719097601a41d1405d80ba0542009cd81047e000428781430272354465b8d3300c235f421b8d7b1b0e43fc36d8f950e7a02946c2804f1a8601dc0098d770c5e02ac3648cfb1af201240db87731b11029687f86dd0b661b6429b80c70ad2124c1d186cf00d305dc123404f895206b42ac4013a1fe1b5427c86d31e3600cc6be8197018e307460f807701b6171c22b868100d2004c30b8495091e36246bf87c707a2029425781cb0052013c0858d61048e312a052c3c30a1101a687f86d31e36115c36e85b30db214dc0198197000202940348d79041a15a46c28209895202ea034c001070e1954157817702f633ec13e8e9880c3354409c8d33032e050c65b8d81018e124403085070a06361412880510412350c03b82570dc61c2c587801f1aee01a467d817b21ce2dfc29c401f8002007c1488d890ee635e2034c143196e354409c8d33032e360406380610a0e361412880510412350c03b849104ae2c3c122904f0da63c6c22b82a1032e3a440bb881500d1095e76a8cb68413361c65b855d035a35fc76a849100021d9410480b3095a36240678079052611b42388d731aee2e1c67d425182861064220823e849f22a4390424d818e15a40f587110745091e000846d08ea090e18a8cfa848311d46c0423f8aae0d0c6c2423d9df61abc2568bc5213d08d6003911e8467014437880df126e0f2420782330a92061436b9108846701443788007146d08be27e87311b09089e87f86dd0b6607bc0e2413f827e360c6c082271aa215ac52a40c18eee1b742d980c109f636146a8823108e23f646bf40c18eee1b642a580c10a3235fc116c56504533f646c24227827e39ac09f8985021e361c09f8d8100020fe427584ef07de42bc21c8cfb196e02f43bb86dd0b66089c86c8c7f1afe362423880ce844f32dc3bb86d90a9609ac6c184d9183a307c17080a31b0a159404b851c843b15ac6a8413f8a4a0874236813e843b36042768d7b09b2050c65b803321fe1b5427c87a507d235f41e081c5861635fa0a7c143196d04fe2768d7b1b0213640a78d7d02860c2c65b8d7f006643fc23783c1027d053e2768d7b1b02136400083bf021e050c18a8cb719f600cc87f8475027f302c36a40c198221dda037c06f048902d605e8ffb010502ae23a86e3029d02a623a8500810f362409f8d7e8003000406040378336124c831885e800341046c28d511b0215a424980b500ea000425d87630ec21d9c7c08537015207140418037005a004c6b08cb7047235dc1518086815302ac68d8d51015205d2055cd81208236146a88569092602d401a817f043a35ec0559015010502ae6c080ab08da11c42318d7e843b11d480a872e83f306640cb8d7901ce34ca0fbd04f196d06fe2478d7e800300046c0846d08e211d46bf8c3d1af505c627f815d826a34ca099cc3d1afd032e0658d808183030467d40cf892a08fa000c0011b0202166c285691aa100066c280011afa030467d8d5100ea360424980b5033602140ae8b0f02e232dc06780cb1aed02160998d81092606fc65b80cf1aee0a346b981f90eca1d8c7af8c2b1f0202146bf83c508e23a5c18f85071a863aac69940859b0207dc0428ef71ac107de236847508ca0f2c6bd41bf9b02124c05a80ab02e21d9425d846d08e211d46bf84631af504ce6c08493016a36240df8d77019e32dc099819f9afe11c40cf84ba826736240df8d77019e32dc6a88d81026607dc0cf86ca83ef06fc6bb80cf196e360424980b5015618340fb8d7b02e21d940fec4bb08da118a099cd5100ea360400986d3026506fe03a8d81052618b40ae8d50819718bc6c340c1819a032c12340019b0a00040608e5b1afd067e3b281719f2a1dda060cd810926067c3b287631f2a30ac7c080c11aee0334067813319f503066c082911af2030467d81711af61ddc5ba8cb682e33134397853502ee05c46a140c18196030465b419f9b0202d425d847119f603340df8d76800336046c28493033e33ec06580cd1aee06fc65b8d511b0202d43b287611f2a004c000805e83f306fc6c041d788da11c40e6ce2f1afd067e0cf8d50837f44dc6c3419f80ea36046c284930026360405a86d30ec212ec23a84711af635fc18584391f4a32da0c7c13d1a6505d60bb817b1506350a0b4cc451a85053e35e808504d209b46b08e5d1ae504ce3bb8cb682231f440c740ef9c82008204dc2051c7203bc649865904f2001c63481110a1e026c0994111840a09e471c8007029e081413c8e390e1e044400381331a0e1eea088c0070222)) (q (ReplayFast.packedGroup 6 0x34cc6a88d4302f20e8a016c5631b02000c68d8d7b005a00dc0c98039196e43fc06186d90a6e010c2498d85035a35446a181790381010e6c38d81196e43fc36e85b30ac61b3c89b846d08ea35dc0378cfa8073064c6bd85631b02000c68d843b061635fc03d848f08de354409e80c70eb634cc67d8b7d02ee0e8c38f87130e3230ac2d9845b097e182c313812b1b1100de0168d7b0ac636046a8803708760c2c0c78d7b1b0235fc237848f00f6031c2b180031a3600040cb875b19f62df40bb83a30e3e1c4c38c8c2b0b6602cc22d84bf0956182c6c44037996e00cc0248d7e806743fc30481ee805b000c68d8d7b1b02360c0168d3301aa35442bd819709520c840bc8d43004706b42b04013888e089a001c003006e004c6be80231a6600b62bd81b11d19008e6c08033196e00b40098d7d004635ec60e8c1f01fe12543e38d88806700b403980131afa000c01b857b09521d72016c11f002635f401180370072000c60e8c1f005a32dc0218007023a14fc1c7865b0cd215ec254807306d100b601b805c80572e446c440258066415a009c023006e360c01c80030ac6004c26c853f071e038c0128d3309fe437c3b78f1b03d6171c0b48d84804b000c009802309b235ec01c8563000238fc6a88d43026a32dc01980bf00be1b5436c84f90a6e1e942e4846d0485004e01c802519f600ac0098d32805700e400180371b06008c6bd84ff148636041278d4301be31142c040259b0200dc6c180231af600e400185630922091c05e80ff097632dc3b281351ebe3a8c6994023806e000c01280231afa00b46bf847d0af5008e00180250a8213bc355805100720f240118415223e00ac848402d807200040128a2f19f6000c01b8d830ac6125c1e2802d196e04d469984ff1aa2106c0cb80b902a21d5460b817b1c9e14dc6a1812705762a0c1c381ab1af100b624b8039000200945178cfb0eee1b742d980691b0100960128d808057266408e4025805a35f401b8d830072000424880250eca1d847ca80b71afe030467d8777196e04d46998d5109fe065c01540c188fe0c52012c02d1afa009406080370922000c2b180d3196e030c25d846d088a1162069c02d1afa009406080371b063544118846d00e61162060c039000e1e22034c0030ac6030c0698069097502de01b8d830072000c2b18f5f1f2a3a5c0b88cb70eee354406d8cfa804b00dc01c8001018200941e5816b1afe42bc67d8471016e037465b40c189b235f406e8cb70186057406180371b061244001856301a612ec67d846d0181037626c8d7d006e360c24880030ac605c4521851907f21dbc6c38ef11d2e10846bf8821066900b601b8d83079200b465b8439026a34cc1178a42805b36040168cfb0046075c05bc7770dba16cc36c8537016e00e400185630976124c6c28c45021e350a016cd81005a32dc061817d01a500b601c83c900a2008c0008315006e000c60e8c1f087208d42bd90db062e13ac8558b8916b6201a011c3c900a200dc01c80030ac60004011802d19f63a6418a8d8101560bfc2bd84130e1e42aa069c0391b02000418a80030ac6030c09940ab887232dc06180aa805b037c6a183c90006158c0698439196e361c6c0802d02f63542069c0dd1a66037c6a1819d01a600dc6c180030ac608bc0928f3b0e2a043e2e48d50806f000c09f8037021e050c6bd84ed079211642a086ec82873604087813f028632dc07f848f038900de001800100720c542a0813f006e147c27685d2806f000c0008039062a150409f8037090a0126295830a806f00dc024813f079210dc5bc9054806f000c00080391d32050c65b8c1d183e3a4413f814f1aee35cc6c28cb11b0200dc6a8413f8006050c65b85631afa043c6c08491018603fc6bd84ed027e11b425d815d84ae1d920a7c5750aee0a0a09fc0ff1af6030c01c80030ac60004857845919f60f2c0cf410f8a56000a07fc0390006158c12390ff0c121b3a01cc0030ac605dc01c8cfb030a35446a1819501fe35ec6c080c703821c547ca90ff196e043c0a18d82821f000c01c8cfb021e03fc6bd8d811aa206146a181950ac605dc06381c10e2a3e5487f8cb70e3216cc7af813f1afa05c4390413f827e38bc25d846f1afd04fe24781cc821f03fc6c0803919f635440c28d43032a000c2b18177018e070438c85b308da043c6c187910462396c6be410f81fe35ec6c0803919f635440c28d43032a000c2b18177018e070438a8f9521fe053a07fc03919f635440c28d43032a05dc00185631b02031c0e087151f2a07dc6c080ff1afa12446a880030ac605dc063814302ba360a07fc03919f6012400183c9027e32dc0a184390af642ac08780ff0dae1bc209fc03919f635440c28d43032a000c2b181771b02031c833413388da11fc0df84ba814b02dc3bb80a50db2361429b86fe807304cc01c8d7b02ee000c65b85631b02361c016c02d016e042c3bb846d08e21b746bf85b308c620842468d890c521302099cd511b02000c01c8d7b0266050c6c1807d0a8605dc2b185830d52063409f8d7d092205760ae8151832e0e8c27f802b0e2104fe21c810f046500e601c81338172354201cc1331a6605dc1208039021604d465b4133800600e40bb85630482020c372853707463542085c777016e1de2009c0dd000e4482001cd810006004c10e8d8280d3) (q (ReplayFast.packedGroup 6 0x33ec0098041010636140278d431b06000c68d8001012211fc8768d811af6159426f80870a3a1a2c0168085007d021e0018d1b01ae1dc437c80850e39012603a8cfb002601040418d851b06000c68d80011afa13ec024809108da11fc6c08d7b0e4244046134049810636146c18d7d09f6000c68d804f1a86035c03a8cfb02ee01246bd847f1b0215946c38821066a17842bd8ae28027020c6c2844900263602041c0031a36013c6a18083010b05e46a8408380ea33ec7f8847f1af602066a880031a36360c0278d4301ae06541908d80809f01d467d804f1b0a35442528bf51af636046c1808108da39240018d1b09be00f41de83d107d235f43a58765046102060278ff11b09013e6c08d830006346c2b280811aa2066c06381c10e2a3cec7808d330352031c2b2819b03821c642d987150d321c4422480010d96013c059408180ea33ec2248d81002601046c185650926000c68d800102ee1fec236847f1af600f426f808109761d947af874b0d321c141f4851d1afa0ef404b84a304aa297408d40819b02031c6a84013996e030c00940758006346c037c05d1aa101a60018d1b00bb05fc008403589523962009cd831afe000c68d8cb7005e36042b2849300be447436986d91de2152c02780351af61c140098d7c809f3bc42b28d7f0946129c6be8d8909f618a424f85c50d22146a01acd831b02159465b84930006346c017805f0dba16cc0fe4011809e32dc00880031a36360401a810b08da11c46bf83cb1fb2361402e8d50809f013c0378d811b0e08e46bb862f00e629ba027c0031a36013c06a8d3301ae350c0d4806f1b0200046b0824500d209a41388d77059a0e7c0398d870006346c09e8d831aa215ac53787530c5211c404340699b0e09146b080031a36013c06a8d33001e01bc6c080bd006a020437186970d3207c40f980f500e604f46c18a6f0bde087428e404f8022000c68d8035009e01a41e58075196e042c3bb846d0daa1be407e84d9010609140298445081d020e0018d1b006a01a403a80b9196d01d60088069018201d42368d7d0022013c6c180690796020c27d822881073604027806900220f2c03a846d0106361c042862908ca3622042cd811afa12440278d83017a13043b28699002a146a041c46d045a360a03acd811afa013c6c180bd0006346c01a80830dd216cc1188d5080d3013c6c080bd0006346c01a8d7f08e2020c371865101fa00440018d1b006a36046c18d7f08e2042c65b804709b202f404186e90b66123c03e84bb0aca14446c288611afa0f2421c90ab081e10d45d98c94809f360405e80031a3600d40278cb700d235fc8048b7e80d3013c65b850f1b0202f40018d1b006a01f450a86d30daa055c37c80fd1aa236040018d1b00220f7402e80a51b0a158c2ae8c0f0e06350a027c50f00220f746c080bd0006346c023843d1aa204f4699804f1afa01a46bf83cb00ea065c01a875b1f7e11b4619407580de360405e85630ad23614252855d1a8601d42598a6e80eb000c68d80350002020c0b180bb1af101a605e803508e2020c3a086e31e761b0c28184e0809f00446a8813d1a66065c6c080031a3631bc6c280690ad235fc238875a802336046bd872f0dbe179c37186510ef632dc23a80031a3600d403e80111b0602a407d80751afa10ec016830b148635fc2438c4d143620042a68187009e361203ac72f0dc61d2c7af86df08ea01d404283bf03460fac22f80b583d231ea054c0031a3603540c740118e5e1b8c32880bd09be1c7400880a880df360405e80031a3600d40378d83016a35ec26f872f01521b8c00880d0816b189c6c080031a3600d405b8d7f08e2123c05a40b7816e01bc6c18d811aa215ac0528cb7018310e418540b98e6a042a05bc06f1b06189c6c080031a3600d46be8491016a11c46bf83cb1aa212440018d1b006a02d42388d7f08da02f42b5872b0ece14dc0e0819b0451021624880b880df01bc3138d81017a000c68d8035016e35f421d830b1afe11c424780830dd216cc25f85631b02155c04240b78c4e36040018d1b006a124405b8d7b017311d405a40b79b02124431380031a3600d405b8d7f08e202d205bc06f087a011c1e58d810922189c0018d1b006a02d42368f5b082101be3138d810006346c01a8cb70ef635ec3bb810b0dba11b423885b31afe01bc61e8d8480df1b2c6a84069886e0c2a02ec0031a3605fc2b480a480a303144e040498e0a3fa438e4037805a35f46c38a43006e00e46c284ad066a1784533403989f6141c0c78d82806f36042488d87000200dc31386291b1204ac0594037806e0f2c1e785631b0229bc35a8039081a11b42a081890972122415e8b8f0ece3ecc6a881930a6e05dc06381c08073190411c8430806f361c02385631b02104c207859d08da00dc01c84b900871d9434d80150be900e60238d8700023604314862f1b1235dc11c80b316f2069a01bc047081e361c6c0803714de18a43178d891aee08e45bc861c806f150435a82230c7100b66c0802d079200dc21c8fad1d1636246c38b57002a18a45a64037805a0f242b18d810006346c65b802f018600dc72980b1091a361c5fc8038806f360465b80c30006346c0178563000210dc02f8d870db21b7429b85b3006e00e424680b28073000426086290d7e362201bc5630af6000c68d81b1035a) (ReplayFast.packedGroup 6 0x4477d823d095a004c31240118d6a008c010820101de00441ca4023805a301435a8033004600ac0254033805a1ad47aa8c050a821224252909e805b3d5435a80a71c8500ae35a809a804b13845684023819a430200fc1bd0a1615ca009c5911cc621ec33a40118c8208e47318fff07aa080a006c54906f6023408887c280071a0c5f08c05071619d402987248003354400080110336360403480c70ad233ec0158d7b001a11b4857817703821c54001806919f600ac6bd8001001a11b40268093003e0f24208870f20a900360088d81002635fc006806919f600ac6bd801f002236042b480c7002635fc24c819b005a34cc012800307a6362414982991aee35cc01b8c2f0c4e05dc25f90230381000e6be80131afe0f147ca8f5f1b02031c0018d1b0d3e008c7ae8cb6804b00446c08569018e066c0018d1b0e2a00940e0402d80d233ec0158d7b002236042b480c7033600cc6bb80350c4e00dc6c4802d1e761c540e081c702ee30bc32a83a4805b000c68d80d5005635ec00f802d002100de0348cfb005635ec0268001183a307c14f82991af235cc5c3827d09060eac16640358006346c06a802b1af600446c08569018e004c6bf8499033612fc3b287671e7614dc0918f01186e071c1818d831afa0e7c1c3887b1d5a35e2019c0031a3603540158d7b003e00446c08569018e004c6bf8499033601ec09b8d89019612fc3b28f3b005b30dc1e98d7c8057007c0348cfb002236042b480131afe12640cd80031a360f042378033196e001c01e83dd018e12ec3b287670e9614dc1f481c101f205dc5be88cc803f00446c08569018e004c6bf84990006346c0158d7d003e35ec01e83c108de00cc25d8cb70eca10ec3a58c071b05007e0158d7d00d233ec0088d810ad2066c0018d1b000210e465b801f015642ca015c06919f600446c08569018e066c0098d7f00020f1401a8d7b005a360c27d869f0eaa3d7c29b876500561ca201ac0131afe0f140088d810ad2031c24c846f006612ec65b876500463d7c34f402d80d233ec0088d810ad2031c0cd8001087a095c38a876500560702011c0390021007e01790571f2e31f2008c0131afe00442478d808023007c6c480111b0a000c0008b910362053200fc01f00d233ea00fc0231af6007c6bc829f0022360c6c08199002635fc03d8001018e15ac878871f0b6600ae0bb8133215d00960bb81791c7e350a011c0111b06007c6bc8023018e3602011c0131afe01ec0cc829f004632dc1e080031a36137c01e8b0f1dce2244328874b1eee1c441f4846d08e633ec02087fb020e05dc13480510e3a35dc0078b87074235ca011c0bf1d42009200fc0111b0636040008d850ee6362400f8d7d002635fc1e28d870c522d947af87650e55007e00082088023000c68d8d85005a32dc01780bf00be1b742d986d302ae3c6c7ca802b002635fc0118d7d092e01ec6c0806919f601340088d3301aa065c0918617003e06b40d98d431af20e2412e40119b0a00ac0348cfb009a36040088a43004635f40098d7f092e0f140018d1b005a32dc01780bf00be1b4c778841d0cfa1b742d98f950a1e01ec60e8c1f0362007c0ca81f90332350c6bc80e516c60cbc37780290396133422f401f802635fc24b83c51de2107403d80010c2e007c0598d77095a362403c860d1ae6012425e402d805600442ab8523006d00ae2ab8d7b002635fc0118d7d092e000c68d85631b02031c2378033097632dc3b187671f0214dc6098cfb16fa05dc09e83a31a650046015852b002100ae0098d7f004635f41e284970006346c000843d1b0232dc6c380c7005e017c12b86d30e163bc478d841d066a1dcc6bc819902762e440d681b11a8634cc06b817904ba0abc70881228023008c6bd80131afe360423780c71afa361c22080111a8606b401585050eca3d7c0d18fbb066900ae0008629005500460098d7f1b0211bc06380031a3600f41e2849700f6000406b8179002233ec01a86c1019e00b46bb8d891ac21dcc2eb8d790e8e1e5422f8d73039609f4130403582f2065406b846f007a0f1403d87650ec63d7c328874b09e23bf474b81a301f60fac16a858b02ca132c707402d802635fc36082391aed008e01685568027000c68d8d510026017467d401380ea36046a880351b0a15a424980231afa031c2368013061612ec21d8061196d00d601180351af9008e6a880751b0211b40018d1b007e35ec0118d4300ee035c0ca81790102020c027806f000202cc0d98d790caa0a446bb827d00b60982041c0031a3635440118d4302f2065406b8077009e01bc03a8d8108da00fc6bd8001179e020405981b31af2098c32a408189220efc063803d0c2e2c3c7838eeb0dee1d1c7af80fb07d602d40d1402380de008c027c0751b0200fc6bd84911aa2031c2368d850ad212ec3b280611ebe013c65b406f80ea36042488d51018e11b40018d1b094a3614037819b0ad2070425d817702f21d846a181eb1c7e34ca03acd510006346c0008d81018e119c05884a51b0a01bc0cd8569038205dc0bc80911a86005c0b7406f807e35ec00987151f2a43fc65b806f013a35f2037c03f1af61c547ca90ff196e3d7c6c2804f80721c82024c46d170d00fe0018d1b007e01bc67d403f88fe3e4a009c07519f601240098d7b08fe38ba009c01302ee0202009c04900ea)))) (q (q (ReplayFast.packedGroup 6 0x42878a43068637740e9856d003e14ec31784b10f9e0e92014c0410021006600c801b800e00fc00d8a6f0422004200dc8d712620b44175801111ae006c40880290056297c4988993039d00a646b801114aa006c408802b14be24c4168803f144a12cc1758ba9039e03c40148141081a0d846db402986f60d0c014402b92620b447698010803724c4168803f1a2e072451a401194ce002e00d89310cfe002c535858d000e235c01f8c41098a1ee451a84c71485002e408801b126200ac52f800b14de00fc00388d71b2202bc51a400b94d6002c2db85e91c66314c0fd8bdd00220f743558449090a2892015c03314d600fc01a8a6f0b6e0c7430e801b126219fc408858d05a22ea42ff864f1a2e03c412584c5146a2f7402a860f0892289452a836109660c4200dc303003629ac2c6800b0b6e00fc7928a6f00560c7471981fb00220f7435581d11449002e01f8043006a29bc00588790552006414389308087297c01f803310f2011c79280428067001c46b400b93ce00cc00588d68067279c43c8045007e011c52f801b00662f0a023c02b0159011601f86b31d09010e782893080231624008404198c200fe0108a70807b3ea40f28cb5180a2d1201cc9cb03da230a01bc06702e500d6792861f000e1abc63486590862079446b86eb126100ce32c8f30805b00b42574031805a3b9a017c5911cc616447728687180a1e040ac83f1080629745b585910cde10dc2f980e901c1005600a8b190062257c017800711ea00cc80583610cb638dc3538f71085d00be00388f5002a2c64018895f05a22924556802f0a522c4456f84c717922c52017c015163229245568b0715be2d4c078802e806700548028b18806300548038b18802b00543c1402f86c214bc0398152801b03c40064021802a008434a402d8f9201dc03d853d09961f12015c5e914dd008604b802b0042005404a802d0252079410988f1022a085c0ff8030805b00ac010850f002a2be45768beb174a0f740f28b59174e03c460c88f080570254003802b002a056c4ca82c315522fac26f8c188057001c01589948043060404b8007002a00b40788207005e00b40788007002a00cc5d281e50d2230640108c82806700cc01680f1000e00543488c1903b900ce01680f1000e005409481e50066084c47840338a2a0bc447e402f805a03c400380151832027a015c015005500b60038015005e00b428a8a430f3601fc0f280330426240c5d288ec8067005434882131606320a016c02f000e005447e821f0a1e00540a390ed00aa16641ee802c805f0d2c0038015005e04a441481e50426027a017c50f005e0dec5c28015006602540a58ae88067098c1ee801517d600cc28a8a5f111a26d456a83f904a63e4c5dc8a7c80670254570402f8a1e24340ec8547031500b65f58a5e8057086409440298a8e15b42878191170a01f41714025868e06ba011cfc302f23fb2010c34b0201006e52f893100330064792834d03b60d3c0f3401994e20114110401399120f747d182f080233aec318846f0b4900164c381828007008c01980130a461964731800307ba14b4287834b012e0084003801b10a5000e00986591cc6004401985230046397c7e589d90862197432b89b30a5a00b4001866f00322dac0108007040a098408281e118be2dc40a4812f1c7e1d2419880b3141e04c4000848d0536044c0e1800506a5006601985230026196473180970a5a2b741ee850f0049004e00880230066148c4d9852d005a19bc00c84311cc6397c009800b0052317c1ad8149058e24d40758c788027006400986b5186a1902009c019002200cc291802313b200b4009812102ce1432009c66f000600cc00880230a4626cc00c802d1cc6397c00384310a5a00a462f81491c7e08147e5826113b207845b8859d0c4e19ac073802b0b9a04bc1948a0f0262041405981130caa123400981c3005e0d4a015c097006900a60118020803300cc2968023004200cc29180230b221614296850f005a00640148e3f0292001c1a5809715ba01ac01588d5188235d44a540198066051409c865f002219bc3338523004600643c6859106320ac40168003006e00546648dcf1bba37146dc8d3d0932141c3b54037806603c429180230a5a143c56e84e3146500a601985230022008c00c85950b2626cc29680290f46025c01b800711a900de519880f1b2224ba00ccf2d006614b40118021006614b40088053025201342c980230a4611640168019029238fc01aca0f10a500660298129004600cc29183dd0b0a14b428780030d6a15fc3558019069600ac00dc8d5191e28ca00cc01b0032083c0448ba3086100ce001857a805b008c00180110cde1ad40168431083e197c3338659008e1e3429f8578805b1ad4086402b905a1f7441983c70fdd008e00185808027348468f8d231a32010c36540038d6a000c74581891e8212b43128c05045608e411b81e30a56028a001c0030d6a004c01580210676275c1868237004500ae35a80130056069c745402b80220acc35a8f6d1e7a000c0038ff1180a2f8400981b303620484015802d06fa09ea016c759029900ae10580070476023c08b400380561ad431c84ad00221484001909e80571ad42ba80110c820af431c84ad1e7a001c3378533004206cc1be80a08047069c31d4013a08226f2008cc151eaa) (q (ReplayFast.packedGroup 5 0xa600380050052013c02989f71d12014402b4029800a001c02983dd00b600ac7d44005808201c400280291d120124028c3dd07c601b420f90f5008d00a60038028807701b40f6801c805300741ee8029005707940f6841f00d900a600882ea800b00a4020802b07ba0074003803b002e001400f403b800e23f402a80511e4e3274770806c80570f747338000805301040038017007600ac0148b5300b900ae00380171fda001c015403b800e005c01d802b1fd900ee77189c8800b03e4002400f8df23ddc7f68fa90076149416984d902ee243441480fd098a01b400781611c423c4c12c836e81070e141b3844d0a790206022804100562d4a03ec1e503da3014036402b80fa0102013c4c5004e0052014c02901f200aa033c0150a86019c040808300861a8c28880448107151c02040818a920122033c54300cd01fe0f6807080df005c0f6806e807f05b401f4063868a0004039806300d101e600b801d03da01e203dcbcb00f600dc003807d802e03e400f407b8df6010201bc6b90a8615fc35c803680f3006c00e8273008d01de021854d00890026501800880eb39dc3664071800e005a016c2d305a200b2037c2eb002d00360068016800b06ec0024021804243f2036c0211675004601080108073008401c403d804200f2035c021168901a601081de80cf00840fa40658042172a030c02103a9017e01087fc80bb00844dc405b8042262a02bc02113d50156010883a80a70084462405180422262027c02110cd01360108a16809700845a6404980422a82023c02113b501160108afe80870084596404180422b4201ac021134d00ce0108862805b008448b402b804226b2014c0210fed007e0108852803700845a540138042001c00b82b9003a004c59d81ed00362b4400f9065193a214a00fc01b0a56000200ec0211159004e01082c715a200742e58591000e004c00b401b80420b1c5688007002e172c00d85910026007601082c70b9618147da8007002e0ae407880f910a6301410582390039006e010800705720b1c00b8ad10b96006c07880f910a60d6c00081af0015006e0108b3b0572322c000806d03da0d6c0d782ef05a2019200bc021120d002e039835b0292007404580170015006606c800080130de408c842d01da40f40048057019201c2006cfa91fda07940064011920e0b4c4ed400b98f20682000c03f0b9e006c00081b5007d000600d80070032297c008801f11fa291455b8303001600fc1a68225086a000428781d3181e2e6410d83e707c203d40168722803f004400d803f003e3c74537401f8036001c46b802913ce00540088303007e0d3411284352236) (ReplayFast.packedGroup 4 0x13200ec7f30005006600e807f00d9004e00186fb000201140018015008e010c5de88bb003d003629284d3132e040c096400b807e000e038800b003e0114020800301f22d4c021400380060dcc173800300f600641788013001a189c0198039100a019403140198032000a009c2d300260bb4005800300f60082009c00b05ce0202005c04721ea002c00182b906ea0a14125872706de0dfc0aa837500b21a9c04c400b800600dc0208043004a002c00985911e5e398c1ee8e610089004e00686270051002e012800b03ca006c1ca800d0c4e000c1ba835b00e6092415082c5002618d4030802b05a642fc5cb815506fe06845f1402b939212cc01a400b804a0034313800306b6002c017802980ca01a2012c03b000200340368c7b00d6000c012800b805a2f4c005400d80963cf4001c003008201c400f8e3d008d001615681b90751000e001800500820124023804d001a007400d82a9000e005c03c803d00d900360238007002e3fb4078837b00ce062c0aa801b1f9a0052002c007008e003400d8007008e000c00e8253002e0014026807d1c15001600d8cb500d5000e0258003000a01040228e610a22010a001c041000e005c001806d000a011c76f8fed1f52007c07881e503da007410a87d118410016003800500a6016c014805f1fd9))) (q (ReplayFast.packedGroup 3 0x2c02480210096001c023801700220bb47d4801d004603dc07981e9098a00541c18005010639ca004c0150006000400580090086001c0088017008e01b402482ed1f5203c400c910f16ce0dec33083dd04f6006c23b804a8013003400980090212011c0108383070a002c0248003008a00045d88be5002a009c00b800f0ae2112c25a8030801b004c0048109008e00841c18385001601240018045000206f45d88be5002a009c00b800f089600c2004c02100da011c00580490ac6000c2a38045000214945d88009002a009c0068017002201dc3968e710896072c1d283a70e4e01bc0af85668047008c1d340218026) (q (ReplayFast.packedGroup 1 0xe1b08002800b000c2978fa700e6188c05880748007000c002911100010016004801f000a010c0238045177a0052002c00100061774004801f00da) (ReplayFast.packedGroup 0 0x180050001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38217 : (runProg 6 (evenMask 217) (s38217,get4 s38217 0) p38217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h76 h80 h84 h87 h93 h104 h107 h109 h116 h117 h118 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s38217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4991 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),(R Z5625 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1753,(R Z6348 u80 80),Z1753,Z1753⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7794 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,(R Z5268 u107 107),Z268,Z268⟩,⟨Z1114,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1114,Z1114⟩,⟨Z1959,Z6632,Z1959,Z1959⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z469 76),(R (R Z5411 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1340,(R Z5817 u109 109),Z1340,Z1340⟩,⟨Z2200,(R Z6993 u28 28),Z2200,Z2200⟩,Z3427⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5508 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1554,Z6056,Z1554,Z1554⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z7592 u28 28) u104 104),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5020 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R Z5660 u36 36),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1790 u3 3) u36 36),Z6416,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z5302 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5752 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6717,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3195 126)⟩,⟨⟨Z509,(R (R Z5442 u63 63) u127 127),Z509,Z509⟩,⟨Z1375,(R (R Z5842 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2280,(R Z7134 u28 28),Z2280,Z2280⟩,Z3498⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5531 u36 36) u63 63) u93 93) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z6132 u28 28),Z1614,Z1614⟩,⟨Z2564,Z7657,Z2564,Z2564⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5044,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5678 u36 36) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6480,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R (R Z2930 u104 104) u116 116) u118 118)⟩,⟨⟨(R u7 Z340 7),(R Z5327 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z5780,Z1223,Z1223⟩,⟨(R Z2055 u36 36),(R Z6842 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3319⟩,⟨⟨(R u76 Z586 76),(R Z5464 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u84 Z1422 84),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2388 126),(R (R Z7297 u28 28) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3609⟩,⟨⟨(R Z780 u12 12),(R (R Z5563 u93 93) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),Z6208,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,(R Z7750 u28 28),Z2626,Z2626⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z5227 u93 93) u109 109),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5698 u36 36) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1898,(R (R Z6552 u28 28) u104 104),Z1898,Z1898⟩,(R u121 Z2959 121)⟩,⟨⟨(R u65 Z421 65),Z5375,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5796 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6891 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3373⟩,⟨⟨Z618,Z5488,Z618,Z618⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5992 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z7491 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3689⟩,⟨⟨(R u65 Z856 65),(R Z5593 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,(R Z6276 u104 104),Z1720,Z1720⟩,⟨(R Z2662 u116 116),(R (R Z7768 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4996 u36 36),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),Z5641,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,(R Z6364 u28 28),Z1757,Z1757⟩,⟨Z2828,Z7850,Z2828,Z2828⟩⟩,⟨⟨Z289,(R (R Z5276 u63 63) u127 127),Z289,Z289⟩,⟨(R Z1127 u118 118),Z5732,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6652,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z476,(R Z5418 u93 93),Z476,Z476⟩,⟨Z1358,(R Z5823 u109 109),Z1358,Z1358⟩,⟨(R Z2210 u171 171),(R Z6998 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3443⟩,⟨⟨(R Z700 u80 80),(R Z5518 u93 93),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1564,Z6076,Z1564,Z1564⟩,⟨(R u57 Z2512 57),(R Z7596 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3821⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5024 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z969 u87 87),(R Z5665 u36 36),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1797,(R Z6432 u104 104),Z1797,Z1797⟩,Z2884⟩,⟨⟨(R u71 Z320 71),Z5310,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1197,Z1197⟩,⟨(R u71 Z2021 71),(R Z6721 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z519 u3 3),(R Z5448 u36 36),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1381,Z5850,Z1381,Z1381⟩,⟨Z2285,Z7182,Z2285,Z2285⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6152 u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7687 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4374 u36 36) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5048,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R (R Z5686 u36 36) u63 63) u109 109) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1871,(R Z6496 u28 28),Z1871,Z1871⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z344 7),(R Z5353 u36 36),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),(R Z5784 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5470,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1427,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1427,Z1427⟩,⟨(R u126 Z2394 126),(R Z7358 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3633⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1689 65),(R Z6228 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R (R Z7754 u28 28) u104 104),Z2632,Z2632⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5246 u63 63) u127 127),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1076,(R (R Z5702 u36 36) u117 117),Z1076,Z1076⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z6568 u28 28),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5381 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R (R Z5803 u107 107) u117 117),Z1296,Z1296⟩,⟨Z2164,Z6895,Z2164,Z2164⟩,Z3380⟩,⟨⟨Z625,(R (R Z5493 u63 63) u127 127),Z625,Z625⟩,⟨Z1464,(R Z6012 u104 104),Z1464,Z1464⟩,⟨Z2463,(R (R Z7529 u28 28) u116 116),Z2463,Z2463⟩,Z3694⟩,⟨⟨Z873,Z5601,Z873,Z873⟩,⟨(R Z1734 u36 36),Z6292,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2667,(R Z7774 u116 116),Z2667,Z2667⟩,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5001 u36 36) u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R (R (R Z5649 u63 63) u117 117) u127 127),Z915,Z915⟩,⟨Z1761,(R Z6384 u104 104),Z1761,Z1761⟩,Z2848⟩,⟨⟨(R Z295 u69 69),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1137 7),Z5741,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z6672,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z480 76),(R Z5426 u93 93),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2243,(R Z7004 u104 104),Z2243,Z2243⟩,Z3469⟩,⟨⟨(R Z704 u80 80),(R (R Z5522 u36 36) u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1579 u63 63),Z6100,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2535 121),(R Z7646 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5031 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),(R Z5669 u36 36),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1815 u107 107),Z6448,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z331 71),Z5317,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),(R Z5770 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2038,(R (R Z6788 u80 80) u104 104),Z2038,Z2038⟩,(R u126 Z3302 126)⟩,⟨⟨Z531,(R (R (R Z5453 u36 36) u63 63) u127 127),Z531,Z531⟩,⟨Z1387,Z5855,Z1387,Z1387⟩,⟨(R Z2289 u107 107),(R Z7201 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3521⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1653 u80 80),(R Z6176 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7738 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5055 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,(R Z5690 u36 36),Z1030,Z1030⟩,⟨Z1879,(R Z6516 u104 104),Z1879,Z1879⟩,(R u121 Z2950 121)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5358 u36 36),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1239 57),(R (R Z5788 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2105,Z6882,Z2105,Z2105⟩,Z3328⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5474 u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u84 Z1431 84),Z5960,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2425 u63 63),(R (R Z7413 u28 28) u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3644⟩,⟨⟨(R u1 Z823 1),(R Z5578 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z6244,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z7758 u28 28),Z2652,Z2652⟩,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5251 u36 36),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1088,(R (R (R Z5707 u36 36) u63 63) u127 127),Z1088,Z1088⟩,⟨Z1928,(R Z6584 u104 104),Z1928,Z1928⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z440,(R (R (R Z5389 u63 63) u107 107) u127 127),Z440,Z440⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5809 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2183,(R Z6899 u116 116),Z2183,Z2183⟩,Z3386⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R Z5498 u63 63) u127 127),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u126 Z1539 126),Z6028,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7565,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3726⟩,⟨⟨(R Z885 u20 20),Z5610,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1741,(R Z6308 u80 80),Z1741,Z1741⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7780 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R (R Z4965 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5014,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z5654 u36 36) u107 107),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,Z2857⟩,⟨⟨(R u7 Z304 7),Z5296,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5745,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z6704 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3119 u116 116)⟩,⟨⟨Z485,(R (R (R Z5430 u63 63) u93 93) u127 127),Z485,Z485⟩,⟨Z1370,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1370,Z1370⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z7072 u28 28) u80 80),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R (R Z5526 u36 36) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6116,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5037,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),(R (R Z5674 u36 36) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1848,Z6464,Z1848,Z1848⟩,(R (R (R Z2925 u104 104) u116 116) u118 118)⟩,⟨⟨(R u7 Z336 7),Z5322,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5774,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2051 u36 36),Z6818,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z576 76),Z5458,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1391,(R (R Z5861 u63 63) u127 127),Z1391,Z1391⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7253 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3547⟩,⟨⟨Z772,(R (R Z5557 u93 93) u107 107),Z772,Z772⟩,⟨(R Z1657 u80 80),Z6192,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2619,(R (R Z7746 u28 28) u116 116),Z2619,Z2619⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5215,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z5694 u36 36) u117 117),Z1046,Z1046⟩,⟨Z1893,Z6532,Z1893,Z1893⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z396 1),Z5363,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6887,Z2136,Z2136⟩,Z3355⟩,⟨⟨Z606,(R Z5479 u107 107),Z606,Z606⟩,⟨(R u76 Z1436 76),Z5976,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3651⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z6260,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R (R Z7764 u28 28) u116 116),Z2658,Z2658⟩,Z4937⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5257 u36 36) u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5715,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6604,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3021 57)⟩,⟨⟨Z459,Z5398,Z459,Z459⟩,⟨Z1336,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1336,Z1336⟩,⟨Z2188,(R Z6957 u116 116),Z2188,Z2188⟩,Z3413⟩,⟨⟨Z653,(R (R Z5502 u63 63) u127 127),Z653,Z653⟩,⟨(R u126 Z1545 126),Z6040,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2501 u104 104),(R Z7588 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3756⟩,⟨⟨(R u84 Z894 84),(R Z5618 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1749,(R Z6328 u80 80),Z1749,Z1749⟩,⟨Z2735,(R Z7788 u104 104),Z2735,Z2735⟩,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4992 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,Z6352,Z1754,Z1754⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7795,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z269,Z5270,Z269,Z269⟩,⟨Z1119,(R Z5725 u109 109),Z1119,Z1119⟩,⟨Z1968,(R Z6636 u104 104),Z1968,Z1968⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1341,(R (R Z5819 u109 109) u117 117),Z1341,Z1341⟩,⟨Z2204,(R Z6995 u28 28),Z2204,Z2204⟩,Z3428⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5509 u36 36) u93 93),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1555,Z6060,Z1555,Z1555⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z7593 u28 28),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5021 u107 107) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R Z5661 u36 36),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1791 u3 3),Z6420,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨(R u7 Z315 7),(R (R Z5306 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1184,(R Z5756 u107 107),Z1184,Z1184⟩,⟨(R u71 Z2016 71),Z6718,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z5444 u36 36),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1377,Z5844,Z1377,Z1377⟩,⟨(R u76 Z2281 76),(R (R Z7135 u28 28) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3500⟩,⟨⟨(R u7 Z722 7),(R (R Z5534 u93 93) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6136,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2576,(R Z7658 u116 116),Z2576,Z2576⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5045,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1868 u116 116),Z6484,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z341 7),(R Z5338 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,Z5781,Z1224,Z1224⟩,⟨(R Z2056 u36 36),(R (R Z6843 u28 28) u104 104),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3320⟩,⟨⟨(R u76 Z587 76),Z5467,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1423 76),(R (R Z5867 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2390 126),(R Z7322 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3610⟩,⟨⟨(R Z781 u12 12),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u1 Z1668 1),Z6212,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2629,(R Z7751 u28 28),Z2629,Z2629⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z5233 u93 93),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5699 u36 36),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z6554 u28 28),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u65 Z422 65),Z5376,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5797 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6892,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3375⟩,⟨⟨Z620,Z5489,Z620,Z620⟩,⟨Z1458,Z5996,Z1458,Z1458⟩,⟨Z2454,Z7492,Z2454,Z2454⟩,Z3690⟩,⟨⟨Z859,(R Z5595 u36 36),Z859,Z859⟩,⟨Z1729,Z6280,Z1729,Z1729⟩,⟨(R Z2663 u116 116),Z7769,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4997 u36 36),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R Z5642 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1758,Z6368,Z1758,Z1758⟩,Z2829⟩,⟨⟨Z291,(R (R Z5277 u107 107) u109 109),Z291,Z291⟩,⟨(R Z1128 u118 118),(R (R Z5737 u63 63) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6656 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3071⟩,⟨⟨(R u76 Z477 76),(R (R Z5419 u36 36) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1359,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1359,Z1359⟩,⟨(R Z2212 u171 171),(R (R Z6999 u28 28) u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3445⟩,⟨⟨(R Z701 u80 80),(R Z5519 u93 93),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1574,Z6080,Z1574,Z1574⟩,⟨(R u57 Z2516 57),Z7597,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3823⟩⟩,⟨⟨⟨Z35,(R Z5026 u107 107),Z35,Z35⟩,⟨(R u84 Z997 84),(R Z5666 u36 36),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1803,Z6436,Z1803,Z1803⟩,Z2885⟩,⟨⟨(R u71 Z322 71),(R (R Z5311 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,(R Z5766 u109 109),Z1198,Z1198⟩,⟨(R u71 Z2022 71),Z6730,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z520 76),(R Z5449 u36 36),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1384,(R (R Z5851 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u76 Z2286 76),(R Z7195 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3506⟩,⟨⟨(R u71 Z745 71),(R Z5548 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,Z6160,Z1634,Z1634⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7693 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5050 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5687 u36 36),Z1023,Z1023⟩,⟨Z1873,Z6500,Z1873,Z1873⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z5354 u36 36) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1228,Z1228⟩,⟨(R u57 Z2095 57),(R Z6847 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3325⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5471,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2401,(R Z7359 u28 28),Z2401,Z2401⟩,Z3635⟩,⟨⟨Z811,(R Z5575 u93 93),Z811,Z811⟩,⟨(R u65 Z1692 65),Z6232,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,(R Z7755 u28 28),Z2633,Z2633⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5247 u36 36),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1077,(R (R (R (R Z5704 u36 36) u63 63) u117 117) u127 127),Z1077,Z1077⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6572,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5382 u107 107) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5804 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2171,(R Z6896 u104 104),Z2171,Z2171⟩,Z3382⟩,⟨⟨Z626,Z5494,Z626,Z626⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6016,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2472,Z7532,Z2472,Z2472⟩,Z3696⟩,⟨⟨Z881,Z5606,Z881,Z881⟩,⟨(R Z1735 u36 36),(R Z6296 u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2668,Z7775,Z2668,Z2668⟩,(R Z4962 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5002,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5650,Z917,Z917⟩,⟨Z1762,Z6392,Z1762,Z1762⟩,(R Z2849 u63 63)⟩,⟨⟨(R Z296 u69 69),(R (R Z5288 u109 109) u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1139 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R Z6680 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z481 76),(R (R Z5427 u93 93) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5832 u109 109) u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2245,Z7006,Z2245,Z2245⟩,Z3470⟩,⟨⟨Z705,(R (R (R Z5523 u36 36) u93 93) u107 107),Z705,Z705⟩,⟨Z1585,Z6104,Z1585,Z1585⟩,⟨(R u121 Z2541 121),(R (R Z7647 u28 28) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5034 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),(R Z5670 u36 36),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1816 u107 107),Z6452,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z5318 u107 107),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1206,Z5771,Z1206,Z1206⟩,⟨Z2044,Z6794,Z2044,Z2044⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z545 u107 107),Z5454,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,(R (R Z5856 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2308,(R Z7217 u28 28),Z2308,Z2308⟩,Z3524⟩,⟨⟨(R u71 Z751 71),(R (R Z5552 u93 93) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,Z6180,Z1654,Z1654⟩,⟨(R Z2611 u118 118),(R Z7740 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4563⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5056 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R Z5691 u36 36),Z1032,Z1032⟩,⟨Z1883,Z6520,Z1883,Z1883⟩,(R u121 Z2951 121)⟩,⟨⟨Z387,(R Z5360 u36 36),Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R Z5789 u107 107) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6884,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5475 u107 107),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u76 Z1432 76),Z5964,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2426 u63 63),(R (R Z7444 u28 28) u80 80),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3645⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z6248,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R (R Z7759 u28 28) u104 104),Z2655,Z2655⟩,Z4922⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5252 u36 36),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5708 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z6592,Z1931,Z1931⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z446,(R Z5391 u109 109),Z446,Z446⟩,⟨Z1322,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1322,Z1322⟩,⟨Z2185,Z6900,Z2185,Z2185⟩,Z3388⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5499 u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u126 Z1541 126),Z6030,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7568 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3727⟩,⟨⟨(R Z887 u20 20),Z5614,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,(R (R Z6312 u28 28) u80 80),Z1743,Z1743⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7782 u104 104),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5015,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R Z5656 u36 36),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R Z1787 u3 3) u36 36),Z6408,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u7 Z306 7),(R (R Z5297 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6708,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3120⟩,⟨⟨Z486,(R Z5431 u36 36),Z486,Z486⟩,⟨Z1372,Z5838,Z1372,Z1372⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7097 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3488⟩,⟨⟨(R u7 Z714 7),(R (R Z5527 u36 36) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6120,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2556 u117 117),Z7652,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5040,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R (R Z5675 u36 36) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1853,Z6468,Z1853,Z1853⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R u7 Z337 7),(R Z5323 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5776,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2052 u36 36),(R Z6819 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z580 76),Z5459,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1392,(R (R Z5862 u63 63) u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7254 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3548⟩,⟨⟨Z774,(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),Z774,Z774⟩,⟨(R Z1658 u80 80),(R Z6196 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2620,(R Z7747 u28 28),Z2620,Z2620⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5216,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z5695 u36 36),Z1047,Z1047⟩,⟨Z1894,(R Z6536 u28 28),Z1894,Z1894⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z398 1),(R Z5364 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z5793 u107 107) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2140,Z6888,Z2140,Z2140⟩,Z3357⟩,⟨⟨Z609,(R (R (R Z5480 u63 63) u107 107) u127 127),Z609,Z609⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5980,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z7450 u28 28) u80 80),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3661⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z6264,Z1706,Z1706⟩,⟨Z2659,(R Z7765 u28 28),Z2659,Z2659⟩,Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5261,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5717 u107 107) u109 109),Z1103,Z1103⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6612 u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z461 u12 12),Z5400,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1337,(R Z5814 u107 107),Z1337,Z1337⟩,⟨Z2194,(R Z6961 u28 28),Z2194,Z2194⟩,Z3415⟩,⟨⟨Z654,(R Z5503 u117 117),Z654,Z654⟩,⟨(R u126 Z1546 126),(R Z6044 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7589 u28 28),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3757⟩,⟨⟨Z895,(R Z5619 u107 107),Z895,Z895⟩,⟨Z1750,(R (R Z6332 u80 80) u104 104),Z1750,Z1750⟩,⟨Z2738,(R (R Z7789 u104 104) u116 116),Z2738,Z2738⟩,(R Z4983 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4993 u36 36) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),(R (R Z5637 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1755,Z6356,Z1755,Z1755⟩,⟨Z2825,(R Z7796 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z270,Z5274,Z270,Z270⟩,⟨(R Z1124 u118 118),(R Z5730 u109 109),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6644,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u121 Z3048 121)⟩,⟨⟨Z472,(R (R Z5416 u63 63) u127 127),Z472,Z472⟩,⟨Z1352,(R Z5820 u109 109),Z1352,Z1352⟩,⟨Z2206,(R (R Z6996 u28 28) u104 104),Z2206,Z2206⟩,Z3430⟩,⟨⟨Z683,(R (R Z5513 u93 93) u109 109),Z683,Z683⟩,⟨Z1556,(R Z6064 u28 28),Z1556,Z1556⟩,⟨Z2507,(R Z7594 u28 28),Z2507,Z2507⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5022 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5662 u36 36) u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1792,Z6424,Z1792,Z1792⟩,(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨⟨(R u7 Z316 7),(R Z5308 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1191,(R Z5758 u107 107),Z1191,Z1191⟩,⟨(R u71 Z2018 71),Z6719,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3199 126)⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5445 u36 36) u107 107),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1378,(R (R Z5846 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u76 Z2283 76),Z7142,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3501⟩,⟨⟨(R u7 Z723 7),(R Z5535 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6144,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7659,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5046 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5680 u36 36) u109 109),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6488 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z342 7),Z5350,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,(R Z6844 u28 28),Z2083,Z2083⟩,Z3321⟩,⟨⟨(R u76 Z588 76),Z5468,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 Z1425 84),(R (R Z5868 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2391 126),Z7340,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨Z782,(R Z5566 u93 93),Z782,Z782⟩,⟨(R u1 Z1672 1),(R Z6216 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,(R (R Z7752 u28 28) u116 116),Z2630,Z2630⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5700 u36 36),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6556 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z424 65),Z5377,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),(R Z5799 u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6893,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3376⟩,⟨⟨Z621,Z5491,Z621,Z621⟩,⟨Z1459,Z6004,Z1459,Z1459⟩,⟨Z2459,(R (R Z7526 u28 28) u104 104),Z2459,Z2459⟩,Z3691⟩,⟨⟨Z864,(R Z5596 u36 36),Z864,Z864⟩,⟨Z1731,Z6284,Z1731,Z1731⟩,⟨(R Z2664 u116 116),(R Z7771 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4957 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4999 u36 36),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z907,Z5645,Z907,Z907⟩,⟨Z1759,Z6376,Z1759,Z1759⟩,Z2832⟩,⟨⟨Z293,(R Z5279 u107 107),Z293,Z293⟩,⟨(R u7 Z1132 7),Z5738,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6664,Z1977,Z1977⟩,Z3079⟩,⟨⟨(R u76 Z478 76),(R Z5420 u93 93),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1360,(R (R Z5828 u109 109) u117 117),Z1360,Z1360⟩,⟨(R Z2213 u171 171),(R Z7000 u28 28),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3446⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1577 u63 63),(R Z6084 u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2518 57),(R Z7603 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5027 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R Z5667 u36 36),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1813 u107 107),Z6440,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2888⟩,⟨⟨(R u71 Z327 71),(R (R Z5312 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1202,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1202,Z1202⟩,⟨(R u71 Z2023 71),(R Z6754 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u76 Z522 76),(R Z5451 u36 36),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1385,(R (R Z5852 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u76 Z2287 76),(R Z7196 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3517⟩,⟨⟨(R u71 Z746 71),(R Z5549 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z6168,Z1637,Z1637⟩,⟨Z2596,(R Z7723 u104 104),Z2596,Z2596⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5051 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R Z5688 u36 36),Z1025,Z1025⟩,⟨Z1876,Z6508,Z1876,Z1876⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z363 71),(R Z5356 u36 36),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u87 87),Z5786,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u57 Z2099 57),Z6853,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3326⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5472 u63 63) u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u84 Z1429 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2402,Z7367,Z2402,Z2402⟩,Z3641⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z6236 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u179 179),(R Z7756 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5248 u36 36),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1079,(R Z5705 u36 36),Z1079,Z1079⟩,⟨Z1924,Z6576,Z1924,Z1924⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z431 65),(R Z5384 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2177,Z6897,Z2177,Z2177⟩,Z3384⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5496,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6020,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7537 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3706⟩,⟨⟨Z882,(R (R Z5607 u63 63) u127 127),Z882,Z882⟩,⟨Z1739,(R Z6300 u80 80),Z1739,Z1739⟩,⟨Z2671,Z7776,Z2671,Z2671⟩,Z4963⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5007,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z935,(R (R Z5651 u63 63) u127 127),Z935,Z935⟩,⟨Z1763,(R Z6396 u116 116),Z1763,Z1763⟩,(R Z2850 u63 63)⟩,⟨⟨(R Z297 u69 69),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1141 7),(R Z5743 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R (R Z6684 u104 104) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z482 76),(R Z5428 u93 93),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1368,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1368,Z1368⟩,⟨Z2248,(R Z7027 u104 104),Z2248,Z2248⟩,Z3471⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5524 u36 36) u93 93) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1600 u87 87) u93 93),Z6108,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2542 121),(R Z7648 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5671 u36 36) u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1817 u107 107),(R Z6456 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z334,Z5320,Z334,Z334⟩,⟨(R Z1207 u20 20),Z5772,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2045,Z6795,Z2045,Z2045⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z574 76),(R Z5455 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1389,(R Z5858 u117 117),Z1389,Z1389⟩,⟨Z2310,Z7232,Z2310,Z2310⟩,Z3545⟩,⟨⟨(R Z754 u80 80),(R (R Z5553 u93 93) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1655 u80 80),Z6184,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7742 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z4579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5193,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,(R (R (R Z5692 u36 36) u63 63) u127 127),Z1038,Z1038⟩,⟨Z1885,Z6524,Z1885,Z1885⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z389 1),(R Z5361 u36 36),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R (R Z5790 u107 107) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z6885,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨Z599,(R Z5476 u107 107),Z599,Z599⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5968,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2427 u63 63),(R (R Z7446 u28 28) u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3647⟩,⟨⟨(R u65 Z840 65),(R (R Z5581 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z6252,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R (R Z7762 u28 28) u104 104),Z2656,Z2656⟩,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5253 u36 36),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5710,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1937,(R Z6596 u116 116),Z1937,Z1937⟩,Z3018⟩,⟨⟨Z450,(R (R (R Z5396 u63 63) u109 109) u127 127),Z450,Z450⟩,⟨Z1328,(R (R Z5811 u107 107) u117 117),Z1328,Z1328⟩,⟨Z2186,(R Z6922 u28 28),Z2186,Z2186⟩,Z3390⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z5500,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u126 Z1542 126),Z6032,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2481,Z7572,Z2481,Z2481⟩,Z3729⟩,⟨⟨(R u84 Z891 84),Z5615,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1744,(R Z6316 u80 80),Z1744,Z1744⟩,⟨(R (R Z2692 u20 20) u36 36),Z7784,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R (R Z4971 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5018,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z5658 u36 36),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z6410 u28 28),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨⟨(R u7 Z309 7),(R Z5299 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5748 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z6712 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3121 u116 116)⟩,⟨⟨Z491,Z5433,Z491,Z491⟩,⟨Z1373,(R Z5839 u117 117),Z1373,Z1373⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z7128 u28 28),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3489⟩,⟨⟨(R u7 Z716 7),(R (R Z5529 u36 36) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6124,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2560,Z7653,Z2560,Z2560⟩,(R Z4322 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5041 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1859,Z6472,Z1859,Z1859⟩,(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨⟨(R u7 Z338 7),Z5324,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2053 u36 36),(R Z6839 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3317⟩,⟨⟨(R u76 Z581 76),Z5462,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1393,(R Z5863 u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7255 u28 28) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨Z778,(R (R Z5559 u93 93) u109 109),Z778,Z778⟩,⟨Z1659,Z6200,Z1659,Z1659⟩,⟨Z2623,(R Z7748 u28 28),Z2623,Z2623⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5221 u63 63) u127 127),Z141,Z141⟩,⟨Z1049,(R Z5696 u36 36),Z1049,Z1049⟩,⟨Z1895,(R Z6544 u28 28),Z1895,Z1895⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z415 65),Z5367,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5794 u107 107) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z6889,Z2145,Z2145⟩,Z3359⟩,⟨⟨Z612,(R Z5483 u109 109),Z612,Z612⟩,⟨(R u84 Z1438 84),Z5984,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3663⟩,⟨⟨(R u65 Z849 65),(R Z5588 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6268,Z1712,Z1712⟩,⟨(R Z2660 u116 116),(R (R Z7766 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4950⟩⟩,⟨⟨⟨Z247,Z5266,Z247,Z247⟩,⟨Z1105,(R Z5719 u107 107),Z1105,Z1105⟩,⟨Z1955,Z6620,Z1955,Z1955⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z462 u12 12),(R (R Z5402 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1338,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1338,Z1338⟩,⟨Z2196,Z6976,Z2196,Z2196⟩,Z3422⟩,⟨⟨Z657,(R (R (R Z5505 u63 63) u117 117) u127 127),Z657,Z657⟩,⟨(R Z1547 u93 93),Z6048,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2503 u80 80),(R Z7590 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3793⟩,⟨⟨Z897,(R Z5622 u107 107),Z897,Z897⟩,⟨Z1751,(R Z6340 u80 80),Z1751,Z1751⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7790 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4995 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5639 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,Z6360,Z1756,Z1756⟩,⟨Z2826,(R Z7845 u104 104),Z2826,Z2826⟩⟩,⟨⟨Z271,Z5275,Z271,Z271⟩,⟨(R Z1126 u118 118),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6648 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨Z473,(R (R Z5417 u63 63) u127 127),Z473,Z473⟩,⟨Z1353,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1353,Z1353⟩,⟨Z2207,(R Z6997 u28 28),Z2207,Z2207⟩,Z3441⟩,⟨⟨(R Z699 u80 80),(R (R Z5517 u93 93) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1558,Z6068,Z1558,Z1558⟩,⟨(R u57 Z2509 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5023 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R (R Z5663 u36 36) u107 107),Z958,Z958⟩,⟨Z1794,Z6428,Z1794,Z1794⟩,Z2878⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1196,(R Z5759 u107 107),Z1196,Z1196⟩,⟨(R u71 Z2019 71),Z6720,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z5447 u36 36),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1379,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1379,Z1379⟩,⟨(R u76 Z2284 76),(R Z7158 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3503⟩,⟨⟨(R u7 Z725 7),(R Z5540 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6148,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7686,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5047 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5682 u36 36) u109 109),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6492,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z5351 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),(R Z5783 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2086 57),(R Z6845 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3322⟩,⟨⟨(R u76 Z592 76),(R Z5469 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1426 76),(R Z5869 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2393 126),(R Z7353 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3632⟩,⟨⟨(R Z783 u12 12),(R Z5570 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1675 1),Z6224,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2631,(R Z7753 u28 28),Z2631,Z2631⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),Z5245,(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R Z5701 u36 36) u63 63) u127 127),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z6560 u28 28),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z427 65),Z5379,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6894,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3378⟩,⟨⟨Z623,Z5492,Z623,Z623⟩,⟨Z1461,Z6008,Z1461,Z1461⟩,⟨Z2461,(R Z7527 u28 28),Z2461,Z2461⟩,Z3692⟩,⟨⟨Z869,(R (R (R Z5597 u36 36) u63 63) u127 127),Z869,Z869⟩,⟨Z1732,(R Z6288 u116 116),Z1732,Z1732⟩,⟨Z2665,Z7773,Z2665,Z2665⟩,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5000 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R (R Z5646 u63 63) u127 127),Z910,Z910⟩,⟨Z1760,Z6380,Z1760,Z1760⟩,Z2837⟩,⟨⟨(R Z294 u69 69),(R Z5283 u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1135 7),Z5740,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R Z6668 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z479 76),(R (R Z5423 u93 93) u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5829 u109 109),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2242,Z7002,Z2242,Z2242⟩,Z3449⟩,⟨⟨Z703,(R (R Z5521 u36 36) u93 93),Z703,Z703⟩,⟨(R Z1578 u63 63),Z6092,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2524 57),Z7604,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),(R (R Z5668 u36 36) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1814,(R Z6444 u116 116),Z1814,Z1814⟩,Z2897⟩,⟨⟨(R u71 Z329 71),Z5316,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),Z5769,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2024 u104 104),(R (R Z6783 u28 28) u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z525 76),(R Z5452 u36 36),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1386,(R Z5853 u117 117),Z1386,Z1386⟩,⟨(R u76 Z2288 76),(R (R Z7197 u80 80) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,Z6172,Z1641,Z1641⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7735 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R (R (R Z4510 u36 36) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,(R (R Z5689 u36 36) u117 117),Z1027,Z1027⟩,⟨Z1877,Z6512,Z1877,Z1877⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z366 71),(R Z5357 u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R (R Z5787 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6855,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3327⟩,⟨⟨(R u76 Z596 76),(R (R Z5473 u107 107) u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1430 76),Z5956,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2423,Z7396,Z2423,Z2423⟩,Z3642⟩,⟨⟨(R u1 Z817 1),(R (R Z5577 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z6240,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R (R Z7757 u28 28) u116 116),Z2651,Z2651⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5249 u36 36) u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1082,(R (R (R Z5706 u36 36) u63 63) u127 127),Z1082,Z1082⟩,⟨Z1925,Z6580,Z1925,Z1925⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z436,(R Z5387 u107 107),Z436,Z436⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5808 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2180,Z6898,Z2180,Z2180⟩,Z3385⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5497,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6024 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7538,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3725⟩,⟨⟨Z884,(R Z5608 u107 107),Z884,Z884⟩,⟨Z1740,(R Z6304 u80 80),Z1740,Z1740⟩,⟨Z2677,Z7779,Z2677,Z2677⟩,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5012 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z5652 u63 63) u127 127),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1764,Z6400,Z1764,Z1764⟩,(R Z2851 u63 63)⟩,⟨⟨(R Z298 u69 69),Z5292,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1143 7),Z5744,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R Z6688 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3118 u116 116)⟩,⟨⟨Z483,(R Z5429 u93 93),Z483,Z483⟩,⟨Z1369,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1369,Z1369⟩,⟨Z2254,(R Z7058 u28 28),Z2254,Z2254⟩,Z3472⟩,⟨⟨(R u7 Z710 7),(R (R Z5525 u36 36) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z6112 u80 80),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),(R Z7649 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4266 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5036,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R (R Z5673 u36 36) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1846,Z6460,Z1846,Z1846⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z335 7),Z5321,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1208 u20 20),(R (R Z5773 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2046,(R Z6808 u28 28),Z2046,Z2046⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z575 76),(R Z5456 u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1390,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1390,Z1390⟩,⟨Z2313,(R Z7251 u28 28),Z2313,Z2313⟩,Z3546⟩,⟨⟨Z768,(R (R Z5556 u93 93) u107 107),Z768,Z768⟩,⟨(R Z1656 u80 80),Z6188,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2613,(R (R Z7743 u28 28) u104 104),Z2613,Z2613⟩,Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5212,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5693 u36 36),Z1044,Z1044⟩,⟨Z1888,(R Z6528 u116 116),Z1888,Z1888⟩,(R u121 Z2954 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5362 u36 36) u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R (R Z5791 u107 107) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6886 u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3353⟩,⟨⟨Z605,(R Z5478 u107 107),Z605,Z605⟩,⟨(R u84 Z1435 84),(R Z5972 u80 80),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z7447 u28 28) u80 80),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3649⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z6256 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z7763 u28 28),Z2657,Z2657⟩,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5255 u36 36),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5714,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6600,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z3020 57)⟩,⟨⟨Z457,Z5397,Z457,Z457⟩,⟨Z1331,(R (R Z5812 u107 107) u117 117),Z1331,Z1331⟩,⟨Z2187,(R (R Z6936 u28 28) u80 80),Z2187,Z2187⟩,Z3412⟩,⟨⟨Z652,Z5501,Z652,Z652⟩,⟨(R u126 Z1544 126),Z6036,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2486,(R Z7578 u28 28),Z2486,Z2486⟩,Z3754⟩,⟨⟨(R u84 Z892 84),(R (R Z5616 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1746,(R Z6324 u80 80),Z1746,Z1746⟩,⟨Z2732,(R Z7785 u116 116),Z2732,Z2732⟩,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5019,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z943 u3 3),(R (R Z5659 u36 36) u117 117),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z6412 u28 28),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R (R Z2874 u87 87) u117 117)⟩,⟨⟨(R u7 Z310 7),Z5301,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),Z5750,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3123 u116 116)⟩,⟨⟨Z493,Z5437,Z493,Z493⟩,⟨Z1374,Z5840,Z1374,Z1374⟩,⟨Z2279,(R (R Z7132 u28 28) u104 104),Z2279,Z2279⟩,Z3491⟩,⟨⟨(R u7 Z719 7),(R (R Z5530 u36 36) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z6128,Z1606,Z1606⟩,⟨Z2563,Z7654,Z2563,Z2563⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5042,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),(R (R Z5677 u36 36) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6476 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R Z2928 u104 104) u118 118)⟩,⟨⟨(R u7 Z339 7),(R (R Z5326 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,(R Z5779 u117 117),Z1222,Z1222⟩,⟨Z2054,(R Z6841 u28 28),Z2054,Z2054⟩,Z3318⟩,⟨⟨(R u76 Z582 76),(R (R Z5463 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1421,(R Z5864 u117 117),Z1421,Z1421⟩,⟨(R u126 Z2386 126),(R Z7256 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3551⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),Z6204,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2625,(R (R Z7749 u28 28) u104 104),Z2625,Z2625⟩,(R Z4611 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z5222 u93 93),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z5697 u36 36) u63 63) u127 127),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z1897,(R Z6548 u28 28),Z1897,Z1897⟩,(R u121 Z2958 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5372 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6890,Z2151,Z2151⟩,Z3372⟩,⟨⟨Z615,(R (R (R Z5487 u63 63) u109 109) u127 127),Z615,Z615⟩,⟨(R u76 Z1439 76),Z5988,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7452 u28 28) u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3670⟩,⟨⟨(R u65 Z854 65),(R Z5591 u36 36),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1718,Z6272,Z1718,Z1718⟩,⟨(R Z2661 u116 116),(R Z7767 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4954 u36 36)⟩⟩,⟨⟨⟨Z267,(R (R Z5267 u63 63) u127 127),Z267,Z267⟩,⟨Z1108,(R Z5722 u107 107),Z1108,Z1108⟩,⟨Z1957,Z6628,Z1957,Z1957⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z467 76),(R (R Z5407 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1339,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1339,Z1339⟩,⟨Z2198,(R Z6977 u104 104),Z2198,Z2198⟩,Z3425⟩,⟨⟨Z663,(R (R Z5507 u63 63) u127 127),Z663,Z663⟩,⟨Z1553,Z6052,Z1553,Z1553⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7591 u28 28),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3794⟩,⟨⟨Z899,(R (R (R Z5624 u63 63) u107 107) u127 127),Z899,Z899⟩,⟨Z1752,(R (R Z6344 u80 80) u116 116),Z1752,Z1752⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7793,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R Z4990 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38217 ok38217)
