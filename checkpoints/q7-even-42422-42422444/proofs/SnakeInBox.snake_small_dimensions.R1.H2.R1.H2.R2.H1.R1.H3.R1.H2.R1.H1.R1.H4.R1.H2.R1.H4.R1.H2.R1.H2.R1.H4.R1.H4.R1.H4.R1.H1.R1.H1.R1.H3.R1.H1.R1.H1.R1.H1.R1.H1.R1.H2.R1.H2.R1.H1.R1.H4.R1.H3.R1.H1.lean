import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s32342 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136347495350279) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 981896874993221686) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 138001461411888) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 891794097059708948) (lf 958517) (lf 958517))) (node (node (lf 1155211) (lf 1080989263955099748) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8412724209487914467392) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497235140) (lf 7231799291609604079624) (lf 14497235140) (lf 14497235140)) (node (lf 3293473) (lf 8781541974282720559126) (lf 3293473) (lf 3293473))) (node (node (lf 12013707411) (lf 9150666010240467468316) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 9150666047623862812768) (lf 101716973740181) (lf 101716973740181)) (node (lf 1585320401457315872) (lf 104462732296200) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424599) (lf 765702103586127908) (lf 3424599) (lf 3424599))) (node (node (lf 88521223348365) (lf 1008905279020417076) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 1130514567211335702) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738633) (lf 7305703363693911605260) (lf 66527500738633) (lf 66527500738633)) (node (lf 136348770959367) (lf 12752191592) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1597575) (lf 1035933476472012864) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 126450951569462) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 138001864179780) (lf 1695823) (lf 1695823)) (node (lf 2048236) (lf 7969714098252183502870) (lf 2048236) (lf 2048236))) (node (node (lf 6346382602072256233604) (lf 1117024658043895920) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 9150503904843137646664) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 6493974564656153624584) (lf 1777753) (lf 1777753)) (node (lf 3260721) (lf 828753601236353050) (lf 3260721) (lf 3260721))) (node (node (lf 10537312389) (lf 1116987273641377836) (lf 10537312389) (lf 10537312389)) (node (lf 136352328261812) (lf 1130485978969063432) (lf 136352328261812) (lf 136352328261812)) (node (lf 15369789603) (lf 999873891047030792) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 828759099599880230) (lf 3457381) (lf 3457381))) (node (node (lf 14966595743) (lf 8486403092794760036404) (lf 14966595743) (lf 14966595743)) (node (lf 6912860231) (lf 1130525562596212762) (lf 6912860231) (lf 6912860231)) (node (lf 15906676909) (lf 6051207677487115059220) (lf 15906676909) (lf 15906676909)) (node (lf 864785695783780396) (lf 1071975470918910040) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 2483200005) (lf 1008918476045942860) (lf 2483200005) (lf 2483200005)) (node (lf 11879637129) (lf 981896874993221690) (lf 11879637129) (lf 11879637129)) (node (lf 16040845519) (lf 1130525565817438282) (lf 16040845519) (lf 16040845519)) (node (lf 3514795) (lf 6494019608349008805910) (lf 3514795) (lf 3514795))) (node (node (lf 1302667) (lf 981870486713974812) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 9150620998433449492552) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909840411) (lf 828753600028393480) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391803) (lf 855780696961450016) (lf 3391803) (lf 3391803))) (node (node (lf 2214764553) (lf 9150485875051465343020) (lf 2214764553) (lf 2214764553)) (node (lf 175926222913568) (lf 1130484879725854732) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909249589412) (lf 8781316788803793485836) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408241) (lf 8781541983078813581350) (lf 3408241) (lf 3408241))) (node (node (lf 6510092321) (lf 9150593965840568942644) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745221) (lf 137999447556128) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436039342) (lf 7305604288900155785236) (lf 131957436039342) (lf 131957436039342)) (node (lf 900818886352863243) (lf 1071978769856446558) (lf 900818886352863243) (lf 900818886352863243)))) (node (node (node (lf 319495) (lf 119855827992666) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 136347495776314) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069697327304) (lf 5903624711100845686792) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3326223) (lf 972878684648833046) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 9150503880653881835548) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 1026940568922259546) (lf 12953460881) (lf 12953460881)) (node (lf 6510338139) (lf 7305703361494888349704) (lf 6510338139) (lf 6510338139)) (node (lf 3293511) (lf 8191237162221244547104) (lf 3293511) (lf 3293511))) (node (node (lf 711654513434574986) (lf 9150620983040286703660) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 137998105378828) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 855771899526119436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3187075) (lf 999903582290165802) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 136347495383094) (lf 2617548835) (lf 2617548835)) (node (lf 972888033719779464) (lf 1130512369261789222) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059)) (node (lf 1080962875944468532) (lf 999917871512141912) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 286731) (lf 105562444922938) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 1035947767908483126) (lf 11611185315) (lf 11611185315)) (node (lf 1495237412451287052) (lf 1130525564072607792) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1693419988130267224) (lf 5903651740395191353366) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1155085) (lf 1117018060974129252) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 9150593972437638709312) (lf 130303739125925) (lf 130303739125925)) (node (lf 14497120404) (lf 8191029983444245594120) (lf 14497120404) (lf 14497120404)) (node (lf 3227943) (lf 999881587628425238) (lf 3227943) (lf 3227943))) (node (node (lf 14161207443) (lf 8043591158634331406380) (lf 14161207443) (lf 14161207443)) (node (lf 101167217918100) (lf 1080989262411546724) (lf 101167217918100) (lf 101167217918100)) (node (lf 15101321433) (lf 8191237149027105013768) (lf 15101321433) (lf 15101321433)) (node (lf 3440987) (lf 792723701350400036) (lf 3440987) (lf 3440987))) (node (node (lf 86321998758028) (lf 1116991671687921716) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369576645) (lf 1130534358420930582) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860044872) (lf 891813890684928012) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 85771235573788) (lf 107764488405060) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1335443) (lf 1116998269764829248) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 136347495776310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 122058542325854) (lf 6375989319) (lf 6375989319)) (node (lf 25636487262) (lf 6272631657866327261206) (lf 25636487262) (lf 25636487262))) (node (node (lf 7527046286980775231620) (lf 8855211860285916020764) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8855419050058031251528) (lf 7449468967) (lf 7449468967)) (node (lf 8120901705) (lf 7305631303900850290696) (lf 8120901705) (lf 8120901705)) (node (lf 3391797) (lf 828755800259641370) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 1116987273641410604) (lf 1237015) (lf 1237015)) (node (lf 172627285327898) (lf 1130494775062216712) (lf 172627285327898) (lf 172627285327898)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383))) (node (node (lf 12819095703) (lf 8265060178308352278580) (lf 12819095703) (lf 12819095703)) (node (lf 927851487757353094) (lf 1130494776672829472) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856929895) (lf 855766402504769556) (lf 62129856929895) (lf 62129856929895)) (node (lf 1008900883859898412) (lf 891820491110137924) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 11074084997) (lf 112157300195339) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 1035947767908483130) (lf 12416491657) (lf 12416491657)) (node (lf 15101190345) (lf 1071978764957499486) (lf 15101190345) (lf 15101190345)) (node (lf 3211529) (lf 7969759134248457289750) (lf 3211529) (lf 3211529))) (node (node (lf 1433735) (lf 864776894657544220) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 8265123241897275113548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224209946) (lf 7453232278088559411208) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 882806692772347936) (lf 3350935) (lf 3350935))) (node (node (lf 1261056276323024916) (lf 8486484153190006341676) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691323553) (lf 1130491476795719692) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616163) (lf 6493929530858903093260) (lf 61029942616163) (lf 61029942616163)) (node (lf 3359091) (lf 8781623047872106397734) (lf 3359091) (lf 3359091))) (node (node (lf 123708011454623) (lf 9150611980239078457396) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101532535098123534404) (lf 1130500274499485732) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129856913457) (lf 693635713455046676) (lf 62129856913457) (lf 62129856913457)) (node (lf 1008905281637974068) (lf 972885278631592004) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1368199) (lf 1026943869671735392) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8265042170506912530496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069697294480) (lf 7453151213295266594824) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3195163) (lf 882809990636142614) (lf 3195163) (lf 3195163))) (node (node (lf 1187981) (lf 8855419025868775440412) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 8855473103149164445786) (lf 3691421747) (lf 3691421747)) (node (lf 778271) (lf 882806691161735176) (lf 778271) (lf 778271)) (node (lf 3539273) (lf 8191246169420499304480) (lf 3539273) (lf 3539273))) (node (node (lf 981871590588432522) (lf 98959939256372) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624729795) (lf 1130534358286712852) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 7305649320498383061004) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3416479) (lf 104465954111536) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1035933474257109046) (lf 11208532131) (lf 11208532131)) (node (lf 58829174300739) (lf 1130534359494672422) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023651) (lf 104465953882132) (lf 2023651) (lf 2023651)) (lf 9060171830)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161978) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1026943867054456886) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980237) (lf 108864000139334) (lf 13758980237) (lf 13758980237)) (node (lf 16712122584) (lf 6125039690877872898070) (lf 16712122584) (lf 16712122584))) (node (node (lf 81000833945388945089052676) (lf 1080990363466727526) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 9150611986836148224064) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973270551) (lf 6272586614173472079880) (lf 5973270551) (lf 5973270551)) (node (lf 3195179) (lf 6493974574551758274586) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 9150395803058917769260) (lf 1220629) (lf 1220629)) (node (lf 170427993702438) (lf 1117019159479009382) (lf 170427993702438) (lf 170427993702438)) (node (lf 123709958062240) (lf 8191246156226359771144) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375457) (lf 909831589339938852) (lf 3375457) (lf 3375457))) (node (node (lf 2214846487) (lf 8412580087702768582708) (lf 2214846487) (lf 2214846487)) (node (lf 13758931077) (lf 1130496975293464602) (lf 13758931077) (lf 13758931077)) (node (lf 1630363545429098570) (lf 909831587729326092) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1035913685262712860) (lf 999907981276201030) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1089541) (lf 1026930675263766600) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 1008911876090232890) (lf 11745419427) (lf 11745419427)) (node (lf 1695943) (lf 138004682752110) (lf 1695943) (lf 1695943)) (node (lf 3227907) (lf 8191093041535610290198) (lf 3227907) (lf 3227907))) (node (node (lf 385055) (lf 7379508363183486566428) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 8855446071655795523656) (lf 16040468655) (lf 16040468655)) (node (lf 8120967257) (lf 720650714149552136) (lf 8120967257) (lf 8120967257)) (node (lf 3522869) (lf 891813891624452122) (lf 3522869) (lf 3522869))) (node (node (lf 10134634630) (lf 8412580083304722071596) (lf 10134634630) (lf 10134634630)) (node (lf 12886466718) (lf 138001461084168) (lf 12886466718) (lf 12886466718)) (node (lf 13134604255219359170628) (lf 828743704692031500) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3359083) (lf 1071957877524906022) (lf 3359083) (lf 3359083))) (node (node (lf 1318945) (lf 8412697181293080428596) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 104464343015456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 8191029990041315360788) (lf 7449960551) (lf 7449960551)) (node (lf 94567328989228) (lf 999907981678854214) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 13221601413) (lf 1117004867103031372) (lf 13221601413) (lf 13221601413)) (node (lf 96768164659336) (lf 1026943867054456890) (lf 96768164659336) (lf 96768164659336)) (node (lf 16174915785) (lf 5903588682303826657288) (lf 16174915785) (lf 16174915785)) (node (lf 3195149) (lf 828759098526138390) (lf 3195149) (lf 3195149))) (node (node (lf 1695919) (lf 8412580074508629049372) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 8855473095452583051340) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 6494019600652427411464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473729) (lf 999900283084193824) (lf 3473729) (lf 3473729))) (node (node (lf 50031738724379) (lf 8412724198492798189612) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624206496) (lf 792710508083281932) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731273252903) (lf 6051225687487578062860) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539315) (lf 7969786166841337839658) (lf 3539315) (lf 3539315))) (node (node (lf 123708011454609) (lf 1080962874132480052) (lf 123708011454609) (lf 123708011454609)) (node (lf 110514274869385) (lf 1130525563267301412) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723664432) (lf 855771900062990356) (lf 202317723664432) (lf 202317723664432)) (node (lf 1026919680415924276) (lf 8781560015069509140550) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 13490004101) (lf 1080987064931844192) (lf 13490004101) (lf 13490004101)) (node (lf 95668988559498) (lf 9150485886046581620800) (lf 95668988559498) (lf 95668988559498)) (node (lf 1794259) (lf 5682272789415183171592) (lf 1794259) (lf 1794259)) (node (lf 3391773) (lf 104463671820310) (lf 3391773) (lf 3391773))) (node (node (lf 11879587985) (lf 1008892085552283676) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 9150666044325327929434) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926708908190) (lf 999900281473581064) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342667) (lf 972865487422292000) (lf 3342667) (lf 3342667))) (node (node (lf 15944730714125) (lf 1008905279020384308) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1130494776001740822) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243941) (lf 855775198061051916) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539325) (lf 909831590145245232) (lf 3539325) (lf 3539325))) (node (node (lf 11476983971) (lf 918844280247222326) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 138001461362730) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056403) (lf 101165002719252) (lf 2056403) (lf 2056403)) (lf 119856096297014)))) (node (node (node (node (lf 1335429) (lf 900825487650652224) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 1035953265466703926) (lf 15369347237) (lf 15369347237)) (node (lf 13758931085) (lf 122058139672670) (lf 13758931085) (lf 13758931085)) (node (lf 16711876792) (lf 855771900197208086) (lf 16711876792) (lf 16711876792))) (node (node (lf 112710479126669) (lf 1117019159478976523) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 1080969471202246720) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1540282755513466902) (lf 7453178234893030866952) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3522861) (lf 7453205266386399789082) (lf 3522861) (lf 3522861))) (node (node (lf 99516339626131) (lf 1026915279751790636) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 16845881461) (lf 12953526453) (lf 12953526453)) (node (lf 7181492323) (lf 909801898499457032) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 7969885242734605287460) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 9150449850652492824628) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1130511268944838682) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 7969885229540465754124) (lf 16175177957) (lf 16175177957)) (node (lf 1116978478823964700) (lf 999910180299456586) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4630585349) (lf 1080973870792310856) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 1026930672914726970) (lf 11879637157) (lf 11879637157)) (node (lf 14966972619) (lf 1130514570432561222) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 7305658333195195957270) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 8412526031313100505116) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8855464086054305038408) (lf 12819226791) (lf 12819226791)) (node (lf 16711885001) (lf 7305649318299359805448) (lf 16711885001) (lf 16711885001)) (node (lf 3473719) (lf 828753601639006240) (lf 3473719) (lf 3473719))) (node (node (lf 5972877333) (lf 9150449846254446313516) (lf 5972877333) (lf 5972877333)) (node (lf 1581121) (lf 1130522262853320712) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 7453151215494289850380) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506539) (lf 999903582021730342) (lf 3506539) (lf 3506539))) (node (node (lf 6509830173) (lf 8412724202890844700724) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 1130514567882424352) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058031) (lf 6272586620770541846548) (lf 132507192058031) (lf 132507192058031)) (node (lf 98965106638900) (lf 999917877283504216) (lf 98965106638900) (lf 98965106638900)))) (node (node (node (lf 7231862348606289805445) (lf 1026940570868416602) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1117018059967332410) (lf 1400875) (lf 1400875)) (node (lf 16175079625) (lf 855760904141242376) (lf 16175079625) (lf 16175079625)) (node (lf 3211535) (lf 104465953898518) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 9150449837458353291292) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 8486511200076538052698) (lf 12953460909) (lf 12953460909)) (node (lf 1126020317460381850) (lf 8191120055436793167880) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178821) (lf 999903581619077152) (lf 3178821) (lf 3178821))) (node (node (lf 85232590957989897410068490) (lf 1026915280154820652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 891789699885613068) (lf 5033730115) (lf 5033730115)) (node (lf 13208364209916567371814) (lf 855768600991186956) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3424633) (lf 909828291207708714) (lf 3424633) (lf 3424633))) (node (node (lf 8265006124671624773776) (lf 119852807700534) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564270277) (lf 1130500274633703462) (lf 14564270277) (lf 14564270277)) (node (lf 132507124990128) (lf 7969714097152671875092) (lf 132507124990128) (lf 132507124990128)) (node (lf 98963160465419) (lf 999907975907491910) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 106507) (lf 1035953267681312868) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8486484164185122619456) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564352197) (lf 6272568599774962565128) (lf 14564352197) (lf 14564352197)) (node (lf 3178785) (lf 882787997316579350) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 8855473069064303984668) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703204) (lf 8855473106447699329120) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610177917086) (lf 891817188951375880) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490125) (lf 828755800930730020) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305586188) (lf 1080962874132054068) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11953832472922519257092) (lf 138001058545686) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243913) (lf 7969759128750899150860) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441023) (lf 108864403341382) (lf 3441023) (lf 3441023))) (node (node (lf 15235113123) (lf 1035937872303685686) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 1130525563669954602) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 104463537602580) (lf 1728691) (lf 1728691)) (lf 126450682740747))))) (node (node (node (node (node (lf 548869) (lf 136348502523958) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 1117004865827602486) (lf 55528894275589) (lf 55528894275589)) (node (lf 182524098199620) (lf 1130511270421233712) (lf 182524098199620) (lf 182524098199620)) (node (lf 16712130791) (lf 909808495569223700) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 1080989262411497483) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 8486511185782886891584) (lf 97318390292621) (lf 97318390292621)) (node (lf 14497235092) (lf 7305586267904576503816) (lf 14497235092) (lf 14497235092)) (node (lf 3195173) (lf 8191327228716233981974) (lf 3195173) (lf 3195173))) (node (node (lf 14161191059) (lf 810742494550982700) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1035953265735155812) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556818464) (lf 1071961174046523400) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490135) (lf 855780697229885476) (lf 3490135) (lf 3490135))) (node (node (lf 720662262378037388) (lf 1026919677798334516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543875) (lf 1130522263792844822) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642313) (lf 7969786150348663422988) (lf 66528037642313) (lf 66528037642313)) (node (lf 774704907143184412) (lf 130854635896942) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1204363) (lf 1035933476740448320) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 1080990361923141686) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214727) (lf 138001998397510) (lf 5302214727) (lf 5302214727)) (node (lf 25636487262) (lf 8191075027137100775446) (lf 25636487262) (lf 25636487262))) (node (node (lf 7526974222789667537028) (lf 1117024658312331376) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 8265123239698251857992) (lf 7449485359) (lf 7449485359)) (node (lf 6510288969) (lf 828750301493461000) (lf 6510288969) (lf 6510288969)) (node (lf 3309873) (lf 855775199000576026) (lf 3309873) (lf 3309873))) (node (node (lf 12147990677) (lf 981879282807029804) (lf 12147990677) (lf 12147990677)) (node (lf 32439015923739) (lf 1130488177992351752) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363)) (node (lf 3506533) (lf 104465954029606) (lf 3506533) (lf 3506533))) (node (node (lf 10671579287) (lf 900818888634728500) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 137999044902938) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 6124994653782087483412) (lf 15906480301) (lf 15906480301)) (node (lf 900814492534374444) (lf 122058139566174) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 4630814725) (lf 1026932874287022156) (lf 4630814725) (lf 4630814725)) (node (lf 12416508041) (lf 1117004865827602490) (lf 12416508041) (lf 12416508041)) (node (lf 13893214409) (lf 138002266128458) (lf 13893214409) (lf 13893214409)) (node (lf 3547567) (lf 828755799991205910) (lf 3547567) (lf 3547567))) (node (node (lf 1433739) (lf 1008892084880850972) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 1080973869248757832) (lf 62126769446957) (lf 62126769446957)) (node (lf 50033349713947) (lf 855775197792616456) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440955) (lf 7969786161343779700768) (lf 3440955) (lf 3440955))) (node (node (lf 5972959253) (lf 9150503889449974857772) (lf 5972959253) (lf 5972959253)) (node (lf 175926222913568) (lf 1130485979237498892) (lf 175926222913568) (lf 175926222913568)) (node (lf 1062975421309026468) (lf 5682272791614206427148) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3441009) (lf 909818391173873702) (lf 3441009) (lf 3441009))) (node (node (lf 87046201075363972919820304) (lf 8486529193584326639668) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166948361) (lf 1130534359092019232) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317645164718) (lf 7453178241490100633620) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 918833285130780683) (lf 130854635290728) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 581639) (lf 119856096428122) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 1117024657037197370) (lf 58827831861283) (lf 58827831861283)) (node (lf 1008919579920498832) (lf 828743704423596040) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3408153) (lf 999900282413105174) (lf 3408153) (lf 3408153))) (node (node (lf 9731940489) (lf 8265123215508996046876) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 8855464095949909688410) (lf 16174817457) (lf 16174817457)) (node (lf 794719) (lf 7969786148149640167432) (lf 794719) (lf 794719)) (node (lf 3375433) (lf 882793494874718240) (lf 3375433) (lf 3375433))) (node (node (lf 8043492070650799079562) (lf 1080958476085968940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 1130534357749841932) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 7305631306099873546252) (lf 135805189808295) (lf 135805189808295)) (node (lf 3219847) (lf 104465013997610) (lf 3219847) (lf 3219847))) (node (node (lf 2885984291) (lf 900825483422728246) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1130514568285077542) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 6494019607249497178132) (lf 679987) (lf 679987)) (node (lf 1116991672695062580) (lf 8781650096957661364312) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 548875) (lf 119856096297018) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 119853881704502) (lf 12148056227) (lf 12148056227)) (node (lf 182524098150412) (lf 138000521297968) (lf 182524098150412) (lf 182524098150412)) (node (lf 206716307144808) (lf 6272586621870053474326) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 42333143932933) (lf 1117018061242564708) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 8486529200181396406336) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973368903) (lf 675614717875765256) (lf 5973368903) (lf 5973368903)) (node (lf 3309863) (lf 1071939182069088278) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 8264952087519248678956) (lf 12013756563) (lf 12013756563)) (node (lf 99517749035156) (lf 1117018059967381604) (lf 99517749035156) (lf 99517749035156)) (node (lf 123710025179297) (lf 882780300735184904) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473755) (lf 101166076461092) (lf 3473755) (lf 3473755))) (node (node (lf 87971467526284) (lf 7379562419573154644020) (lf 87971467526284) (lf 87971467526284)) (node (lf 13490495621) (lf 1130491477735243802) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860028488) (lf 999900281742016524) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 900805696441352220) (lf 1071964475802632260) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1597587) (lf 1116998270033264704) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1117024657037197366) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 138003609010270) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 6493992586751244533782) (lf 3187075) (lf 3187075))) (node (node (lf 139275) (lf 9150359765465805717532) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 9150566955237920948296) (lf 11879702699) (lf 11879702699)) (node (lf 729161) (lf 7453205256490795139080) (lf 729161) (lf 729161)) (node (lf 3424565) (lf 855777398023864346) (lf 3424565) (lf 3424565))) (node (node (lf 450583) (lf 7379562415175108132908) (lf 450583) (lf 450583)) (node (lf 1414162721943142426) (lf 1130496974085505032) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139264581) (lf 6124985642184786214924) (lf 57731139264581) (lf 57731139264581)) (node (lf 3228009) (lf 972878685722574886) (lf 3228009) (lf 3228009))) (node (node (lf 14966579351) (lf 918833287144243252) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 1130496975696117792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 7305586274501646270484) (lf 7584211051) (lf 7584211051)) (node (lf 1035922479140667403) (lf 999906882167226436) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 13221568645) (lf 112159515033676) (lf 13221568645) (lf 13221568645)) (node (lf 12416589961) (lf 119853881704506) (lf 12416589961) (lf 12416589961)) (node (lf 16174932169) (lf 1130534363252768862) (lf 16174932169) (lf 16174932169)) (node (lf 3227913) (lf 8191120063133374562326) (lf 3227913) (lf 3227913))) (node (node (lf 1695879) (lf 981870486714007580) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 9150566957436944203852) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558295504352788506) (lf 7969741112153366380552) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375425) (lf 891813892027105312) (lf 3375425) (lf 3375425))) (node (node (lf 1261056276323024904) (lf 981879283881033772) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115288670369) (lf 1130493675819008012) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273482311) (lf 828744804203675660) (lf 57731273482311) (lf 57731273482311)) (node (lf 3391859) (lf 828759099868315690) (lf 3391859) (lf 3391859))) (node (node (lf 106113677893777) (lf 1035926877456089140) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101460469257547055112) (lf 138001058660388) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 202317723713640) (lf 6272613642368306118676) (lf 202317723713640) (lf 202317723713640)) (node (lf 1008905279020367883) (lf 999906876395864132) (lf 1008905279020367883) (lf 1008905279020367883)))) (node (node (node (lf 1630343) (lf 1035951068658057312) (lf 1630343) (lf 1630343)) (node (lf 783720904639398026) (lf 8412616123096857378880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1080987069563076752) (lf 7969660047360073564168) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3244315) (lf 891817189890899990) (lf 3244315) (lf 3244315))) (node (node (lf 10805715081) (lf 9150566931048665137180) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 9150621008329054142554) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195727) (lf 891813890416492552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162443) (lf 891800694129475616) (lf 3162443) (lf 3162443))) (node (node (lf 1286173) (lf 864790088797044788) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1130488178931875862) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 7969732107153134878732) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3441021) (lf 891813893100847152) (lf 3441021) (lf 3441021))) (node (node (lf 11476967587) (lf 105560230330422) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 1130500274902138922) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 882806691967041556) (lf 2023635) (lf 2023635)) (lf 9328607286)))) (node (node (node (node (lf 1106053) (lf 9329000506) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 1035951066443415606) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871749) (lf 138001998348358) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712122552) (lf 6272613643467817746454) (lf 16712122552) (lf 16712122552))) (node (node (lf 81000834017446539126980612) (lf 1080990361923141643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1035933474525855808) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376022039) (lf 828747002958528520) (lf 6376022039) (lf 6376022039)) (node (lf 3309867) (lf 828750302701420570) (lf 3309867) (lf 3309867))) (node (node (lf 3556941843) (lf 900814488306368556) (lf 3556941843) (lf 3556941843)) (node (lf 170427993702422) (lf 9150666050922397696102) (lf 170427993702422) (lf 170427993702422)) (node (lf 1859683) (lf 891787499989942280) (lf 1859683) (lf 1859683)) (node (lf 3408225) (lf 972881984123240484) (lf 3408225) (lf 3408225))) (node (node (lf 6375612447) (lf 8486367063997741006900) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 1130500273828397082) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 972881982512627724) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1035913683047514123) (lf 108864000032838) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 872488965) (lf 1035937874518523976) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 1035933474257109050) (lf 15503515811) (lf 15503515811)) (node (lf 1827023) (lf 1130512371275055172) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 738672809240461334) (lf 3252619) (lf 3252619))) (node (node (lf 647199) (lf 7527082315773431414812) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 9150593976835685220424) (lf 11745452199) (lf 11745452199)) (node (lf 8120901705) (lf 8781370829800298774536) (lf 8120901705) (lf 8120901705)) (node (lf 3359031) (lf 999900282681540634) (lf 3359031) (lf 3359031))) (node (node (lf 10604437638) (lf 8486367059599694495788) (lf 10604437638) (lf 10604437638)) (node (lf 105565935485086) (lf 1130511267736879112) (lf 105565935485086) (lf 105565935485086)) (node (lf 13134604255219359170596) (lf 855765302456254476) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391851) (lf 891817190964641830) (lf 3391851) (lf 3391851))) (node (node (lf 2214846493) (lf 8486484157588052852788) (lf 2214846493) (lf 2214846493)) (node (lf 1646665) (lf 138001461280800) (lf 1646665) (lf 1646665)) (node (lf 7449960527) (lf 675621314945531924) (lf 7449960527) (lf 7449960527)) (node (lf 1116987273641295879) (lf 108864402686022) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 11074183301) (lf 1008926169741606919) (lf 11074183301) (lf 11074183301)) (node (lf 101166211170440) (lf 1035951066443415610) (lf 101166211170440) (lf 101166211170440)) (node (lf 16175079629) (lf 6051162634893771505672) (lf 16175079629) (lf 16175079629)) (node (lf 3244301) (lf 855780696290361366) (lf 3244301) (lf 3244301))) (node (node (lf 7600842271574581133446) (lf 8486367050803601473564) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 1117004865827848268) (lf 132503030849709) (lf 132503030849709)) (node (lf 1126021967331868874) (lf 855777396815904776) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3506497) (lf 101165808025632) (lf 3506497) (lf 3506497))) (node (node (lf 50031738740763) (lf 8486511174787770613804) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115221553312) (lf 1130500272888872972) (lf 106115221553312) (lf 106115221553312)) (node (lf 56631493189671) (lf 6272586616372495335436) (lf 56631493189671) (lf 56631493189671)) (node (lf 3252619) (lf 792726999885283370) (lf 3252619) (lf 3252619))) (node (node (lf 864779649745649808) (lf 1116991671688314932) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270279) (lf 137999715991588) (lf 14564270279) (lf 14564270279)) (node (lf 16175194349) (lf 7231844334202947633172) (lf 16175194349) (lf 16175194349)) (node (lf 1035926879402246196) (lf 8191327255104513048646) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 13490069641) (lf 1080987065200279648) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 9150503900445091135552) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 5903633718300100444168) (lf 1728707) (lf 1728707)) (node (lf 3440925) (lf 1071961174986047510) (lf 3440925) (lf 3440925))) (node (node (lf 1319057) (lf 8855446047466539712540) (lf 1319057) (lf 1319057)) (node (lf 12148170899) (lf 8486529217773582450784) (lf 12148170899) (lf 12148170899)) (node (lf 123160269373598) (lf 101164197412872) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375437) (lf 8781623044573571514400) (lf 3375437) (lf 3375437))) (node (node (lf 18143888187405) (lf 1026919677798301748) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 1130496975025029142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 828755799320117260) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359103) (lf 972881984928546864) (lf 3359103) (lf 3359103))) (node (node (lf 12013854883) (lf 981894675969933366) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1130511270018580522) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 891817189756682260) (lf 2056371) (lf 2056371)) (lf 123154362794038)))) (node (node (node (node (lf 1597573) (lf 981890281211904064) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 125351439925302) (lf 12148056197) (lf 12148056197)) (node (lf 15906480269) (lf 138003608961118) (lf 15906480269) (lf 15906480269)) (node (lf 2056411) (lf 7231844335302459260950) (lf 2056411) (lf 2056411))) (node (node (lf 95118293049477) (lf 1117019160754192486) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 1116998268758081600) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1540279456575832086) (lf 7969687068957837836296) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3178801) (lf 6272631660065350516762) (lf 3178801) (lf 3178801))) (node (node (lf 10537312403) (lf 1035922479140749356) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184565) (lf 138003608412254) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181459523) (lf 8191327221019652587528) (lf 7181459523) (lf 7181459523)) (node (lf 3375461) (lf 855777398829170726) (lf 3375461) (lf 3375461))) (node (node (lf 10805829787) (lf 8043681235024925491252) (lf 10805829787) (lf 10805829787)) (node (lf 4899528771) (lf 1130512368456482842) (lf 4899528771) (lf 4899528771)) (node (lf 16175177933) (lf 8191264172823892541452) (lf 16175177933) (lf 16175177933)) (node (lf 810742500255236140) (lf 111063023288394) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1409392645) (lf 1080973871060746312) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 1035937872303685690) (lf 12416508069) (lf 12416508069)) (node (lf 16040714443) (lf 1130525565549002822) (lf 16040714443) (lf 16040714443)) (node (lf 3416479) (lf 7969741119849947774998) (lf 3416479) (lf 3416479))) (node (node (lf 1302673) (lf 9150395794262824747036) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 9150611991234194735176) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930377) (lf 7969732104954111623176) (lf 136904298930377) (lf 136904298930377)) (node (lf 3506487) (lf 7969741125347505913888) (lf 3506487) (lf 3506487))) (node (node (lf 2214780937) (lf 8412616112101741101100) (lf 2214780937) (lf 2214780937)) (node (lf 175926222913568) (lf 1130525561388253192) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497435301) (lf 7969660049559096819724) (lf 130307497435301) (lf 130307497435301)) (node (lf 3285391) (lf 104464745562150) (lf 3285391) (lf 3285391))) (node (node (lf 35736342732817) (lf 8486511179185817124916) (lf 35736342732817) (lf 35736342732817)) (node (lf 57730333745223) (lf 1130522264463933472) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957436235982) (lf 6493947549655459119124) (lf 131957436235982) (lf 131957436235982)) (node (lf 98965375074356) (lf 118760007336024) (lf 98965375074356) (lf 98965375074356)))) (node (node (node (lf 1105927) (lf 1035947770123173978) (lf 1105927) (lf 1105927)) (node (lf 25841543503907) (lf 126450951569466) (lf 25841543503907) (lf 25841543503907)) (node (lf 15101141137) (lf 7305541231908302716936) (lf 15101141137) (lf 15101141137)) (node (lf 3244303) (lf 882806692101259286) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 8043681221830785957916) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 1008926170412744794) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956382669815962) (lf 765686710423339016) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195205) (lf 104464342908960) (lf 3195205) (lf 3195205))) (node (node (lf 87421711769747) (lf 9150611975841031946284) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 1130512367516958732) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 7305604284502109274124) (lf 131407143526599) (lf 131407143526599)) (node (lf 3449251) (lf 101166479114282) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453079184) (lf 123151745237046) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495625) (lf 138001058676774) (lf 13490495625) (lf 13490495625)) (node (lf 958547) (lf 720657311219318804) (lf 958547) (lf 958547)) (node (lf 98965375500340) (lf 8781650087062056714310) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 221195) (lf 1035953265466703883) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 981890278997311552) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352149) (lf 6493929528659879837704) (lf 14564352149) (lf 14564352149)) (node (lf 3211553) (lf 7969885235038023893014) (lf 3211553) (lf 3211553))) (node (node (lf 1812127763) (lf 9150620974244193681436) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703188) (lf 9150621011627589025888) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 909831587460890632) (lf 1843297) (lf 1843297)) (node (lf 3539277) (lf 855777398694952996) (lf 3539277) (lf 3539277))) (node (node (lf 88521223397525) (lf 1116991671687888948) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490495683) (lf 138001461198870) (lf 13490495683) (lf 13490495683)) (node (lf 66527500755017) (lf 8191120057635816423436) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473791) (lf 111063426596938) (lf 3473791) (lf 3473791))) (node (node (lf 8338730055520019054755) (lf 109958276907062) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 138000118644778) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1126035161941164210) (lf 7453376399873705295892) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 9329000502))))) (node (node (node (node (node (lf 286727) (lf 136347495350283) (lf 286727) (lf 286727)) (node (lf 10773132750418740527108) (lf 1008926169741606966) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1495237412451287052) (lf 1130512369932877872) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16645021926) (lf 972858890352525332) (lf 16645021926) (lf 16645021926))) (node (node (lf 1400971) (lf 1080989264223535204) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 1008911876761583680) (lf 130304007577771) (lf 130304007577771)) (node (lf 118761350267028) (lf 7453160220494521352200) (lf 118761350267028) (lf 118761350267028)) (node (lf 3162407) (lf 972859989864153110) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 810742494819418156) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 8855473108646722584676) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585320401457315872) (lf 7305793433487435923464) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359067) (lf 7305703376888051138596) (lf 3359067) (lf 3359067))) (node (node (lf 87971467575444) (lf 1035926877187293236) (lf 87971467575444) (lf 87971467575444)) (node (lf 13758963909) (lf 1130525562327777302) (lf 13758963909) (lf 13758963909)) (node (lf 13282196226605860044900) (lf 792710507210866700) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 810733704162213916) (lf 909834889216999492) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1335435) (lf 105562445267008) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 1117019159478976566) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 138002266832970) (lf 6375989323) (lf 6375989323)) (node (lf 3129454) (lf 720658410730946582) (lf 3129454) (lf 3129454))) (node (node (lf 7527046280383705464964) (lf 7379472334386467536924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 8412697192288196706376) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 855771899257683976) (lf 8120967257) (lf 8120967257)) (node (lf 3326257) (lf 7305658335394219212826) (lf 3326257) (lf 3326257))) (node (node (lf 12147925125) (lf 1008900880973905964) (lf 12147925125) (lf 12147925125)) (node (lf 172627285393450) (lf 1130491476527284232) (lf 172627285393450) (lf 172627285393450)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331)) (node (lf 3539301) (lf 882806693175001126) (lf 3539301) (lf 3539301))) (node (node (lf 12819095707) (lf 8855337974269622157364) (lf 12819095707) (lf 12819095707)) (node (lf 127007083520195) (lf 1130534358689366042) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080994217999302828) (lf 6272568606372032331796) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 981879282806915079) (lf 1071978769453793374) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 9463472261) (lf 1026932871938015243) (lf 9463472261) (lf 9463472261)) (node (lf 12416589989) (lf 1008926169741606970) (lf 12416589989) (lf 12416589989)) (node (lf 15101190349) (lf 1130534361910591562) (lf 15101190349) (lf 15101190349)) (node (lf 3383707) (lf 855777397755428886) (lf 3383707) (lf 3383707))) (node (node (lf 1695883) (lf 85769020948508) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 1117002666804592712) (lf 62125695672337) (lf 62125695672337)) (node (lf 1558297154224275530) (lf 7231871349203642138632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473723) (lf 792721502327144480) (lf 3473723) (lf 3473723))) (node (node (lf 5972860937) (lf 8265123224305089069100) (lf 5972860937) (lf 5972860937)) (node (lf 106115691389105) (lf 1130488178260787212) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757741613220) (lf 6051207673089068548108) (lf 129757741613220) (lf 129757741613220)) (node (lf 3457393) (lf 8781559997477323096102) (lf 3457393) (lf 3457393))) (node (node (lf 106113677910173) (lf 1026919678201331764) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259970569) (lf 1130494776941264932) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407076245678) (lf 7969687075554907602964) (lf 131407076245678) (lf 131407076245678)) (node (lf 981883680853491723) (lf 7969885260326791331908) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 1122439) (lf 1117012563684425818) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 7527172407557188288576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080977173958426768) (lf 855765302187819016) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3490073) (lf 101165136936982) (lf 3490073) (lf 3490073))) (node (node (lf 10805715085) (lf 8412697168098940895260) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 9150612001129799385178) (lf 16174686353) (lf 16174686353)) (node (lf 778331) (lf 792708308187611144) (lf 778331) (lf 778331)) (node (lf 3457353) (lf 7453376406470775062560) (lf 3457353) (lf 3457353))) (node (node (lf 981871590655615114) (lf 1116987273641803820) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161584323) (lf 1130496974890811412) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 7453205258689818394636) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375485) (lf 1071961176328224810) (lf 3375485) (lf 3375485))) (node (node (lf 2886000675) (lf 981890277923356726) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 1130525563401519142) (lf 50033081294923) (lf 50033081294923)) (node (lf 1666395640378834994) (lf 855777397621211156) (lf 1666395640378834994) (lf 1666395640378834994)) (node (lf 1116991671687872523) (lf 1071975465952804952) (lf 1116991671687872523) (lf 1116991671687872523))))) (node (node (node (node (lf 548883) (lf 123154631229498) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 1080983764853276726) (lf 15369281699) (lf 15369281699)) (node (lf 13758980293) (lf 1130534360165761072) (lf 13758980293) (lf 13758980293)) (node (lf 206716307144792) (lf 828747003898052630) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 42334217805837) (lf 126450951569419) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 1026926275271098432) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376071239) (lf 8781325793804024987656) (lf 6376071239) (lf 6376071239)) (node (lf 3326247) (lf 6051252716781923729434) (lf 3326247) (lf 3326247))) (node (node (lf 14161240211) (lf 8486313016404165951532) (lf 14161240211) (lf 14161240211)) (node (lf 101167217803412) (lf 9150666049822886068324) (lf 101167217803412) (lf 101167217803412)) (node (lf 15101321377) (lf 7453376393276635529224) (lf 15101321377) (lf 15101321377)) (node (lf 3490139) (lf 1071957877390688292) (lf 3490139) (lf 3490139))) (node (node (lf 1302559) (lf 8043645206227906461748) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 1130493676758532122) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076801099) (lf 101164465848332) (lf 61030076801099) (lf 61030076801099)) (node (lf 981870490002604060) (lf 909835988728627270) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1597603) (lf 981894679258415176) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 900825483422728250) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 16845881448) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 828752501456273430) (lf 3195139) (lf 3195139))) (node (node (lf 139271) (lf 810733698457960476) (lf 139271) (lf 139271)) (node (lf 11879702695) (lf 8412724213885960978504) (lf 11879702695) (lf 11879702695)) (node (lf 991321) (lf 7969714090555602108424) (lf 991321) (lf 991321)) (node (lf 3473717) (lf 855780696558796826) (lf 3473717) (lf 3473717))) (node (node (lf 86871553228934) (lf 8043645201829859950636) (lf 86871553228934) (lf 86871553228934)) (node (lf 105565935485086) (lf 1130500272620437512) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139264549) (lf 6272559594774731063308) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309929) (lf 999900283486847014) (lf 3309929) (lf 3309929))) (node (node (lf 14966841503) (lf 9150503893848021368884) (lf 14966841503) (lf 14966841503)) (node (lf 1035937878814244998) (lf 1130500274231050272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584211047) (lf 7453160227091591118868) (lf 7584211047) (lf 7584211047)) (node (lf 1035922481624170540) (lf 107764891058244) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 10000375941) (lf 1080976068271767563) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 1080983764853276730) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16175079631) (lf 5460866824533992112136) (lf 16175079631) (lf 16175079631)) (node (lf 3326217) (lf 765694407004733462) (lf 3326217) (lf 3326217))) (node (node (lf 1433759) (lf 1116978477548388380) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 9150593979034708475980) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12765570287405265141786) (lf 747672311913824264) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408193) (lf 909828290536620064) (lf 3408193) (lf 3408193))) (node (node (lf 1269787) (lf 8855419034664868462636) (lf 1269787) (lf 1269787)) (node (lf 106115624272048) (lf 1130494775330652172) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616135) (lf 8191029985643268849676) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424627) (lf 855780697632538666) (lf 3424627) (lf 3424627))) (node (node (lf 123705863938193) (lf 8855473082258443518004) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512069) (lf 138001461313572) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792662138928) (lf 6493974571253223391252) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 1008905281906409524) (lf 7969903275824812474438) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 1122313) (lf 1035951066443415563) (lf 1122313) (lf 1122313)) (node (lf 95669055742090) (lf 8486403099391829803072) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728595) (lf 8191020976244990836744) (lf 1728595) (lf 1728595)) (node (lf 3277083) (lf 972881983183716374) (lf 3277083) (lf 3277083))) (node (node (lf 11879456905) (lf 8412724189696705167388) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 1080983764853407834) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195679) (lf 909828288926007304) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195211) (lf 7969903254934091546656) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236565) (lf 900818886352879668) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1130491477466808342) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 738667311682322444) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473789) (lf 101166881767472) (lf 3473789) (lf 3473789))) (node (node (lf 12013838499) (lf 1080969471201902646) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 138001058709546) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 891813891221798932) (lf 2023603) (lf 2023603)) (lf 105562444922934)))) (node (node (node (node (lf 1138821) (lf 131950724382778) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 1080987063388209206) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 138002266783818) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708208312) (lf 6493974572352735019030) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 81000834017453136398098442) (lf 1080990363735162982) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693907620) (lf 8855473088855513284672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375923735) (lf 855768600722751496) (lf 6375923735) (lf 6375923735)) (node (lf 3440941) (lf 855771900465643546) (lf 3440941) (lf 3440941))) (node (node (lf 3557007381) (lf 981879282806997036) (lf 3557007381) (lf 3557007381)) (node (lf 1396146124410372118) (lf 1117024657037197418) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6913040483) (lf 8781541966586139164680) (lf 6913040483) (lf 6913040483)) (node (lf 3440993) (lf 999903581887512612) (lf 3440993) (lf 3440993))) (node (node (lf 2080595991) (lf 864790091615698996) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 138001058578458) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545428901930) (lf 999903580276899852) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85771235967004) (lf 1071965575314260038) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1409359877) (lf 1035937872303685643) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 1116998268757737530) (lf 15503581351) (lf 15503581351)) (node (lf 1958095) (lf 1130514570298343492) (lf 1958095) (lf 1958095)) (node (lf 3285391) (lf 828753600967917590) (lf 3285391) (lf 3285391))) (node (node (lf 81605370723245044590002182) (lf 8043591149838238384156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8486529204579442917448) (lf 12819226795) (lf 12819226795)) (node (lf 15101272265) (lf 6272631650169745866760) (lf 15101272265) (lf 15101272265)) (node (lf 3408183) (lf 891817190159335450) (lf 3408183) (lf 3408183))) (node (node (lf 2214780949) (lf 864785693569187884) (lf 2214780949) (lf 2214780949)) (node (lf 105565935485086) (lf 1130512367248523272) (lf 105565935485086) (lf 105565935485086)) (node (lf 13134604253569890156580) (lf 7231790286609372577804) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3441003) (lf 909831589474156582) (lf 3441003) (lf 3441003))) (node (node (lf 4362346527) (lf 8855419039062914973748) (lf 4362346527) (lf 4362346527)) (node (lf 48933166964805) (lf 1130511269347491872) (lf 48933166964805) (lf 48933166964805)) (node (lf 110620845065368920025317422) (lf 5903651739295679725588) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1116987274648551468) (lf 1071965575716913222) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 13221666949) (lf 1008926172358901850) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275464) (lf 1080987063388209210) (lf 101166882275464) (lf 101166882275464)) (node (lf 15101173905) (lf 6272523563778688778248) (lf 15101173905) (lf 15101173905)) (node (lf 3260685) (lf 7969786155846221561878) (lf 3260685) (lf 3260685))) (node (node (lf 1187857) (lf 864776897476165660) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 9150666036628746534988) (lf 12953460911) (lf 12953460911)) (node (lf 1126021967331868826) (lf 7305676339897124077576) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522881) (lf 1071957877122252832) (lf 3522881) (lf 3522881))) (node (node (lf 85231410240267290920763402) (lf 8855446056262632734764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 138001058463756) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 6493947545257412608012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 104465954062378) (lf 3375481) (lf 3375481))) (node (node (lf 1008894837821505680) (lf 9150666023434607001652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490512009) (lf 1130534359360454692) (lf 13490512009) (lf 13490512009)) (node (lf 16175194289) (lf 7305631310497920057364) (lf 16175194289) (lf 16175194289)) (node (lf 1035926877187244043) (lf 972886378143219782) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 900799099506311300) (lf 1117015861950873696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 8265123235300205346880) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 6051207670890045292552) (lf 1728659) (lf 1728659)) (node (lf 3490077) (lf 7305793441184017317910) (lf 3490077) (lf 3490077))) (node (node (lf 1450129) (lf 9150593952646429409308) (lf 1450129) (lf 1450129)) (node (lf 98968060313746) (lf 9150612004428334268512) (lf 98968060313746) (lf 98968060313746)) (node (lf 1008928926708908190) (lf 1071957875511640072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440973) (lf 999887085186564128) (lf 3440973) (lf 3440973))) (node (node (lf 1279039888305635348) (lf 1035926877187260468) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1613893) (lf 1130500273559961622) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 855777397084340236) (lf 57731273498697) (lf 57731273498697)) (node (lf 3383707) (lf 999903582692818992) (lf 3383707) (lf 3383707))) (node (node (lf 15235080355) (lf 1008916274136809526) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 1130512369530224682) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 972881983049498644) (lf 1859795) (lf 1859795)) (lf 123154631229494)))) (node (node (node (node (lf 1204359) (lf 1008911878707740736) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 1080989262411497526) (lf 15369412773) (lf 15369412773)) (node (lf 130305886822541) (lf 16845832296) (lf 130305886822541) (lf 130305886822541)) (node (lf 3113076) (lf 7305631311597431685142) (lf 3113076) (lf 3113076))) (node (node (lf 112711552835717) (lf 131950724382826) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 9150666030031676768320) (lf 1433647) (lf 1433647)) (node (lf 1540282755513368598) (lf 8191047997842755108872) (lf 1540282755513368598) (lf 1540282755513368598)) (node (lf 3211569) (lf 6493992588950267789338) (lf 3211569) (lf 3211569))) (node (node (lf 12147925139) (lf 94565113970732) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 1130480481410842632) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 972852293282758664) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 7305676356389798494246) (lf 3391845) (lf 3391845))) (node (node (lf 10805829783) (lf 8265042163909842763828) (lf 10805829783) (lf 10805829783)) (node (lf 5302198343) (lf 1130514567479771162) (lf 5302198343) (lf 5302198343)) (node (lf 16175177901) (lf 5682272796012252938260) (lf 16175177901) (lf 16175177901)) (node (lf 94567328563244) (lf 999917876880851032) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 2483134469) (lf 1117002667811340360) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 1080973869248479290) (lf 11208532105) (lf 11208532105)) (node (lf 14966972615) (lf 138001997692998) (lf 14966972615) (lf 14966972615)) (node (lf 3449251) (lf 747680008495218710) (lf 3449251) (lf 3449251))) (node (node (lf 1433745) (lf 864776894657511452) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1035937872572366920) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007624) (lf 738665112659066888) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522871) (lf 765699904562872352) (lf 3522871) (lf 3522871))) (node (node (lf 5972959255) (lf 8486403088396713525292) (lf 5972959255) (lf 5972959255)) (node (lf 21475369008) (lf 137997836943368) (lf 21475369008) (lf 21475369008)) (node (lf 129757741859012) (lf 8191020978444014092300) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342703) (lf 1071961176059789350) (lf 3342703) (lf 3342703))) (node (node (lf 53330676293661) (lf 1008905279691817012) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 999887086058979360) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436235950) (lf 828747003763834900) (lf 131957436235950) (lf 131957436235950)) (node (lf 98965375107124) (lf 1071975471321563224) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 73735) (lf 1035947767908483083) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 1080990361923141690) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174882961) (lf 5534689829625983565832) (lf 16174882961) (lf 16174882961)) (node (lf 3260687) (lf 891813891356016662) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 8412616103305648078876) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 8855446081551400173658) (lf 16174686381) (lf 16174686381)) (node (lf 1826911) (lf 8781415865796572561416) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 1071961175657136160) (lf 3162439) (lf 3162439))) (node (node (lf 120407194837147) (lf 1035922479409578028) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570650179) (lf 1130514566540247052) (lf 5570650179) (lf 5570650179)) (node (lf 127008828350631) (lf 6272613637970259607564) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473785) (lf 891817191233077290) (lf 3473785) (lf 3473785))) (node (node (lf 1008911880453062800) (lf 126450682773558) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119310502109321) (lf 138001461329958) (lf 119310502109321) (lf 119310502109321)) (node (lf 958515) (lf 6272631656766815633428) (lf 958515) (lf 958515)) (node (lf 1080962875676033076) (lf 1071965570348154950) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 352267) (lf 125353386131556) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 8855419045659984740416) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14161584277) (lf 828744803935240200) (lf 14161584277) (lf 14161584277)) (node (lf 3244321) (lf 8191246163922941165590) (lf 3244321) (lf 3244321))) (node (node (lf 10134659219) (lf 1080949679992946716) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 1080987063388291168) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018337) (lf 972881982244192264) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359063) (lf 7305676355290286866468) (lf 3359063) (lf 3359063))) (node (node (lf 88521223397517) (lf 900818886352912436) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 1130511268676403222) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642341) (lf 765688909446594572) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506559) (lf 118760007991384) (lf 3506559) (lf 3506559))) (node (node (lf 1351717) (lf 1080973869248479286) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1130534359763107882) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 991349) (lf 7969885233938512265236) (lf 991349) (lf 991349)) (lf 131950455947318))))) (node (node (node (node (node (lf 548871) (lf 136348770959414) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 1026940568519524406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 182524098199564) (lf 1130514568956166192) (lf 182524098199564) (lf 182524098199564)) (node (lf 2039929) (lf 999880488116797460) (lf 2039929) (lf 2039929))) (node (node (lf 1663115) (lf 1117018059967332359) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8855446067257749012544) (lf 95119232770189) (lf 95119232770189)) (node (lf 14094467220) (lf 7969669054559328321544) (lf 14094467220) (lf 14094467220)) (node (lf 3211559) (lf 8781623039076013375510) (lf 3211559) (lf 3211559))) (node (node (lf 12013723795) (lf 7379508371979579588652) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918116) (lf 9150621013826612281444) (lf 101167217918116) (lf 101167217918116)) (node (lf 193520556769312) (lf 7969876220142187741192) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391835) (lf 7969786163542802956324) (lf 3391835) (lf 3391835))) (node (node (lf 87971467575436) (lf 1080962874132086836) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907840344261) (lf 137998776467478) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282160193960349040712) (lf 104465953816588) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 85771235541020) (lf 999906881764573252) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 1597579) (lf 1080969472745799744) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 131948912394294) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 138003206357080) (lf 7449731147) (lf 7449731147)) (node (lf 3129438) (lf 8781370837496880168982) (lf 3129438) (lf 3129438))) (node (node (lf 7527046286980976582794) (lf 8043555121041219354652) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 981894677043822664) (lf 7449468971) (lf 7449468971)) (node (lf 794713) (lf 7231844327605877866504) (lf 794713) (lf 794713)) (node (lf 3375413) (lf 6494019610548032061466) (lf 3375413) (lf 3375413))) (node (node (lf 810733704834072708) (lf 1080958476085575724) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 172627285393434) (lf 1130493675550572552) (lf 172627285393434) (lf 172627285393434)) (node (lf 1035953273856082082) (lf 5903624713299868942348) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424615) (lf 891813892429758502) (lf 3424615) (lf 3424615))) (node (node (lf 14966579355) (lf 9150485879449511854132) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 1130493677161185312) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 828744804740546580) (lf 1957999) (lf 1957999)) (node (lf 981879286095626284) (lf 130854232637544) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 10000343173) (lf 1035940071326973963) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 1026940568519524410) (lf 11879620745) (lf 11879620745)) (node (lf 16174932173) (lf 138003608305758) (lf 16174932173) (lf 16174932173)) (node (lf 3178761) (lf 7453250300183650320406) (lf 3178761) (lf 3178761))) (node (node (lf 1302663) (lf 1116978477548355612) (lf 1302663) (lf 1302663)) (node (lf 62126769446929) (lf 9150666034429723279432) (lf 62126769446929) (lf 62126769446929)) (node (lf 1558297154224275482) (lf 7305658325498614562824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522875) (lf 104465953980448) (lf 3522875) (lf 3522875))) (node (node (lf 5972959241) (lf 8412697176895033917484) (lf 5972959241) (lf 5972959241)) (node (lf 106115691389089) (lf 720652914045222924) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 6272568601973985820684) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 972868785957175334) (lf 3482023) (lf 3482023))) (node (node (lf 123705863954589) (lf 8855464075059188760628) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745161) (lf 1130496975964553252) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 8191048004439824875540) (lf 1974385) (lf 1974385)) (node (lf 981883684142137396) (lf 891820485338775620) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 1237127) (lf 1026943869403299936) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8043681241621995257920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069697327248) (lf 7305577260705321746440) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3162395) (lf 1071957876451164182) (lf 3162395) (lf 3162395))) (node (node (lf 11879456909) (lf 8486484144393913319452) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 1035947768177016922) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 778319) (lf 104465953783816) (lf 778319) (lf 778319)) (node (lf 3490121) (lf 7969885240535582031904) (lf 3490121) (lf 3490121))) (node (node (lf 981870491076804746) (lf 9150666019036560490540) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235326147) (lf 138001461182484) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 855774098549407756) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391869) (lf 8781541985277836836906) (lf 3391869) (lf 3391869))) (node (node (lf 3422871587) (lf 1026926274868150326) (lf 3422871587) (lf 3422871587)) (node (lf 58829979623499) (lf 137999850209318) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 855780696156143636) (lf 2056439) (lf 2056439)) (node (lf 1116991672963498036) (lf 1071978764487688286) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 548899) (lf 125353654517818) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 1117012562409111606) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906480331) (lf 16845881528) (lf 15906480331) (lf 15906480331)) (node (lf 136905775325369) (lf 7969687076654419230742) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 80999653353768227677749252) (lf 126453166194790) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 8855464081656258527296) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376071191) (lf 5903651732698609958920) (lf 6376071191) (lf 6376071191)) (node (lf 3162411) (lf 6272613645666841002010) (lf 3162411) (lf 3162411))) (node (node (lf 7748434236364146507923) (lf 810742498040643628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1080990361923174502) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272225) (lf 7969885227341442498568) (lf 15101272225) (lf 15101272225)) (node (lf 3318163) (lf 891817190830424100) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 8265006135112823734324) (lf 2214846491) (lf 2214846491)) (node (lf 15369609413) (lf 1130494776270176282) (lf 15369609413) (lf 15369609413)) (node (lf 61030076604459) (lf 1071957875780075532) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008892087498440732) (lf 972886383511928902) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 7158066364012550996100) (lf 1008916276754251848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 981890277923356730) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695947) (lf 130854635348078) (lf 1695947) (lf 1695947)) (node (lf 3219847) (lf 7969732112650693017622) (lf 3219847) (lf 3219847))) (node (node (lf 647175) (lf 7084360458003596869660) (lf 647175) (lf 647175)) (node (lf 12819243183) (lf 8486511190180933402696) (lf 12819243183) (lf 12819243183)) (node (lf 6510288969) (lf 8191075019440519381000) (lf 6510288969) (lf 6510288969)) (node (lf 3506485) (lf 882806692369694746) (lf 3506485) (lf 3506485))) (node (node (lf 86871553228934) (lf 8265006130714777223212) (lf 86871553228934) (lf 86871553228934)) (node (lf 12886466734) (lf 138001058430984) (lf 12886466734) (lf 12886466734)) (node (lf 57731139018789) (lf 6493920523659648335884) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342697) (lf 101166210678822) (lf 3342697) (lf 3342697))) (node (node (lf 8191210140627843104918) (lf 8265123228703135580212) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177416278150) (lf 138001058627616) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584210991) (lf 7969669061156398088212) (lf 7584210991) (lf 7584210991)) (node (lf 94565113888779) (lf 972886383914582086) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 11074117765) (lf 1117004866834595916) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275492) (lf 1117012562409111610) (lf 101166882275492) (lf 101166882275492)) (node (lf 15101173961) (lf 5682227753418909384712) (lf 15101173961) (lf 15101173961)) (node (lf 3178765) (lf 8781415873493153955862) (lf 3178765) (lf 3178765))) (node (node (lf 1695903) (lf 8043645193033766928412) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333678096) (lf 9150611993433217990732) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610245066907) (lf 8781397851398063046664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440961) (lf 972878685319921696) (lf 3440961) (lf 3440961))) (node (node (lf 32437539397651) (lf 9150566939844758159404) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115624272032) (lf 1130496974353940492) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029942616103) (lf 5903651734897633214476) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473779) (lf 7305703380186586021930) (lf 3473779) (lf 3473779))) (node (node (lf 123708011454621) (lf 9150620987438333214772) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502125765) (lf 1130514568150859812) (lf 119310502125765) (lf 119310502125765)) (node (lf 202317723713584) (lf 828750302298767380) (lf 202317723713584) (lf 202317723713584)) (node (lf 1026919677798285323) (lf 909835983359918150) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 9740205138888510980100) (lf 123154631311456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94569476931722) (lf 900825485704495168) (lf 94569476931722) (lf 94569476931722)) (node (lf 745555) (lf 666607518621007880) (lf 745555) (lf 745555)) (node (lf 3293467) (lf 999903580947988502) (lf 3293467) (lf 3293467))) (node (node (lf 1187977) (lf 8486511165991677591580) (lf 1187977) (lf 1187977)) (node (lf 3959840787) (lf 1117012562409242714) (lf 3959840787) (lf 3959840787)) (node (lf 123160269373646) (lf 972878683709308936) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260747) (lf 8191327234213792120864) (lf 3260747) (lf 3260747))) (node (node (lf 18143888236557) (lf 981883680853508148) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1130493676490096662) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 828753600296828940) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506557) (lf 1071957878195994672) (lf 3506557) (lf 3506557))) (node (node (lf 15235063971) (lf 1116998268757737526) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 104465014104106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 972878684514615316) (lf 2056419) (lf 2056419)) (lf 109960223064118)))) (node (node (node (node (lf 1204357) (lf 136348770959418) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 1117015860944044086) (lf 11611185285) (lf 11611185285)) (node (lf 15906480325) (lf 138003206307928) (lf 15906480325) (lf 15906480325)) (node (lf 136905708208312) (lf 828750302432985110) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 95117487743109) (lf 1117019160485757030) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 9150620994035402981440) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1540282755513466950) (lf 7305604282303086018568) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3457325) (lf 7305631313796454940698) (lf 3457325) (lf 3457325))) (node (node (lf 3556941829) (lf 1008900880973873196) (lf 3556941829) (lf 3556941829)) (node (lf 170427993604118) (lf 137998776573974) (lf 170427993604118) (lf 170427993604118)) (node (lf 7181475939) (lf 8191264170624869285896) (lf 7181475939) (lf 7181475939)) (node (lf 3490145) (lf 104464611344420) (lf 3490145) (lf 3490145))) (node (node (lf 6375596059) (lf 8855301945472603127860) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 138001461231642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630361895557480490) (lf 104463000731660) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1116978478555529244) (lf 972888582535184458) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 2483101701) (lf 109960223342664) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1008916274136809530) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1130534361507938372) (lf 13893198023) (lf 13893198023)) (node (lf 3293443) (lf 855775198732140566) (lf 3293443) (lf 3293443))) (node (node (lf 1187979) (lf 8264952078723155656732) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1026930673317609544) (lf 16040452267) (lf 16040452267)) (node (lf 16711950553) (lf 6493992579054663139336) (lf 16711950553) (lf 16711950553)) (node (lf 3424567) (lf 738678306798600224) (lf 3424567) (lf 3424567))) (node (node (lf 1543675913) (lf 8855301941074556616748) (lf 1543675913) (lf 1543675913)) (node (lf 12819218590) (lf 1130514566271811592) (lf 12819218590) (lf 12819218590)) (node (lf 13134604255219358924836) (lf 7305577262904345001996) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3457387) (lf 972881984257458214) (lf 3457387) (lf 3457387))) (node (node (lf 4362346525) (lf 9150566944242804670516) (lf 4362346525) (lf 4362346525)) (node (lf 57729259987013) (lf 1130512368859136032) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192058063) (lf 6051225691885624573972) (lf 132507192058063) (lf 132507192058063)) (node (lf 1116987274916986924) (lf 111063425941578) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 13221798021) (lf 1008926172627337306) (lf 13221798021) (lf 13221798021)) (node (lf 101166882259080) (lf 1117015860944044090) (lf 101166882259080) (lf 101166882259080)) (node (lf 16174915729) (lf 6493884492663606050824) (lf 16174915729) (lf 16174915729)) (node (lf 3162383) (lf 792716004769005590) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 8855301932278463594524) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 8412724223781565628506) (lf 16174686383) (lf 16174686383)) (node (lf 1126021967331803290) (lf 7453250292487068925960) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3547567) (lf 972881983854805024) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 9150593961442522431532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 138001461116940) (lf 4765294659) (lf 4765294659)) (node (lf 13208364209916567371846) (lf 828747003226963980) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3408249) (lf 891813892698193962) (lf 3408249) (lf 3408249))) (node (node (lf 1008911880453079196) (lf 109955995090998) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119310502125705) (lf 1130496976098770982) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177905) (lf 7453205263087864905748) (lf 16175177905) (lf 16175177905)) (node (lf 1035926879670681652) (lf 8781623065464292442182) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 1138699) (lf 1117015862219309152) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 8412697187890150195264) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 3522845) (lf 8191237156723686408214) (lf 3522845) (lf 3522845))) (node (node (lf 1204243) (lf 9150611967044938924060) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1035951066711900256) (lf 1482805) (lf 1482805)) (node (lf 123160269275294) (lf 882809989696618504) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457357) (lf 855775199671664676) (lf 3457357) (lf 3457357))) (node (node (lf 1279038238836817932) (lf 98963160481844) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530505183301) (lf 101165137043478) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 7305676342096147333132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408255) (lf 107764891713604) (lf 3408255) (lf 3408255))) (node (node (lf 12013887651) (lf 1026930672914726966) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 1130514568553513002) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 999903580813770772) (lf 1859763) (lf 1859763)) (lf 126452897726518)))) (node (node (node (node (lf 1335431) (lf 1026926277217255488) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 1117018059967332406) (lf 15369281669) (lf 15369281669)) (node (lf 1062962225558880396) (lf 138004682702958) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 7453205264187376533526) (lf 2056429) (lf 2056429))) (node (node (lf 112711552966797) (lf 136348770959466) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 918844282260521032) (lf 3288719403) (lf 3288719403)) (node (lf 1540282755110715414) (lf 693629116385280008) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 3244337) (lf 855774099488931866) (lf 3244337) (lf 3244337))) (node (node (lf 99516339626117) (lf 1080958476085542956) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711688377) (lf 1130484879457419272) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 8781623031379431981064) (lf 15369789635) (lf 15369789635)) (node (lf 3424613) (lf 8781415882289246978086) (lf 3424613) (lf 3424613))) (node (node (lf 12819112095) (lf 8412616116499787612212) (lf 12819112095) (lf 12819112095)) (node (lf 6912811079) (lf 999883787524096026) (lf 6912811079) (lf 6912811079)) (node (lf 15906676941) (lf 5903633724897170210836) (lf 15906676941) (lf 15906676941)) (node (lf 94567328596012) (lf 118759604682840) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 4630618117) (lf 1117002668079775816) (lf 4630618117) (lf 4630618117)) (node (lf 12416589991) (lf 1117002666804314170) (lf 12416589991) (lf 12416589991)) (node (lf 16040714439) (lf 1130534361642156102) (lf 16040714439) (lf 16040714439)) (node (lf 3482023) (lf 8781397859094644441110) (lf 3482023) (lf 3482023))) (node (node (lf 1695889) (lf 918820090991263772) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8855473093253559795784) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 6272640657369000624136) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 8781415878990712094752) (lf 3359035) (lf 3359035))) (node (node (lf 5972877321) (lf 8855337969871575646252) (lf 5972877321) (lf 5972877321)) (node (lf 21475368992) (lf 1130534357481406472) (lf 21475368992) (lf 21475368992)) (node (lf 129757741858980) (lf 666609717644263436) (lf 129757741858980) (lf 129757741858980)) (node (lf 3375473) (lf 7453376409769309945894) (lf 3375473) (lf 3375473))) (node (node (lf 4362346513) (lf 8855446060660679245876) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 1130525562998865952) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317645164718) (lf 855768601528057876) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 900818890580885556) (lf 122058542219358) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 188423) (lf 1035947770391609434) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 1117019159478976570) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079569) (lf 5682263782215928414216) (lf 16175079569) (lf 16175079569)) (node (lf 3293455) (lf 909828289865531414) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 9150485866255372320796) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 9150593986731289870426) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338139) (lf 855780695350837256) (lf 6510338139) (lf 6510338139)) (node (lf 3227975) (lf 7305793446681575456800) (lf 3227975) (lf 3227975))) (node (node (lf 120407060603027) (lf 8855473077860397006892) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644392003) (lf 999876090942701580) (lf 6644392003) (lf 6644392003)) (node (lf 135805726941383) (lf 828750301761896460) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539321) (lf 909831589742592042) (lf 3539321) (lf 3539321))) (node (node (lf 1335331) (lf 131948912001078) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 1130511269750145062) (lf 14564270217) (lf 14564270217)) (node (lf 811091) (lf 6493992585651732906004) (lf 811091) (lf 811091)) (node (lf 1080962874132037643) (lf 1071967769371410506) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 614411) (lf 125351439925259) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 9150566950839874437184) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564237461) (lf 855766401699463176) (lf 14564237461) (lf 14564237461)) (node (lf 3277089) (lf 891795196571336726) (lf 3277089) (lf 3277089))) (node (node (lf 10403094675) (lf 1116978477548781596) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 1117015860944126048) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520556818520) (lf 999903580008464392) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408215) (lf 7969759141945038684196) (lf 3408215) (lf 3408215))) (node (node (lf 86322065875085) (lf 981883680853540916) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 1130512368188047382) (lf 13758931139) (lf 13758931139)) (node (lf 62129454227529) (lf 855780695619272716) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539327) (lf 122058542874718) (lf 3539327) (lf 3539327))) (node (node (lf 55528894275619) (lf 1117002666804314166) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 138001058758704) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 8191246162823429537812) (lf 958565) (lf 958565)) (lf 131950724382774))))))
set_option maxRecDepth 524288 in
private def p32342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb25b4cbad02762cb2003c00716e51e96153807d180e2f3c5dc8c4104ea038421690a6800f2eac5f58b9117f22fdc07082a300f603ec21684c1000d199e30f87a50cce02045b48be90572307c14a90bf83e209c2855c3cd072d2fa65b487a50c3e2fa40c690ab1786432414a8c0d856a0cda5f4cbe9181a307e85f832e97d32da45f4866701021e94139861f057e0a5415a8271005242845d2807b21a22ff40708bc32182307a868c2b50cce0204138801f0e8a108484e80d3035a312a5fec2a100c243448534b6996d2063433387a5050e2ff403e828b181a0a7c0d68c4b213a06a45c4805f033e2f0c07080b50cae18ac34d827321a70b24868c339065d42be0be90c696d342bc5b490d1167d2da619b80c916d143461248c1e97ab1d8434246678cce03045ea46678f4a43348648bc30c3e199c14c8bd503522e2409d90d097ab1e9486682af17a943461238b3e97ab42fc1994b638ec619a2333cb630f4a43348648bc301b242ac157807904e6186c140827117aa00a4016803d21422e940b7808f0c9e18ac33390d10666033c0d681a907fa312c5c48c4501f613040ab50d18f4a42fc866c61f052e0a6c04282b52199433e14d90cd83d609c2865c7610db91bbe0ab80b50cd218d63b18658800f055c334866d0c5e18d432c86ef016a001c1f550c9833e0abc1a483328f4b1e9460f50c78c3642e60418164986f0cdc15783528f4b1e9403280c9167e430485c8bc28f4b30dc86087a5181a430e1a2832ea183067c1a383328f4b42cc5fe87a504ea2f5461b8bc304922cfc85cc337035242c609d8b88a143069484a4c378f4a42cc5fe80cd055e303413a8bd5065e0d1c5e18b6904922cfa5b4c14102762da45c4892381fa04b23d2d0b912461e9419749238c361e9c85880bb035a06a40d2819f18962e245d280fb186e43023d2c337067242cc5fe861b2172248c4a582610f4e1e94858807d214142e685990b917f9428605e80d1055e30348508bc3068e307a860cc452096125461f50bf868a307a859c085216542e61978339217242c430d807d217e312c19b80bd0186034414e82b9055e2fa46068061218142fe03e832f067242fc85c90b1066e427430d80c301a20a7415c82af21522fa46068ba500c2429c26080db21863112862c41107f5430e1fd841116c542fe85c861b09ca312c85f833301a213e285fc4e518962e2402f90b92162186c19c90bf017a030c068829d055e0ad46068bfd00fa43068509021178542fe85c8336a17b18e434550bb8a2e164483cd0790e6142e60d684e5189542de3bb87338ed21cca85ac68b016a18e432f50a98c3642a2859c2b504d942c685590af9786307c856c347065d42ae0c6861b031e06445d28b89010642a60828168a14f0b24852c0b521471a6c3b08656a143186c07082c90d361a8431586350cae19fc05a909d189613d427d81c302d642840b28ba4986f2e945e190a1213a01ec30d84c1114e055c0c381850cda0134052863507fe1bbc1f58359083230da850c16b02da05bc5b48b63213f0134050509d8c3610a42128c3f2096311284dc0c701920cda3a2c0bb017a0cda31fc63f0e89426683d8624a12f087482450958c36424e0418168866317bc2f38566865f0cc4066832ea1230af42e2908f819e0cca35ec3850901190e32186bca0df41bc35f41f383e607d42fd508da0ee13fa845ce811c72153c73f5089863e184a843c4b90c2142160dc8500a10741ec313508182a205d280ac7570c7718ec3b39014a0ff1d5c354c7690d5141f607981d88d57187428186ab0ecd41ee3b990798c8a1d963b2861ca0ef4194389507583da00ba365c6450d9541ce36586b38eea1aca3b5c76b0c391aae3b487128c7b1aac19f863d0d9d41c63b9906f8eea1a9a836c2fb03df18740f786aaa0d706f4834c33f20cf1b34832c63b0ece18723a6c12b062519963a685e48c83190433247058eea1c12831c63d0d6e0c4a37ec7750df919ce33990618eb61aaa82fc0290056149a82ec1cb0132061a82dc4a720b304ac24c50578bde188282ac2b304d5414e2f49051896e1842235c6230b961dcc3ba873e88c3118405f846aa09f02140f5904d856a09aa825c087086e0da41fe504986320c1a823c0fd024d411616590438d0a41063b0869aa07f02fc06781d4875301ac1d4503d80ca03ac03a503b818a032c01750398c3a1c7c0f7c75b0ed507b60f681ef0bf540de0358437075140d603586110c060ec2819c06501e60f7c03a50318882034a817c1a109e1185e3018616a05b03ac0ce81d483bb03ac03283dd00e9075e0ee80bb03ad40ae25d8618a0531434813c43308d1409659b84c11675406e04383632035408e21884f380d60f341b083aa89df13cc06784eea0430684286843309e9407e032843107aa0eaa80ec06501de0f6c03a501b881a10bc1fb50198c3a0cf43b387690d9918363b3863b0eae183280bc4b10c1940562fe861ca02717c4310501187ce1314807c61d0e0a40363ba8764a0170adc13650098bfa182c29990078eae1c763b4871ca00b168c31050038892116c06950018c163ffe3128ffd8eaa3fee3ba87729ff317f4256860c9fef04340b14ff588e611d40174ff38bfa18327f8c2c30ba13fbe17683249f833f047d885551e713fb60f882b3046d3fae26f8fe988de1312304c5fd0c11) (ReplayFast.packedGroup 6 0x11403a8081014a113c0ed4ad1a1662b440c890ad17552b4603082a316d2429247cd12317962f140308667084e01fc5ec80430546187c13990cd11f20a541248bfb1656172406f90a5031a064405690af175523e6866808104e6448c5e28667084e01fc02180070c3e186c2f785e7056a09c48748029214244945fe80e1171617642b38bc10b92153c57488f9161e0f9c04f8ad0a24b06440ca8b8aa2472f14333842700fe2f64021800722462dcc04282b504da09c4874827300522db485080e116d6063c5fe51238b1e2e1a880c69121bf437c1654b878c3e17bc2f385d90ace2e1c60bc5c90a9e2c3a5e5cbd916f2436c87480d1033e0cbc5e581950332186c5ca910118352f2e5ec90db21d20ad4061832f0672067c3a28bc50cce109c03f80430546186c5f687a516aa42bc5ca80fb2042306c2608bcb01be2cbc0229033091e305a5e5c06117fa02d413982750cb22f2c317804f0cd202840b58156969709d45a55121808e40f25e2c007178a2f6a88fc61b032a06645c78be5220344048634bc5800e2f148568ba8978b199c003804317b2447c5eb8b7100be109c03f82a301c206445f385c9214a09d45e2824902762ca288fcb7100be109c03f82a3010a0ad4136827104e600a48508b8f032a43a45d480e1214a17245f3511d97c6155461c511b8ec61942852d0a50595446606d911792962d32806c5550a9e30f23b9c5e50c3a40343a446458c8a1dcc313471b9ff61c6a88ad0390a65444e02780a0a22301f403081e517d6099c343910f8ec61a42886c56715cd442e02283d500e9436686c8688a213073c1a9510780c22faa882cb03161d440e5f18b3717d6037c82250ff92ba16ac05750fd8cae1d8432750fb81b609ec1654a5b8b56296a47cc61b15d229740a888f8a1f300cc001806f045a191c007862b0dba0e8a4a5c42f129543de213842b1871000e342868b0c5618e432386e1000543d632d80b4a18b02d432b865b0c5618cc32386df0007000c03750a9816a0e8c32d8c0d8ea61b7a601c1a9066d2ffe0ef827097d70794116404380862f660d48bc980ce04ca4a5c0810c364312021c94b00862cb406e90a9175902ae0c081d28087001c33390f5008630344a580d517fe01145ec8beb0102187c2f785e70492159c6058bc90a7e0a542a780ab01492c0e12f8a5c815710642088c03180e14bc2c78b0280872dd44a580d5015643d4333800717b20aa42f785e7019a06b40d2819f18122e4c5d680fb01ba2cb486d82490ace302c2a780450102018430f8bc903c208b4343862f0c5a43dc016835504e2004414a8043014a106460150f7a03e43ce24a8c04929743d4040866721e6001c5ec82a900c2252c066818d034a2e4c03d80b50cb618cc3448c0b0a9e08b40ef81e504e22faa4a5d0f50102001c5ec866721f230345f5833701a243ec4a590f6a1f70794154806121f643b45c990f30552018434486330cb602d40cb90eb181143e603d807d17262fac84a82b5005209c287bd0f30552018405a865b0c661a2419b82b517d6079487d50a9a1ee0cba4a5c0812152252c8578baca1eb199c879800717b20aa4030861b219a2d4c859807917d60cbc87c90fd21ea02d419b80c301a242a45d690ff16ea252c0cc90c7181244060e784f4a153063c0c88b9321522dd287fc61b21da2e4c0cb84f9181143f60f282a900c2196c319868921f708b42a78c0aa1f30cbc5a980d9175a43de1a38bfea1eb01e40c6819f016a03645d650f38c36109c2158c0720963012878c0d3004604ba877c58f06b613041f750ed810642a2875c61b09f1001e15c800717d3063419b40af92be16c44b140078cce2fa400382b9015e43a60cf8336815f436c86690b3057208ec121832f066e0ce40d681a9015e43a43d28b49168604ec58e50e9975a2cb409d8b748f4b01f413b80db000902be30d80af084e10b421587a5209630ea5f4c007219a42cc15c866717d20cda873c0f701f642845c850e59736412c5ce50d5a1aa02d2871c08f0592438632890df8ec61a7286ec087085e034a003c0070476435c0cf90db86a60cba54aca990b622a5286cc7530cb5435e15c8336a1ab197c16686a38c721a8a868d0d1174206645b550d1832a065c5c2400380060e8a002c2a30c360b24853869b000a017c031862b16e62dfc347904b04ce163c5c04c1f80f601f45c840078572001c19b4ba78b6224324a5cb93032a2dd2056cb91032a2dca003c1a9033e001c5b78ba702762f2c1218b26800f067c0d48007175a2dd409d8b2d04862ffa003c6670572020485f800717d2078c153807d033e06940d481ad031a033c30f829500d2186c2f785e704ea02b4197823706720b242b2869b209618ac34782670b1e2e0402f87a4815b020430d80ad01c2252c8628bb897d3067c0d281a9035a06345f58b9116e62fe45d582a300f6017c21680e1016a195c315869b05460cbc19c82cf16d317245fd466d8e7619b24a5c2a700fa186c213858f1296099c348862f0cb202d40708b8b09822efa003c029214200b400c861f0572020485f82950cce186c119832f0e8a0cdc19c80a50142033c0c681ad0352067c1ff816b07fa0d4c12185d9000e2da45ba8b6f16d62e045c282750b1e13044a54b6980be1e942c78b6912c616b44ae4b698b1e186c5b48275171a2f445e984c10b92)) (q (ReplayFast.packedGroup 6 0x2e548648b8b1826092c60190e6a217073c1a850e7a1ce2daa882c2eb05f3180417c4bfd89c6189a5c6cbfd17194096607823b047e2f3413a8c0097fb010c13990db17e230545bd8c0f204a09d413c8c0116ae092c5fe8b30a2072c3c61250ff82762eca87ccc25084e30c286dc08321b54096607808304e62f341248245166230048128b5704ee2fc40f5826ea04b30545bd8bfd97fa4092876c1a5066d2e361398b972166304c19b8b910352067c5b58b8b172a2e34873c13b1645436e137826d0052033484a50d3878a00e403750d189621836306861ca15b066c857509f8d621b5c3af8ff8a01315cc8044b8d849609245c98275171940368068bb3033605a407f9025826e2d9a806cc15186b04ec5bd4c15834643b25fec0830c3603fc0bf81668087304c0d28bfd00860cca609c2bd055e0012021c1a500860b5419b4043834a2fcc0214bfd834a0afc0028bf3857a0cda5f4c2ed064d2f9e5c8858f17392f968128b2297c713944a74a5d94ba2f1a5f0c5ef0bce2f5e2b585c497a710d40694bcf853e0a845eb4bc7857e001415e832f169343a41a94a5da1660afc5a48005057a43046018337019e06340d281ad0b8a170460f85c7178e090c2b088f9179e2dcc5908b6d170a0a7c02e8a5d21492f3e47c805f179e2eac5df8bb7053e10a48524bcf80be2f2c14f90a514ba04ec59d4bcb82762caa52ec429084a2cd452e8c38978f186c2f785e716e22f5c5d48be50ad6017c14f80e1209642942128be2978303fc8504b658176030484f4b49978e01945b28b55057a430411590b30bde179c19b8bc10176033c06d80e10b8a2d24885856a978f2d945aa82bd218242cc47c8bc1857a0a8411580610bde179c19b80cf035a17142e085c7034a15ac60f839917824294325842517f12f1603381a902592f0615e82a100c22ff421085c50b82151c2e3904517d52d965aa82bd17d12d5615f800496970bac5b2462b8c562d2c5a74a5d8c36412c342c13b16fd192e30d8bf720962fd231cc61b07f62c3c1ff8033012118be3a986888c5709ec13b8bc6815f1d4c32540ad8c362cdc8258b34800b0cbc0578007015a2f8c333804317b218ac3428bd700fa186c8258be10856179c2f7856f22322dc4317861f06720d1c5d48191000a17645f3825f0b92153452e462b8c36412c5f0842b16e2436c197819f21d20ce406882b5223e2f5c3d29116815f2f6433380430546186c03080af2136436c197874521d2030c06882b50c56412c1fe801b00560d541b190a116aa2dfc5be8b73085615545f5868b0c721b841d183b3077201d45904b558c36412c19c8bed18262e5421581950f4a252c5aa462b815e02b460a40af80c218bc0568bd90cce010c15180070c3e17bc2f380af049217642b3862b17022cdc62185c90a9e04ec5dc90c1056a2fdc88291028c57092430d904b201a18ac87f894b21992d9617c906f064d296e3ba86be8c57186c825900d0d0a18cc151862b0b92296c12f8bfa8c57018488285b316562fd45b98bfb027604dc1df8bab16ca43e40cf90c1068e2d3c05e80aa815f18bc0568043000e199c30f85ef0bce17642b380af179e2f4c34285c90a9e0a545e3910521fd02be2f7861f0a7e09445e5862b0d0a0a5405785c90b522fec13a90fe815f021c057827504f62fd45a78bfb0aaa038c0228b05014a14bc20a8bf28d0b021c30d8bc08c57078403082a30c3e44746218bc5045a43fc2e48685052a18ac15a869b21d20b2c0708bb89797019430d904b18862f142e4854f015e2c14866852f01c6011461a83d100e92f16139827521662fda5b0c0f30a1e076a319c0df01b6252c58e462f865e02b45ec861b0c5e18cc5c08b73010e2f02319c62f015a010c00386670c3617bc2f38633010e412c2b78b6117ae2f0615a8271005a0ff45c3c0cf066d2d8630d904b16c20ad45fa855516d304ac5104b618c36412c0438337019e06b41fe802d04e22fd4568c49517f118ce5fb8be3010a0ad4136827121d209cc0148bb9214203840c88b9d066e01ec0d68bfd085a3102317c0ad0c5e30545ec862f21b643a406880c30672199c021861b07fa00ac850861b209609644a5902121a218cc5878c3b085a1e92319c25908561e945aa462f80fa02b45ec8043000e199c30f861b0bde179c1a385d90ace2b445c38c170c66064462180e10c5e412c2158c3c961f186c043904b07f610445ad4ad18c362f8c5f3904b0b922f842a68b0e91f3038406f8b24815b010c0038667178a2f2c056858f11f2038419783470c6523e633380ad0b1e448c5e58bc5084e01fc02182a3000e18bc0c68191032a23e413b8633068e187c2f785e70bb2159c54a82c3161e153c5b090af17452a5654985ad152923e60f282670d1e18ac34d90d28c67187c2f785e70bb2159c60b8bc08c5f018415180b50cae196c31586330d361a245f5832f067216b416740ada2462f2c5e280610cce109c03f8043054623e48598b69015a2eac0c880b50cb618cc344813b165609245fd8bc70a9e078411640ad8cce010c5ec807f084e2f145e5912311f22da456890b321ce0184151819f21820d1c05e80d103a605ac05690af02f62d3c5b2827b178e092409b8b2a815b01fc30d80ad172202d432c862f0cd2055c26084f917f12da685980d501c2037c06d8bab16562d3c0cf834700ca) (ReplayFast.packedGroup 6 0x2dae02e8b438aaa2faa58bc05d17522edc5da8555227529ee03d842d0c362c6461284c1145f163c52583ef06461b723d2c65f033a06a4337c0dd1765197e34d830f12b2063406680c100ba2dac5b88b8500f619bc89c865f16e609c401687a517120aa451786d901be035c5a18b74945f033c06385470aaa0ec45bf47a5861e25645b5869b170a030406780cd0cbe2dcc5b8826d227219bc03d818d00ba17142e085470f4a1b6415082dd16e91b6685a822c8cbf0c3c34d8b8522722dc4337895916d601ec0c680cf019a017415286d9171217142e08547045a1a2c387865f016a1e9606f85d516e91b661878b71054a1a6c5c2913912b22dac03d8b17031a033402e861b0db22e04260858f14960c8c5bd90e916da037405a86590ec61bb41f786dd86ba0d7c3b946d9819e030402e861b20960fec1fe8b7f07fe0d541b1855516fa00e41dc83a30dba1d8436c83788d370c3c0d581ad16f519be06680c103be07941388b728c6f033c0669040861f25643378b9702762ecc8a48b490252033419d914d061e017460787a50c6e30c434d8c0101be2e2a34dc0cf019a17042e280c10c3617bc2f3856b209630942608a2f14f60b74136892d04be2fc231bc959172e01ec5a4818d019a017430d82a9085a1a6c6008637045a1a2c387865f016a446406b8c2516ae13041418a7b1757163c5f8469b8552017406f80b50cae196c3b087530d361a24167822d0b8e16a42a38a948f4b25645cb807b1692063405d80cd018201740e2834b1802037c1508b8b186210b4853827304da2fc43d2827516ae444c5e64b8b8542033c06685c50b82151c2e3822d20860b3a337c0cd02760c3c8a480cf21d20cbc33782a1054a0aa45d68bab178642cc16f85c08cdf033c06680c100ba2ebc1a28bad01be19bc5e185c50b82151c2e382cf0d3e1d4c344822d17d62ffa337c5a700090c3e09d8959019a0cec1878b9721d22e2a19dc1a1035a2eca187c0cd0276453419c9149019e0304197830f05420a94154914f18010c3e5d99151061e2d2407d805d0cde08b4345870f2232309421284c10675446630d91188cdf033c06685470b8a30c431bc54f18590cee58c807b031a017432f86370cde02d40ab80df02d6451c19d80110d9a0d741af874b8ed21d2c2f251518c3604fc24a8c271846412c61284c109c6143c502514f97e230c413682dd0b81453661590e9177d452e28781d6a29304ec0668ba921d22f728a3c0bb018200c4019803916ae451c6104b49819a03040ef81e51691451e20c80a2a27f01f403f913ea28b0a7c6005143819e033421184271876312c8a0c5610b8944fe24a864aa27b186c6129119a096446289dc3b907452ffe5ff8baaa1ff04ec5df50d9885a4272117d0d9045d256687f81a512b12d0e1418b42a273186c21284291702412c5bf50ff8336069487f5137855e43b231ac011016a18d431646938e1e1a4a89ac0fd22650a060f58280a267019c0d5812ea26307ac14b512f81fa2f12141c081050609b287ed0fd016944b632c80b4a257021486f4bbba22e0d0a140c085050209ba5c1cbbb1705194e0578652a25311bc26f84c684cb01f4132460b8bfa182a893d09501fe062a892c7770d831da436051238102039c1459112a22f1d6436750df83e20acc13850bf8e1e18da3b3c61d0eae1da43b34bbb97762db40a38b20977704fc09e8b2497072e0c5dd813b167141062ea85c0969718045a54c038eee1c1e3b487068eb31d6c3ac4b8d8cbe02d254ccb9712b330545bd49358e061c643be46cb8c0204d417d465185d60bea0b2c61b171a1b2c49a8959153230546008b7b00be19445d980e10322059406680cf034e30ac6018bf104e242fc0168bdd07fa0a84612807f084a42942e3868f8b821a3c6184c0381c201f414f8c03186217042e285c70a8e4294888842917ba15846114c03885a300a0b2cc1516f619445d9819100be30044ac861b02d20594014801d005603fc0c5911717e2410486f8c3118061084213911f87fa3092601c29f00fa038460150df96f6437c220843f223b30ac88cc4951845437e07480d2a08330045f8829f00fa03844ac861b01a20ff4612904105762f7488881e50a8e099c2dd86910b8e437a820cc0117e20a7c03e80e1208230c288bcc1516f60644070805f0c36436c138809f01a20a7415b83fb1862309403f9041884e300e852868f8b9230b2328c959182a2dec02f8c010c36066c0b48165215e00a401580ff02d62d5c5b3807901b600ec04786510c9e1d8c3b086590d1e300c13880d1053a0adc1fe8c31184a109c05a9021033230aa601cb5700f230045f8829f04ce07940f18bdd179a2f1e11d8c0e9743300430d833906a2066c0b48165215e00a407f816b16ae2d9c03c80db0076023c32887630d3a0b2414e829f169309c45f84a99926a2e5a4b1c68f20820b224acc61f010a020414b87b0926b0cbc3658b8d00862e4c49a800518260ce45a48b8f05420184609861b066e4304067818d035a2e2c5f08ba101c2412c5ce807f084a429a49aca5d219a0204609861f217e2f1c11d82948d972e343658043171a300c365cc0f057e2c6461690190bde091430f853f12b208fc2f38935151a0b741688a990ae2439c54946bf867a1b2c35f495985b20c7c171896312b215f44b250e78ace15ac21f85c09807))) (q (q (ReplayFast.packedGroup 6 0x30121aac8a5029d0c8e0a781a1033e001c06b8c2b16ae13045a4415992962fda0a7c00701be03745d6814f21862eba0a7c66f000f0c3c4ac80cf019a186c0a780071736412c8a08b6c800f053c0038959061e44ac60f818d019e033402e835d06be06740cf81a10cbe0d5405a86590ec619a43768c232282186c611904b17e230c45bd80fb02b20c8c58c8c250dba0fba1afc35f061e44ac3428637019a033c0a7865f0cce0a9c00390c317d91a1631b830f000e053c1aa835d12b244ac60f818d00ba02d434290c303522ebc09d8b788d0b19643b186ed0cd2307c0c6861b0d0a055c0068bf1184630c482583ef18491a1605d80c10c3605ac5f88c3118462ecc825816d02de30945b38b570b1e01341f683ff0145198633080b486bb053c1ae819f03420cea32fc64b054e308c8a08c308c9744ac5f8435d86ba0d7e0d684dd0c962eca1aec35d06be43fc5c2435f86ba186c260835f20962ee409d8b8086bf053c3428bb686bb053c0d4833a86ab033c066861b2082436461d914306bd0cee30d8c231856412c2608c24829f2564187912b183e063402e86371152053c5d28b9116ea0a9c05a414f8c6e0c3c895861b06ba053c19d8a4b0cbe06b45f88c3106aa163c612465f8c360d740a7833b1496197c31b839912b217bc2f381af0cce16c42b28a488677197c34781ad186a0cea347c35d0cbe22a431b8959061e44ac60f818d00ba1a3c5c480b48d1f2dac1aec65f03621a3a0a7c14f0cbe22a431b8959061e44ac60f818d00ba2df41ae80b517522b421aec65f000e2564187912b183e063432c87630cd2055c07d835d16f52df632f88a90c6e2564187912b183e063402e8b7d016a2e245d4c1ad17332fc41538c3097130c3c895895915a306bc568866696fb2dac26e81ad0c960cea5b5c65f000e25640d790c3175e04ec32f80cf0182186c5c284c117020ff45b5836316f9197e454863712b20c3c8958c1f031a017409481a90cbe2fc461882a7016a19643b186ed06aa43bc612435592b20c3c8958c1f1152063402e863718622fc415380b5019e030430d83fd16d60d8c610414f829e0d54452c1b1033a1a3e0cf88a50d1d0d561aa81ad17112b461538ad097130d540d4800721862de424a8c1a86ab05ac4548637000e2564187912b183e063402e8bf118622ecc153816d02de02d45b38b570cb2448c5b28763179a09cc316869106a92dfe05a86570ec2191c0374b758c6e256406780c10c362db41fe8b6b06c62e625b7c3ff07f52db6187912b12b205945f38ba487df163c1f74ad195a22dca5b5c6570ec2191c02e8039077201ba454c637085610a462581a1035642c45e146378c6e001a452c49516f51a3e19d8c2b033e2efa1aed0c316f1001e18780cf019a0d7460081a9035a001c5ba8c09228243ca31cc3bf00ba43121aec35d061e033c06685c50ac218e419d868f17662edc5df81a9092a2db2347c63906760d7418780cf019a17142b0819d033e44745bd435d8c722564187912b183e063402e800714f60d721afd04b18810d7619d8bb3172e2c646188bf1185606745a68b7b016a03ec32c87630cd21bb489e858f09820fbc1ae815906be0c8c3b94355861e44ac5f88959183e033c060805d0c3600dc0f1801104ce0d542c7911e8c7318e418780cf019a170400388a5019e033434748a5861e033c06686390b82001c452912b204a2fc2452c30f2256033c06686390b82001c53d81b112b2187c4528b97011205bc0c38297115122960678c31114a109c2159102914b2564187912b183e063402e90a48c73187c31c85d88d3743dc61f84231889197e61581ab16f518e631c865f0d3609d44524b5b8cae02d2452c30f114a06ac5e8823b18352d264a58c24914b04ec5b7823b16f11a6e1878639225601b45fc81ab17962dca32fc61f061e033c06685c50ac218e42e389592256307c0c6805d0cbe0a5c4a5869b17f22fd45fb81ad084629ec852469b8c3e0c3c895865f052e252c31c85c7053e1a6c0d6864a8d370c3c06780cd0b8a15844ac912b183e063402e8c3b1882108c852465f8c722974325cc2b035630d231cc1b1061e44ac4ac80cf019a030430d861f0c7210b421284290d36427432585c50ac230e461e83fb1296406c5878451030e0a5c619816f04ee0f1445246398b8e2564187912b183e063402e863914f62f1c32f4a7ba28a2fc232fd0a517e209d45e64639861e25648958c1f031a017419783390cbe0a7c31c80b48cbf0c3c0d4912b02762dca187c65f03520c3c5ee469b8c36109421490e48c73428c167430f94f6033c06686390b8a151c32f819d03521a6c187818d00ba2a645d98b49185601ec06e86d9169b186c2128429184a2c5e8258c2294f7033c06686390b82197c0d480c1162e0a841528bf114f6300258bc65f03522f7253dc2dd04d918e632f81a90c721e9661882a917b918e632f81a91862197c0d4869b18561e9432f81a90c7229ec5ee8b1703522d2258bc42d031a017403d81a90db215542a380cf019a031c0608c2317e209c401683b094f7197c0d48959172d18e632f81a912b22e5c21687a5031a017403d80b50cb61d4c34486df0cb21d8c37686570ec2193c32f819d0352033c060861b14f6412c1fd83fd07fe0d541b1894b162e2d345b58b5b02de18e25a6c07b17be2d3401c816f0121) (ReplayFast.packedGroup 6 0x69c6158b4d0db2151c2a785c50d0908b60f082a100fe05340b2802b01ee03fc5b3804110c21b6411683e90d1521862a38551203e308a345c011217e1a2a42dc00716611e960038b2e8ddb01942f8807509860f7c240466f80be01845b8414f829e001c337412d833a04b236ec19d01a519be5988243181d053e0a78b9683cf0214805414f86aa186c61281e720421bb40a781a11149053e61584c1181e001c59880eb00ca17bc30f8249098630842a1814f179a300430d861f17e20a5413a89470a5e30b2261c04b2039079e1aa8c25176619bc87c8685180203840c78bdd0542018458c807b0bde179c30f85d90ace30b436e854f182e130c36c858d03ce1dca376cc2b09821b763428c010bde179c30f85d90ace30b42e4835c8d230adc2e2414f810a0adc0a7827107aa006403a466f8b4e2c6484c466989861dca32ec0610459196e042861f219e09b205ac65d0169196607a843101a5195e23790108c9703d431bc43301a50fbe87e809286ab001c598824b181d0cee16a80d28667130460d400d81a20cda003c00d1826001c19b800d801a2a645cb861b01064032198d0cb0c8d0a0e21a8b7c801b001c00680d505060cc436e8081000a0af421a8b4486630a0c00680dd06650a0e00680df18020a0c003833b0662186c2f785e706aa01a415689590d0a2e2461284311732163c61685650a9a2b9a1aac283000e0cec00680d70662035430d85ef0bce2d5c3428081129630942c7886106aa10c406982d715da16b4886435597ba1a1430d85ef0bce15bc611855515cd0a0e00680df1802003406b8282866310d45be800d01be3002169c56b14910036169800d000a18dc006c00d0842001c30d8b4d09f230aa187c42106a90036169800d000a18dc006cb5305a60cec03d805d0c362db4187912b14f602d432c87630cd21a4437683310c96195c3428c232096309442d858f07de0fb4006800f07fe055c133816b04e609dc5ab80e9014d195e325833116da01ec02e8b5305a60c3c8958a7b016a19643b186ed0cae1d84327833b0c361a145c08c25010e252c217866f16ad192e325830e86632db403d82d3061e44ac53d82bb086a17145688547184618e4616430f8cb62db403d805d061e1e9405a86570ec2191c6118b9900d60cc48118c21007201bc1d983ae8d1309cc164465b96da01ec02e830f0f4a02d432d87530d122dac5ee8b430d092dae2f3830f0bde0e642b787a516da2d4c19d807b00ba186c5ee8bf10d0a02142aa8ae70db2077c2d5826f04e64292187cb6d05a601ec02e8b6b1726451405a86570ec2191c6118bdd03ca0c3c8118c2121a630b25c9c43505a6001c1aa8bf096db063c5b68a2e96d72dac169914500f6017405a8bdd0cb61d4c344805d17d615446164b6b8732053c5f84b5385a62d4c002863716a70b4c600469b8b562b9a1aec61b15da16c457442d38676001c30d82bf05a601a41568b5308421a6c1ae868501ea034c2d988628d371084156839912b22df434d4b5385a60ab40038b9316d643245a98a2e97270b4c1568007066e2e4c16982ad00d20afc19d800717320d745c4c68501ea25645c480d2973310c46114b9385a60ab4003833705a60ab4895833b00f6001c02e8b9916fa2e4a5ccc2d3055a44ac19d807b000e017421a8b93973202d432c87630dda2fc43428959170230925c4c85b18492e061ad83ee962f138c56d4a2f832e30aa199c007055e0ccc1a290c9175d08be11780b485a70b4c00386df855e0cda169c33b000e186c07a86df08422df487c82d3162d1b7e003861b0dbe2a9c61546df81ea2c6419d807b000e017430d81970dbe2df43d28685016a19643b186ed05a6308c035904b184a216c06982ab145e2fc242dc61b010a2eac43142d38d0a2f7430d85ef0bce0e642aa856f10b6217c5738a4901a616ac1558ae917e20b4c12f89488dbf2f7403d805d085e10c421a8c2518461e94342835b0aaa02d432d87530dbe0e8c1df8c2c96eb03d45ba4b7d856241025bcc7630dd92dd604282ab01a50fee04383fa96df03c40ea428396ae0a0c5f84637857a18da5b6c61b20422eca5b5c18f066e2eca5a9c61b20412d2630d83fd810e0ff25a2d09b01a52c3e03482ad01a52b4615d9140861f0174187433b8676001c30d8aa7886613e21aac2b706a9229630d844109f10a0e155828286771394615833b09ca001400382af114a0cca337c27716de19ba4acc0870c3610bc07a865f8cbe0ff2342c667186119be019809286770cec342833b0cdd22a606f84230c7122961a28c1a8c6f001c19b433b80f6065c31b829d05620aec15e833b18022f743478c2c8dbb037c06b8b528d1f037c21485510c710d560428271003e187c042826d04e2034c0f583548d0b0af4615466f800e0cdc6154637886a001c30d85c10c6e021c1fd83fd08ae197e01080d28c6f1304003833718490d7e13a8a5c86ab03a414d4323810a0adc138802d0c3610ec1fe430f8a8e1b620a7c4350bde179c04290df056e2f5a003c0cd019e256400380df01ae053c5c98b45129641045b6414f829e067c0d08c2b029e067c0ce8b7b061e123c613430f829e067c06680cf061e001c06f835506ba0d7c61880d7161e30942c78b5718460c8c05d861b07a6143c5538463083230841e28c2c86bf0c3c0a7819f0c950d762e091410baa)) (q (ReplayFast.packedGroup 6 0xb8c2ec488d80fe01f42cf8599108e224c4468c3b208a1652857c3890911428e10e830ca13b0ba418945978e9e1cc42cb5031871e150a613c6c320c2194233acc2710ba04442fe807b00fe01e43b2876b0ea21c148308675099605dc2f190310f25309e2fe9055213a224c83c8c26a13b17f403f807d0eca1cbc84dc88d0b2b16ac2ca50558c361882826c1cf069d411639786f2a0871c4c27f50418a4200ba264c4e10991403603d807f08da11c4806503785c60d4a818c12305f61f52814c121090d4096290851f005d407623884d2a01b132c42e500b9fe6445c19f41c7839a071c0694ff782460c2a7f6c7591ff1397e10e83069baf12d46b2c3890901312e33b861c988b1d941758a5b065531063b38608987f0bac1954c3d8b3e223461a887a987701fc03c8406987317fc3a84c3580fe01f46124c3390f630c62ff874e894b1294306c5fd0c1930b616c834c984f01fc03e859910f62234612c5170b2d303615a90ec801301843708c0d217a43d4004865c8e931ca43a44c2180a2028a5dbc0f3176d307e1ad83bf06630e8c198806e8c6f06840798636983700e406f83c500dd305e02280a2982710d42df4b398b46107a267c4cf1671302605f80bd0b8130160858160980303fc0cd817b02c104360b090b9021a134a133c27503c6099a5ffc0d108c92fd6003862097e3005c0984bed833e076a5f5d00508c92f9e21984f68ab7156c2af85fa97cb248c72f4bdf86da0dac2fd4bdd8cca1c2426246af8df21aba5ebc3d700e92f460f782fc979b14340ed46dd80ce1b725e5c0cd03a52f1e28a8534978703442314bbf8bae18825dbc50d03b12ed62cd862097670abc0d6864a975f06b415e9030975b10f41d74bab85d60c925cbc431172d2ea621883a897430c9c5ccca5b0ec92e5e1b083a8972b14ec3104b93805a0e5a5c5c2a10a9e1724822865c971300a41144b8183de0be20f6c1ed04512df6057806e96e318c43534b6d88620ec25b5c43f01a5099e14f910104cd2d9e81c853496b700a4083830904512d5e82b853c96a703a420c80a4969b0c444acd0650d691d4e13b829f00fa1d1c0008752915303cc0ea47758daa0cfa20ec36706ca17ea148c04f05221074052477186221dbe35986a68edb0a4431047698e2e13fa3b1c0db007a09ec3a3476181e6118a3adc4030df21d423a9c29f12b11d1e03c90e287df01e41f746d980c21b6239ec061171508be030822e8ddb011c376473b80fe22a2347c2a10d1d000e03180028cb301ac32c4737854a4442395c00717c901be02e806e8a6b17fc29a409380f2024a133c07d04cd055e03d81568747018c1d1408f80f2023a1f5c07f07d50fb603f83ec812301e4048409580f2025217ec60105f90bee30082fa85ff180417f426980fa09a229bc5ff0a6d14c62ff85308a6717fc29946658eb61992393c75b0e4d1c063ad87008d6f1d6c35b471f8eb61c7a338c7690ce100463a980108e331d4c39546eb8ec22d6a36bc7610dd51b5636b86d48d8f1b5c36346b18dae1ac234cc6d70d3119de36b86768e2f1c6438b470d8e321c32381c7190e051be638c86f88dcf1c6437346758e3219d2398c7470e6d1ca63a387288def1d1c37b46e58e8e1b92390c7470e4118c63ba86308e5f1dd439846c98d921cf2396c6c90e5d1c3e387872c8cff1cec33f462d8ec618b236dc7630db51a0e3b186828c3b1dc430e47518ede18723a7c76d0c3917963a885e48e931d3c2f246318e921792008c631002118b6316801082ab063c0aa46518c0219425a2cc13066d2d0e3019086967f021482a4b3d810a413259dc0f320510fde04383f68153020405440a5810202921fcc08707f108de034823684e30214138426b810a09aa136c08504d909be042826e89ab186c26a44d78c36135a26cc61b09b1134e30d84d2875701ac1d5407580ca01d2051c0810145028604080a0814f0204053412f80ce04ba59cc0831fed058e041816282c3020c0b041678106059a26dc61b09b50eb603583ac875f01ac1d7416587c60592056c00701592cde3018610966b0da481b41dd80960772599c0691fd92cc60038b3e965f001c59d4b2d800e2ce2595c007166d2ca60038b34964f001c5994b25800e2cb2591c00716552c860038b28963f001c5934b1d800e2c9258cc00716412b460038b1e9533001c58e4a7b800e2c8a4b1c007167925664b18266928f167c3104923833a2296033892282ab01ec07c816d02a9218607e813180ce04c234bc7470d2d1bc620d86208d1718842cf8319045104b6033812c8d0b1a140b7816d1a711a166b281711bad04ce033819d0265199e28784688c57068428581d4876301ac1d8435d8a160cce0d084f682d340fc27b4165829e44dc0a782af066e033c197861b0bde179c0b4816505c61704576856706ba199a0b2c169066605920b4c14f21862e540a782af066e033c19785ef0bce0ccc17185c102d10cce0a782af066e06b4861833286bb16b457343558d921bc20b4c5670cce16ac1ae414f981e0d540a78169184908b603c80db04f600f404741698106186c2f9861f10b601941218249045a066c85780eb218e05a414d817b002e436c1858075180218ac5d085e703b60c841f4c4bb0c2108b660a866f10b601fc0a68a9917ba2ecc6008c2d179a064415080e103c208b484a80cd019e) (q (ReplayFast.packedGroup 6 0x1e16195879f063e3a6c3f587850f121aa43de4d518102021416f91628f7b0c643de8d4385d2045417d484b85d20bea406c023002a0c6409347858bfa1e348b5880d03fa1a2c08883050f7a0ba43c282fc8d170204041818886570c7c74d914906561a2c3f5478d8102020c8bc468b810e008c00a808506321ef4174868b024e1e2408a82fb0d4e1bf48b6880b095a04ac23784991b4a36b42608db68d171ef417485fd0102020c74e81cf101a405c3ab86a922ea0bea195c31f1d3645ec19583191d3a0d2c1a381cf0f1a1a2c04080851e9a09ec6ba468b86323a741a58347039e1e340428efb0bfa43441398015004a3a740e783470d1621048b691688f1b17f4040825f1afe1f6c43791050f0b41fc80b432b863209cc18f8e9b22f645240408015004a020c6a1834b068e0cac3c6825f0f0a35546a8868b1ab20234425478580460054093808102a21e1469982771bcd353e12f87fa8f1b0d1c0118015024e02140418eab02a237943c2d16d022a1f1a195c081010a020c3c3878505da1e346dd832b1aa63a9c361827b20c244123c6c4ad025636ec05b8087010a020c7248e470c56135c72584c10f19350e01180150632049c8a48d430f0e353c6dc8dbb84be1e526dcc023002a049c0428db9025636926dcc0c5018202dc0438015010a45b43c68db90256384a6dcc1350282050c7238c791c92130403a8e4b096a13c26a7c08501061e5412f8e0b1b7204d47474d438046005418c8127229202040418d5d1d1a36dc6dd8d43026a353a746c31922da008c00a81271aba097c8ac4dbb84ee09e40b98e91048a3a326dbc0810106349413b82791b7609146db4f038bfa40026cbcd9704f23c5a6bfc27904ea35fa6e5c1ef22093556040808304f209d46aa4d679ace09dc7814d5d810a457c6ae816f02e2372a6aed15f01020214696816d1ab945ee06180c1010e0cdc0a75159a2b21e528bcc1cf030d45a6043808510ae45a4437517787ce13128bac111031137d66ce8d2302de367a632cc65027e37d28b3c2ed0d661d3274dc8171d36459c3cc815122e721948b6c087010645b28b4c25f07ce3d7a8b3c80705da020404183190fce18040c4811120d93a760408083030d3a6e040808322ce1e648b9916b0f6e45a404080850106354444f825f1aa609ec7534d51810202140418d511d3609dc74e517386321f9c8b8c1fd169545be12f889ea2db11c426c516b81020214041829322d30d2c0c35167a2ce45a40b580810046005404280830632049c3f381151a4a36dc13c8db8a2d305ac0408023002a021404182450632049c3f381151a4a36ec13b8db8a2cf201c17687b70102021419386c320c20b6414981fd220a0c643f345038efa1c5c28151658e9e18fc2e551638b3a0a5a8b0c7310d89457e04080850106354c74781731b71307e2118c1ea2bb41e42c9515b8e9e173e31f85cea2b3054443151578a2e15f42995147842a0a62831c081010636fe6df8d61a28e37440b88d60a01f1b0435a4e95a0c61de26dfcdbf1d29131e80784c6a2ab0c4c8a9cff30c861d7a8a8c24706a52e861758ba0a29f0bac836514d8ede0c4a8a4c023018204ba620c5fd188136fe6df81731ab1451e0b6816f1a65451602880a4a2871804832514184be44f63b28a5b064907de0fb81f90bf52e3603e829f171944ee27b80bb08cd44e607a8466a26f01fc21286eaa23f036c0708c50a23b06940b05119833e034a88bc4130c41444e26a901aa223012403a510d8b0215f455f51038aee15ec2b98ab89e8f3f947a385551fa9401e2be8537200e182a880c5170a6943fe1619018a1fb17343aec63f0eb943e63009082a1ef34ec09f8d229807300c26350f389820faa877c085056a034a316c62d0c914396215854d0745438e87082ca8347068c082812e8d2b10dc34a50bf834a0ad4196500d8e1a1df47b2c5ab0c450a3e1478c3d81ce029261dd0610d9d30e612f85ab1ec930ce04f818a98632ecc1a948999ff6188a449c5150a6521ee5fe850110bb1c5c3be484785b20d4a379c31f0c3119d610a8306899b03fc0b044c98b5618920bbc177099a30e443d4177899205dc03f80790df21c3480686bd090242fc42344cd8cea226426486f310ba01ec03f86110bce11bc27284cd0e161cc4449862090db18043b247f98bea14f2264c6f310ba01ec03f8c3110da138426487090e0211bc82d87f8986319d425b8898911b0704280483588e21af23eac47109011eae3988c308de7186c31086f3111a30ec43d88470bfe30f23c9c4b721851bce37986f70e5e224c619469586d20eaa0bbc1770d2a17ac24046958cea184444c417782ee1a543d585a30c4219d444c85e70c211bee298871f0e691a5641a817706ea04441c7887b0d2a1f5433a8899063a186234ac07900fa080413f869520c21c7c17e85e10a6905de1ba807900fe211c41a84090df619dc37b811100f601e40bb879302461f5486fc6010e9d436607480a4a1a718442f4853ea19f0ba4862c6b105f120d68628834a18f17dc2a14c3da0f230f2862d0c310ba120c236900d0e12139438084ab093204ac3fc46758c1a19d425488348ceb19d430684a100fe01e4244848306ea0e1480688470e161bdc20450c388e2120a85fc3750811426e2388486912701fc03e85992136224a85ac223061542c61c78486a08b) (ReplayFast.packedGroup 6 0x1ac2848fd8a307466c2b6847f00ce14242878e7702763b822b6d1a10ad945e667983b719d115b68bc9183077e15b28c1c0cb018e13dc8c151a3878a3f528bcd1a122f2032c063806b235e3f4c8d18480a2f345e48cd8eef10ea46b4035847f071e219c2c08fd5235f45e477784a910e946b61d980cb0172118a8cdd19b00ca01ac6338dff0196031c70083c71bfa142427b519b80ca2b441d9919b077e0ef47028e070a1245d28cdc06518da0ecc8cd8eef230212f4635519b80ca019c62e84910a1231aa8bcc4fb23360ecc8ba515f8a3a14fa7f0d15f0c4515b61de91791fc115a62b685e90ad146ae06380b903b546a672d813b1d913dae5df82549ac73d5c13b8f6a9ab7356c74b81711ac5356e0b9816d1ab5469e2f18496a34b04ec76f507f80d6019c83f8e1ca3430ecc8d051a388e213c28d0ceef09793c5e0f08f16a33f0084009859b0b320e5a8cec0cb004246528cdc0cb018e019430d84f5165d46663da87e304022222628c7570d520be2627cc4f18c231340b78c5e989f313c6288171191d313e0b9816d189d465e1008536a32b166c1fc43318e3a1bfa000c00f00020cc28c9c13b1dd521be174886ea323166429e518f8a2a14c28c6c2df06a545ee033806522f5462e2d08620a31304ec77351878f76224a8c2c06b00ca347c2aa8d0e9ddf45e47774ebb80d2019c0328ccb1c7604ec75d5181894e12ac41751798196031c27b4eefa3020c7c8bc918500ce3a0c8c180c70172076c09d8eeea30b45e48c291872306019c06380b903b6051c7115187863e46028c2d179027e460e035806700ca346c64484911a2146068bc918088d716b423551818196031c0339181230604fc27b8e62a307032c06384f71f39460606580c700ca13dc678517f99de04f463e51798196031c27b9178a2f7373c8bd8c6300ce01948bec13518f945ee0338dcf00ca328a6e7cdcf027605046d34dcf9b9e04dc70b517980ca2cbc25c9175a2de1882768c13b1da145be06580b908d2166c2315169991245a4657516b863e076a8b4c13518d93f9e20786209fb73f9c7ec854f1fb53f9e2a885551fcd226644c8710a2c7189c8afc7690ef9456619e91578daa1dfa878c013003e167c2d18228a1a31aa417d50c7857e09427accf5920b5431641781c1103141fe09b8dd4a02f04ac7088e250aa23872800c5a10446431c1834f8b8a3a15aa7acc6fd0e213c5e15086d88007000c32e4eb3a0e60cfa754c1e11d4f0aa432e4e9b808a038c03a4e91887e0eaa746c0cf017e076a725c0bf017a17121fbc36307ed39261b885fa9c8f02e405b836300aa00ba39bc109025d0b1603f858f03ca1b6432e87370d1a0b1436485b49c270e5402985429c17062c07f90929bcf10ec1b883f88e171cc43854de580ce43c26e5c7570e3a14c25b6cb6d07c136f623983969b7712e435e4db98a2e14c26dbc187030a01340524da58a3a14f26b9c08d1aab1d3c37b840a8df716ac28b86fb0b21354e179811d0615353e2d485190b212e7e2d1809f052d0df61be838d005d227602880a8910b3e2c67a83b91f2921ce3008dca90271c7c3a147f58a2e14cc3ddd0c50e491ec63c384d68f2b020404285a104460a623c3c081010a0b643c1c2150525136e10a830c89af135c26d88170fea20542fe90650eee132440946159eb6363413b8f6c89b7135c19586150c260314061860309b613bc40887bb102617142d88fa48c2b12dc195861889af0cac3c384d70f061e5425b86150f62031406180c10c061eb42e283370b623e0a3cac32b0f1a4524439879504be02140958e4290e70cac06280c1010621cc25f815109f213947594873865621cc12f916d10c521ce06180c1010a0cdc7aa478389ae1e343c1832b018a030c06080850f6e1e64439845311460cdc2e08c39113d21ce428808d22de02040428d7290df14643b9485785da4502420c27b1ae51fd619580c301820b8c3f8c3370699135e3f884dd0f76021c04184d68fe30cac06280c301820cdc27b8f7e8f9b180c30947bb89ca138c42b44db818a030404380830bd613dc26d47878fe21f343fa8081010621043c38187031206c409184df0f76129c3008869a0ee1402420c1510fea12fc06280c1010613c489484df0e1a2e7c3a847f186561f343c6878702a221043ce47cda2da1fc23c1c32b22f61e0c25287cd10761e1c8b687f102a2210604280831a9e3aa241dd1670eaa3fe2406cffb0c491ffe2cc86208f9b1e340438081010a020c8b688570312048c3e6886f04be3d641f3894710811f363e68015010a0094434822904023be412f886e8fc3080488247d182a244a23d4c5a70c491e6e7f991430ead1e166e78dbd02de34c23c1c79d065645248b687a701061e143c18151025638323c2c5fd0102020c3c681890f52044409190170f361d5c35486508657452418f8e9b06561e143e8879d0fc21e3425287a88fc345b43d383190f36020c3c1880d022a05440958d9c8ebf0bec358875f1fe51f4616c8d510bfa02040428297052616840fe87d10ffe221444e82ed0a2e0c643f091050d5a1a9c35887210c621d7c299853508da405c2c0837510e620ec407c4b509011f460fe83191ff21d5c38e86a9220a1f6c8ab87d08f7b1c84356478586560c7c74d8081010a1e7c6a888150f0a1d5c305857d05b2203c3c4c2190525))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4e06d87528ddb03bc3764093807a024a1e1cd0b07851f7e2b9910c8fb3037c88f47cf8ae2224a3e5c1a1176d15be18c90a2864701ec30d807f173a412c5cd807d172244ac5c78323174a17bc2f3856e8f87186c0b3802b2172033c1fe81a5029d1f06063806500d62ca430d80cb232613e459744cf834e133a3d5c55500051d6600d8595885e0fe22b7c5550ade05da265c4cb0b2a01fc03c84070dee437a39cc11105fd1a663ac860a8b2b180403f807d0d3216642cf8849109a41e42ca46998d321804422859b110621fc83c87c08d33180434c87390b461eaa34cc07d00f2080413f86990f5f180430e47398c021ce43d747ab8e722122265c4cb0f561f3a39cd0791869132e03f80790b3e1f643e184cb0e721be420347c589ba188a265c4cb0fbe1f0603f807d0b29132e03f80790b3616643ec87c30f9e30d439c86f90e1a10241bb87c109961f2c3f28feb0f891f963ec85990f9e30d439c86f900fe01e42cd87c308120ddc3e083750e6a1d642388481094212e47f987e48f571f643d58c349fb3180c84444cb80f601fc1ba84b5099612027e5c5eb0c21132e236847109961f12329c0d70122194c0374fc58bee15aa7cdc0df00053a9e07480a689eb10ec15b85be800700040014441888206b427a4e799f363e9c2c78f5a9ceb15fc2bc8583160d2af62d685ab1579372e28e8564958315c42bf857d1581342655d91031569305e0718c169a0f11c426a4ce1834e1332666c525005d2cfe0f88b3e8157067407280aa820b04145e245bd83d208da2ddc5bb01a216f202dc51500b532e628a87130e221c747fd85310a9a188a640c2e90ee5016e6e5860a807f1554753400780ce00fc02d800719020ef41df8e849903019c0328c870776322a003c00700b60ecc0338065163245d2003c05b007e001c64083bf0a1e019c0a08e249903019c032805b163200fc6408620990713046424c8187663f64640405b807e320c1d98ce1199a00fc1df83b900b6320c2848cb89a0b05f40514ccd990600fc1d98ccd19c3338425e4ccd80b6320c01f80650a12125468483b71a41016e02d8ccd07663f64310806521d62c72670c4951ddd333609a8006998b188c7fe8ff2971b41dc283469384ca1a4c5c64cb9892a3f2a641cc83092200fa369c3430a0e1c5c3694c83800e320c088848899070ecc0328b2d1f89016e003806500b6320c09b813919dd320e02d803f00ce019463e83bd1cc1016e0328007022245ec3d283b300b500fe8d683b3007e01ac0328b2900b5316e161834280b739d4310403f800e016c088907f007d15b603580671cfd016e01f8141000d00fe02d806500d6019c64180070ada00fa2ebc5eb090515b6032806b00ce320c286850f1a22123c68743ef8bea121a162c38f0ff2121a02dc06500d6001c675806500d6019c64183b3018e02e48c08d0f097a04d48b58ca8807f04d46544007876601ac032856d236e001c01f916f199a468a01fc007236e341c0358065007e016c2878ca880b7019402d850f194d016e03283b70a1e32c201fc007236e01ac032803f22f233aa01fccc5000e46dc2b6806b00ca39e46828d1300d6019459483b3007e316c8d28620807f01940358b2903260ecc06c803f0c4203240358065003e016c2eb859d0ba64674670826b1a2a34341508cd5085a153c162405b8196032405c806b00ca016c00f846507fe168c207826b1a1a335421282a507de09dc13c8ce1048a32e28d2c0cb0172106c8d98464a327019c0328495163139e62b691b7000e333624a8c8180ce019464083b71915331600391b700d601a40328cc7198a0edc666400797ea001c1e28e791a0e0ecc03580671cfe39d48c9409384f6024a73ac50f22dd001e00383b322ea01ac8db8e791a0e019c73a850f234946fe2cc8da49cf30efc1dc856d236e019c24a8e78a36f341c23f8065236e15b40338495237b31748ddc3bf1b6546e62d68624a36f0ecc7ec91b69a3704ec6ea4d078766341c00391ad07720efc1de8d1aa35b341c00383b300d618847ec83c29a0f01ac03291ad1a1e2cb41d98d1d076e3f1468351ad876601948d68fd9236e0eec4b18620a36f01ac03291a3965218828c1c3bb07823412875c0cb019200845a490c1a182053a7e4cc6b077631ba7e3c3bf077a38127e2cfd90c410f0e1e18fc5078e3f1a1e1c3c32345342e1dc83bf077a3f222b6cd0b0ada460c87551a183ca1b628c4c13b1d0914de3de8536a1d70ef41df83b9000e0ecc68dc6211fb23f222b6c56d2306342c68d806b00ce143487591891cf5441e1529106a1d7342c1e3856d2306346c286806b1dd6019c035813b1cfd3f6606580b9082e467c2324fd391420b0c4144d1b80d63f4c1e38fd89a1715b48c18d1b0a1a01ac0338065234243ac68583bb190604f46544d0ba1d601ac0328d0b1a2546d6341869c9a17019c032849119150ed668983b51a1543ae05c83b301961194875806500d6343c1d986211a3a467c1db8d06a367004c86c91af8b3a18828d0d18300d601948d091af2363343c68383b71a3946be8d091ad80d601948d68d050782344a8d6c065076a0eec68551a1a306346c875919b882e1882875c0cb018e43aa68dc06b00ca346c68883bb1a41460e2b6919b00d601948c185091a2234841db847f1a110d7e1af8b22a30715b48c183b9078a) (ReplayFast.packedGroup 6 0x440697591288f771eec88052ff8bfe08043b592fd8e3e418417f82f902221784971d2e3090d4bee1ba8488a5f3082c10d802e8daf0af415c85688c9f1b5c32751d98bfe41943b291d90e821cbc2e6827525a51a4e14f8692a553053495452f78b4a1882406c80d0e7d481e2d59206a4a70bec9298498a5eb11bc2728c030c4d4bce16191588b9f173c3bd52f185f604d4189465f810e197a977cfd915d119961748664a5db137484152eb829a0612373c6e70e454ba60918308a5cf129c5c652e5a0ca1b3462d52df8daa4b7a971c3750a6922662d588990a014b863ba8bfca4ef138c93b52df8382316a96ec5ab25a54b6e31390711c914b663bb92d78bfe419296ace9b04a1359e6b392d38a2e164a441c8830acd1fd610087f49fe30b0c7f886d1067930ee61d82fa8cc71aa433152d1825611bc26f91290e121262385c70b0b212dae0358b6aa59f1ef429a52cd87ce100a43fc2e910fd4b2e2ff91d8a51f4a3c26c4fff9ffe3fca368c63f0da14b260678462a58f04240984f599eb213fa962c0cf08cd48162fe9204a5871c4c90052c188720fea95fc21d0a814af62d5915b8586456a95dc11f044e0c2a95cd29f00a2062295bc46f09be416a95ac5ed0c254ace2718eeea56315e47f852af85861732956c46d09b1101e1f18406a55710e41fc52a982220612953c5ab1f314a96119856aa54716648af52a18b32151294fc18503120394052529d8096094294dc21f0a894a6605b80c508d14a5e3df80070f3620f294ac0d1075215a26f7ce6119de04dc6f7529393a626b41f389b6a52314642d48592a51f10e427b45838b0615e44e7528d8ad6159411a85c0a01b0f9c8064c41895a3102945c34f048a0d42944c19f03094a1e05b80c103b63a72942c0bf22894a0e174906c9fa73f4c3da5281830a062407281da9fd70f9c7f551cfa39e107a93fc373005d49f61c7927b86c60fe2821c23b0c253fae26f90431fd549e625188688ed31d4427184a30ed149de0e086aaa4eb138c7ccd07b0c45362e7cc8f870802362a85bc3e7216d49ce2f584790c2149c62d587651ff649a23adc3e70eb543f687e860a986b044461a526f8ad6159c936c43f075146762cf919ca4d716ac907500d88de139480684c4a4d3139431152678b3e0e3c6d252658bea159a931cc4b02f1498628e8540a4bf138c89d525da32e204c7f850678c02419c1a1525b871e0e2423052598ea21c5c2509200a4af138c842525584f60bfa929c6a90dfd49463b285ad1ff6483a927c4970e131c043844b09961215f42c18ab696132c242c08ac2a49b0e3c925c59f0a7949260de8500989718046255247897a1202915c2012455491608a906d8c0241b290ec5ff2439490e08a81b7230d49062dc8569055a176291fc4e3216d48f6507894f247708045c052398942183239cc6a90e7148ae3b582fda0c21c7c17e922b0a6948de3938556a46b11c424090c306c601541cb52338a42083429f52318b3247c2108c521042214fa917cb350ad148b690491009fdb17f47f6876aa4570dd40888486a45306f419f522788e2489602b8053090d488e2cc8ffca4430afc80c521f863e0b8c12751ef8b62359c8f751fd857e47f285bd1ef216e485a90ed0391b71486e250879aa433114c90a52178b62188a90ac42f07f5484e2f685f70ac9484624a8d3c97030ba43008b808e1f1c3c370520f89c6188a804c515201148361748630a08327242ba89ce8727151429f83932081482e171834ca4131ef417f5207a2b21892902c1c11719480e3a887172403138c27f51ff840231461748c511fe547f60d88342a3f7080428a82e90f7614d28fcc04f015147de1008e4985d20be21b7c36f1c9147d61008bb6a3e7080417f51f19ffa16528f7c5190b6216428f6c5a70ad1433e867861c971f2e3c13551eb809e028a8f2c2e923c947a615f8294a3cf03a405151e583fa0be28f1c369086e0fe23bac7750efd478610c8294a3bf18046bf51dd89c2420a8edc007105d19c633886cca3b3145c88a51d7881a10bc240847308e20ff2304c4a90c1147562558ac4a3a710bc23451d189ca420a8e7c42f07f947360dc88d0a39706dc80551c9897a120a8e3c57d0afe2b12814c3912051471607f8126a38717f42ff89c8a383001c41e4819800e20628dbc007106d46ce014802b04e203441fe51a3819a033c8d150438e0e410a61fc14d187d46b60d8833e97772eec7f951a585ba0a6a8c0c111029a0622837d06f1755453e300914e9ffb0dc48c04b8f85562e3a0fcc1f91ff9468e138802d07f91a6634c8778a33b0e1c6d2519381e611a28c3c63d109546061b1853ca2f310ec2e051758a3a447a8b7c73322d71d042e54b9d85b22e7289dc5ad0c45447e3018564957f16ac2d88abea21b04ac7334af98b5616c457c51038b5616c44e650dfa1be2bfa875cc3b0685437e2708aeea14706f4434486f8c0221ba83fc0cd03b541e616c829aa0ef2af45614ffd83d614fa6bfc4e32105359e398877b0c49342e0cd80d2986b07f417f47bf800e1efa5dbc1ef05fd2e9610c8544973b086414d4b9b800e1e2a5c8c1bd02e92e3e15b85d896b70f4c2b44b29837a2a72449d1250c49165e2ff85170b2d220e15b85c090ff15c48c3484d8f821882424c0fd16b51d1e06d874680b715cc02d48459afe359a3f2c4332275)) (q (ReplayFast.packedGroup 6 0x21ac2b485a71c7200fc2508fff10e915b671c803f094221d47f987550dfa15b4003882f0f1e01ac03385730aee153c2a8886710e23a0424d849d08a24e7c236846f09ba379c26988548adb38e443a878f0fe621ac2b685551e051fce71c939d10e91f262e08568807f38e443a806b00ce00fc2568e7a807f3844003878f1c7221d40338065095a321c8688e211bb203743e483051c5e3fe40f080370eaa01bc7fd864717aa00fc31247c99c7221d425687c90fe60ba471c915510e9434603380c70172076c1a38e6c9c2338e443a8da380ce12b4730478f80ce01a43c78e34903b0f64243478f80ce01a471c8875095a019463b878f028238448d583471c6d1e3e0348067018e02e46d190d10f920c64091881d03b61e3c0db8e10a1a338e443a90d10fe518b6316806ea1a30ba48a983149c7301ac03480671dde43448ed93ab1c72123425c8e3aa75704ac3f950d18fe604ac86887c9063a01ac0338e651cba15443e6886aa1a31fcc9d5831f0172031c0ed87f305d203240338065066a427463f8e190d6a050486853ab80d2019412981fd0edd4ea61768310a74f4b4c0fe825905294e962ce82df0bb14e8e051829aa74317ec23d830aa73f0e248c8539d80d601a42b485a71e054e6e03580690ad14e662cc83891b492ce604f8b38a537166494d4ba58b422e92818c59f2061024e06d80928423168410851c38c02470a9cbd04b029d32063008c8098cb04dc63250eba1d6194292ad0650ed61b34830925506854e5610c915ea727011c03a538b896a14429c4cfed145142060798bd28ce742043398650a6f304543af4c3b98760cfa9bbc05100aa060a9aec0cd019e170231ec5990c7a087481d463da24a18f29a0c081010e107a8d8c3c32361488e2f585ed021d44962cc9057071e14f231ec5990c7a430610c903ba0ae14fa071c0e301493d4628f83830a7931460e790368c7b16649c4938f244646fc31e85d90b6e16e422f935d26f201d4310936f21821e9231ec5992446457c0fe91bf07064e3c9c4923318a23d4481d863d266940ee05b93329ea3488c8df8383271e1664919847926ee16dc9bc8f51268240ea7a8d22326ee169c8df847f094216648af81fd271e4a7c0a6860d224a3d429bbc59927121762911d3890b324ddc9c59222a723050409a8c7aa447166422690910c42488c5a453778b324e249bb538f8b320e5494d538ba08a31440e7844d26b60d429c4c59927124e2c8af538da192053a9c4c59927124e2e12382450f4a18829c4c2d705ca0b8c2cc85450a7e0e542908237064201d41294c299852420a9c3c1a322f94e1606084f6a70713e42885381839e062a893c4dd0a21314699980bb039603a4893463d8f7e20648e080070fde476c96d82e918a213f431e533d872a4cf29bfc47108ea424a83fc0bd20fd4df60cd9092a6f70fec0a74c4584be3112194c25f065109f612f827ca6db129c4ab517d9b9e328c8be8c629ea32444439892896472c945918a989e9748540a74f0784ea0cf277fc38308e6121a77cc2751755360e2cc853e90833d2c4208ef8908b21147a68d7504f63bea6bcc08726d935ae6b58f511b0609e47834d6b9ad609d413d8d789ad735ac13b8efe86bf2c940a7835f163d11de0af847685570aac13651278c42449c0c35379a4460fe2964c0bb25914dde99993759c961762591d0b314ba09dc591537383d609ba9b8c1a521254dbe3e081870316020c9b180ff178201540a7936d86c600ba6ecd3691bb231ac09d8daea6d70b7c14d5369a6ce321c0a08e20a6cf04d409b8caca6cb0ad4138534da69a24421afd0b306bd4d8e01680290c36424c85080cf26c32d240a7535f89ca138c56f463d8c7a0be29aec45321b14d6e15e85c4a3133bc48c48d1ca6b3056c0c2819d021d4d5695584d8a077134c26a83f902be40ea3b7ce490ede42729a2c15d09a94cce9a285d8a24b4ccc31291250eee097c3609354a6af0a7c39d535597d228a29a9c4e314ad4d461b09346a69f04242fd534d9312097c4e9534b8a7e17dc28f852106164d2608c802ea68f0bc4179802ea67b0e0c99e4b5380a22d4a9a0c4ef08e24d029a2c43508c54d0e2198462a12318842ec9091029d4d0627784d902ba2f9a99fc2bb046d4cf6091933aa24b4494999533b9aa60c2c178802ea67329842d88a5ea66f048c18641f983f209c299acff5005e046c241512591260ca2314c325224a18a2999cc03149d4cc635b87788203040408185faa65f0bac17489daa0e341c4311447788ee135234cc6990c454cb62558a6ea657013c05244a98952268a994c5f9090114de29b82f88e1311bc1f384e520b21c2426249eb825627aa993c5730afa27323d1c0070f454c96239932386fe1202990cf9d092a3e3a98fc0bd01760cd2126c1fd0499197e1b083ac887710ec32f531d84aa4444127531b8aea2c4a82cc4e520b14c6618c9036a62f04ac7305315a5f20c1a82cc46f20b14c4e272846f12694c462378630a61f259c10089d4a2d71c748b551d98b564762986c31b069d4bbe2ba92eea6171dd431253098c060fa2601c4e508de300c3115307a0f646e2982c5ab21314c0e18c834e888b115422280d28c8b137432253018222120a97dc5ff10d148ae2ff922a999b148c66652a58a4a4a92975c37f090d24d60958627126a1262894c11125f5) (ReplayFast.packedGroup 6 0x1a8633f86a0981b036401e808f0caa19fc0e1818d031e1334568467d8cfa45fa5becb7d021a06c401d847f0a22130c60684c3007611fc0d8810d170611f435e838908b24bda5cac1471cc20d147364b7d821a00ec23f836509860ce427d88db16fa06c41a981b1098600ec23f810d17060154182812700522e549d848db91b6051c09d8e5491b7236c63d4c0d83622e0c2198c9a96fb2d8c375c6eb028e38ba5b1c0d9045a1d8c32a80b10cfe070a46dc13d19c51bae65d813d18e919f60a3813b1cc119e6014812687ef0154182853b22390f961c185a484bb009c1cb425b881a49ea0aac101024d04360d8803b08fe44d4288403b898606c446d8143007614449818dd88077142401d40f7a22e10e426883f6807711e425a88db01b2130c1b28089270200ec27d8339026a2df407b8c890326070c33d8b632236023c0aa8c7104b631fc0d2810c84b72c642178c9b272209dc63f8c0d18f10556644814d22aa444c64140f7896a2e5c23c88db01b2130c1b2803b09f60ce45be80790346444c07b818f038619ec33c8b63223645540aa8091011e09741f2806304b61baa1f2cd110982343212ec3e51a2e10a4686425b84e60a7412e825b19b2130466b425b84d6077e014813081ef036426181a311b62df401d836500f20ce427d8c9d192e32640c9806306b6070c33e867b0cf2446c89b808f053a09cc07b801103be096c1358c9096fb050446dc4c301124e041b28dab11b6317c5be818f032636c40d18dc696fb0364261836501124e046d588db00660ce427d81c316fa19f262fc13b0a124c0c0a38dae91b706c446d8509260631ac62ec13d18b9236e2888c6d096a11e45cb8c67092a31740d18c5f1a0e444c63488da9b5706c42618089270236ac0d193c70a1237149e78dc5077e068c1d98b97237636ca6e2c1a307662e5c9e04dab87662e5c0d884c301124e041b28dab1f8e319c7e485111a0e37fc25084b7203637146fd4fc98a12051c6fe4fc7867203641b284fb098636ac0c781c30cf62d8c9e591bd01f6055c25f901b278a14247e38fc8a7970ce406c836509f6130c6d5818f038619ec5b193031a0e406c9e2815701ef03dc09853c5a78a0efc6368c69898231a29e2ce070982380a981c50903561cdc2414dc5898218344754dab87662e5c9e24365a7960d941d98dc5172e05bc0b98dab260536c60c981911b6136ae0b98daaa377381c24a8e009b57068c1d98b97027646ec6d553cb86ca0ecc6e28b970362130c0b5816f02e6319c62f81a318ba4f1c28493cc82c712fc0b14e0f84ee0a7c1644dc5836211fc288816b19c2130c0b78e0f1b894f1e28884cf090537160d88dc50a22130c1b2847f07662e5c9e381a302e64f2c9e0d3c118cd4f2e9e593cf98ba4f3624a8c6ca7970efc9e4c13b1b654f1e0b78173278b317c981cdc1077e37226e2c1b106ca0ecc261816b02de37142198c9b06a144761cb802b024d37163e18a7a9937188420b911c86cb06c464d930306ca326c08e847f02de130c6e28e0ea23b2efc07a84649c1f44bc5684dc582d644726e1c31b0c31326e1b2847f00aa05ac26191c500aa326a6cec3cd172d326e0b7816b024e03f4568cad1028e04f46384ad1993604ec707436582e6130c56886211b3a120c25a84a10c1a0d926d6c0bb019e11926cec1b1098605cc0b7816b08f214442678c5f028e37121b2c17302de05ac0d88dad096e144424193bd06ca133c5d48dc11b3a12446e24dad882e05cc0b7816b03622a84562927b1b5a144424190c3099e2aac1f38dc29b5b105c93d8ac5154211e428489ff0256134c55583e71b86068c6d6527b885e49ea9e1c59d0b3625040468aa0a78304ec6d548ef802e23ba9dfc1a702c14ef60d58bc8a777367409d8c5ea50306c48be48ef80560e5a20ec02d00560bd420e47538b1e1d4a469c8ef0382234a21bd281033a06121b4cbc9026202ec00b8074801f10dc1b483b08017153c754868d0e5a161a004c0090746002c00786d88f5f1ac43d753b986c64aaa9dbc59920894ed602f806106294ece2ce829489d713ac21784d2a763015c11453af863a087495a8306a75b15a41ea8254a757048c86153a78b96204e4098530a73b03ac0ea48a9a06e1d260cf88a88aaf1d242ab52b39fea12023bdc25917551ca6394877aa46f0b8c95185d90a8a10d42e28e4b0576094402583db00e9476e8dc871b0f9d46ae91b8778a2df3f6418f8b33049d44b628b87210e624e9c2994f9b85be0d4274ad16f0b21198602b8d7887d715542a78f9286ab0a847cd42659d2a189a04ac35b0846018c03f81950cc244b41aa910f22360fac132815101292dfe02e8b7ea2ab03e40c78156a1a30f7c07785092685433e0fe90ce9bcf379c366424d857e0932717c13b1c5d129625288289b4b0e242d08da49c7338e48685153826e050471150d1807e138c01f8eef10061f8c781c2e91da304ac739ce9517f938e6252803e9c23398c7688cf09bcf1b044384875819603242ce85be905f00fc252882e90e30bac193482f807e20bc95987e290d7154474248679dde138c01f482f807e4acc40182e9105d2156035806900ce39cc71b85551cd520be401812b007e01ac03484e30c0a15a42d38e950c451fce09588028ebb1d74305478f826a0cfa01fd3ab007d15b609b8135196100fe034806b0ada))) (q (q (ReplayFast.packedGroup 6 0x1dc04280831e363a8c6b88f351c6e3ccc77b81e301ae00cc07d83bf06b618b2278c0c5018245b425b84f082e3180c79c80c3018a17140b884e510bd05c604380850f0205c43d08f41092a38fa3d0c0830a9a163c75284c110c51e7e2cf9299070e4d023cec80b04be218a3c0c7810a9e153478e47819ece154478f466d8aa23452045ccc3018a030c045866d0f02091c12092a30f911e0628e878118be135a3c0c51d018603041968c5f018602dc17392a3048a339a336c7811d26330c045866d018a030c2e2879d0f3e33523c0ccc30b42022c33680c3018202045ce82dd065a1e743e3466d81021e042d08b9d18be092c3364781848e092c06180b709ae0b9c2cc853f0cdb17a430980c301820cb401282370e8e226a314c6012031098606180c1066905be6b18d88816b356c0b7408b8116330c6d88e92812b315404a8c5304ea315a04ac27704f232da045ccc3010e020403b8085010618a43d08781113e452440b8cf9192a334c62c8cfb19be31fc130825f04c6036c211835b032a03ec04a80b50c6a0f9c336808b02ad1f6e867853e8f43330c31480c501861e842e2879d0f8e16642ec479d818603142e28025046e1e7468647c7818603142e28895111e16ac68147a1818a030c8ba87890b3217023cfcdb3111e1e762a88cbe8f131474301856b2086457a314c6290f12021c04280830f3a1e7c17693af0fd609243d086131ef61f6c3018dc104be1f1c3eb8eab17de146433447eb8102021442247a183fa092496d876f092a3de23cfc081010a1fec12f8d751e9a09ec77d82491ea91e763cf8db10f391e7e8a48db122da36ac3d3812b09ca39ba3c4cdb10f121e7c3d08599102a0b0c3f59149010202147b48249025638ac72082791a911e8606180250f42184c30182370e8e20423d0c0b7002a37523c4c78910121e2441287ed05da36c43d0825f1c5d3916121856a9c5f02145f7913c9bab092403a90d307ba15123c4c081010a1e2426b4629913e030c0428025196a20ac6d887b70c5208dc11e92a311460b0c40b825f1e9918a66d887b7113e201c0428e55113615a48a488170b4e0bb412f8f5d1c8a12543144db1810202143c44cb5865632d2661c0c3004a330c6ea888b1b62226c11b85711c5e3cfc72ac081010a1d1c1248e549e7f228c06180c1065a35447494e2f9baa222c6d8889b0ae2228c0618025046e0304171824b065a1d1a6d8cdd5111636c47174e938186030426b832c9c5f02140408e2f048208f472ac293108a1eda717c5ff1bff15a42d390989bf717b47e24de787be18626eac015016e01d425c90870bd60f6c2404da1825636826e3c2751a5d3716694852f1a69370604380830bd613626afc3df00e9334616e8292998733446618d5e9993030c06285c4997f030c06285c50186009411b80871992021465f8ccf0a9a223a661c0c3004a08dc06083371b66223c2a88cc29b67030c06280850b8a37046d94cbf997e163c6674dc199a6163c6814db3810e33ea668ccd11b63030c060833699a3357c66891491b6231fc24a8cfe9b63180c6d785090c2136be062938499a3201c8a4812b18fd32d661684d698ab315465a827b19a136ae06280c109f1357e06180c1066e33e26abc85107ce45ca686cd150a9e331a66ac08519aa021c6868d150b1e227c8ba888e8727167c1c94d17805a00ac17a45df88da177c9714ce3871e0fbc8184ce189b24efc2694cd98532039c0514cd7842a0a5265dc12b067a0fdc3674c9d9bce0cfa64dc0eb2221326699389c30aee271a64bc4d1205d32462f082f8990b073c2884c838456094263dc3e1184303a420c8c2098f323ec2b8890098eb0c649054c71863e30b2636cfef067a09648f44c6b857e44b2634c101005d319e26c8ce109a52e4e00c8b9298bf0864606c5a10a7d2a4e1c78480926724cc549825f14650d7e30f829506bd2e56486898504be272a164c0df053e078c01b8275059246d410240e3808a038a5c1c04f21b12df69b08363029d2d8e02a848095a311bc8bb41738b56164a086c5a1272903de0b980f702191eae2cf85448ebb15c42354753810a0adc840417382e604323a3cf790aa23c8a375c42b0f551a8e06b806e8d130adc138468188620eba33fc6bf1fdd19561bb853087ef1adc38083658626178c24d428d81e61442144c1711e863f3c2aa8fde82e305c479f854d1e8905c62a8854f1fa105be69b8dd502de3702086cd5f02da355a07bc1711d2502c63ae85d0807b222c3db82010fcd00ee0d8833909f602242618365007611fc288810d170619f41468123030e188407b80b10dd600f41a28b6311b500f606c84c3007611fc0868365051a048c0d88b830c421444044818701ee02c4375803d082e10cc19c84fb06a2326c5df838905121694139808f0caa19fc0e1819118fd0a2609d8b94816306c4945867d03621444219805501b20ce427d83450476236c34082730b3a0a241fb81c30162064433d868900661d1a344cc79190a1d4c646467b857a17021fbc28904e6236c06c867b22360fdc047829f054200cc65f46818a76105c9d8802d072e11642d243f78d021a8c46d80d90d110a3606c84c3007611fc086867d03622e0c288805506ca0ce427d8b7d04e618842d18c0d0dd60a3418283f711b60d4409381ad0046007407f900315a20a740c782c90386) (ReplayFast.packedGroup 6 0x349c0cf8d3287830f0469944278856109c69b8d3907a62cd22c3c04918991586697843f847e34c2167c5c9059d0f060cf81a9184e349a1d1cd3506ae161a005c00b0093090c698400b9a7e03ac695800b078234ec0ee83a31a6e0f5c21f903d222234b400d80311a5237140f2804887470f0469d8b411a7a077469a800b1a5634fc01280650aa20edc1ab842907461b8485e91071a5a0adc2b08d23033a42022b0c3c11a762d0490843c19a7e0f0469b800b004a03ac0328561019a124443143c187aa0f022b0c4350c6e1b74691848f1a790f06695800b087e34b40f28d3f098603ac88880751a52371400d803100933a442a391070d0e1a0c69882070496371a005c4c31a7e34ac6a08d350ac2012469d83c110ee002a024cd410ac234fc695854f009234a46e2800b1d520ecc346872d0a1e161430384bc8093012481945619a7e172444a400b9a523714005443f887e03ac0328085056e034c36e81a11a4634f42478d3b07ae40f400d926c80df01bc0778c4c80df078c0fe85611a6e34fc2a380d5017e00dc1df806f183e192469c80f50d0634bc13a82071b8a0d8c20683f8984f04ec6914bef825e041c9a74851827621425e8c49510a12e76698823b1a512dd615082a51a5e2dd46964b41968203ac28590d107be2ed4813482d8aa234fa0ccc199032e20b469148959a5e1c3e1258d30859709d416545878a9a34d46e283b721ca1c3c2c34893966a34da447c07d2341222e0128d3e90ef092469848639792348a42fc1a1087a143427b4851825e348a422c23b1a6120b60d18d24904b309c43847858b3a0b7466b40f781ee1e12411c5bd04ad206e7678815994604fc70b4811827e05140a38d9e9017202c13c82751a91202e6a282771c5520268d48ce8900f4b5c38947fb81de4e4a3ebd07105fd1f260db930a8f5b012c03a47a785c6095a3d0c1230d151e7e1c492608e17167c3854787843a4a8a3bac1fd19a11c2e1c793408c7712d4857427d896a120a012c27d0eae3fe4012427d8c760092045c7750c4d00960129173004a1c2c3cc808b04fa1ec4943427d804a1c2c3cc8e9d004a022c40b87e70c02031406080b703b61e1c3d082bf05b21edc3a7869704fa00f4171879f08cd1e86012870b0f32205c3f382eb0c02020404287a105261a2c0fe811117a11e8606080b70116135c0ed4787804a227a385c025113e009404588770372030405b816b03aa1e1c040808501060f9c428870b1d1e1e8440b825f0f6e168c8a347a182d6008c00a80830fce049c08a8db48f0f021c0418e990e17054440b44c587ce1c2c2624025804a031401383b1004a03140138b4307511e0613c82771bbd022e01280c5004e022c1d493090761022e012808b004e11645d446698b3a0b742ec464d8bfe42ea045c4f10115081630091d08117227c45180c5018617042d5808a81f7180483d408b8186030419a80778c4a30bc83d4025840a03ec06180c1004a08dc3d8832d00ee205c408831d0e8d01de07d87b1040a022c036807710561e044114077840a030c012823701f64524045806d0182020c19c832d0c9a1e0440382ed0f4219a43c380770aa204ac735478781f6030405b808101060874182888b0ae215d4451883f08b2076c0c18d610f3119a606180c101f60ce41968205004a08dc045806d010e020c1298f7b043a222c2ff85150cd2219495687728f03030c060832d004a08dc0628087010a020c18e8253042a1e843098dc109f2171414487811f8213043ce87a68c9b030c06080fb06720cb41028025046e022c036889b063a094c32682150f5a097c447420581f60814342c31d0f9919d62ff91d08c9b02040428674840b151c07d808b0102021440b82050ad2484c32687b71d26227c12f86759aea00cc06b8087010a3d7c60f8f5c8c9b020404282150cea098e11f8292840b022c07d88170a8e0bdc06180c1010e020404285a70c9a09cc3c382150f2a0cb4149829911160b742d188a3113e15fc342820504c6359a342c0870102355c6c8420581ae00cc35186490d0608147878c1f1e21193640388170f6e169c44f858b84be224c7f7440b8066162c351872d0c9905c6046840a81f7022c07d87e7100e0ba403680c10046005409781710f32049c08a884b0d4e1acc3fd8cb50d0a0d1c0958da68d0b021c04080831b9e1f5c05a8d5d1bea1f241a28685032a04ec9ab8dcc8ff700540118127018204bc05b832103a645f20b8c08b01f605c23f6cec7027639623f5c1371bd10d6e0958e5882e31f9c40382e90d1604440b882fa81f713c41ad80fb0182008c09780b7002a020c09381d30faf01b43eb8137028238223ebd3bb1b691e8675a85511d450d6e1ad80fb81f63a720b8c12b229903ee27880c5018603040118025036204bc13087a10c2217ac3018dc1046e171427c8171090604443f580fb10361f5c41147eb8182031427c880b10221f5e2728fda81f703ec3eb87c785d630ea3d0c0c116c10d6e27880c1016e074c1ad44f18186030419b8cb486b7031406180c1016e0d6c6f2916d0f8e12e42788087026e05048a98e1f1c3a13043d047c780da05149b4435b802a008c09380c301821f1c097833506b51f2618883130aa2346a3e3c0c100460c7c0978dce8f430efc416435b9ba204ec6d440fb8a9e1544985813b1cd501de02e80870102)) (q (ReplayFast.packedGroup 6 0x121a2aec1b720d113d62d1829a89a300ac00d8126887f10bc20883fa806f00dc6c28d6d04ea35f2213c901022a27521f6c4e315b10e8e2718adc859737bc1658da7028a31f2165c13f0272318a159c60118890aa612f839f1ead0a9616f834c850301e414f8277214909ae2b88515274d09a64e5857713a1099e152888e845f19f440d422185d24de208cc2f3023242d2103c385091107962d0854283330dd41f18b38832b097c7f74177903a120a0a9c1ad09ed03761108125061502ce07480a0815f4d7c311406f857a446202fc0e1050101260238bd6806f00dc7a982791e1100de13d82771e01008e15885d505cd002e208875921b1002668487df15822b1a001c55d1a4609ac00580031a6e01ac21880091a7e00940ca400b8016000c69b805f009234e46a080031a6e10c4004806b0016037469990ef1a5a163c0578d2b03ca02cc01b82a10046441c343868d221e2de436482690b6a171c23283ff07da12fc0a9806e81bb000c69b8431016601ac01b80af1a560a84370800901ba223c2df40dd800634dc005805f8a8e1a02005c003001634da024c0031a6e003c05780090092313401180dd16b6017a06ec003112502ce0248c4d0aba43dc2ae8d230842000c69b806b0092313400484271a8202cc69e84251a720f4c86e8695027616e43338d268167157469180031a6e012442f82068007008c0048003016604bc06e40038092313401b86e1015e34ac150882d000634fa06ec037015e34ac1508049189a1b8469180dd0a8e34fc001873b085234e469e82070a1a12443878d3b031218aa06ecd23006e02bc69582a10dc203746a08555085605dc095822e81bb348c01b80af1a560a840248c4d001234fc21a8551077e05dc39d868f1a7234f4103850d01ba34b48838bd50c8e306c87b8d3507b2103423140dd8ea613d4010883308a24aaa057c199056634b415d8d41006e1b840248c4d1a7e17244228d2904ce03742c7869f1a7202bc12d8c1b1a690666034800921ba34e415481991a6d0aa6034800908620aa20ccc0690012066469e84330553222c069419980d234fc01b8049189a002401280d3086a35042a682a303321cea06ec29f059500de01b8d2e81ab103423240379a7e10fc01b80250012153c2a88d411a6e0ac45b54037806e012462680670046002487b88511a62349c1a58b60806f0e8c6a08025001200dc69580dd0c72034a01bc025009231340048b0f055234dc11c8d2901aa00da154c2ad004a002432c40378092313401b80230012307c69c843917a234f206ec2a9004a0124626800901a2108406e80030cb234da001c3bf0005037602480dc87470094004803085030a8c87a4049912a21dc69f83a31a82009403280ef00120a0421880d31a52012469f86e103c22e2c13a8d2d056a34ca1d1cd3f004a01940778009050210c40ca428181de34fc012806500120a046a08435032b065406942819a6e34fc2e4887709860e8a0d4c36b090d037662680d58aba037469386e11a5e0024698834b16c243da037d0931a49017e09790f6806303d40d44023805600c469b80d51a4a008c210842908462dd469e40238ac234f401186e10ac634ba011c0311a6e157469184911a76158469e801d0046017c0c88d270c6e03441ae405f89a219746958d33006234dc416865d1a560354692855d1a46017c0378029111e1b6469681e1167a42fc694828104e60ce48538d2e89a3158469e80d51a4a00ac03f8d39087213425bacd3909a313441fe465d8cba0ae4699470f8872325a32ec5611a7a1574691801d00460024219870e81ab34cc06a8009066d15860188d370aba125469140d581aa35040cac2bd1a6503562b08d2b0aba348c0ca80311a6e01bc2aa842b01aa19746994639855e34ca06ac0d50aba348c09580311a6e10ac2ae8d23032a01bc03d85611a56155411740d5806234dc2ae8d23003a008c00480d501a610cc90845618052158431c86e11a5e1a0e15682368c731584341855d1a46065403d80311a6e01bc5ba8d411a62090c69f8c4d0a9a18e25bac56100524cfa341c0311a6e00a4215933f1a81158669f814d00621574691801d0046002434182bb0ac21084387c26b01a515862ae8031029a1a0c15d85610a8e1574691819500f600c469b806f1a62090c31c8c4c8d07488c90985650bea043a32ec2af056a34bc69686e1111d01260248d2a8b7f34cc8778d2c8ac700740118bb31a6500c6218802b0752002e2ae8d23001631341e990f68017002c1eb80311a4d10fe21f8d2a8ac30074011800901aa2f4a2aec00917910f062ae85630bf509ae07980ef040f349c09d8c4c80df081c0378d4105461582037c435040e0a7400e80230052002406982711a5a0a7c697826b00de2e72135c2e50b7d081e695801d05523504004843516e906a61588bd2831b006c03a4031827a34ea004c0091a5e0f043878c4c801334fc1e08c4d0016349c0d48d2b031a0a84070803107660f7c1ea8d3b1a6e154400484291a7a06ac2488d22806302ec0d48d2b054234fc1e08c4d019a130c03a91111b8a006400d80311a520784613865d0d0e1a0c103827304ea09ac6964c278a8e154480f8d368dbb00ac098458783ee09c20d4c6dd0b0e04ec69181a91a652d061e9868090c7103496446e181c2037c693800b18990b3e15182ce8dbb) (q (ReplayFast.packedGroup 6 0x35860358fdc9abb3f5c24a8e869ab734dc736481fa276357431148198b8e206406580c900d601a498484bb1042170c2d68fd71e9215447f2460b8c16356c414460b904e128440c806b00ca182c2be881e8c1701ac033860b0eaa3fec6b0848d091e39fa6b0c8270d3244ec6aec5a7273620826adc8270942171c40c80cb019201ac03293091042170c6ad8571103f0f841c4881e9ab716b403580671fba124474545318a2a15c42984827904e129422c8818894b00fc2718eef0949355e559857f160135265828fc2858b167c1624d478bd612e46b2458f9f863edc2c78f629a8b3e8c7c984951cc93506531857f147d2c265848b0b238e2c52685c0831a1534fe27184e5135d34f60a892f49a7712d42444d399fea121a215c357085534de69b8495091e3eba69bcfb109223ee2215c063085642a2087c5f5021d1f1e2138a63153a1f1c4ea4d35827e3bca3f5c7eb19cd0a46148818a95f32be457e4d33834a3012375c0d70dd534c605d80cf08d131a6032804718d134be10088728f031e040014d2d81ea11a2695c4ad094e2aca112c5a1044a08441be4c5186323142694c5f908e611d497c8ff69a4f12342478e6a9a4b17fc30e4d23834e10e484a802b169134562f685f70acd343635a874c9a1311d4093481b90360cfa682c09321c243ea12ec43508d1005600a825c998705446614cfb84320b749508c21053533d6040829299d3305c1494799a0c61e62112c2250a79335e088914e844b4094112854499ab082410b802e851b0a340e9851099a723dc2bf890099a306c4893410f821e3332661cb9917d132fe6ed856d1c491f1e0db87c6997716c498548f1837a4c2a45cc9b9117206f44c848d591aa2a140db88f0996f001c8624b2996022ca44804ca3a65e0bea0b6c16d067d07de2fb85ed0be617e40fb912b0d12159a24bc46f09ca125a64bc46f09ca493c5684c9595ae0ddc5644b8b81e62e2a621c0db1c1d2f360d08bcc9817166491b480b87a6202a5fdc5a320a9008e07a8022964743345914ba385be4eca351c0330d4529762ce936a8b7f06042df479d87be1fea21dc19f01e6186c15e843b0f822e2c0128c4301062e8c8108c470982432460580810c3e1d4c14b8a5d0f3a2fea611cc230c364e5a632d1950c4131662bf92ee98af01b463246658c02199260fc0df183d212600b884898ab04e49b341a986c206a2405c43110152a8e2718aa298a7208c12a45fd8bfa18044db4c4d81ca3412622c05320e930ee1ea87fa9863014c017822907064aca20ac05106c610541cb40d5885e0352047c0db21c6023a617c12102363332613c361215523560dc81c111a91b4e0de86d29837138c8b14bf39b7617ac8434bad871e2e924dec6b706211c565fe885d249109a613489bd09c61c52383c4df0fa21c1c38984a72109274e2d6916493a30b840e58352939704ac48749c583d61a224d1c60322be08ec7c54977886602ec27b471584d226f425384ff0e261c54380897720b6176c83249958b3641520b4c1a102d1243e1768e72895306f40454269921e09a47f6905113a509a64d18fed13a609a425489d10c0616ec4e58bad0b5a15e41cf8fdc921f3fb44e9826909ba12a44e893090976272c37983e9132a17a43ae85ad138a173c62f82c3121d2f7e176874c97af0cf48ab862697ab12dc2414bd1896e1cda084c0fd0212120a39bc737114a120a5b0cc312099131e0a884c684d309a45e884a116c12f4625b82689767180c28e915f208649ba2e7c5cf0c4909a613489950de63fb44e94269895227445d98bd104d2274c308860313962f4e2d6930a84d327442fe82690afa271408692e5121d2f465e88c4113a52f4659b89cb095227445e5c5ad10192ece0d88510973b1f5412d901c971710d40374655895a4c5a254c655132a12a44e98b6b896e1bca32acb6b0ca92de62ff855c93574b5c366465588b2268c25589cb0952274c22c89a30caa15d44e28599073e25dc0958cbb07ee0afc3bc87a90bb119564e58459134619542cc839f096e3d441d68fd48cab114c4d58459134627142ff8515207219525bac4b724692dae22c89a30c12274c259860c8c13180c82844a98c1a11642544581a02a16043044b618c1a274a59ec38f237d2c4e2ff9068961f168416c91e0960b2c1458985b116292c162d585ad16211fb63f68ce695833b54733813b19e9225628c85b10ab1224e2928270911f16ac8b58db8901b20342e5426b8b5a09aa405c50f0ec11b86370880b1a8d222e0958314829304ac0a44877a4121f3a42fceb91c6a04ec6604851857208da422c31d1cc120b625b8618903b0454941481ba0e60c42299c6010e9e187439086b1192214ca3efc2e106a51d66090847f24fd1cee0d68bf28a4f1344293905f0032049a2f2c5150bc914de1758536870f0e1c3d5470f80d64d420b0c16102ce069c26946e18112202c714827b1c811b665ef83a88d9302f45e5469581fe061a053c0e5014d1a3e21290f28d1b061c02681848d0f014c02781888cfb02dc06081d88ccf097c94845938b26458419246638b3a415232ed0250446079231cc04d23cd16fe072804d014515ee95a8308829304540a48663109500260048e750b7e16042bd8b048b7f39d42df8b0c89db13b49a245bf8a5239d498d45b58b3a085c8d245638a8217dc18545618722) (ReplayFast.packedGroup 6 0x397463e8d4b00661a8c0468649109e1b6c1c28e5b06ae0de2010c03f00ce0194165834b1bb1007e38e801f100638e403580650e4a01a412881fd00420f841c488890e3a032c06484591142358c3aa40218e3a2054392401f8e4a1c7440a8e39089e1164035806507c20dd4034825103fa0074009801f07124ec44268021091e049c86184830e8e20a443a90090512210c42c83e710f9123e01f806b00d23214885873b0ad220a424787e88eaf1aa46a14755912e21fc3f14725a3821c7425680070f7e1fbc7f987550e471acc174874c8e3b00fc034806506320952375c4a50611182e375830a8baf048c39145d1824612947fb4021819600842d183f88b87129418544b182560ba492944a58bf2120a1a1c123090d09366508e15027e3b0a058c0951ad604fc370405ba0a212dc2eb403f816248e402d83430162093425280c7017201ac03480670b8612c425a803f03b6070480b88028963016c05884b10499170e258889680b702c4250824d000e12942e1831d107a016c8e58b9a80b7093400385c3063a20f41a1883301621f04305805b0ba217d42fc87ff106e4e8202dc0b1000e0d0c41985c3049a001c18e883d09423fcc41c87570e3a016c418821d1ac1016e09187cf00b607f41ba87239fee1bae2fc84868c170934003831d107a12847f987570e3a17b430588391fee07f410e87cf1061182e2f585d18f82048c243919f0c41170e05887bf103e001c90d883c884702940c14343816209341a1842323820c7440f45af85d218943bb877926161aa435b92f0884702c4126842309630c74413442386860934211806900d615a406580c911120c843c385c088474b5c034806b0ad2169c3bb862486ab08547fb43438162128421140b186aa35b41aa8343000e01ac032883311220f841ba84b1112e02c41c4887889630d0c1aa889100d60194126800710660f8425880c90196170c25280c700d2019c18e87d3066a1fdc92187911f7a3cdc7368faf19fa16bc09d8c570dd63b5c0c08d9289630dd4126800710660324063806b00ce0e2443c80b1112e0c743e983350fee0ba40958d2704c902c60348065200e15f40fe90c701610d561a1824d0ba20d0c003835508b2470441984ad084701a403585690b4e3ffa1aac343000e031c05c806b00d2019c01f81db06aa470465b8833096215a47108ee70b4e12546624355807e0d0c065806b00d20084228860b0ad20fe42ea80c70172076c01f8343000e12940e084a700d6019475d8cad1dce3bb4761842306a9182e2528897096248122e8c007166e20cc22c831d1c710d0e06480c70686174419a824d000e01ac0348067105e11643f7812b1c6e39ac2a88e708ba320842a384a50196032406385c30c16220419a8bd30ba22152305c60b068603242a380cb0b860934392831d0e451c96034806710321c942488e3d0aaa3a2a392c06b00d2019c0328d13027e422a391c0c9018e0cd42a380cb0b86129403585710fba1ff4174881b0a9e35c2305c0c90a8e032c2e1806b00d2019c03285d110d6422c0a38c8b0aa231da2e8c13d0276182a1a1c8211fda001c25280c90172019c032883d111217441a181c1007e11641738fd311b51746032806b049a001c41e83e106ea14542a380690ba2094410a83208ba30afc16e88a10fe6204c2e843439112145403284a500d21c8c12882bf13560d0a391c8890f6a0194035824d000e20f41f08375094a031c05c801f03fa4ec418285350e461c9438b86d518b6228422c803f03b6141c0338065102231cc09c8c60904301ac032882107120f82435c06b00d2019c71d886b1cf520be308831d105d20867f6824d000e032406391c1063a1efc3f78335104220e42cc90d31afb07f45c048218a8e032c064806b00d2171c41085c31aeb3f0c79e8d718aa23ed26b0c57700d201941288d61236d123e2bb8547019603242e185ad091d358615f8d6099973c1c7f7469982461222305c06900ca4614665448f80d6019c34c860b091a123c7404d618b5243f269bcd371cdd20a6448900710f11fce2be8571112d1fa602d88808e8f17d42f5806b00d215aa32ac5a118d913d604f84f4849b1d1c3f9824d00ce205432a806700ca0b2c08887b9213e19443f447478fe609343a38815896a38e23a3c747100602e40338065045e01ac0958e5d1cc212345e68e628fe7093406380b900ce01943f981db03a612d409182ca8fe709343a384a500ce019411784b5007e070470b87f300ce00fc0e08065102909363a384a500ce01948e0882906ea09346b08d5d173606dc40ac815201535863df824d0e8e47048bd8111000e019c032822f09421d7c17487ee849b20a41ba87472382001c25280c7017206c40e987ef1aba1efc256824c9abb048c5ddc4870bf20c2241bc1fd201220c2414c747238212940338065105220dc250847f2502402a126cff30eae1aa4034806505d20be41268bba906f001c3f7812b0e8e368c8e048298192031c19a8f76904f12ec71c48218b5620da40fc4b71c711d1e3a3902b10cd1d1e06480c7066a01ac03480071f02184c30187471065206603580691e8d182e03580671ab91296252860b104e20644148ff30eaa3fec40f860b104e20644148d611042209c2e38d6d819603246b1c5c1273535862e380cb0192019c2a385ad0aee170c6b084951d15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9410e874687db13941f64da1863235e26cfc2e30b7b095c12a85bd05720d326c9cd33034a361626683089af3048c6ae8309023f0e2c1bd86da803f047c10d820b003d35b62b491e31ad9047e183830d023e1b6a00fc01f0db60c226b8c2e324160d4c0cf83370b7208d49d64d6d89a617ac9324d6b836e0cfa6b1c59d0f0a085416e8b3325aa0a6a3e9c38f0fa533ee2ce8cfa988b311414a4cd599aa4cca6b0c21306f134e65b190c29a5308ac18b41e78d2e08cc0fd81e7252a09b2685c0250ac615bc84b8cfd87060bc434b4cd581d20a5a666d35d066d33165a99380996f05341594cad866e328605e823526390e061c0924a98fb14747c5836124dd158e10e85628fa7167c16287ab02361f4a63bc21f041a00ba635c5410bea12022b1c0250a82158c28f85210d2d119e05e80d108cd319e381877d0c4d0976604825c9883005c1ca8c410fa73d44012853d0bea17bc2f487d291a706dc4694c57a59241f2622d1eb052d310601285450a7e1fe61ca878a8f730e3c3fc8a92854b4e943dc82a488af115c22380d29863417c0804c2f85ba46bc2ce861b243242425ffc37b0e392fa696c8624975f139456b4b9b9a0e10e45b141558a4e05525c5c1c502ba36da5b1c47118cd2246225845d01a51a5e092869690ff13dc0d384d890d72d8c24147d38fa6121a41fc0572539136e23884da8fbf10c436c46c586f600ba0b3c0ff02cd1a5e08e802e898f11bc27284c68d1b41a40a1906c89b7186c91381ec800f046c003427f8b920cf20e8c1d10fbd03260648fed13fe136c46f8a3f05da2aec69e8aab0cc62504095827f134e45348fb427f947e237c69e8aab0cc62504238861b0c424f0c562825f1fde1b1434b873110fe09fa26dcfed157617fc4ff8a3f09b62acc8ee889089b708840648fed13fe28fc55d883f039e31444d3886b15562b14171910b09b625048fb825f20dd136e2ce862100861d1400290cd0d1a01d426d809f242a1caa435ca3f18a2269c4ff8663128247dc8b386a684433fb41108ab315761fde2ff8d7e844303247f68abb13fe0cbc11089a70642303c8d787f7170108867f68abb147e17fc4ff822111be330c44842219fda29c451f832f157617fc110886a914341a40d888a0954713945514b618f421f3a43cc1230f4221e2450d2ed0a21225e04f8186911304ac17688970e9903260648abb13fe17fc51f888911232aac3b28ffb14b6224431348978d6a0994360889189ba13b45f44889947e2206176883b8256139413244ed829a341a110c12308e2121c9d589ff09da1fcc5e48bdf02561adc6d48c7f0d9e050419f40c9819220ec110487f83fa30946a983e319c1032606489f690fb097c96e48798f9e120a064c0c9188108861108c4090eb1ddc26447b5839e1e343da8c8490d7474455548679cda33f409d8ed690b323bc003485588e24bfa0a4c1b9094e0522427c15125a121361ba826a9087350c4ff483d8256399241cc379090520560db8814906f02f45ff42db85a20b6c0694833a186120c23a806490630bac3fa406580ca0622417c4bd091120a609185d10912120c02b8dbc904f3fb456348039c92212c0fe81111005208620e8396903f403c5ef4819838220567598bde902748d480e4803986647f427a47f78fee269a076c253049e03b403a4437834610da110c221147d1ff668b86d88fef08044a047f383ba3a6c0c547ef9da633cc09d8e648fd30694944433b85c20cea3f1c1d101a5001e0038d388fbb001c685410f800e043a3e9c00718891f3e0038d288f83001c66a4225800e08923dfc007185d1ee60038b8a8f6b001c5b047a3800e30c23acc0070eb11976003865c8f2f001c6664791800e4372330c0070cc100c6003803080df001c037478b800e409219dc00706751d7e00392b28ea7001c3a94755800e42023a3c00726951c960038d788e3b001c99a46db800e4d1a368c0072679111600384448c97001c99d463f800e4be21c9c00707250df6003837c8c6f001c87741c7800e071a2e6c0070c6d136e0038bae891f001c32540d3800e034a017c007005d0de60038ff4869747dc4f142919fb22ad2144c2010a6502e618c82d9042a02e2110ca390afa28f20cdc5a3013e0a62065c63f18d61732064c9fd0afa27fa063c5a70cd102e626d825722420d4a035c0a9113a01342434069800e4c52033cc5b0da24aba032d37d031500fe0cd817b03a500862df8181024e040c35e401f800e047c9a44007807e001c18f80070c32001c25b8866803b12843794007800e00fc00e80cb018e007c0108d5d102a38e43ea84f91909008600f8007007e01ac0328319102a0f8200fc007007e007c16c82e30f820e24009c38525ed001e01f801d0f8202e401081cf0c42004c003806702463574148830c80cf4a5c009c4ad2381001e01f83190f7e001c3f782e92382007c16c87a30f8200740108621039e004c8ff875f106204442cf828f0315008600f80cb007e0b8c696401d80ce007c009801d00d2049c71c80210f7212b43cd4021800e12b401080c9096a1e2a064c4ad044220543df40678026007403481270172007c01f82d90142019c3da87970fc60454001808d109e03248e08387100646646d040c98f8243c43104069802600fc18c80b9003e0b64050806b00ce01940038fed0f6a1e5c40191c10256) (ReplayFast.packedGroup 6 0x33f43d385a4801b01a40068252803b2c2c47f8a6119862bba006c00d00d20c1c2fc8481096e17cc31080b905e209bc26b8df50672143c2848353069e2efc1568d3310a249842228d071fda1694064935d081e0072109ca851c2101a6006806905c6095498c81c918ea082c0e8ccad10a101a605c82af00ae135c10980b909ae0034157805707ca082c0e8806913be028c2d283630c422a640a7803b16460d2458e43e588fe0c2426b85f30db621141f28620855f02e4157848109ae3582157cdf5001a2eec23d84b70172143c2848353069e08e4827821d055e1a040048d44855f0d4c1a782af1bea2eec08e83391fda36cc9178ce10192007600e8ab11c21007673c801c970f0dfc2304b2d929e24844948957109e22aa006c00d170e12f46638b2d176a05a498c4b87970e00320b4d03f0ec100360068168998f12ac695421384260e0c4ef400d897a181c19c800d0039330e2ff8cc2957f2afc83b49df8db6277a64dc2411bf53076795813f1c69306660c854f0aa23e5260ccf270a9a3cc2336c66d198e15346674ac195820fac42f465988ca36b432c84350ad1304664d9036970f1f346cf42a59aa20a92336c54f0cd92dde05e80cd03a9111631084450b492da6291856922f20dca584c4311a59161e05180bd0b0d2c0e15e8ccc8e930d4c3a4834c876b0f0c1da4afd8866144257bcdb30ad12ac6542857f151b13945724a8589ca2bc2513d11100ea049418648d58b562032422c47f0ac30dfc702416988c24a64034cd610902120c1bf811d0ac201a2078d19b08c1003646a80f111aa3f642dd8845157a0c6c6fa8e67001a4c3481f8169144d00360068153144f3e941d7895f892a3e52422cab113fa272c51e40f1863618640788fd90b760c6c7ec895f261a40fc1d786130bda0c1c1848c9b08fe21124afcfd90636054c1d786130bda0c1c184821b08fe211481e915081e302e47ec831b144e4c341a6903f01e20b541d781d504da06744af4a2781723f6418d90b31bea054c1d7895e93bf1a5c184495f93be04ac7218e5d073e257a4efc9df14460aa448f495f9606257a47ec12b143d22164fc857113ed21162d58884874704ac50b41e589ca0e8a0a9c0d1170d00360d6800d02a5007642281e50632007447e84a715fe28a46fa812b150923f600e8a27063223f2542c8ff14c234e457781511c1a364c30581c9069d289e18c801d11fe28a46fa812b096a2bfc0dc84e31519007600e831b0f9a12e45428df50b7639847d085ad16d120f67ca8f310aa23e9a36fcb052131079642281e523aa12846e141e5908a1b7c18c883d03ca3e7a41ecd0b161107960f28b09145237d441e41e591fe07944b28d0b183a18842cf8ad3011a3a9c6c648fd945237d498b46df8636235436f8afd11fa06e46fa8a2709c604ac546ce1702d2398a542c31b1bea4c5c51349eba07e464a36fc31b0f9a0c6c6fa88d513d60d4c1a78d310dbd27ae0d88169207e27ac60c83af16ee125460841e5a00211fc0f249eb8eca3fec5c691b915ed235618d882c908b2a6c42288d5094e2a1246ac8d5108a128498489eb02120c742dd8a951ccd2356996884591aa12dc4f581091089235646a93af151923562ff8a8511aa2e323cac4711b420d8c26c416d90e205b4328464b86ea3552305cc051b09170e77f860b072a192a111c46f11d907963ca822303ca42d477f83950db5083e69d8695041e170a702c5610611368623893551a0d35e60db865c9a3b0e0c36d478b8242046c3c54b61822247224a5c25f0b624b4a3a3ce85179221841b4819d1c0a34740a08ef088474aec3a342259792068c43080bb033a108a08cc795023208921a1cb61068515be0db856e844f087411348f382622f2408393588f570e3c3d548d78b3a085416e829b0c420cbc4a5814e8cbb235c0e088f283cb354c32e81e50bee03723e7c7cf036e47345404c65875a0dac24045618bf21582368c7a11b410e4e1c08392844f1b443d0822698a31e846bc4bcd81e62f321c0c51f07011d6623992ea8c5b11ec3ac42818c02495202ec05d0c59036e06d82808bcb17fc2f248ed8c024832468cb4918c919763ca865c886f218421b48b79b5a2f223e7c8d1038223b22b7c1c1116d00ae091856f0f420c643e78c51005537d6430813105e60c22368c7a10da137be7d98d0107723eb26f2c29b05320b441384dcf8bf20c046e74b9b96c60fe406784cd1735377e34485688f9f1f3c975801e9ae31a544074cada4160b8c6b88cac9bb71e5c0fd4dd58556093a6e8c20b04360c1441c4dcfa5d6158231fc6970c7e0c322b0c2f10d2e158436d4dcd85860cf21b2c12b06c9358618c85f908ea1b1623980688d2b0e2c1bd869706f209f22ebc1cf0d2a4e021aac3550bae354c178838b0d892e2e05d8b8a844f048c2eb8487044e358261ec3190f6900ae18c81cf2212413400f82d905c200ac00d85a5014a1884850818686fb17dc17882f306fa4afa145c28b1879371e1ec8c848ac70e242b14109821204c26e2cbc917b206741a74d39896a1f5441a847109d634e41bd83f89b830e941f047b98b3e1ee22b9ca1d0ae6288a5b6c6bd08e62db26dec5eb0bea4a326ddc0250bd64a941bc4db59cb204fc6734db3886a17026d8c389254136ae6738ec7028237a22dac09b0b69025e04b85b49b4f006410493a29b47)) (q (ReplayFast.packedGroup 6 0x4dc04a431b8636120421885eb0db10c6618c8b0c8dbb06dc04544a5854a4c8c34b437f801e0c741bf82490ff60c2c25e84a486ff003c18e86dd0e510d261bf834918dd1ca6007831d097a1184024832f001e0c7442d90050e52030c6e84729865e075c0618dcf0616331c43088668dbb12f443c46858d0a37ba34ac45f22211a163428cf7077e3ea2342c3c5076e33e22bdcd971ec515b60ce8736860f2f248be42218b763fb41978306818b0e5468e40c39fda030c06286dc80d3296412f895a803f474c20f400f80d2007c2298069003e1164024800f0442087410a8695065e048c6ae88290fe615b2052c0a500c9088699b800e803f007c3a4857a803f007c2dd80491fda0cbc11040a5814a02ec849401f801e007c974430d981219f200fc685001e0124186801f0b8303140618fed0b821baa186c74903521d241868dfb047a1ca23a4c123001d1b762e086dc8e5301241798131065e15b238ac0d1211d1bae0128087010a0cbc2c7889e8dbb0214197889f0f6e205c61c88a28d8b3f0c7da83bf1a051a0e39491b88c7f153c2a68f32819715c40654069801e01a4007863f10f119f615882e68c7f003c62884bc8c1718944de87788be7008c12a436381ea0b9a184ccd905290c1e0048d4886074d7401842f184ae1a0c12942ad9fda2c1431240ed8cfa1e62060c0c10a1e1fb2060cdb51ef901ce0eb85ff0f9e2ec2007c0ed055a082c10d82f1016e45b406280c1096a1bac10a8049001e01cc0e99382816f0de46b8400fa0560c0c25a800f016e0304012914903a61fba178c0ed055a0bc4024820b04360c1c1848363004a17ca1b1c37906c517ce1978f80860f17e41818482801f1a5c1bc932306f647e400742f181da0124183830905e20f745dd42f18bf20bc41b8430781da0f7c18343638d2e0dec240430790c201243d342ad81da0c1c1568049065e4ca408f80251f010bc6197860a855b0c1c18680ed096a12e443082ad05e20b743c2912b049d0bc602481d709420cbc2f990050fda3e0460b83d705e244ac120829285e33fb46fd85bb05e10ab618385f301da0f7c1b1825701ea0ab2178cc1905e2138c57d42f195f623ec38a8a96855b01241298257055a0b9a076c63f01d909860958a2a81db03b402480c1016e074c13082f084432c147c140ed81da1bac0768049023a1b1424086dd0c320cbc11084ab1ef91b7667e8e5e8d8b17e436240ed80920cbc076830905e604c42b640ed81da143c130c049065e21843f640ed809203b405b8261144e182e8a4874885e345248be40ed80920cbc07686190fd503b607682f106110df62ff914081db11fc1be820b0436277c1bc80ed00921fec30b8bbf097a2ed43098603259217a462986810c160dcc06881d107f5185e197885a86fb0c1c178c5ed0c2612f2076c63f01da0124105821b0f4e1b744ef40ed80920cbc0eb830d060e0494178837d0f62289c05e80ed0c2e1fae6638f7c8f632184117437d86fa18fe0778a2686fb0c1c1788d5306fa18fa3d3c32f0e93075c3f6437d861a0c1c12b85f908fe17dc2308b0906fa34b2368c5ff22291a56424813081db08dc07645d18ae22582280c3a5242a0dca278c7eb09af129c5804445a0ca1ddc26483f1a106138c57f43198b562c2a0b2c16503c90126024831904161ec400686951ac2203a18cc049001a41242fc82f109e235c2057d213086a4a32024c319015e012410a800d0612135c2fc8371823e121a057c123015d0db67f6935e815f0c6405788a924150b56176821384be16c42c941d1a51e1352057c00d0da20c643a480af0da20032057c0490f6202bc18c820b0436277a0b2c4e307da15c45d740af8092448c12387b1060600346b0837b015e1bcc007c00f07c102be024800d09721ec46b08303048e448c00783191bea128410e80ae801f0e94007836d0c0a05942fd40af86f608e416a824716d218140e88b63042606c47f68b05015d084e2778247057e3fb458285cf042507461b887a50bf5012618c830705e2012498c82e318ea067c0e8824e86fb0fc41b94049801a1b4418c80490e9102be9af80af0eee1df496b87170a022bd2024c3190f620034183811f0bf212040068319060e17b430987b1088a37d4186811f0be617dc1788c690f4e01cc1be85f900920dcc1f185bb1fda2c142e8864d15ea48fc58347eb920228ac5318b01109e2bc23d3c3a51935111618c87a70632111412b47a1960a2f8c7f14699886a44e2222c31905aa111418382f105e61ec4006863f074a36cc90945d1a21a28a22b6c7eb1cb115864ad857f12cd14966a08a5882cb053c5958b230472059200ec01d14511116183825305e208da1f2d10b164a2c0c5aa43c3831e064453d8c1516310ed62608d1886ff32fc0a093c8863746c41e1918307690ade65e8ce504ea336a006c00d056e0c6c034c0691ab90ade1f2837f001a0adc18c87a1024615821bfc69900190ade0068c3d08c20dfc15b83e5063601a215bcdc306fe003431e81230ba20adc24143e5801a00ac25e437f801a0c646ae4363977e095a006c31900190d262b68c8a856f17c42398057176a0e5a157c5250ad207ec15b8db2854b17e42398697061500360068a2705c203ac1a940b9854a4632034c6130c3217b423f8308801b02e40348307061a135c2f982f1024a18844ef800d06fe) (ReplayFast.packedGroup 6 0x248440a88aa8233233499c87c880ef3fb449c8a97153627bc16a8a3480e7087421192bb1b4602042bd87b6802b0054024832f002601cc2ce812480e7003c18e8fed02320054024832f0026047c0b581250b3601cc501880113c2201450f8921145217fc83481b5037e097c2ff90190c3a359c8a0859705821b1c2d982ef07ce1bbc19440738026003c18e8fed0232171c0b380730bfe41a40da81bf0bfe0bb480c90650c3a426484182a30d6a1b1c21693a9276a3fbc03e826700ee4292039cb0b12b6065436186b700e5059e009800f00920cbc00a81250b360c747f68a590cea293c2ff92d72132420c35a85a7267213740958d291ad9049631090552432053a08fc119001e0c747f6811f143e2de4463411f8232003c18e8fed0092047c40a88ff1156059c47b411f94b217fc11041198026012446b8049001e0c747f689ef146a207c09240158232003c18e8fed0026047c57f8a57142e2bd42ff816712ae08542ce801482cf17fc42b411f823204760e092e082330124007831d1fda004c54d8a9113de28d42ff811d12721e1412c8118823b27bc51a82ed06fa2a4208ccb991fdd01de28a85ff20ca187484c86b50d9a1b1c9d48ccb00ed03b60e08b1280ef153c3684013801e0c740248013043a3fb403b8b15153a28ac53180ed160a18943bb877f0d821b540ca865512cd03b65318a2b021a259c05bc81f032901de0248fed0026003c18e832f00ee02dc2dd8b050ac63f0a062c21d070e168408c8ba518be08441c685f50bd237942c38308818745648dc40b7802608743cf80778026089c024832f001e0c747f680c30b762c14062807723721dfc36a80b70af23f0a062cfed14e22a5c2bc880c8187004c10e800f063a012428e9261021a030c062838303ce170a06ecac515420f9c55540779fda0ab48ab8076816f35ac46f40779ad623ea009c049001e0c74009801d9fda16ec582832f00ed0056832861d0d9a1b1c63640138092003c18e8015003a1704009821506a901ce52c8bdf143d0076024800f1fda0cbc00a801d063a01242fc830104fa03b41b8401d801e0c747f68013042a00541858073096a113c06e811d023e0dec05b8b9b02ce007205bc215016e31ec3c1823f05a22bda0b3c259225647b46b3411f8892047a08ecfed14b2287c444811c81bb00540098215061601cc22780dd001e0c746a980491fda0cbc1cc83a5074e308c5cd801d023a17fc110811f08fa0f442ad83c10dd609440178797057e07ec12c8d6702ce16ac33f8a2a82cf23642638a7e823f113c25a84810bd617d408f86390f0608fc16890e6823f17d42f5912b110504767f68319035d01ce024800f063a3fb41978013002a01cc08e8167023e2e6c5b1802d07ea082c31c91390f05082e8958dde823f3fb408f416797f64014277935f185504767f6832f00e60e641d28c23200a2e6c08f40b7849633a2009c049002a003c08e8249065e216c05b8013068504967f68a9b13de24e40ca8a34816f0124007831d023a08ec14c85ff002a02dc1e98dfe816f0124007831d002a3fb414c811d0416086c06183050bfe430c05b811f888a13c208ec049001e0c7400a80c3023a048c131830a823b0124007831d1fda030c1978015023e128408e8233047e090c59f885b096a04940b381d388e205da0b3d35f165a13bc7b08f7504ea3c52092c69708fe11ec31083a50a460dcc20785a4823b047c024800f063a005408e8125009209441868569079e0fbc0e9411d823e0124007831d002a0474092c3d70ad2169c5f48298823b0124007831d01860a9412882ab061a15a41d2811d024a376c34b411f8092003c18e80c3002a059c2fc8301023e1212152c0491a2a37ec60483a50cfa1b6c038825082cf0124007831d0186005418582a50466090c0b38dc10d2d0a961858049001e0c7414c85ff054a30ec6ff42a586160124007831d0186005412882ab023a04943cb81fb005e12940b382a50faa140214ccfed06322c344ad8a9125e61892142c285028e04f463f4285994a04fc70c4263823e0d0a110c8cd0aba28d20fbc5eb090d074e2b385690bd60f3c24340af9a0202bc76d41afa13217fc2ee8ae51076287a0b3c37b0d2d02be09d8e70802b003c18e8049002a0882013c1b717a500561bf800f002a3a6c1248243004e1fec0c5830b039a17b42fb8075003649ba013c049001e0c7400a824904863fb4013832f0e6e3a6c18582f31a2a4d746048c0503a604bc6df8cd31bf239c409a8eda804f1fec00ac00f002a009c0b38215035e1a2c18585ed0bee07dc131870f015d098e00d809b04c649ba0d7c1230029059e0b38027868600560078027184206bc10a8015050a07dc1854285801e009c61081af002a08541808d9d0509005610a82990f06105c11f80f505a2005432c4285a256094415782851bc906be01381678092059c30b862082cf105c2d240278092003c18e8fed0e6e0dfc2928481090e143c284831b004e0cbc3424027801e2184180830500922ea42188b35004e4074197816710b606bc1e082db04a114962f585f508e62ea46de84350ac90c6e007831d1fda0dfc0248737060a0c04092811d065e030c342885b0f2e2ea459a831b274200b45b185090abe09bc00e858f0a4a1584558825f1ec11cde56388df14e22b142d587c88e5308cc12846d98dc2))) (q (q (ReplayFast.packedGroup 6 0x3fc11b80cd03a213dc1348d3f059217fc45c8bbc85930a4c7cc80b1174d0ade81183b109a21212108c00f014e08448e189cf04d216c484c4211815208ec6d841f58b6249d2054c0a7047e090c11d800f03ea269c2c1904113aa18f46c1851f075a4a841ba800f11764e3c3d589ad19f602a44888b3f012a02341df8b591aa907d611d800f0a42084419081f4842308ec02785210486003c13485bb0f56084441b823684232ccc007802d04220eb419782c9056d1486115800f0a4a360c950852120a60e3c05e82368a4b14944d0896d02560c5c321877f0a611496292857512e612ac1cf812b07ee1de4298c5670c4914964ba84ab02560c5c35d86430e061dfc82c862717fa26cc26e89bb08e2134c2298b7486430c844d08571133d0c862bf8579138507d64e381f50e350b261648579120e30e44be42c9921a30e44c242b7939a1c6c2d886c483eb15fc2ba89cc82cf12b44e440e5932607044dd40a7801e181c190804f9fda2ccc18f823f0476003c0b381f512220d443cc804f02661b82027c799001e08fc18f816712f6013c88589c1121e2622027c23b063e0adc164800f047e059c0fa835101ca1f9c053804f08a212b43c540778db214c403b42c9801e269c2c187868033006433c42b7801e0c7c0fa8167047e08ec1a88b33122225ec099812b1c66393413a8e5683eb0c7c00789cf166608ec1158ba3161e27543c582690a2a12b42d485590e4e1d0c2e54167863e003c599823b045621440b38911042214943c5416790a200a45e2834716660ce411f8243047607d40b382b70f0a0b220fac27310a200a45e281f500320c7c007897b139e2ccc11f823b04561e6437083170c861dfc3d38d830f1615d44d3845121b11e9e4e791b913a91e66007831f025625ea3c2c78502760ada292c9cf174609a4256852513a91e2e18f800f1fda2722164ce4d0592395a3c3cfed001e27544e789a7181615d44e4478599623adc76282c91d7916267f685888f073fb45154781897e13ba3afcf0d1ede09ec6c747538e36209a349d06f0ca106ee0dd86928e9312dc450473782561d3413286b709ba1b3c8d685108e3727f438d8ab90bfe4744554888914791c8e23784e517b91c6e38d89fd001e2694095909d0c861dfc55f86248e3727f400789a50c06147438d9261181a31f4115893f15860ba409583150d6a1b040ca8a3c8e37003c4d28d7d13f91c3e39186a68ddf0c7c05c46eb8bfe18044cf442b8daa1ac4363816c854f01f4153842a8cbb19740dc8d79150d00568618483091211d400a46db99da1b4667884c119251af600783208d2f04f409f8cb08ba317441db83c519511116222913a8d0f462c2f78c5e819716a4065464184021902342c32f029d1a0e1008bc68cfb1ff41d446598c022eda32ac20105d61eea320c00f12f518e625a820683cf1db40f3462d9bb220443168c55028631ca316c81118ba3182142c28510cd17de6938d368bdb3b04729813b19bd174676f83bf194d170e7468760890b3f2c24245c19d1a464a05ec0bd178506361d783ad017e06322d9c1a90759163e49881c112a1161e9b98dd48af700a400b822888533c9c2148f2c8aef0e24155853c8a9f188482a854e87271f0414940a19616084c6a7404f8142005c02783928acf16c413445638a3245722b0d0851201157e13c8f4e8ab7138c27f885d2275155e3fc82aa8aab137423b8d3e8333223c0cc8e948a9f13bc597401f803e1182298c0030f0209ec6f141a989a206a2292c6831129148e08a88aa8a2717444b3450189a21d62278c957037222aa263c1210716121a062c12101890a660d1829903a113162ff9250895b27542b889ce894b08044a9447b966a2e5c20f44458e3614c2059c0b3083d074623881d0834f069c5f34423a20609a2042c08501020a5a1f7c0cd019e1712038c08519e9016604d821700e20e2c090805887832ffc3af43a78d7a342410343a58eee0e3635486c106dd0dfe61b834e86fb105c20c936f0c410dce3a993a486e3179c310436f8ca24aa44384105a25e04140c243559f66155479d434388de155a194c51511d9014e0298b89024d0bce27282f2863b03bc232428b996a0a2c1a8431b890621ac88e84808633351c843430d8c3640840a7938d164642b4395430b823618b20f6c00f03d90c261ee87f2860b0ce44694021809a0082180c18b01fe4dc2179c46f09890bbe3de919685b703bc99942bd857a0d42168cd1706dd0b061558540855f248c8998510855b04dc70e42ab8bea1e2c24342a5839e36da14cc1ab1a0d0a2e0e487e284df0b6400242678a1e3b4a131c389096a31aa125c1a701a507961f685ad03c9089e2539256844302ec962421d840e4a641bc421b895a4db210ac0cf07f1084e5678ae507ce2c2a0fdca7315360f9c53f41e78d0e4a7a0dfc04f051506be176881a821f17dc08741758c821aea0b3ceb71c6604ec65e406581ea118a00ac065002a4ae208fc5ff211904662ff8b6680d301a458540c58716426a052d1cf009a02ca03bc7811bb901ce2d692ae809328742bb8a18802b01440524013836e05d2007c00f002a08740098d830bde1e1c0628d62801f0124007831d0026005410e8fed1b0617dc289859924661e1c197826f00e601dc08c811f118e28a451281b71975047e08f82ed102a23fc10988fa823f) (ReplayFast.packedGroup 6 0x16ac1314647a56e25ea0bcc28102f119064db88eb1a86283a16ac2d5124118ae08a88f48b7f450c38945398c021d4221bc47109aa426c91391c4855b098c0fdc5ab04d104960998bd906a103767388fb309223eea001c59920aa10dc0928003096e1442051c141055900ee1cf81ae8007116431e8fed001e114c31585bf00060454949400388a611647f6862b01ba00ec2cc8125086e3d445d485110a7219040018c6108fe1742001c03b0c56049421b859908be114c62080a30a223fb42df81b703f6191c23f80028c8f16645ab46418b322fd2315c5390b32114c8f88b2b0c41172e38084968b7f23fc47583e711c100ee29c89630ffd000e01d80028b273fb41348b4b14c1150e00789a68a73116434a84c3254110de2cc8453089a2a9c0d68436824b166422991f10b321884092843b271a1762246c51f0a8510a62cc903a87fb4a842618256824b166409242cd8d420b321f5c4ab11bd07ae0f58b8e86af4a0c50f42d58c82287a14ed1c3210506662d58198851f218496384868453218496388f28423067c5bb939d18a507de007897883cf129c2718898832f49341c7870b0555062602680ff02fe049a0c0c5f50a72121a0b3c09f0b96066a0a2c02d003608a209ccc9902cd04b609589592139037e28c82d480bb068c9de805c81af180434640ab84be0bb42c9409180020fac41e408190fe13ba03dc4bf07f9017696384d4806b12fc80d40018cf23ae401a8cc10d1e19e475c864f0a1e00040ea862b033a3cb471a805d07a61254793405d8cf23ae4327850f000207545ed8d3100672ed4964400182d619e475c850f000235bc01a8cc10066035c5ed805d02f63a8423f8f251ed601ec1d983d30d463cbc12a8f270c8e19241ab90cb223643940488f3107fe1a6203dc0011ade00d4660803301ae193c81384691e5a10bc108405d8cf23ae401a86c9198100d633c8eb9098600d41ef879d0a1e20bc0fb8612806b19e475c80350a1a3cb4795805d1e5619e475c864f0ff601d46f08017027204b202ec3d5091a3c9a01ac4c3006a37843fd83d51e4e19e475c8f2b0faa40842468f2c808b049c0818480806b044433c8eb91e5604e471a902d0002068c0c440018002106c36c4001808a19e475c80ab030237843278bdb03ce33040a280351e56202c793800108c611842178435177e3ca47988f2f1e42153460f400183ce00040df8252800319e475c80ab030237840f38cc1028a3cac4058f2707b23c941ab8f2f076604dc71a93bd085205f47508197033a00d403d80f901023c8406f805d16fe000414e87551831079e33c8eb90156060474d84c307be1222022c6791d7202ac0c08de102fa2f6c28786f10c423cac0f3814519820114147824e815719e475c864f0dbe330438d81d50a1e3cac60e81451bc216fc22780aa8e3719e475c819f1e451b7e74d8045182e0f7c00783a6832f065c9de8f2c815701340c080ab001a411a36ccbdb0c411b266f08137026638d2347cf2b183a05144918de0825b04b471a46798cf233043478e35027a04d4795879d1bc11a3e33c8cc110c237840a18f2b0c9e04c400b8d5e84230844794467980da06c40a08de110c2217a332c12b1179193e07780f504a9066628b81988bef16ec7d345e19fb21bbc63885bb04dd172e0c48259187d160e3bb81b1071906ae0d58be686070c0c2bbc4f5138a2e7a1e1c3c31639155e8d1909487c3297c1f08a97001e273c2ab860106df1d94834861d14b606c41b7455791f6003c4e7852585d64912268c09f09a21b3435486c10ca2460443844d1867e0cf40d882bf112e13d40a6917086df1ac41b7442b8856187221bd37b0c410f8600789cf07c210dc26843e18c020f8221bc3e10a4a226c21b85a10aae15662bb863c8aaf180436f453188de1992292cb070a4a17fc36f4525886e0b7c2ce86630a4a4854310814f02a64d6c0024525960e17fc292845315f5149621b866323ba2baa290c1150372498a268c8fb144a1dac8308d42890b1adc3a644498aae150221bc9611622297c1f0860110ae2892200c4df0ea221a438681b122010fa6300915d0bc241b21f0c00f139d0d662d592688643103480d80d508c22e4c4778e470f250c167d2895f1ccd0b061228618856f17dc6ad426389c63f82112c00f04d108461ac84010d1e193c04841b3836a06cc3b141af825606ba0e3c3b30d0106be1d986811cfe04cc43083691dd638040a08d12815326fc2b889b8814f25cc2b88978809f084405480a7009e090c11d822b001e071c11284b9063206bc1f4805b021217ac435812700520b243648236835f06bc4c989c3060a2c4a0d7c26312f2265c4c3865d035d098e2b8899111722f4a112c00f1332273c0b389d51176098c2d688f11381071e10880a9004a029c11d800f038e059c1c482c0838f02a412184b9038e0e145b641c784860094054804f065e12e4112805b0892042409083c10462071c14242258152013c1978b33097208fc121823b044a0a4c21b86110bd6120c0c08284844b003c10880a904860c642dd84230b4a2cc43104211815208fc121823b001e08442288b33056e4ecc25c90870bd621ac22c90d9044a02c448189051396242a164c32f05090ade10880a9047e013c121823b001e12e418c908708b217ac22582b718f60f841c584831666075c82381270052)) (q (ReplayFast.packedGroup 6 0xe7c0b745499d3608c42a48913073e16c47c98f950aea392c48c911107f915260b7839f0b010aa6134854912da25a44ba82a9120515260958e511cba390c6a58b9504ee0e7c48342418f9a379c6cf4231967e161a0e3c4b70212071c73d41c5994611ea00fc09f003d04e64f781c1142d040e898829a81d70cbc76340d395ea4774572407185f211ea024d1890d2e1e4a023c1c506a1008601084c3091100de2918910804309041218353008e04441208243001e08f4379892301d6448401087a108da040c23e81270faa31ac23987b5038a01c40178233046207c40698293086a224401b821b20423fb436c40378526470c37080370272012434a83e10ebe1944175854916e11e86261848082eb3fb44b34071996a01c4749414b8256052c0ba8314899f133c43591c509051e6609993bd0a21041e96381070bf510f621e90348f2b12ac25389f48f27322c0a38e248f172f7c1c686b485df0bbc8fb478782560e7c25581c71cf621846fe4785882e11823bdc46f0d8d0ea62538c1a835306a41d4464ba242121a31cc5710aea1d4a2f2c6bd04a515f6149912b04a115ce00786de8a97003c23d42618d5642340d884a103161224044864a82cb045447b4143928215d44ad40a1801204440078139022a3fb43c3814302ca028413043d18d7a45f2130c00f2386152c0c281a31a7612d40e9c4c30c5902861f08571001e470c05092e715e9028600783e10ae2470c004863904fa11c43a7873101410596088800f027204547f683e1028605940e9857111f9074e088800f027204540a18fed04c20596004878707c2003c09c91c302ca0ba409981d3161a152c13e8d3b096a073c23686bd05960f442f28e5d0c86154418a454ba5ce2c020e9c3e1001e04e4174857103a62bd4253800f0272141e2df850683a70f840048133001e470c13e8d3b096a073c23686bd05960f443b9854b1cb9059650f83e10ae228aa024c0490afa04ac2b94049825601220a1c00f027204540888143026a05047f6800903621dec1f087870f0a05940d1818482cb00240e9800907be05923c2c48309124b1c6438e6104861e120b2c4ef02ca32223c3cc7911ed1dee3bd8d3a8f0b321c71d83d10aa239ea3bdc4b50212130c64346398c7200223b8c57d07c119960dc86648ec732cc69a8e26826f386c65381371ba51d562ff861d02321ac464847439fda24822eec5dd0ec91c9e2d58a208e37003c4c546f18de22ff20f3c1b903cd1bc63be8717044d1b1e2538f588c530ba43b8884a808b011424445e18bc218822d7c6010c5221cc30e82bf03fa1b1c3bd82948a9f16ac2d742c7a0ca1ddc366876b0d6e406419f82c70a9d1a0e272875c8c9f482434145d18ba2193a107c4b5041d155e30d8556820f041c09846df9fda275236cc5bb0f411b263e38900843b087424142af81fa0aba2f1c5e312691a8e1148e588d43180493a46578522275c4fd868712260bac30091408b0318044eb82eb228115be25b83a585d21cda148ca390ade27dc06483a50cae29ac8b386a7220a07f42c086b50d822eac12c8ba3052116068b386a7220a07f432b8a6b01920bac2c083a48caf180430e82eb0daa1ac432192f1067d1606188822b243d0a4649d8ab701be0a421d2c9f7074a16044448a388b03139455243a58b0229ac00683a50dd607bc2c08a6b001a267c6a188dc874b1604535800d133e195c55681cf14720e943134657894e1604535800d0dd642322c0c581155a003c3758d7e8b033fb455d89f70ea6003c4cf8609156a46e45e987770ef21aa435b884b026a42722b7c00f133d153e17486250c4e2e04188842d03263c5a23dc6a3085310a418b89bf0dde160218bc31704d110a613480a9137e0c5e36489b90bfe4c12063c5ff085102a635183170b0202a44dd8657018e2ed42f7809f0b3a415430186131a7e11ec722854e818f16044c7856f018e4c2a32bc9a90b0216741349055135e188469f84ef1636195a24fc6f725990c5e05489bb16861a8a054c6a10b020c5c36480a90b3a415469f43178d4225c431387790e021adc3a6812b0bc60c5c2a8849e8d931a1c2c046a18d421a8e7f689c08d431a845e589be8d431a844ce839f12e2151c0d746a18b02421c2f391ae8197032c3a7458184d200ec48580b712e115662cc8558885307ec84c43ab8402097c837910486cb2ca40078a9d20ce275206bc50f0b8100ee06b803b14a23fb418c8a5680773fb452b86a100750a661d5865f0a3e464206bc6c906ca035c14c926708c10a6606b829906cb0d9406b42998852295206bca51146e035c52b82990075035e51b858114a100ee52980d7097228dc2ba8a5313b600ec51b40d793b6003c4c086f301ae15c452a86110bce04ac351876e81af0cbc5188981265e035c7dd46c99fda295a350cb43146e0a6635089db0afe29540078fd9130204ac997829913b60cbc3b78b7b0d4708048d7892485330a644ed46a19fb2276c197800f02562604738932f05330a6441d8a4486c3180c3098b370b3246fc4d183cf06c22eca214c9db063228dc529839f0af206ba1b2ca37095616647a889db1766294c1cf800f13020d9435391e508510d964ed86b30dfa0d9234cc2df19a9104e23884d908261e5234ac9290dc21a3e09589e08d1b24445a589288cf33fb41f0464f9dd63b8c1dc8cb08c93) (q (ReplayFast.packedGroup 6 0xd2a10fc16f0c3e46bc3a9821f05ca187c8d787530b560b0435089f505d2189416b87770d521b2c98542e58192187c8d7875302de0b0453482e50c7229b4301861109421922172c61f235e1d4c2d5860122c90b0630f91af0ea6168c0b782c113e22a7c2a78a648583032425b82c085af1324998909c8583032430f91af0ea614a416085ab0a2e168c17b82f305ae27cc86188130faa015426e83751042111430189f885af0ba40b7873714ce05bc444873714590b0630f91af0ea605bc10fc9fb004229ba0b7c2c10ea6032418f8fd902de27ec2dd8abd062905be16b85c7019205bc7ec8abe82df032418f85c7001a03240b7827b0f9a16ec18a416f85ca0034294821f12da05bc1a78913110a20c210fc21f02df05bc064421f85ca17fc2e3834f064618e410f434f9fb20322191c2ed228224f2172c0c905ca3f6416083230b3e0a4431c8a3a86470b043a980c91fb20c7c55e85bb02de00342d2852904f60c566e2910c8603045432c42e5843e0b5e3a982c1801a0d54064421f8b8e032418f8fd9157e17da064cfed0191083674d9393031503262a180c9058229c43a989ff004318049838020800f40c41c7821f041a001c63b42c1801a269c16088df0c021874358884285670bac300874f20da0acc4398731022205340fe866707c2457c930859f25710b06562800d134e03243a982c11566450c3bb926a85832b1400689a7147e073c0648753057b0e3443a40c9947e03240018ab3057a2aac31e870711bd0af62a189ff057a198c3008a3f03de16644a08e4903fa457c1f080df15890af6331894110aa0a4212bc6bd04ad088e37e86b305d2088c09583150aa6126a158c5791fa90a6607082a8848b21cc5304237807623d411b867315bd08de315847a8397296410089888133072c82e80991c15039e180818681670ac415e406586a20d3c195833a8047008c0018be70632008c0d680cf06c201941c09361128d0196001859908c601949ba40a3864635d2011c59901660b0401180a307b21512051c0b30d0e1664011845101ce0ecc14c82c10c0e14a42e38245048e184c2f49191079e33ac7c9840b1b11008e011861b128e0f54011c4370b320d843408299246602cc16b823705820b94171868700064e3c03a8023014621845e482c52591028e24683ed1582422c122854508fe0d241fe80a31a3512366888e7d02763ba221bc0b305c60b9421b82450c2617a40018e8d249a118a21bc0030b321514746838f08c50a662cc829920ae360a14cc59901660b0412286130bd246441ec859920aa02cc12286130bd2493405982470b3248cc16b8361046e0b8c3438607000614a42e380e7065e0a62160c2c121a50ff633683ed22d10f4e657813519110a661cc83d300461b1419183ed05310f4e55183fc853333fc1df8fbe816710dc059859907a6176421a8d9d237e0a62059c59901663ff42ca80b3010e10342cc9233001e1a1c9c7837900da121a059c437097216643c4848d253614f42ec86870006332472582ab01664cca246c4370b320f642ec843500060e3c05e85c4886f16642ec8435166e18442f4919120464d6c1f7842d97920ada1fecd9519fe102c7df43d5a46240721d0cc451b4e1a2213dc65712d9064e3128627085a0ba436a86b10c860cf419f8e49062203840c9827a86ab0c7c00043238c7e0d5216dcfbf09fa3b6a0dfc3830919039e0df80e7228a1512163c5990a7e000c12382da80430084163405f8042017a154c0210c6909ee0108f1680230084008425580424292126c02121a9092e01090a684832b4c4a1825f148508f60eb822e846b236c1264031806215a2116c92d0382251210bc00f036717f430e86b10c81068613b827b1df9067e00789c682df211c0b7819f05b206848b7829283431bcc10b9032833f184c2f38c2d05b2067c3b690d7049d05be3e682d90b7901c623d932f00e1059e219824a8057298c0e7802b0dbe1e2c5154159920216ac47f414b8c0247d20a1c09f270104f6088816681b7044432c40c38b064c2a05cc9ad1176023448840a58ec604f40a38c8c80f32ddc2e6406d871e167c2a28197070210dc052402180f201b40104091896a0f0203fc2c3018501f60c38d070342074203cc0b9004201fc03c807d0c360c8c06d8b4f01222d7206dc32326c6186c04f80db26ca09c40a780d107f5036e1918c1500fe01f45b98bf7227e348c5fc40b980fe01e403e80210646436c0ac8b4e8043003c01040938222016a048d1b30aad01b63e1832280d312e4379402189961882000c00100d20b8c1a6802119420f5436b406980020b8c12a823500430d4c874834c8003367c17180690002093c1ef8020800300040348679047a0f54225809126b6482a034c0010cf2304474d80b904620004171833907fa093c010806d1fda050c42080690aea28fc12f8ac480db3db46c68f5b0c2a310c34e911b1e163fb44ad8093045a24444a0811506ee37c423f8f8880030b8c19c85c70c0e1f3430c86ef0942367c118806d0482063474d8369055205bc174812b1cca394472e8e431a960a7c0318c430d3e18bc38c85490aa20e84000814b01b608f40d98e2c8a9309dc031829f05d2441c49e895d0b0a052c1db839d0f7606cc06d416f831a08c40b78e9b13ba288448d825f108203bc888416f9d3608c42a489fb123a) (ReplayFast.packedGroup 6 0x24520b9c9450d0e2b5a04cc027149613441344091898e024200fc01f1a620262044cfed032a2b940d982170a5e07f40d7821915e2167416e829b011205cc56585ff1aa9085e0d9821700e606bc10c8af108b24d7c2778c47235d08660d9819515ca003c4db82190a5a283c1748aef0b5606cc10b8073001e26dc0ca8ae50bfe41b43b98f99022211b413e935e843323545774217842e06545728af10afe05cc56583770561085e0b98acb032a2b941bb81fd035e17fc2ce82dd053602246aa41b3941e003c5c089b6835f003c4db8195247a2b920cdc37708b201ca0cac687004e003c4db894f149e065457882b315dd06564328559004d05ce432802702e62bc40ca855915c906565278027032a29fc0cd894f09a206ba0caca4f141e0bb40b98af10b36009c8098aef0a2e06cc4a781950d86114400689b704020bf20d9c2df0aee4e920cdc2e5149d05ce0b98ae5071e009c0b98ae510ca0aac0b9924b15c905ce52781b30e66171c432802715de21f428b85ab02e6253c2c88259013e168c0cc830307c60a5c0cd827b0afe2ce411c8073079a15a20d9c1b30afe01cc3bb8bfd089e2b7a0d9c02705ae066457741af801e26da0a5c6a70d523fec366862719a20cfa013cfed042e052c1b082190366003c0a5898d022a009c49681af00e60c5410b930914f2080443b845914f9052e00783230696052c4b7434b864606bc10b838100e50c8e1918219036e06bc0398315042e4c24007924306950e0618c8a068647086410b838124860c8c1e7ca07004628321c0c1af00e60c54007845913690c8e10c92430297086408a80270296245210cc027042e0c5400788b5114e0864474800311ca48ec4604219835e01cc18a930911ce06cc03f88ce804f085c0138315035e01cc22c88e92612239c2d6821911ca15c42ff9164804f003c0d98315035e01cc22c9309064626344d980271369086625d85a10432434a1b0c1af00e606cc18c8a76864704548a7928313b10ac690e8aee835f06bc7f682b1064604548a78a4e8647003c0d789b709660c8c7f942b1835e23ac00784b30f3622d20d7c361079e239c1c083b309561a041cf81af11ca008c15888e8835f0d841e788e7073e15d40d788c0879f0e0459b4361879e0c541c083610766003c30485b324862824255839f1faa15e42ba8a0d0006281a1e7c31506c204541c081b30c1229e43c389e4870312dc18a4361801e12ac18a896f025612dc084836100062cdc4d889b30aea3a121b0c00f136a003c4b7834f825612ac1d986110e8e180c2bc89b286972f4c4d942c18582087a191c5fd0ecd0c560d98323062a1bc44674323862a003c19186f111690c8e18a83231196206446043238c0241aa18ac00f08f6238c300811503de0712179d27900e50b960078d2f136d0b5e00789b70512253a0d9cfed001e06cc37984b709de003c17284e305ae0bcc4b742d785ca138c27782d7022a2304179c12b063e371473142d789c601a403986f309420bcc460812b10961a9c37e849d073e0b5a179c5bf044d0b96007842911c6207450242d79fb2239a13fc6a70d523fec366827f0c490a461d9858884f715c43b8425f94c616ac530412d8b5a2872065c32f0d7a303c8d740c9a45219c45c84073801e032c0648b6b00e6032430180cb20a20322039c07314da04b406480cb00e612dc1d289f8825b25b4096897d05da20ec82a899a819703240658fd90196097c534827b052217fc0649259166d09ee12f800f131618044f180cb025a433c8af425f823a097c039827b043e152a13dc6010a95097e4fa81c113ea003c13d84e30f2a4bea10fd0650c3a1ddc0c940cb80e62abc4fc89cb147501ce2a380730196003412f86eb043d097e12f8bad00e5097e06580c90de6097c01184b708c1097e12f80cb001a16c4375909884bf01cc065800d0a8e09a4300821f81921bbc55f90988197087c16b875304be032c007898b004e22c216bc0c900464b5c148425f8c02419410fc777043e46e43a9421f80e61ea433440cb80e6151c064825f0196087c4fd40cb8a8e0324039825f0ea604b406590c10521032e2ff80ca84bf1bbc16e8669185e10d47258691173e118a10fc00f04d204b40648753004217845374073819201cc0118753043e01fc039821f0192008c3a98529001e0b5c48340738522097c0398913058317fc83287770d6a1454640909d0926189a12fc29100e64b5c1008777170218942d889fa80e7087c00785ff120e4b5c3a0877704be1d4c31c807284bf04b431285a72442176210fc21f001a097c06486f3094212dc23d82c10046156c3a942c18192087c379800d04be12dc23d829106aa13143a9425f843e0324300800d025a0d5412f82910cae42242f487da84bf1d4c300863913a5087e495821f052217fc00782c11315087e38d80c900461d4c2d68601213105be2d6821e825b04b430f816f235e16843a98291001e031a0b7c16f052217fc096800f12fa241c007812d04d2215c4b6416f8c3e1ffc3a9816f025a003c4c5897d120e09a412f82c30cfe25b2096c12d0cae187c0968291231605bc172892b0c0229bc17491411459024e049928285cb187c09682910ffe1d4c16bc0210cad087e06191b8825b1fdc10f860105ae04b448942d784021804064876b0cb2418408891f700b627d2160c76b20c2))))) (q (q (q (ReplayFast.packedGroup 6 0x198c90a8213071a301c5dc86b501c20c4c188819105420b340e1413d9616073c00782bd139104e677c887281db272c50f40eba1864eac08889c901d61a9c3288a5881d74eac4e487d514b6186c52c8871029a104c31040d9961a192458540d38d7e21c2066c00f1391031e04f801d024612f4419409d9f0e3e142608eae809b0804327404597f6009a01cd1050ca207f409e401d97e63fb40078451009a00742cf8039070a120410380450bea384a00ec451009a46741f0801d004e00e422780c70942027447a8a171a8611bc11186a6813b1284228804d003a009c01c844f018e137c1c384ff058a07f439c871280fb1af411e404d803a009c01c844f018e470c2808385009a168c8e7935f00fa027425083a6818f11ec45d87071311013602680c7006e045491d88c6818f05bc32c40c588f622ec3e889888073113c0cb83850072121c236848909420074013836d1fda03143638a1f0bfe1002062c03b1102285a01cc1971fda0e1401c8123003a0db48e184ef02220a3c01380c5170a188201cc385024600741b691c309de0444147802707663fb406980c51cc639dc01c82491c6214bc744403982d60ffc6448e770072194c20d8d4c818b1a3c1d1876b229e1c04323407d8ed6419438087130eee052c03e908520b2231a03ecf6515fd017697f847a809b272450f8af5029223da00ec451009a00748ce8385213620d425a84a108e22fec5b183e31fda01742ff807d001e4bfc0a140a98eee1c4c907822702b101f62788b8d12ad01765868b0b15ea079c47b404d8c3640147f68835009a265400e805d21da2c0c15c8b5a80bb0174026815d070a426c221817b00c901b67378ed9027633fa02ec3852136048c41a84b5009a05ec0c4814d132a00748ce8547022201741d986bd018e0cbc07582311f021fb47bb8e591b0e3d54297852b02720f5c34781911ef20364153859301561a32026c835096a01f200ec04d032e1814007845117f6136c00e83852136046c0628835096a11c48b6861b08860f7c03e815d17ce0cec80e825107e607cc017404d8c0a003c41a84b5070a426c8b6861b0a020064026806d174a168c61880a90f8241e435e82f080db0e14302800f21360064238861b00da30c429382f50bf501b61c28835096a18140268451001e426c08884a100ba45b41c3859f00da07f4054807917ce137430680cd03f203b2026c00f2136186c026818902aa07445d28b6482df4a0c16a407d88e201f420884d882971584580414384d227249a6859681db16ec58280ed0fae4d32076ccdd1d7e04ec72740df82220712063c9c912b62c3457a8a91058607048758a588153107c1ef91d6811306740c14069a44a07b202fc1cf0b46050c802809f112e4d8c5e0928b1bc9009e02f802713ca04ac03480730956003c4c682e9011202a430481c7073e29e2054c05f004e27947688a74813316b42e740278132009c1ff8069001a02241aa846081332dac044402781121bcc25b802680ff0dc484440278112009c03f81971fb20c7c4e880c701da401404c80a9141a29345768ae901be2532054c06900e6022462c85ff0b760034054814b08d628244a48ae714920ba48a0414b804e08a458b83ed0b52476c7338201032903b603480270be240a427785bb00ea2cbc0f28b30818f42242f38bb48133026456b40a9815225ba04cca471396281a03fca011482272c564406981120c64044806909761bcc02f930900fe27943cc812b08b2017c53c8a7d0b5a15c42dd8e8a80d3022403484ef00be02240138a7513ca138c253812b097208a4741407f80be02240348a7680bf003c044805f00fe26c401189b501320c5c063807312de12dc1a7409980be25bc27d8098818f017c03f89b106320222054c90904d2215c4bf407f801e017c03f80c71369026602f8d3f1da2129c2f1407f81da017c04485ff0672003c3a480a880e31804160405fa3be017a033c57900e5017e02f808900e201fc5038a05079e0c6425b8073166e282404c85ad0af21cfc0338ffb0362449c89d407f80e2017c044814b0ade022456b8ad9004601fc56e414b80be01c4044814b15ae008c56e82c3240e2b6a0a5c6090111026604483cf25622822038c0710112017c10084b70132022425b8b370c2228242f5851517aa12040888375259e0bfa04cc14b23ed01c602f820105ee00ec03882eb0d4e1acc3a68a0480bf04740e984a102de02640b98089004e2b5c4298a0505d204ac3a684b90ede099435a86b90c861adc03981ff0406139c27486a90dca1dfc367884b0c4a200c19f833d0226017c64a814100220e6c1e541d3813204740138a0505d21d3435a86b704521aa4367884b067e04440d881d3091106ce257807282df026419c8945045a4b8204cc1b302e6022404c84bb02de0e94503416f8112116425d8217261205ba10bc3a5141905be013816f0362144426e875d042e0af4573416f842e009c0b7869b2615085e1d289d88133009c17b8339042e168c80284d106e217bc342832f01320f8c825885b181e47bc12182d2842f085c19c8219235e4854342421980e608645068a0b0afe235210cc56f0111085e5708a07042e16742a78ae2842f16bc52341738d0e05cc0d9c91505d2245404484b70e6d05ce29481b305d23b440b941b38c0249dc50241af867a121436741958256) (ReplayFast.packedGroup 6 0x3c00042f580461562149c29305e90c4618886df0b3a0c4c82a802686271a1c8e191d08623171c04d8687238642620f1c1e303310c3e00e80730afe493400842df8136039c0f6858b03cd09d6933867883c7007403987d30afe00420d0c1e3034235dc13a8d80834306842af4009852a16ec0048fdc856b16bc0aa42979f76124473842879ee23ab42608f7484c30ddc03942398ba201ca11bd393090d089617582e902dd081e0bc82eb169a1d0a0f2c1e703da215c0a541e39dfa35a413b8f0483c344cc8be41d98e0a2b420d7c23d0402091202fc00301e6224431e81d8800b017c33181af001a0b7c2ce81e1235e078c3a2800508a60e820f1c14f242a10bc280936083c307840d7800d0002078c0f28a5d1d360b7c12881f126c907960f081af001a00040f182b505be0a1c866900525920cda0f1c1e10cc6009c02f81af05be16745d1829704924e9434c8411088240143e1872a83c306bc7cd81b100be198c013800d00e6078425784e110f5078611b847a835f017c2ce845d274a0b7c22883a082bf057c01340398d521b0401c413980be1a1c00891c3027235fc126413981f6041603887f7032903ee6bf847a81f308c40fc824d049e138c8a7811104c1039e082802701ce139407c800303c604e433c800f227603ec13441398272043407cc011001e09a407c81e500e24e220cecb9d004d04e6112819d01f2079409c81e305864e2417481ae82730c3c09c801d00e6114c25181e08273089409c8207033a0c3c25082390622078404685208623000c0088d250d620644112430f8272081c07c81e5061e07840de800f0a0e09a2187c139040e03e40f2800303a72de40084139833a074c2ac80110bfe04e20c8c20105fe44a43aa4139832203e40f2876514b64064007813904d100467f68010818b3fb4062425f9fda097a054cfed01510c0e7f684d6846f3fb411b41cb9fda072a120cfed048102e67f680b880573fb401542fd9fda4d4a01bcfed006d05667f6815885eb3fb434a42d59fda0b52176cfed0d1d0b967f6836485af3fb41f542d39fda4d32166cfed0a250b167f684ac85833fb498742bd9fda148a159cfed1aad0ac67f686c8854f3fb46a042a19fda109a14acfed160900f67f6803c84df3fb43f342659fda1eca12ccfed1055093e7f68a34849b3fb4544424b9fda2a72123cfed140509167f68942847b3fb44d642399fda2b4a118cfed14e508b67f68ad484533fb456642239fda238210ccfed11e9085e7f6890084273fb445542079fda23fa0fccfed133107b67f6898883cf3fb44bd41e59fda2a6a0f1cfed162907867f68afe83a73fb444f41d19fda27ba0e3cfed12ad070e7f68938833b3fb44b241979fda2c020cacfed142d06467f68a6083133fb452141799fda24a20b9cfed14c505be7f689e082cb3fb440b41579fda23620aacfed1199052e7f6891082933fb445d41039fda231a07ccfed020a009c08180f900522bfc86f877b271104167f68a611fda222451441039fda003c134896502060044100824482073fb4530800f04d203e408181cf00062c5451482eb071a1ad437f8777062246e4313862504560f8426e85a7190a12845ad8569245e0e645d4836b092e0162081cfed001e09a430083f081f33fb447f8a61001e149413440ed8aea01ca073cfed15fe009c00782690c021dac38084df08de416c51440d99fda28a42d58a2a819b3fb44b385ab12c9026e0fd86de810b11dc013406f88e2009a030d09b004d017e00f91ae80b3134c01340439a0e009a00fc01f0c3e0b6414a912b09ea010c127861b068e3d2a021c2d900860d445a286ed0fd1010e00f861f05b20a54895829b013613d41398339164a1e9458f8b2100c20a840f0804307860d4447c8b5504961cf418740438c360ce41a38c4d029e29ec1fd92c10c6628bc021401f8c3e007c123808504920d4c1a689d104de10d4037401f8f4a186c02c814f00be10fc16c804706a2053c30d861f0052040c14b865b2366034433083fb06e6007a02fc61b003a485202cc61b04e60ce41a380e7068a08ec08283c3013e0a1c592866f179e2d5447c873b165e01642e39215049a109459540598cde0ce433d80438842092a014c78d039e017c16c910b00864e2c25a8059035a2bf41e0845b154e18dc014802d218636840bf83928087010c16c81532215010e16c910b0e8a0b6488581cf00be083406691af0cc648540218b45004e06b439540cd80be1192008c0ed01f2004454881cf14b203341c687770c4e004407c8a9101b22a32008c011019904f60db811502f100460088205004d03e647b800f139204541ab40eb8ed201ca008c01111ee06dc06680eb230e287a075c165002303b452c800f139243e400789c905d6470c0b584bf110e137427480eb0d521b0417d82f9064a0c9c07c804103c605340ab84d50cd611b4008874b0a362c2a075c4dd01b22a4400789c90d9a0cfc0d8813d104a0444075909b203a10540c5413d89ba13b206cc00f01da0ce40a4813d15ea198c25380d881db29640768af482932a440e7861b0c4227240a4859b16162c3415e8a588293272450f82e9039e2e2c0a482fb022211c484d938109d601943a2914482931c3c50f40eb896a03aa0a1c02910b104f652c813d0672287c00789c905d2017c13981cf09f605ac58691af05be)) (q (ReplayFast.packedGroup 6 0x1a1c30082191ae6071a02fc04f0116017c0cf8373071e496c3438373017a0dd410f827903ee024c0e1427986e602f40498230843f0dcc05e800f0c02024c0fc41f78c7a02f46b981570127024c9db419f809e0dd41ec838903ee19e400e8011033e003c00e80110a2a17fc10f8d550232349405c86b104020af442582d4843f003c00885150bfe039c00a85b10ac6046408882d325060b520cfc00f0a2a067a0fbc00f009e0e2400886790a2a09ec045837503ee308410f82790b3a04640fe829a84f317fc131c29524e9087e15f82dd05b20b920fbc139052a0c0c131405f809e017c1c481c58fee00420cfc1af0231017e027800f06e60e3c045925b0c7a4b240128339017a017c610868701d6037e3008149017206f45a340a78366098a049c4350b89013e04583750126013c939807307b2037c37987f7014d051e27186f3115e075c2538227037232e477340a7a10e179c0a38a83001e11ec8d78177014e24ba0a3c00f00e211ea096c08100b1037e027807307b21bcc93980930116037a091c12302ed037e011800f01be264408e847a81bf0ba47818d0d0d52037c0bb4073809e008c049808b06ea003c261813b025a051c039847b094e2ff41a8812b07ee1de2039c35106aa04ac1748f031502427468683f70d721aa436786e5038a0cfc0a08072828f2bcc8ef89c2825b03b430b812d08f604ac3b791af094904b60d984e317fa1df438b85051e060392027c08b028e496c1908d310126013c811812d0de60c7c23c8bc917ce16ec02c846f09ca1b1c57c8304825b022c0a38d312046067c09680930116496c0a383211a62128423c8be7262601620cfd31f0e2a11a20a3c08b204600741ec86f30442119c19a812d97ce10b2049c04f011604b492d8a1d009e04b40fb86010116285404980ed07b21bcc93b89ec825b04b4261813b863e367a096c08b012604b4011813b13ce138c253888d0e223fec90b8a1a8277022c04987f7025b49cc0118375142203b41ec90870bce003c23d91af0906245c053c1110099024e027808b1426288c271802314320c4c25389e9100e2232027c08b009e024c2ff857114261c9c93a4093809e171c045809307122864508812d001e1a840534093809e171c045806708c20e3c50c404f8b8e022c0278067069e11841c7800f13860ba47688af2809f022c81183db07b20e24049804e814b0444050c06f0905024e2e386f3003a08842338335004a2fa42e485ab152a024c313877f0daa02840528147068102967b9848f1f71028667f848f19bd024e26e842c809f171c379801d0442119c19a804f0c02024c54092511515026605287631d0e04ec68f40938c02087c00e85c708ce304c11086f3066a0ba42d6860b0456028a027c5c71826003c4e180a30132013c15f88228117408c1ba808b07b611641ec838904f20284049819f0502003c4e191b90ef23fec35b85dd0e990a06140805a833f116402d819f050317fc140409388b2024c050c6790022003c16282e9059a042405086bd02560bec7308e5d0d4e122c19442cd801e004416282e904f619e4050804d059a00a416c80e7042e350c353922d0d6607f4641888a84f3022c1c483d907b609e2164c14d0d4e1914021427988b209e4008827b0f0509e622c800f04f2029c300805b050321845b591d1007e0b2213cc05b02222dac51189e912ea09fc32889dc8117408c13c805b0ff6414443081110bce12dc5b5800f004a022c001845311de2e4c8d787a316a6000c1d2835507460a044ba8a19123608041978f12850303b41a8897313ce24646cc8d0f02760a02045c27916d6003c02d88610ff612dc829902301160e9c8118355074604ac5118975069e180450c8c5f12364af451043a793d20e961aa812b074739ec1b68c86811709e45b5800f00b6044425b806701da0e941d181b1007e022c4cb89ed08de0d5427284b08117139404543a5871e271c54783a5143900fe28680f3007e010a1d1c8610ff62bf4232931f050909e633c8373074609e435e80f68747019c001838f045a003c36f860106ea039c12d875b00cb36b4037805908661434232874500c909e6811867906e6019c00187b9045a003c36f8383072a009413c923306f200bc41c80ff06aa0d44073825b1f9a0f9c1a24279800619e4811853b0b42039c12d8b5302ea0d541a88fcd1e3236641f3827900de4c0414a83e886e719e4076801081ef11fc28784c322fa2fc441680250a1e11fc261917d06ae00441a780f708a6050c09840f7898645f40d180f7028636b4097435780060e3c45b40f7883203dc0c1821684cf130c133835719de0db46ce8f8e86af130c133835706d636746754267898633cc1338f9f06e636747c94267898633cc133847f028237c21d0ce0d0982398a1cfcf9719da051c09f8be51d990e7627181b324910e6e188839385be052a1c3c06f00b101ce1e58072870b0f240394381873601ca1bec39d00e50dde1dc807286e70ef4039436d877e01ca1b5c3bb00e50d961db807286c30f140394357878e01ca1aac4ab00e50d461cf8072869f15fc039434d897e13e21a5c4bf21710d1e25f9092804f1354013434589b2009a0aec15d004d0cee1fa8026864f0fcc01343238c36009a03cc50d00f10c5e0e7837c854b00a4152431580523312189c00f06a9059e04181668003) (q (ReplayFast.packedGroup 6 0x54027860320a200cc219805108f2096c0404051802a2cdc02740339b3a00540278603098641440288043009600cc8cd81688097096c395403380aa0054027860321120054027860320a200cc025405580a2130c021803500aa015c1b68ee509823a5a02bcc8f098232aa02accaf06da3ba2028c7c3002a013c3019051006603c2025c7cf069e1972019c015009e180c828927304b600cc1a281a700b100ce0278d9d004a012c0198163006223ba019c04f002a180c3e190510065012e00a804f0c0641443c084c304b61cac0198015009e180c82887810986096c3958d9d001e005c01288210063105c9208456802f00541c5804f0c0641441c8846124e64b2402a8be704b6016430884a11b3a003c028804b002e3f640f285c3045600c41a393768063058c02f8031116622b43848268806300c402b405f989e0db405a4057918622fc7f588c480630ba444586bb0e06416200ac04f002a015c032838b07220e5402a80511b5a00446ce800f069e1b7c018822b0f06017c17493811116085c3ab86b480630094018883e80cb003c032838f002a0e2441b8dad01160cdc02b838900be03d41c78015106e024a02fc0570d7a017a049c0bf0515022e00a8065071e0e246d6804f021a2d4c1c18057004a03542328433086210d46dd85691b9601641198b3f005e0d5c261808b0126175c1a59223022211fc133823f04760a4c058914f0295024e35e80c0811700541c4838f106e36b419b407984b62d140a7406584b601e40088065069e0f340278375012600441a78dbb02ee0444007801d011600442ff81af05aa4a0c0a58d730291024e1e6837b07b2015c22d801d07b6013c012871d046615a404981cf054a371c059816681271af42f94079802201941a7804f00ae0dec1ec83db004a01e404b871c80f300441ba800f00f207f43aa831080f3013c02b801100ca0d3c1e680791b7609f203cc01100ca0d3c1e6800f18420f641ed847d024e03fc07e8345004a024c1cf822f00f20e84368813f2641024e35e82d90af901960328015009e0f340078dbb0dbe05dc088809302ea00448f9870f0f05024e02783cd1b760f6c02b80250126024404bc029046608242f24093802a003c02783cd1b7605dc36f83db00220dd46108093049601c43c1409382220b64073922d03fa15f2032c093184e025c00a878311de36b402b837500ca00a409784c30d7a03dc1d240658022039c3c1822d001e1b7c10b806500e2092a032c065259a1abc6a14097801e004400a82c10dbe0dd404b4093802a003c36f801106ea024c16080978f060ba43dd80e68127106420b804f0986024c119820904a641e435e40938832105c00a800f00221b7c1ba817305d6039c3dd81fd1bc9015e02b8015012611841c8840d24b60044159804f1b3a36ec0d9812d09be047c0084093802a024c0cb809709be11bc3638782812f00541ec809300de120c0888097024605cc8a786de812f01bc1ec8483002a007411084cd00de096c1a24093879a0e2c0278dbb002a496c02b81f700fb004407385ff24e1015e21880cf002a496c00884c300ae11fc452807d069e0e943c1407d86f6033c02b88a508fe0154261804f086210d42b480bf0a8e0094119871d1842075410f8099045e0ce411f82350b921f6416782910e5a1a9202bc4c3009e10c421a8569019e009402b807d07162f24316903f04660f0203ec015009e118411983910439015e1ec84bc802b01f400a8093002e012c02a8057017e033c226812f097a075431640578126012c02b80151842025c16e857c812f013c0498d9d03ca025c02a804b00ae005c00a8c2100fa04c4062823f00bd0316007822b167e01dc0a58743057a18a204bc00f01260e548e180110722005403e92c908c62f9c04b800f06ea05c4037805907c61d3c04586f7080606ba049c0c5002a308403e800f009e0dd46ce8dbb0232000c00891c311de2e4c39280e702c2082c04983448233013c6ce8dbb018a0054610807d001e0dd496480bd17ce095c00891c311de2e4c392805904e2039c049c517001e024c3ba811884af01f405e92c9066e2f9c918805909ca30a2062c015001e013c1c7840d088e114c00891c301ce145c6ce8dbb010201643a887650e1a03141129310843f075c35e822f08fe45f200ac21f009e367400a81e58ad2175441f401580fa087c025804f002a367407380250b6a015c007822b03ca17ac2fa85650baa095a00ac5b500a204841c89381097a005210fc025001e013c10f822b04660de413c85e701ce46bc0f24207854a43b488541e585ea470c008851703ca0894915820684f3013c10f823300fa003c0128d9d04f2007c1b38564803f10d412d841d0d0a2df421d801f16a64dba13cc2f5072e1c7422984bc843f36740278569086a16e42e98be10c4101f61c4801d00fa013c1c583cd1b76003c8e18011089611641ba817103ef096c096417181ce024e28b81190e9e127c0d7407d87b60b74002825708b20014027838b079a36ec1bd83d907b600943e08209078205dc07e807c811717fc3a787550dee08f40a581710291017e07b8266809f013c33c808b06ea017c0498389002209ec0cb800f08f607dc0028105820a09320fbc00f08f6071c8fd8194833f089417c409380be013c33c808b06ea019c1b9800f032e0e3c23d863d0452) (ReplayFast.packedGroup 6 0x1362dd829508c2045c10d804d094e11ea026c679021601bc052848106ea0e240268010822f1f947f184e50339002600e84bd0011043e0738679021e139426e838707c647ba087c00f0622180414a8f98801319e400e93250f720eb41a88008821b05d4116808d042d02560738d7b012a366a018c0b9006211bc437410b89ca1e046248f988203040410c40a981ce02a498281968153419405440b380de02ca083c4e3038d040e26480e68203040c4e5815481ff1b7c160887281fb003c16040f78b4616ba07ac453038d03a6074803a816702cc01340f182260aa2074c1bd02a903660a684dd008503567c88eb109823e32013c3452556009a062c0a704310306081802102ad02d67638ce70fda05044528de8806300c408140b381fe058410a84cc8163039c0f3814b03da159c055403d8c02453c30e81790076093c96f8172804b00440128165007a14dc1374093801e024a04ccd2f0021025e35e835a812b0f9c1204093a5fe1b7a043c087068902260448510811f003c0fc408995fa0d3203cc531048d01a61f3872280af003c188404f82e6003c12584d10dbd00ce7018e0709823722015d2c7004d0006019860116d600ac0278057000201a46a182ff05aa000c06c909880d31ebc019c05700f100c63a1808d048d00ae01881cf16d6039c034802b00661154227820d07ca251c008834f11a900ce03480330062442c0e7874502a64e2c23240698062442c01981cf00ae003c001845308b2117c226820d054a43b40d282b904a215ec0a2834707f20e1a027cb6b001e0524000804e80af003c5b583110002011c5b5800f0f5e0c4202ad3930f4900ce5b5800f00ae0c445b5805700aa0014019405780ae2dac00080690006004403c80e701120804916808f0336091a047c001250601e2044cb6b00f20004941874280f32dac00781e701ce052c05b81ec80d32dac007839309ba43e202fc00f09ba0a7202bc45316d6015c00781e7000200a202bc00f16d60e6c02ac0012505013e9418102808f089417d40338c0213743b28ffb01b2188a018cb6b05b20b8c000800f072600a6112906c803f37c400f8deb0cbe37b41b68c6301de1eb200fc3650d0237b2000c11116d6007c00280012702073c0c28b53090e17c49bf8bbf034a011a000c01f00022dac00f8003000a00a47538011089a11640068037009e06a41aa819b006219e41b98351231e1b9c1c24031803e2dac0028111006215a417182430476049459f80768053114c00fc05f00662dac02b8111003e003c1aa839b005245f409481a3008614e423784e50e061262014c055022200cc00f802916d6003c150839b00be11542619111090e211c67185f5006e0044187828880ab015c02f81110066007c0148b6b001e0a8441b8dad009e01547538069098603bc243879100de13946c5406982220c1a02fc11100be143c244405f80ae00cc088801f06aa017c2878482809f013c11e405f80de11e42728f9c80af0444019804a809f0454111404b8a122cec02b4029a702073c74d93870309007e0278033001e2dac088805f0052068c1b492c71792010c24380bb019e36b41ba801500962fac8588317006e004400f82de8053017c5b581110066003c03c84870bd617c42fa85f900de1f7c01482a109ca01a412482430a8215ac008875d0cf100a624385f90bd617c43ef85f516d64e0401486211d36106c5c180e908ca10d41a485650a820dca03ccb6b0222130c00a834880d312341e9811106ee050409b40659a420ed464f405f8222142402bc4890a22130c981862c8067044469d84b50c7609f418a847500ae4e2c89983db0066012202bc04f022209f42fa85f10bd634ec25a805703922fbc26182ca80b3159433c405784fa11d469d938b07b60782027c111009e0034195801d0c7609f410785f125ed01462d580e6809f013c5b581cf05420144073405596d6039c806832300de462c243801106ea0d3c4474051822a18042d581110a723e6437c84dd09ca0c8c037848700b20dd41f191170806088a027cb6b073500c62dc80310baa117c22982068063013c0288115006101465b580e70b4e000c0088005029607b428b80ab03cd00c60278b6b00620522027c459001900c65b580050426000c00880e70756055200fc11505de040a00bc04f002a180c82880170046496a00bc0150066005c028804f0c06130c82880251b3a007c06880bf019e10d488f85ef0f2e1efc0bb81431fb2106422381db112630cc1738056803f0054019801700a2013c3019051004a007c3cb87bf02ee050c20c80550062464c0c54057979205dc828832d04ba01a403285ed00ae24dc48f89271032255202bc34f0b92163c76e40558f2e056c044810e803f0054019801700a2013c30184c320a200942b2856b057601540078fd900ae184c00f85c7210e18442ea823b005e096c1388081072e11fc342805907fe1064018810702b6017a032c09506da068202fc32f00ee0a1c02f806500f2022e67f836d1f6101e60b58555022e13047af8d91053e023a032ce9f1d56356414f8d0480bf36a46fb84951be5015e02f871d097234c403c80570bf5017e1bd8b8680af00bc38e810b020212e406b81430832060a02ac02d03e607c40f48b4905060d7a028c04f002a180c01283791b3a4a92019c033009e00541ec8b368067)))) (q (q (ReplayFast.packedGroup 6 0x3c188803708a600c4008838701ce0f8c326825f0a4a056201cc001056100de01b80050646308c0008715035a0d3201bd0050027003c0188001003a001400885ff0072084c0a581c3006e4194625835520da1bfc00991a7092e036201cc0010062004401c815703f208041804039802200c400e80050bfe4b5c3b586ff0072052416b8201092e013201cc45300bd00c601c803100ad00e601c8031001e024a01cc01d006200e40078041800a07b423d82d317fa138c0d987770ef21b0438091a7064900e606383108063000401c82f7003a004407380310272078c02740318022145c17b80050bfe00c40bc81cb00760bf40d9804100de491c1ba87bb0a6a0cc48d340418b961daa018c5ff23a217fc037924706ea19540184039808a010401c809901ce114c0ba80cd01861322022c04105ee05e40e580628083010400e801108a605cc153819901cd01062688039803a0014000824f008a00e437f835500810116000824f05d600440e1820105f21a9c35980f08083125c0224005800a000402e80110bfe35fc08240058082034c023805d000a000419786bd0c4e3dfc3bb86a9071a19442859300800b03d4020805900ba00442ff846d0be201bc8d780e7012a08b428b800481eb034c023805900ba000407a404181a60164000804700ba010407ac03909a21ad4078cbdf03a1010602c80f109ba034c000805d002213941918387235e0f8c0208231049609841a786fb01cd03c607884e500dd03c6069805d19ae09f2069c04700020cbc00086bd05da1a8a031c16f05da1dba02cc01100ba018c10080d300b214cc1b2875480b308041cc85ff01b600ec97f92750a6617ac2fa85a70a9a016206dc4b51a4a1ac40c840d380c6026402e40c58c4e1374272804280c7000402e80110bfe070c0bc87f7038e010425a91d1014a1944164882480830244031837d07020104313862509ba139427482a3008605345a58c9d104a07fc10180e101e102465eb80d309ba13940a6804280831ddc3bf86a90d821b548828651175621c419f81ff0082044c14f818f0531017602e800f0622052a02ec00f0022011c2ff826f00ba474403780c50122025e00081df065e025c0f340c5818a08f4008826100020cbc0f386bd1eee04ac47781311cb10316139805d0127114c1c9405d80ba0042023c00f008e0004188809302ae0306292824e8127011c18880930b3a0ad402383110a4a011c18880c10021024e02380110bfe1d947fd8093001e0c440588525018301c40b740b18206085a049c00102ae093c2928056811f003c000808f042e03040a4408f802217fc02fc1b70c3a1b5433b8c5b027a1b7a023c05f008e023c00080110bfe1d3c3b286f71ff6024c0ab823123a22ff40469083049a13740cd838707c61022049c0110bfe074c8e8800f00de4bfc0a4408f800200442ff808e80bf000400885ff00be023e0e1855d0425017e2ff808f23a2017a047c5ff000243fc8e8806f25fe023a02fc06f0125011e00885ff003a011c02f80b101ce1dac06280fd0ae6474402640c5869e4762058c0110bfe033484c405f8002011c00885ff00be070c109906b01e9017e008800f08a6017696b87770bfe47445fe806f00b9011e00e804706d60074008834f00be000400885ff183602c4229824b0ae610ac10b40b1800200442ff8219049a003c215831080bf00741538c1b08a600ea023c01d00c6003c188804702aa0df413980110bfe4744000824f002217fc02f838701ce0f8c96585972106406483481ff09d206ea054c5ff25da010a023c001001e0c4402380698a4a055a023c00f01ee0c42014c4bd0141002605082af009100161ac900d00f21de2000c001000a00a4272800f001211ec0d99162801308140144005803a00a40028009001e039c02383111b4a004428b82250c02039c03480b0808f039c27283930c021d940ec80b080530014007806f008e02a40738393044a00a4088848706ea0e2400887bb05aa08040bc89cb038d02a6023806f018a0444243837b06ea02a40078311014a0f74345801d001236940088225098e039c013815f005e1eec0fe82d90e5103160078029062102a600780a90622040408a80288153001400783930c0202a2023c00f018a01bc007861d01f61ac45b08046818b18041d4847a81570d3c90e80e6814f02ac05385ab018a3e6426e84e5020e0e1c0468406814f03ac0cb409b8dbe08f423d80e70136192480680a7094201bc6b24095a022039a002c0950012166c8228b3d0022169c002800f238600740f780a70402067a053c0a708f502c66bf8228812b003c04a801101ce145c8e1800501f608040cf82250d5a1a9c390863101b6177a055c0eb0451025600493990a3a46fc16393b70b6e4b243b08015097a2f24024404d80de4bf2002c005001e052c3008031838e086c9014009801e19e407380010012001401891c3009a07d40e3404d815600c60268009000a00040738679001e166460593b723e207ac5c18cc907de2f9c17a838709ca00c404a40ab801e000433c80e723861d9439780110b623e644a582fc809b0024228912506e6004400280010cf2039c28c800f016208943fa81c71da21d0a004c0090002043c14a867901ce14640e38195015600ea004c00f0cf20004004810f009a1284085860104c5042e36f855b08f5) (ReplayFast.packedGroup 6 0x4437984b916d600745b782e31a61007600086f300222dac5bb90890bd63f6418f84b90c96314a00ac0011fb20c7c0088b6b05b2211c1088c2c8023000418f8001003a1bcc25c8b6b00222ed45df80bd25921fc2008c0010f9a1bcc5a080150c2617ac243879d06e212e45b584611a62103c5f3837f070e05ec008809c803b000400a86f3097217c424389d100a90056000807f00020c7c0008b6b0de612e43e689d10f5a367c3c2401386ca0d8467540118db60ddc06a40098c320002003c0010632008c230400580463f2c18d40039b5a0222000c0050d0e003c0028001001209640fc8601000608c400e838f0022092c00980150556093c17580e724ce19e400383510b5214641a1802c802b00040048157018207e2008c0050002002400191250461000e000800903f2180412c800507fe004400182f5049a009401380ea8023039c00480010386092c0fc8601254e403426e8043196e093a004c031000a00540018009047a08b40108246801300a40188005002a000c0048011021a023402080b88053001400a80030012084c10b81490c0201448ad4011800a00540018011029601040ba4011800a00540018011058600a42b940118062001400a8003002201bc6eb800900d6000402f8b51106e0d8a014c60100bd0056008803100120054013806f00d60004014847b01d6315c06f4029802200c40048015004e00a401880090c0218743588011002a00142cc811105fe07f40df80b2804f00149cf8db10a3e02cc0c04015800a00c404d803101ce005433c800900220014300874f0c3a1bdc35880a707121e7c61a8060802b00240088547002a039c14a851910da3fec397859107c61f141c340158dbe11ec0a484e3037a140c92f40098022009c0ae8031000a01bc01c82f5072600040048037002a044401e401580c2062c9428014806f00440028009004e05ec0508061071212f200ac00524fa13dc1c34009802201bc0028dd70072009c01882f5006e12040508c0115fa0c7400a8008806f009c008806f034600c4000814d000a00e417a8393006e01140d881cd0a1605ec0be838700c23bfc1fc830901a209b41738077193a05e2022c027008a062c23f8005006e00440378039004e057c2244045834600c400080e302fe0f42013c011006201bc0218345004e0cec9dc801b09020d7486c8186806f00440378005006e3bfc088803905ea07f432c8392806f00440378031000200dc050804502be02141a2843906ba060c071932b01764c7c35e80b4808b0014008806f007231da01bc01100de00dc01cc083010d00de08d8c77000900b6002870b071e0aac03790b115260074016832724ce1a04185403180220c8c4a38004804b00c43b287051ff61dac2729269004a3fa2018c005000613943c08601047a02e40188b5f113a46fa018c4e50cf242dc073402581ce2b442c6807880270074002806704e900460098011040a07b2008cd3d23a218040088148802708140a54011800a09bc27282f517ae0b0c36f4005806e001419191af002500160378005002600e40088025038211640078030804b00e45898010802700e40098025009e05d4007814b008300843a14025802600e40128041023a071a020c025008200e400889ab1b99010600885ff1afe065a012c01300de001402084c7002212d4407800f06ea0dec012871d01fe0014037827d022200e40008097065e1af4328827f1f010106002801102f2010400780db03d9010600885ff1afe00ea009c041038a00442ff87651ff6004c0818196802700e400885ff0026003c1b7831080270014037880f06f609f400980b2808300e4008816f001e01c41884031806211ea002c00f00ae0014188814b01ce02dc0f3400580ae0104007800506aa011402384e518ce125a023c01300220c8c02691af035d011602b8041007202441aa85c7000a00442ff91d1008e0134100826500b2053443886c10089016602180c509ba1ddc3bc877f0d521c0436a86510f1e127202bc041001e00e40098005002217fc0c481ed06aa098402391d102f201bc10092fd0d9e1bd439a8779067a189c26e838707c6101413b8c2501cd013e04780388083003c020804f007200440a586df069e3fc2027c0410072004c0278057048a08b4161809080af00442ff805705824744026cb4b009a05343bc80c480af004413080aa809f00e4009801102f20624153817304c24972020c0130072001400883110082013c0c482a702e60d54130826b070a1b8c3748ffb032605ba027c311002217fc1b78038808b1b343bb833f0c4a189c07081b50546139c12a4041802217fc436861d0ed63fec36a86b10e3e02c401c801310da296c008816d03120a9c1308db901cd00e6000824f001e07e4034804100721164000824f0082004c01c800f03f20bac25a82310496039c80680a520d900e600080390022004c118800504c20d5402280470496223c0734047a35e0c8c64b80e6808b00440008039069e032c12540418002004c00885ff001e03e201cc0110002070c1278d25001e1ac43f081f88027004c01bc675002100c697f81c68027004c00e8031001e0c440204031800200c4009801d002217fc01b803b05fa093c07482f2806f00442ff80a9029a2e82009c013007200da009c057002500e6229803100fa0bdc01c40378026)) (q (ReplayFast.packedGroup 5 0x2e00390230015002601f8008801701244918030800f007402e801d0a1e01140038045008e016c01e80110b360ccc00c80f30fba010c00f809f1d361884005830c803f003c20f83e300f61d6416886ed12c602b41b28b268033011c008801916fa2ed2008c04500aa0072004c01102662f644308dab002200241ef836880273f9c2304011802200240318039000e014c2cd83710055004600480390022004c0c6879d0986019c00f8ec906ca3b4a00fc011001200e4009818d0f3a019c261801f1cb60d94732401f8012004c3ce8011007204d400f40679cba3b2c09a8dec8027002401c917d08fe20240088b4100261fba031c029001100663a28018806300b415b4003800600c202fc3b109e6008e23984808003008c0004007800e170a02ec0072295016e003907e80b310f40004057800e199202ac00701ad014e00385c080a3001c072404f800e1f3a025c007126501260038bcc808f001c746404596860002020c611000100fe3078000807b180c00040398972000201bc007117900c600388ae805b001c197402b8c260002014c4b70001009e00388c8804b001c519401d966e000200cc00717d900560d193bd0055003606780bf01a210cc00640058cbe3192001c003000a114c00080190006001425b87b90c1200544e689c706a203b428a84232356189200ac1fb0002000c00284b70f720054191806f014200742678481222e0d1200ad26918061ddc0a892d713050016001801908f606cc00a8025073a1c447fd920f000a108a012c00703660ab44cb40158002001c011859b2586089c3888ffb241e169c2ec82bf0da64b5c4c8400588f6138c13485ab24ce428c2ff89c68007001c00080250032005425b80051b5a0a345e8804b0f96000c03787fb090201cc0244005800a000200ac0190029009600080190c120056000847b0372129c230802324021c4c27186ab25ae176c00a40198002001c00c800f004a009c5a18992804f000400389970632264425c868300de2134240402588b2000400384b9210e17ac240837b06ea120c4308019001e2cdc4c98319132225ac23d84e3028e10f40eb812b0372388a00cc00109720064007847b0dba137401084e50039008602d8000803b001c01f85108033000425c84a909ba138402180a1029a0444064401592e6138c363400780020c7c00340118f9a0002003c001000e1bcc2618017002212e45b5801513d634c45e487ee802b00047ec813a801b1e441c3400780020c7c00e8353000242242f586f309720b8411b8001211217ac2438001211200542f3831f1fb2004437984b9001a2dac00c82f100a6251c003401d8002) (q (ReplayFast.packedGroup 4 0x2c1d7800909c6000a004c00709f6011c1d782b6800700247d88fbf03ba0d947d54001800200e40168109050a00e41ed80108003000c077807500362ea426187fb00c23a6c000800509be003c0e081b903160032007cee91dea0d94770400380020064002800308fe005c1a48015034600d401980650282137c77a400981163efa001c0190002002400284fb005a000c14784df00d9003601389cb006d000e0078323001a0e1c16888d10025000600284fb0f0201bc00e80190012003c19184330cfa25dc11b8239090e02041689027268600045f38daf035600b405781c10372007c027800300ae009c026852f1cd1007e088800509f600b408d8121200a00bc0f992a507de028c028804b0d26009200cc0410bd6120400284fb005a007400b82db1f75002e01c800b0021001601680050072042401c80410bd612041e6801701b9001600c803b005a003c23d80050012007c8a7811100c21e042728fab1f7e0d946158fb1086219f200fc4791b3a005c7d9801d1f7e139424a80151ce100762198be710c60202002c0410bd600f42408483000a005c0114019805a00a400c8511003a007c00b80290042008e7d98861052d007e01480118022120200ec0291b3a008c02c40198052001c286856d056e10c402f400b8016120c008c5eb0081) (ReplayFast.packedGroup 0 0xb400284fb0002001c02381330666)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32342 : (runProg 6 (evenMask 217) (s32342,get4 s32342 0) p32342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h43 h46 h54 h61 h63 h64 h76 h84 h91 h93 h94 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32342 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4361 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R Z5456 u91 91),Z882,Z882⟩,⟨Z1931,(R Z6500 u31 31),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7156 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4682,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5632,Z1103,Z1103⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6756,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3473,Z7277,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z421 65),Z5054,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,Z5850,Z1317,Z1317⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6854 u31 31) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3719,(R Z7510 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z689,(R Z5333 u93 93),Z689,Z689⟩,⟨Z1744,Z6212,Z1744,Z1744⟩,⟨Z2680,Z6985,Z2680,Z2680⟩,⟨Z3966,(R (R (R Z7739 u28 28) u31 31) u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4450,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R (R Z5499 u91 91) u117 117),Z907,Z907⟩,⟨Z1977,(R Z6572 u31 31),Z1977,Z1977⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),Z7198,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨Z294,Z4722,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5661,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z6782,Z2242,Z2242⟩,⟨Z3548,(R Z7322 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u106 Z484 106),(R Z5220 u91 91),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5964,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2542 121),(R Z6881 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R Z7578 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z740 71),Z5358,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u43 Z1782 43),Z6284,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u126 Z2816 126),Z7039,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4204,(R Z7765 u28 28),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),(R Z5534 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2023 71),Z6664,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3337,Z7227,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z324 71),(R Z4958 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,Z5700,Z1184,Z1184⟩,⟨Z2310,(R Z6808 u28 28),Z2310,Z2310⟩,⟨Z3591,(R Z7435 u31 31),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z557 12),Z5256,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z6032,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6900,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3827,Z7617,Z3827,Z3827⟩⟩,⟨⟨(R u12 Z777 12),Z5401,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1832,(R Z6344 u116 116),Z1832,Z1832⟩,⟨(R (R Z2875 u117 117) u127 127),Z7061,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4267,(R Z7795 u31 31),Z4267,Z4267⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4634 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R (R Z5582 u93 93) u117 117),Z1038,Z1038⟩,⟨(R u104 Z2077 104),Z6733,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3390,(R Z7253 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),Z5010,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),(R Z5824 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u63 Z2404 63),Z6832,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3649,Z7465,Z3649,Z3649⟩⟩,⟨⟨(R Z646 u93 93),Z5305,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),(R Z6096 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6937 u31 31),Z2658,Z2658⟩,⟨Z3866,(R Z7657 u31 31),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5429 u91 91) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u116 116),Z6424,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4304,(R Z7849 u116 116),Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4372 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),(R Z5483 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6524,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3092 u59 59) u64 64),Z7173,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z247,Z4686,Z247,Z247⟩,⟨Z1109,Z5636,Z1109,Z1109⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6761,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3501,(R Z7290 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z428 65),Z5200,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5857 u117 117),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u104 Z2485 104),Z6860,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3737,(R Z7520 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5338 u93 93),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u106 Z1752 106),Z6232,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2691 u20 20),(R Z6994 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R Z4068 u93 93),(R (R Z7746 u28 28) u116 116),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5504 u91 91) u117 117),Z915,Z915⟩,⟨(R u7 Z1995 7),(R Z6589 u31 31),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7203,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z298,Z4934,Z298,Z298⟩,⟨(R u7 Z1148 7),Z5684,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2250 43),Z6786,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3564,(R Z7333 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z493,(R Z5233 u93 93),Z493,Z493⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5980,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z748 71),Z5366,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u107 107),Z6300,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2826,(R Z7044 u31 31),Z2826,Z2826⟩,⟨Z4228,(R Z7769 u31 31),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4539 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),(R Z5561 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2061 104),Z6705,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3352,Z7234,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z328 71),(R Z4966 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),Z5725,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6812,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3613,(R Z7445 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5287,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1640,Z6044,Z1640,Z1640⟩,⟨Z2614,Z6906,Z2614,Z2614⟩,⟨Z3833,Z7629,Z3833,Z3833⟩⟩,⟨⟨Z794,Z5406,Z794,Z794⟩,⟨(R Z1839 u40 40),Z6360,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2885,(R Z7066 u116 116),Z2885,Z2885⟩,⟨Z4286,(R Z7813 u116 116),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4652,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z5591,Z1049,Z1049⟩,⟨(R u104 Z2081 104),Z6742,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3443,(R Z7257 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5033,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1239 57),Z5829,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 (R u43 Z2420 43) 63),(R Z6840 u28 28),(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3660,Z7471,Z3660,Z3660⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5313 u91 91) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1698 65),Z6168,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u116 116),Z6952,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3875,(R (R Z7688 u28 28) u31 31),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z840 65),(R Z5438 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1883,Z6448,Z1883,Z1883⟩,⟨(R u121 Z2955 121),(R (R Z7128 u28 28) u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4314 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4404 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z5488 u91 91),Z897,Z897⟩,⟨(R u104 Z1954 104),(R Z6541 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7189,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z269,Z4698,Z269,Z269⟩,⟨Z1121,Z5641,Z1121,Z1121⟩,⟨(R u43 Z2198 43),Z6767,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3519,Z7296,Z3519,Z3519⟩⟩,⟨⟨Z440,Z5206,Z440,Z440⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z5864 u117 117),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6866,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3758,(R Z7533 u31 31),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z710 7),Z5346,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1756 106),Z6248,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7003 u31 31),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4102,(R Z7751 u28 28),Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z35,Z4490,Z35,Z35⟩,⟨(R u84 Z944 84),(R Z5514 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6600 u31 31),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3321,Z7212,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z314 7),Z4940,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z5690,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2261 12),(R Z6791 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3570,(R Z7355 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5241,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5996 u31 31),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R Z2581 u54 54),(R Z6891 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3801,(R Z7596 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z758,Z5391,Z758,Z758⟩,⟨(R Z1817 u107 107),(R Z6313 u31 31),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2836 63),Z7050,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4240 u117 117),(R Z7779 u31 31),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4548,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5566 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2068 104),Z6716,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3373,(R Z7238 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z332 71),Z4985,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),Z5744,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2336,Z6818,Z2336,Z2336⟩,⟨Z3617,(R Z7450 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z609,Z5292,Z609,Z609⟩,⟨(R (R Z1656 u94 94) u128 128),Z6057,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2623,Z6918,Z2623,Z2623⟩,⟨Z3841,Z7639,Z3841,Z3841⟩⟩,⟨⟨Z804,(R Z5412 u117 117),Z804,Z804⟩,⟨Z1848,Z6392,Z1848,Z1848⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7073 u31 31),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨Z4292,Z7822,Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4662,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5596,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6748,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3452,(R (R Z7263 u31 31) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z368 71),(R Z5038 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),Z5835,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2449 u107 107),(R Z6845 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3670,(R Z7484 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z657,(R Z5320 u91 91),Z657,Z657⟩,⟨(R u65 Z1704 65),Z6184,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2667,(R Z6962 u31 31),Z2667,Z2667⟩,⟨Z3879,(R Z7699 u31 31),Z3879,Z3879⟩⟩,⟨⟨(R u65 Z849 65),(R Z5443 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,(R Z6460 u31 31),Z1898,Z1898⟩,⟨(R u121 Z2959 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z5494 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1963 104),(R Z6557 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7193 u31 31),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z288,Z4703,Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5647 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6773,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3534,Z7301,Z3534,Z3534⟩⟩,⟨⟨Z472,(R Z5216 u91 91),Z472,Z472⟩,⟨(R u84 Z1431 84),(R Z5918 u31 31),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2518 57),(R Z6872 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,Z7548,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z723 7),Z5350,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z6264,Z1765,Z1765⟩,⟨(R u126 Z2809 126),Z7018,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4116,(R Z7756 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4502,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R Z5526 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2018 71),Z6632,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,Z7220,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),Z4946,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5695,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2282 106),Z6799,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3577,(R Z7413 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u12 Z550 12),Z5245,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨Z2596,Z6895,Z2596,Z2596⟩,⟨Z3808,(R Z7602 u31 31),Z3808,Z3808⟩⟩,⟨⟨(R u12 Z771 12),Z5397,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1822,Z6328,Z1822,Z1822⟩,⟨Z2858,Z7056,Z2858,Z2858⟩,⟨(R Z4254 u91 91),(R Z7791 u31 31),(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨Z87,Z4626,Z87,Z87⟩,⟨Z1023,(R Z5575 u93 93),Z1023,Z1023⟩,⟨(R u104 Z2073 104),(R Z6722 u31 31),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3384,(R (R Z7248 u28 28) u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),Z4989,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5818,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2346 u110 110),Z6826,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3632,(R Z7458 u31 31),Z3632,Z3632⟩⟩,⟨⟨Z625,(R Z5299 u117 117),Z625,Z625⟩,⟨(R u1 Z1666 1),Z6073,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u59 59),(R Z6923 u31 31),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3860,(R Z7646 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z808,(R (R Z5423 u91 91) u93 93),Z808,Z808⟩,⟨(R u104 Z1855 104),Z6408,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7078,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4299 u117 117),(R Z7830 u116 116),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4674,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5627,Z1082,Z1082⟩,⟨(R u106 Z2164 106),Z6752,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3469,(R Z7270 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),Z5048,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5844,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6849 u31 31),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3677,(R Z7502 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5324 u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1734 u42 42),(R Z6196 u28 28),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2672,Z6978,Z2672,Z2672⟩,⟨Z3883,(R (R Z7734 u28 28) u31 31),Z3883,Z3883⟩⟩,⟨⟨(R u65 Z856 65),(R Z5449 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z6484,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),(R (R Z7143 u31 31) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4351 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4362 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R Z5462 u91 91),Z884,Z884⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6504,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7161 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4683,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5633,Z1105,Z1105⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6757,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3489,Z7287,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z422 65),(R Z5193 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5853 u117 117),Z1322,Z1322⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6855 u31 31),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3722,(R Z7513 u31 31),Z3722,Z3722⟩⟩,⟨⟨(R Z700 u110 110),(R Z5334 u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u106 Z1746 106),Z6220,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2683,Z6988,Z2683,Z2683⟩,⟨Z4056,(R (R Z7740 u28 28) u31 31),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z5500 u91 91),Z908,Z908⟩,⟨(R u7 Z1990 7),(R Z6576 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7199,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z295,Z4724,Z295,Z295⟩,⟨(R u7 Z1139 7),Z5680,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2247 43),(R Z6783 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3550,(R Z7323 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R u106 Z485 106),(R Z5227 u93 93),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1464,Z5968,Z1464,Z1464⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3782,(R (R Z7588 u28 28) u31 31),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z742 71),(R Z5359 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R Z6288 u116 116),Z1788,Z1788⟩,⟨(R u126 Z2818 126),Z7040,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4206,(R (R Z7766 u28 28) u116 116),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4530,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),(R Z5540 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2057 104),(R Z6668 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3339,(R Z7228 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z325 71),(R Z4959 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R Z5702 u117 117),Z1197,Z1197⟩,⟨Z2313,(R Z6809 u31 31),Z2313,Z2313⟩,⟨Z3593,Z7440,Z3593,Z3593⟩⟩,⟨⟨(R u12 Z559 12),Z5266,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6036,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u122 122),Z6901,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3828,(R Z7621 u116 116),Z3828,Z3828⟩⟩,⟨⟨Z782,Z5403,Z782,Z782⟩,⟨Z1833,Z6348,Z1833,Z1833⟩,⟨(R Z2876 u127 127),Z7062,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4271,(R (R Z7796 u31 31) u116 116),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z5584 u93 93),Z1041,Z1041⟩,⟨(R u104 Z2078 104),(R Z6738 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3433,(R Z7254 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z361 71),Z5029,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),Z5825,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6835,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3652,(R Z7466 u116 116),Z3652,Z3652⟩⟩,⟨⟨Z647,(R Z5307 u117 117),Z647,Z647⟩,⟨(R u65 Z1692 65),Z6100,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6939,Z2659,Z2659⟩,⟨Z3868,(R (R Z7658 u31 31) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z817 1),(R Z5431 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6428,Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7107,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4306,Z7850,Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4392 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),(R (R Z5484 u91 91) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6528 u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7176,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z265,Z4688,Z265,Z265⟩,⟨Z1114,Z5638,Z1114,Z1114⟩,⟨(R u43 Z2191 43),(R Z6762 u116 116),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3505,(R Z7292 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),Z5201,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5858 u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2487,(R Z6861 u116 116),Z2487,Z2487⟩,⟨Z3738,(R (R Z7529 u28 28) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5340,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u106 Z1753 106),Z6236,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2692 u20 20),(R Z6998 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4074,(R Z7747 u28 28),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4464,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5506 u91 91),Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z6592 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,Z7204,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z302 7),Z4935,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5685,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6787,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3566,(R Z7334 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5235,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5984,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2563,Z6888,Z2563,Z2563⟩,⟨Z3795,(R Z7593 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u71 Z749 71),(R Z5369 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z6304,Z1814,Z1814⟩,⟨(R u63 Z2827 63),Z7046,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4235,(R Z7773 u31 31),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4540 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1013 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2062 104),Z6708,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3353,Z7235,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z329 71),(R Z4971 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),Z5730,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6814,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3614,(R Z7446 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5288 u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1649,Z6048,Z1649,Z1649⟩,⟨Z2616,(R Z6907 u28 28),Z2616,Z2616⟩,⟨Z3835,(R Z7633 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z798,(R Z5408 u117 117),Z798,Z798⟩,⟨(R Z1840 u40 40),(R Z6364 u28 28),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7070,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨Z4287,(R Z7815 u116 116),Z4287,Z4287⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),Z5592,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2082 104),Z6744,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3445,(R Z7258 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z365 71),Z5034,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z5830,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2429,(R Z6841 u28 28),Z2429,Z2429⟩,⟨Z3661,(R Z7472 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z652,(R Z5314 u91 91),Z652,Z652⟩,⟨(R u65 Z1700 65),Z6172,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),Z6955,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3876,(R Z7690 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5439 u91 91) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6452,Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R Z7129 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4316 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4408 u93 93) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,(R Z5489 u91 91),Z899,Z899⟩,⟨Z1956,(R Z6544 u28 28),Z1956,Z1956⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7190,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z270,Z4699,Z270,Z270⟩,⟨(R Z1123 u94 94),(R Z5643 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u43 Z2202 43),(R Z6769 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3524,(R Z7297 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z443 12),(R Z5210 u91 91),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z5866,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,⟨Z2507,(R Z6867 u116 116),Z2507,Z2507⟩,⟨Z3759,(R Z7535 u31 31),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z714 7),Z5347,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,Z6252,Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7005 u31 31),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4103,(R (R Z7752 u28 28) u116 116),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4494,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R Z5516 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6604,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3322,(R Z7213 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z315 7),Z4941,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z5691,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2262 12),Z6792,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3572,(R Z7359 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5242,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6000,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2582 u54 54),(R Z6892 u31 31),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3803,(R Z7598 u31 31),Z3803,Z3803⟩⟩,⟨⟨(R u12 Z759 12),Z5392,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1818,(R Z6316 u31 31),Z1818,Z1818⟩,⟨(R u63 Z2839 63),(R Z7051 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4245,(R (R Z7780 u31 31) u116 116),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4621,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5567 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z2070 104),Z6717,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3375,(R Z7239 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z333 71),Z4986,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,(R Z5748 u117 117),Z1212,Z1212⟩,⟨(R Z2342 u110 110),(R Z6820 u31 31),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3618,(R (R Z7451 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z615,Z5293,Z615,Z615⟩,⟨(R (R Z1658 u94 94) u128 128),Z6060,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2629,Z6920,Z2629,Z2629⟩,⟨Z3854,(R Z7641 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R Z805 u76 76),(R Z5413 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1849 104),(R Z6396 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u104 Z2907 104),Z7074,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨Z4294,Z7827,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4664,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,Z5606,Z1076,Z1076⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6749,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3454,(R Z7264 u31 31),Z3454,Z3454⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5039,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1271 121),Z5838,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6846 u28 28) u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3671,Z7485,Z3671,Z3671⟩⟩,⟨⟨Z663,(R Z5321 u91 91),Z663,Z663⟩,⟨Z1706,Z6188,Z1706,Z1706⟩,⟨Z2668,(R Z6972 u28 28),Z2668,Z2668⟩,⟨Z3880,(R Z7701 u31 31),Z3880,Z3880⟩⟩,⟨⟨(R u65 Z851 65),(R Z5446 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z6464,Z1902,Z1902⟩,⟨(R u121 Z2960 121),(R Z7138 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4440,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R (R Z5495 u91 91) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1966 104),(R Z6560 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7194,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z290,Z4704,Z290,Z290⟩,⟨(R Z1128 u94 94),(R Z5648 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R u43 Z2213 43) u59 59),Z6775,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3545,Z7308,Z3545,Z3545⟩⟩,⟨⟨(R u106 Z473 106),(R Z5217 u91 91),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1433,Z5942,Z1433,Z1433⟩,⟨(R u57 Z2524 57),Z6878,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3775,(R Z7569 u31 31),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z733 71),Z5355,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u43 Z1767 43),Z6268,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u126 Z2812 126),Z7024,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4192,(R (R Z7757 u28 28) u116 116),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4504,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),(R Z5527 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2019 71),Z6644,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3331,Z7223,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z320 71),Z4950,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5696,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2285,Z6802,Z2285,Z2285⟩,⟨Z3578,Z7419,Z3578,Z3578⟩⟩,⟨⟨(R u12 Z551 12),Z5252,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z6020,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2605,Z6897,Z2605,Z2605⟩,⟨Z3823,(R (R Z7603 u31 31) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z772,Z5398,Z772,Z772⟩,⟨Z1826,Z6336,Z1826,Z1826⟩,⟨(R (R Z2872 u117 117) u127 127),Z7057,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4256 u91 91),(R (R Z7792 u31 31) u116 116),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨Z88,Z4630,Z88,Z88⟩,⟨Z1024,(R (R Z5577 u93 93) u117 117),Z1024,Z1024⟩,⟨(R u104 Z2074 104),Z6724,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3385,(R Z7249 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),Z4994,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),(R Z5819 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2347,(R Z6827 u116 116),Z2347,Z2347⟩,⟨Z3633,(R (R Z7459 u31 31) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z626,Z5301,Z626,Z626⟩,⟨(R u1 Z1672 1),Z6076,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6925,Z2651,Z2651⟩,⟨Z3861,(R (R Z7650 u28 28) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5424 u91 91) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 Z1857 104),(R Z6412 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2936 57),(R Z7080 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4300 u117 117),Z7831,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4675,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5628 u117 117),Z1088,Z1088⟩,⟨(R u106 Z2166 106),Z6753,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3470,Z7274,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z398 1),Z5049,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5845,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2454,(R Z6850 u31 31),Z2454,Z2454⟩,⟨Z3679,(R Z7503 u31 31),Z3679,Z3679⟩⟩,⟨⟨Z679,(R Z5325 u91 91),Z679,Z679⟩,⟨(R u106 Z1740 106),(R Z6200 u31 31),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2674,Z6979,Z2674,Z2674⟩,⟨Z3884,(R (R Z7735 u28 28) u31 31),Z3884,Z3884⟩⟩,⟨⟨Z859,(R (R Z5450 u91 91) u117 117),Z859,Z859⟩,⟨(R Z1921 u117 117),(R Z6488 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7152,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4356 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4363 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z885 u20 20),(R Z5481 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1947 u40 40) u54 54),Z6508,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7168 u116 116),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4684,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z5634 u117 117),Z1106,Z1106⟩,⟨(R (R u106 Z2186 106) u122 122),Z6758,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3498,(R Z7288 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R Z5194 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z5854,Z1328,Z1328⟩,⟨(R (R Z2479 u40 40) u64 64),Z6856,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3733,Z7515,Z3733,Z3733⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5335 u93 93),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u106 Z1749 106),Z6224,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2688 u20 20),(R Z6990 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z4060,(R Z7742 u28 28),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4456 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R Z5501 u91 91),Z909,Z909⟩,⟨(R u7 Z1992 7),(R Z6580 u31 31),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R Z7200 u116 116),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z296,Z4925,Z296,Z296⟩,⟨(R u7 Z1141 7),Z5681,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2248 43),(R Z6784 u31 31),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3551,Z7325,Z3551,Z3551⟩⟩,⟨⟨(R u106 Z486 106),(R Z5228 u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5972,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3783,(R Z7589 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z745 71),Z5360,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1794,Z6292,Z1794,Z1794⟩,⟨(R Z2821 u117 117),Z7041,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4221,(R Z7767 u28 28),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),(R Z5559 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z2058 104),Z6672,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3341,(R Z7229 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4962 u91 91) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R Z5703 u117 117),Z1198,Z1198⟩,⟨(R (R Z2316 u46 46) u61 61),Z6810,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3594,(R Z7442 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u12 Z561 12),Z5285,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1637,Z6040,Z1637,Z1637⟩,⟨(R (R Z2612 u116 116) u122 122),Z6903,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3829,Z7622,Z3829,Z3829⟩⟩,⟨⟨Z787,(R Z5404 u117 117),Z787,Z787⟩,⟨Z1834,Z6352,Z1834,Z1834⟩,⟨(R (R Z2877 u117 117) u127 127),Z7064,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4283,Z7799,Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5587,Z1044,Z1044⟩,⟨(R u104 Z2079 104),(R Z6739 u31 31),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3437,(R (R Z7255 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z362 71),Z5030,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1227 84),Z5826,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6837 u116 116),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3656,Z7468,Z3656,Z3656⟩⟩,⟨⟨(R Z649 u93 93),(R Z5308 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1694 65),Z6124,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),Z6940,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3873,(R Z7659 u31 31),Z3873,Z3873⟩⟩,⟨⟨(R u1 Z823 1),(R Z5435 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,Z6440,Z1873,Z1873⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7109 u31 31),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,⟨Z4307,(R Z7851 u116 116),Z4307,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4396 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z5485 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1951 104),Z6532,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7178 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z267,(R Z4695 u117 117),Z267,Z267⟩,⟨Z1115,(R Z5639 u117 117),Z1115,Z1115⟩,⟨(R u43 Z2194 43),Z6763,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3506,Z7293,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z431 65),Z5203,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5860,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u104 Z2489 104),Z6863,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3739,(R Z7530 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z705,Z5344,Z705,Z705⟩,⟨Z1754,Z6240,Z1754,Z1754⟩,⟨Z2731,(R (R Z6999 u28 28) u116 116),Z2731,Z2731⟩,⟨Z4092,(R Z7748 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4484,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R Z5509 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z6596 u31 31) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R Z7205 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z303 7),(R Z4937 u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1161 71),Z5687,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6789,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3568,(R Z7344 u31 31),Z3568,Z3568⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5239,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1600 u91 91) u93 93),Z5988,(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2564,Z6889,Z2564,Z2564⟩,⟨Z3799,(R Z7594 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u71 Z751 71),Z5371,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u107 107),Z6308,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2830 63),Z7047,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4236,(R (R Z7774 u31 31) u116 116),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4543,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R Z5563 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z2064 104),Z6713,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3359,(R Z7236 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z330 71),(R Z4977 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1206,Z5736,Z1206,Z1206⟩,⟨(R Z2321 u61 61),(R Z6816 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3615,(R Z7447 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z599,Z5289,Z599,Z599⟩,⟨(R (R Z1654 u94 94) u128 128),Z6052,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2619,Z6914,Z2619,Z2619⟩,⟨Z3837,(R Z7634 u31 31),Z3837,Z3837⟩⟩,⟨⟨Z799,Z5409,Z799,Z799⟩,⟨(R u104 Z1845 104),(R Z6368 u31 31),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7071,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4288,Z7819,Z4288,Z4288⟩⟩⟩,⟨⟨⟨Z141,Z4655,Z141,Z141⟩,⟨(R (R Z1073 u93 93) u117 117),Z5593,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨Z3446,(R Z7261 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z366 71),Z5036,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5832 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2431,(R Z6842 u28 28),Z2431,Z2431⟩,⟨Z3663,Z7475,Z3663,Z3663⟩⟩,⟨⟨Z653,(R Z5315 u91 91),Z653,Z653⟩,⟨(R u65 Z1701 65),Z6176,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),(R Z6957 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3877,(R (R Z7695 u28 28) u116 116),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z845 65),(R Z5440 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,(R Z6456 u28 28),Z1895,Z1895⟩,⟨(R u121 Z2957 121),(R Z7130 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4412 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R Z5491 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1957,(R Z6548 u28 28),Z1957,Z1957⟩,⟨(R (R Z3120 u122 122) u128 128),Z7191,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z271,Z4700,Z271,Z271⟩,⟨(R Z1124 u94 94),Z5644,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u43 Z2207 43),(R Z6770 u31 31),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3530,(R Z7298 u31 31),Z3530,Z3530⟩⟩,⟨⟨(R u12 Z452 12),(R Z5214 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z5869 u117 117),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u57 Z2509 57),Z6868,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3760,(R Z7536 u31 31),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z716 7),(R Z5348 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1758 106),(R Z6256 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7006 u31 31),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4108 u117 117),(R Z7753 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),(R Z5519 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6608,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3324,(R Z7217 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z317 7),Z4944,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5693,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2279 106),Z6794,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3574,(R Z7363 u31 31),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z547 12),(R Z5243 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6004,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2585 u54 54),Z6893,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3805,(R Z7599 u31 31),Z3805,Z3805⟩⟩,⟨⟨(R u12 Z764 12),Z5394,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1820,Z6320,Z1820,Z1820⟩,⟨Z2848,Z7053,Z2848,Z2848⟩,⟨Z4246,(R Z7781 u31 31),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4622,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5569 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z2071 104),Z6719,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3376,Z7244,Z3376,Z3376⟩⟩,⟨⟨Z334,(R Z4987 u117 117),Z334,Z334⟩,⟨(R u84 Z1213 84),Z5750,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2344 u110 110),Z6822,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3619,(R Z7452 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z620,Z5295,Z620,Z620⟩,⟨Z1659,(R Z6064 u28 28),Z1659,Z1659⟩,⟨Z2632,Z6921,Z2632,Z2632⟩,⟨Z3858,(R (R Z7643 u28 28) u31 31),Z3858,Z3858⟩⟩,⟨⟨(R Z806 u76 76),Z5415,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 Z1851 104),Z6400,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 Z2914 104),Z7075,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨Z4295,(R Z7828 u116 116),Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4666,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1077,Z5625,Z1077,Z1077⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6750,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3456,Z7265,Z3456,Z3456⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5040,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5841,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R Z2451 u127 127),(R Z6847 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3674,(R Z7486 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5322 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨Z2669,(R Z6973 u31 31),Z2669,Z2669⟩,⟨Z3881,(R Z7702 u31 31),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z853 65),(R Z5447 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,Z6468,Z1908,Z1908⟩,⟨(R u121 Z2961 121),(R Z7141 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4442,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R Z5496 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1969,(R (R Z6564 u28 28) u116 116),Z1969,Z1969⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7195,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z292,(R Z4712 u117 117),Z292,Z292⟩,⟨Z1129,Z5650,Z1129,Z1129⟩,⟨(R (R u43 Z2214 43) u59 59),Z6776,(R (R u43 Z2214 43) u59 59),(R (R u43 Z2214 43) u59 59)⟩,⟨Z3546,Z7309,Z3546,Z3546⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z5218 u91 91) u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1435 84),Z5956,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2535 121),(R Z6879 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,Z7571,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z736 71),Z5356,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u43 Z1770 43),Z6272,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u126 Z2813 126),Z7037,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4196 u91 91),(R Z7763 u28 28),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),(R Z5529 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2021 71),(R Z6648 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3333,(R Z7225 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z321 71),(R Z4953 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5698 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6804 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3579,(R Z7432 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u12 Z553 12),Z5253,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z6024 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6898,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3825,(R Z7604 u31 31),Z3825,Z3825⟩⟩,⟨⟨Z774,(R Z5399 u117 117),Z774,Z774⟩,⟨Z1827,Z6337,Z1827,Z1827⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7058 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4260 u93 93),(R Z7793 u31 31),(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4631,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,(R Z5578 u93 93),Z1025,Z1025⟩,⟨(R u104 Z2075 104),Z6731,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3386,(R Z7250 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),Z4996,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),Z5820,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2401,Z6828,Z2401,Z2401⟩,⟨Z3642,(R Z7460 u31 31),Z3642,Z3642⟩⟩,⟨⟨Z629,(R Z5303 u117 117),Z629,Z629⟩,⟨(R u1 Z1677 1),Z6080,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2655,Z6934,Z2655,Z2655⟩,⟨Z3862,(R Z7653 u31 31),Z3862,Z3862⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5426 u91 91) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1859,(R Z6416 u31 31),Z1859,Z1859⟩,⟨(R u57 Z2937 57),Z7083,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z4302,(R Z7832 u116 116),Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4678 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5629,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u106 Z2171 106),(R Z6754 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3471,Z7275,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z415 65),(R Z5051 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),(R Z5847 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2461,(R Z6852 u31 31),Z2461,Z2461⟩,⟨Z3716,Z7505,Z3716,Z3716⟩⟩,⟨⟨Z680,(R Z5328 u93 93),Z680,Z680⟩,⟨Z1741,Z6204,Z1741,Z1741⟩,⟨Z2677,(R Z6980 u116 116),Z2677,Z2677⟩,⟨Z3885,(R (R Z7737 u28 28) u31 31),Z3885,Z3885⟩⟩,⟨⟨Z864,(R Z5451 u91 91),Z864,Z864⟩,⟨(R Z1923 u117 117),Z6492,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7154,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4358 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4364 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R Z5482 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6512,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3071,(R Z7170 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4685,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5635,Z1108,Z1108⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6760,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3500,Z7289,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z427 65),Z5196,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5855,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6859,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3735,Z7518,Z3735,Z3735⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5337 u93 93),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1750,(R Z6228 u116 116),Z1750,Z1750⟩,⟨(R Z2689 u20 20),(R (R Z6992 u28 28) u31 31),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4064 u91 91),(R Z7745 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4458,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,(R (R Z5503 u91 91) u117 117),Z910,Z910⟩,⟨(R u7 Z1993 7),(R Z6588 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z7201,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z297,Z4929,Z297,Z297⟩,⟨(R u7 Z1145 7),(R Z5683 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6785,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3563,Z7332,Z3563,Z3563⟩⟩,⟨⟨(R Z487 u76 76),(R Z5232 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5976,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2556 u117 117),Z6886,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3787,(R Z7590 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z746 71),Z5361,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,Z6296,Z1797,Z1797⟩,⟨Z2825,(R Z7043 u28 28),Z2825,Z2825⟩,⟨Z4224,(R (R Z7768 u28 28) u116 116),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4535,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),(R Z5560 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z2059 104),(R Z6704 u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3351,Z7232,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z327 71),(R Z4964 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1202,Z5705,Z1202,Z1202⟩,⟨(R (R Z2318 u46 46) u61 61),Z6811,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3596,(R (R Z7444 u28 28) u31 31),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z564 12),Z5286,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1638,Z6041,Z1638,Z1638⟩,⟨Z2613,Z6905,Z2613,Z2613⟩,⟨Z3830,(R Z7628 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z788,Z5405,Z788,Z788⟩,⟨Z1838,Z6356,Z1838,Z1838⟩,⟨Z2878,Z7065,Z2878,Z2878⟩,⟨Z4284,(R Z7801 u116 116),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4650,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5590,Z1046,Z1046⟩,⟨(R u104 Z2080 104),Z6741,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3441,(R Z7256 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z363 71),Z5031,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R Z5828 u117 117),Z1232,Z1232⟩,⟨(R u63 (R u43 Z2418 43) 63),(R (R Z6839 u28 28) u31 31),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3658,Z7470,Z3658,Z3658⟩⟩,⟨⟨(R Z650 u93 93),Z5310,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1695 65),(R Z6136 u31 31),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),(R Z6950 u31 31),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3874,Z7672,Z3874,Z3874⟩⟩,⟨⟨(R u1 Z825 1),(R Z5437 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1879,(R Z6444 u116 116),Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R Z7119 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4308,(R Z7852 u116 116),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4400 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R Z5486 u91 91),Z895,Z895⟩,⟨(R u104 Z1953 104),(R (R Z6536 u28 28) u31 31),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3107,Z7184,Z3107,Z3107⟩⟩,⟨⟨Z268,(R Z4696 u117 117),Z268,Z268⟩,⟨Z1118,Z5640,Z1118,Z1118⟩,⟨(R u43 Z2196 43),Z6764,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3517,Z7295,Z3517,Z3517⟩⟩,⟨⟨Z436,(R Z5204 u117 117),Z436,Z436⟩,⟨Z1355,(R Z5863 u117 117),Z1355,Z1355⟩,⟨(R u104 Z2498 104),Z6865,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3756,(R Z7532 u31 31),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z707 7),Z5345,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1755 106),Z6244,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2735,(R Z7000 u28 28),Z2735,Z2735⟩,⟨Z4094,(R Z7750 u28 28),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4486,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R Z5513 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6597 u31 31),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3320,Z7211,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z313 7),Z4939,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1163 71),Z5688,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2260 12),Z6790,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3569,(R Z7354 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5240,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z5992 u28 28),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2576,Z6890,Z2576,Z2576⟩,⟨Z3800,(R (R Z7595 u28 28) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z754,Z5390,Z754,Z754⟩,⟨(R Z1816 u107 107),(R Z6312 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2834 63),Z7049,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨(R Z4239 u117 117),(R Z7778 u31 31),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4546,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5564 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2067 104),Z6715,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3372,Z7237,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z331 71),Z4983,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u20 20),Z5741,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2334,Z6817,Z2334,Z2334⟩,⟨Z3616,(R Z7449 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z605,Z5290,Z605,Z605⟩,⟨(R (R Z1655 u94 94) u128 128),Z6056,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2620,Z6917,Z2620,Z2620⟩,⟨Z3839,Z7636,Z3839,Z3839⟩⟩,⟨⟨Z800,Z5410,Z800,Z800⟩,⟨Z1846,Z6380,Z1846,Z1846⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7072 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨Z4291,(R Z7821 u116 116),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4660 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5594 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6746 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3447,(R Z7262 u31 31),Z3447,Z3447⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5037,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1254 57),(R Z5833 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6844 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3666,Z7483,Z3666,Z3666⟩⟩,⟨⟨Z654,(R Z5319 u91 91),Z654,Z654⟩,⟨(R u65 Z1703 65),Z6180,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R Z6961 u28 28),Z2665,Z2665⟩,⟨Z3878,(R Z7696 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u65 Z847 65),(R Z5441 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R Z6457 u31 31),Z1897,Z1897⟩,⟨(R u121 Z2958 121),(R Z7133 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4416 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R Z5492 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1962 104),(R Z6556 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7192 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z285,Z4702,Z285,Z285⟩,⟨(R Z1126 u94 94),Z5645,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6772,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3531,Z7300,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z454 12),(R Z5215 u91 91),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z5886,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,⟨(R u57 Z2512 57),Z6871,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3762,(R (R Z7537 u31 31) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z720 7),Z5349,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,(R Z6260 u31 31),Z1761,Z1761⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7007 u31 31) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4114,(R Z7755 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4498 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u91 91),(R Z5525 u93 93),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2016 71),Z6628,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3325,(R Z7218 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z318 71),Z4945,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5694 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2280 106),Z6795,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3575,(R Z7409 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z548 12),Z5244,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z6008,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R Z2586 u54 54),Z6894,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3806,(R Z7601 u31 31),Z3806,Z3806⟩⟩,⟨⟨(R u12 Z770 12),Z5395,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1821,Z6324,Z1821,Z1821⟩,⟨Z2857,Z7054,Z2857,Z2857⟩,⟨Z4248,(R (R Z7785 u31 31) u116 116),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4624,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5570 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2072 104),Z6720,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3382,(R Z7246 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),Z4988,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),Z5817,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2345 u110 110),Z6823,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3620,(R Z7457 u31 31),Z3620,Z3620⟩⟩,⟨⟨Z621,Z5296,Z621,Z621⟩,⟨(R u1 Z1663 1),(R Z6068 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u59 59),(R Z6922 u28 28),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3859,(R Z7645 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5419 u91 91) u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1853,Z6404,Z1853,Z1853⟩,⟨(R u104 Z2920 104),Z7076,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨Z4296,Z7829,Z4296,Z4296⟩⟩⟩,⟨⟨⟨Z194,Z4668,Z194,Z194⟩,⟨Z1079,Z5626,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3458,Z7269,Z3458,Z3458⟩⟩,⟨⟨Z387,Z5045,Z387,Z387⟩,⟨Z1288,(R Z5843 u117 117),Z1288,Z1288⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6848 u31 31),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3675,(R Z7492 u31 31),Z3675,Z3675⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5323 u91 91) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1724,(R Z6193 u28 28),Z1724,Z1724⟩,⟨Z2671,Z6975,Z2671,Z2671⟩,⟨Z3882,(R (R Z7733 u28 28) u31 31),Z3882,Z3882⟩⟩,⟨⟨(R u65 Z854 65),(R Z5448 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z6472,Z1919,Z1919⟩,⟨(R u121 Z2962 121),(R Z7142 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R Z5497 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1975 u110 110),(R Z6568 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),Z7196,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z293,(R Z4716 u117 117),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z5659 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u43 Z2215 43) u59 59),(R Z6777 u116 116),(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,⟨Z3547,(R Z7311 u31 31),Z3547,Z3547⟩⟩,⟨⟨Z483,(R Z5219 u91 91),Z483,Z483⟩,⟨(R u84 Z1438 84),Z5960,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2541 121),Z6880,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3778,Z7577,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z739 71),Z5357,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u43 Z1773 43),Z6281,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2815 126),Z7038,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4200 u93 93),(R (R Z7764 u28 28) u116 116),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4508,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),(R Z5530 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2022 71),Z6652,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3335,Z7226,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z322 71),(R Z4955 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5699,Z1182,Z1182⟩,⟨Z2295,Z6806,Z2295,Z2295⟩,⟨Z3589,Z7433,Z3589,Z3589⟩⟩,⟨⟨(R u12 Z555 12),Z5255,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6028,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6899 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3826,Z7612,Z3826,Z3826⟩⟩,⟨⟨(R u12 Z775 12),Z5400,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1828,Z6340,Z1828,Z1828⟩,⟨(R Z2874 u117 117),(R Z7059 u31 31),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4266,(R (R Z7794 u31 31) u116 116),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5579 u93 93),Z1032,Z1032⟩,⟨(R u104 Z2076 104),Z6732,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3388,(R Z7251 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),Z5000,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z5821,Z1223,Z1223⟩,⟨(R u43 Z2402 43),(R Z6830 u31 31),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3645,Z7461,Z3645,Z3645⟩⟩,⟨⟨Z632,Z5304,Z632,Z632⟩,⟨(R u1 Z1678 1),Z6089,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2656,(R Z6936 u28 28),Z2656,Z2656⟩,⟨Z3864,(R Z7654 u31 31),Z3864,Z3864⟩⟩,⟨⟨Z811,(R (R Z5428 u91 91) u93 93),Z811,Z811⟩,⟨(R u104 Z1862 104),Z6420,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2945 57),Z7084,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4303,(R Z7842 u116 116),Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5630,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u106 Z2177 106),(R Z6755 u31 31),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3472,(R Z7276 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z418 65),(R Z5052 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5848 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6853 u31 31),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3718,Z7508,Z3718,Z3718⟩⟩,⟨⟨Z683,(R Z5332 u93 93),Z683,Z683⟩,⟨(R u106 Z1743 106),Z6208,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2678,(R Z6983 u31 31),Z2678,Z2678⟩,⟨Z3886,(R (R Z7738 u28 28) u31 31),Z3886,Z3886⟩⟩,⟨⟨Z873,(R Z5452 u91 91),Z873,Z873⟩,⟨Z1924,(R Z6496 u28 28),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7155,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4360 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32342 ok32342)
