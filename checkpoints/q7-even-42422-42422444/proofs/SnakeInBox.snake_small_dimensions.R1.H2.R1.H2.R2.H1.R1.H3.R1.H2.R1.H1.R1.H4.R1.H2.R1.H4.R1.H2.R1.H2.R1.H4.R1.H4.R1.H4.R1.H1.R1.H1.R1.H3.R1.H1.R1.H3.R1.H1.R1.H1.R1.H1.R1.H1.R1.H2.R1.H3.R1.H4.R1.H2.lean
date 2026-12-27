import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s16505 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1130496975025029142) (lf 286725) (lf 286725)) (lf 26941055131661) (lf 14698569931) (lf 7084387477402337886232)) (node (node (lf 81605370723245044590002182) (lf 1130514569895690302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 3557064724) (lf 7449960527) (lf 7822230229749414133804)) (node (node (lf 10256524826167014998022) (lf 7305703363693911605260) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 15235375299) (lf 3211535) (lf 1080962874132480052)) (node (node (lf 864779649745649808) (lf 8191210146121038413866) (lf 864779649745649808) (lf 864779649745649808)) (lf 7449731147) (lf 981883680853491719) (lf 126450951569480))) (node (node (node (lf 1597603) (lf 1130512368859136032) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 15369789635) (lf 8486367048604578218008)) (node (node (lf 2214731785) (lf 5534653800828964536328) (lf 2214731785) (lf 2214731785)) (lf 12953526425) (lf 16175194289) (lf 8043699245025388494892)) (node (node (lf 12550660253) (lf 828750302298767380) (lf 12550660253) (lf 12550660253)) (lf 954875284410613892) (lf 3227943) (lf 8855464078357723643962)) (node (node (lf 55528894341157) (lf 972881980096708670) (lf 55528894341157) (lf 55528894341157)) (lf 131955221430416) (lf 105560230330375) (lf 119853881753690))) (node (node (node (lf 13221666949) (lf 1130500274633703462) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 61029942616135) (lf 981868288093667352)) (node (node (lf 10134659219) (lf 7231844327605877866504) (lf 10134659219) (lf 10134659219)) (lf 516155) (lf 2097368) (lf 837768493180338228)) (node (node (lf 10805813389) (lf 7010528442413815775254) (lf 10805813389) (lf 10805813389)) (lf 57730333745223) (lf 3342687) (lf 8043735284817523802176)) (node (lf 10847144907794593103878) (lf 396363501956268052) (lf 7114326027) (lf 1130491476527284232))) (node (node (node (lf 684626317392527492) (lf 1130534359763107882) (lf 684626317392527492) (lf 684626317392527492)) (lf 132504104607917) (lf 60480320979018) (lf 837755299040804892)) (node (node (lf 99516339626131) (lf 7453376393276635529224) (lf 99516339626131) (lf 99516339626131)) (lf 141300197695649) (lf 2105537) (lf 1080962874132201524)) (node (node (lf 1564831) (lf 855771897110446112) (lf 1564831) (lf 1564831)) (lf 119860593524939) (lf 810733698323546123) (lf 8855464081656258527296)) (node (lf 101166882275464) (lf 1777753) (lf 6862963498122637312024) (lf 138001058463756)))) (node (node (node (node (lf 548875) (lf 1130511268676403222) (lf 548875) (lf 548875)) (lf 26391299309580) (lf 6510338127) (lf 8043618169236979400728)) (node (node (lf 1695889) (lf 1130512371275055172) (lf 1695889) (lf 1695889)) (lf 101167217918100) (lf 131957436235950) (lf 7084387488397454164012)) (node (node (lf 13745439023113) (lf 7305793435686459179020) (lf 13745439023113) (lf 13745439023113)) (lf 46734412161093) (lf 3326223) (lf 864793389479493690)) (node (node (lf 2885984291) (lf 891809490222497840) (lf 2885984291) (lf 2885984291)) (lf 1695947) (lf 1026922976333217803) (lf 981896875395989580))) (node (node (node (lf 2483101701) (lf 1130534359092019232) (lf 2483101701) (lf 2483101701)) (lf 4228243499) (lf 1876069) (lf 981868287690866712)) (node (node (lf 11879456909) (lf 7231790284410349322248) (lf 11879456909) (lf 11879456909)) (lf 34088820293674) (lf 811091) (lf 8412697176895033917484)) (node (node (lf 14698373277) (lf 747678908983590932) (lf 14698373277) (lf 14698373277)) (lf 1630279) (lf 3244331) (lf 918839882200711232)) (node (node (lf 125905692565667) (lf 8781541999571487998020) (lf 125905692565667) (lf 125905692565667)) (lf 5704933443) (lf 125353386082376) (lf 8855473103149164445786))) (node (node (node (lf 188423) (lf 1130514568285077542) (lf 188423) (lf 188423)) (lf 35737416605713) (lf 131407143297191) (lf 1026904284635856920)) (node (node (lf 1237139) (lf 7305658325498614562824) (lf 1237139) (lf 1237139)) (lf 105565935583390) (lf 17181638840) (lf 8043645206227906461748)) (node (node (lf 1302559) (lf 882787997316579350) (lf 1302559) (lf 1302559)) (lf 57729259970569) (lf 3219847) (lf 954868681233039424)) (node (lf 11879637157) (lf 119311307415701) (lf 1080989262411497483) (lf 138001058430984))) (node (node (node (lf 42334217805837) (lf 1130512369932877872) (lf 42334217805837) (lf 42334217805837)) (lf 434227) (lf 16175177957) (lf 864776896805077020)) (node (node (lf 99516339658901) (lf 1071931485487693832) (lf 99516339658901) (lf 99516339658901)) (lf 1153027619828400288) (lf 3252619) (lf 8855355988668131672116)) (node (node (lf 14966841503) (lf 1071944679627227168) (lf 14966841503) (lf 14966841503)) (lf 5167988748) (lf 981870486713761803) (lf 112156629106760)) (node (lf 58827831877675) (lf 53332287234073) (lf 774702705234247704) (lf 137998105378828)))) (node (node (node (node (lf 1204357) (lf 137998776467478) (lf 1204357) (lf 1204357)) (lf 97318390243469) (lf 6510329944) (lf 837753100688637976)) (node (node (lf 1433759) (lf 1130525565549002822) (lf 1433759) (lf 1433759)) (lf 4161159206) (lf 131407076245678) (lf 7822284272944942678060)) (node (node (lf 101715094462613) (lf 8781541968785162420236) (lf 101715094462613) (lf 101715094462613)) (lf 117111747289283) (lf 3227927) (lf 102261024423994)) (node (node (lf 12013838499) (lf 891820490707484740) (lf 12013838499) (lf 12013838499)) (lf 13893198023) (lf 1080966172666970123) (lf 981901274113589332))) (node (node (node (lf 2483200005) (lf 1130507971080994852) (lf 2483200005) (lf 2483200005)) (lf 11879702699) (lf 55531914428452) (lf 1080947480969412632)) (node (node (lf 1187977) (lf 5903633718300100444168) (lf 1187977) (lf 1187977)) (lf 12819325099) (lf 2056419) (lf 94565114314796)) (node (node (lf 119859250954386) (lf 101165002719252) (lf 119859250954386) (lf 119859250954386)) (lf 12027736542807803314182) (lf 3350935) (lf 1026926274868215872)) (node (node (lf 15369347237) (lf 1071965570348154950) (lf 15369347237) (lf 15369347237)) (lf 14295916691) (lf 112157300195339) (lf 131948912394336))) (node (node (node (lf 1237127) (lf 1130500274902138922) (lf 1237127) (lf 1237127)) (lf 11215908654132681342992) (lf 130857387475110) (lf 8855473066865280729112)) (node (node (lf 29139004465171) (lf 7231916385199915925512) (lf 29139004465171) (lf 29139004465171)) (lf 1581121) (lf 2056429) (lf 864790091615698996)) (node (node (lf 4228112407) (lf 1071939182069088278) (lf 4228112407) (lf 4228112407)) (lf 58829979623499) (lf 864774695634010119) (lf 8486484164185122619456)) (node (lf 11879637129) (lf 118761551593620) (lf 6641530511643681980440) (lf 1130525561388253192))) (node (node (node (lf 112711552868493) (lf 1130534360165761072) (lf 112711552868493) (lf 112711552868493)) (lf 12550840499) (lf 15906676909) (lf 8412670146501176623132)) (node (node (lf 117110136348821) (lf 675616916899020812) (lf 117110136348821) (lf 117110136348821)) (lf 5033746499) (lf 3178761) (lf 8855392017465150701620)) (node (node (lf 53328528777241) (lf 1071957877524906022) (lf 53328528777241) (lf 53328528777241)) (lf 13758980237) (lf 85769020735499) (lf 1026937269984591944)) (node (lf 102816082665643) (lf 14564368537) (lf 7527082313574408159256) (lf 1130494775867523092)))) (node (node (node (node (lf 1335431) (lf 1130496975696117792) (lf 1335431) (lf 1335431)) (lf 1062944631225090188) (lf 6913040483) (lf 7822284261949826400280)) (node (node (lf 1187857) (lf 138002266128458) (lf 1187857) (lf 1187857)) (lf 1515701) (lf 62129789796400) (lf 8855301941074556616748)) (node (node (lf 101715631349897) (lf 6124994653782087483412) (lf 101715631349897) (lf 101715631349897)) (lf 117111747289221) (lf 3211553) (lf 1035930175722487866)) (node (node (lf 15235113123) (lf 130854232637544) (lf 15235113123) (lf 15235113123)) (lf 16040714439) (lf 954868679756480523) (lf 1035944469642133588))) (node (node (node (lf 11074084997) (lf 1130525563267301412) (lf 11074084997) (lf 11074084997)) (lf 11745452199) (lf 125909249589412) (lf 954846690329395224)) (node (node (lf 1204243) (lf 7305586267904576503816) (lf 1204243) (lf 1204243)) (lf 4362592315) (lf 1859763) (lf 8855473077860397006892)) (node (node (lf 17594132365324) (lf 7305631311597431685142) (lf 17594132365324) (lf 17594132365324)) (lf 15503843527) (lf 3260743) (lf 8043699256020504772672)) (node (lf 125905692565637) (lf 14698569923) (lf 1035947767908483083) (lf 1080990361923174502))) (node (node (node (lf 9739988966106397196292) (lf 1130512369530224682) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12953460911) (lf 62129454243913) (lf 8043591149838238384156)) (node (node (lf 46732801155093) (lf 101164197412872) (lf 46732801155093) (lf 46732801155093)) (lf 4362469408) (lf 901214) (lf 98962489540660)) (node (node (lf 10805829783) (lf 7305676353091263610912) (lf 10805829783) (lf 10805829783)) (lf 113813212455107) (lf 83569326358539) (lf 1035933474257371200)) (node (lf 12416589961) (lf 122060287918230) (lf 8412417942723020161048) (lf 1130493675819008012))) (node (node (node (lf 774704907479523460) (lf 138003608961118) (lf 774704907479523460) (lf 774704907479523460)) (lf 12550824083) (lf 7584211051) (lf 1026906483659112476)) (node (node (lf 7822230220957885309074) (lf 7010528436916257636364) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 15235326147) (lf 3178765) (lf 1026919677798645812)) (node (node (lf 53330676293657) (lf 891803992664358950) (lf 53330676293657) (lf 53330676293657)) (lf 1062962225558880396) (lf 94565113888779) (lf 1035947767908483144)) (node (lf 102266125508770) (lf 6308978770) (lf 8412526029114077249560) (lf 1130534358286712852))))) (node (node (node (node (node (lf 548869) (lf 1130500273559961622) (lf 548869) (lf 548869)) (lf 24741897609229) (lf 1126021967331868874) (lf 837753098406936600)) (node (node (lf 1187975) (lf 1130525565012131902) (lf 1187975) (lf 1187975)) (lf 99517816152213) (lf 7449927759) (lf 8043591158634331406380)) (node (node (lf 711652314142883974) (lf 891813890684928012) (lf 711652314142883974) (lf 711652314142883974)) (lf 8338874188302428700867) (lf 3244303) (lf 864793387868880954)) (node (node (lf 864779649745617040) (lf 7453340386469849055280) (lf 864779649745617040) (lf 864779649745617040)) (lf 6375989319) (lf 1026919677798285323) (lf 1080990361923141704))) (node (node (node (lf 873787397950718084) (lf 1130514567882424352) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 15369789603) (lf 864774698452910104)) (node (node (lf 3288473609) (lf 7305541231908302716936) (lf 3288473609) (lf 3288473609)) (lf 1515673) (lf 16175177905) (lf 918828888426643500)) (node (node (lf 14698143901) (lf 7010483405318030360596) (lf 14698143901) (lf 14698143901)) (lf 1026932878448541828) (lf 3309863) (lf 1035930175990972474)) (node (node (lf 11611185315) (lf 7453376426261984362564) (lf 11611185315) (lf 11611185315)) (lf 16107815056) (lf 105560230330379) (lf 1080983764853325914))) (node (node (node (lf 13221798021) (lf 138001058676774) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 61029942616103) (lf 8412697165899917639704)) (node (node (lf 1220755) (lf 7305631303900850290696) (lf 1220755) (lf 1220755)) (lf 516143) (lf 2097336) (lf 864790089333997620)) (node (node (lf 10537312397) (lf 891813891356016662) (lf 10537312397) (lf 10537312397)) (lf 48933166964745) (lf 3285391) (lf 954868680561950784)) (node (lf 15503515811) (lf 46734747664404) (lf 131948912312331) (lf 1130493675550572552))) (node (node (node (lf 106507) (lf 138001058758704) (lf 106507) (lf 106507)) (lf 12953460881) (lf 60480320978986) (lf 864776895194464284)) (node (node (lf 117108525670547) (lf 7969885227341442498568) (lf 117108525670547) (lf 117108525670547)) (lf 1153027620231119024) (lf 17248952513) (lf 7822338320538517733428)) (node (node (lf 1826975) (lf 7305793446681575456800) (lf 1826975) (lf 1826975)) (lf 119860593516738) (lf 837755296490422283) (lf 1035933474525855808)) (node (lf 101166882259080) (lf 53332287332425) (lf 7084324427007554584600) (lf 1130507969470382092)))) (node (node (node (node (lf 548899) (lf 1130512368188047382) (lf 548899) (lf 548899)) (lf 24741830492172) (lf 12913153249393756454942) (lf 837753100017549336)) (node (node (lf 1302663) (lf 1130525565414785092) (lf 1302663) (lf 1302663)) (lf 99517749035156) (lf 1080995317645164718) (lf 837764095133827116)) (node (node (lf 18143619768329) (lf 7453376395475658784780) (lf 18143619768329) (lf 18143619768329)) (lf 55530505183301) (lf 3195157) (lf 8412580091001303466042)) (node (node (lf 2886000675) (lf 891817192172601406) (lf 2886000675) (lf 2886000675)) (lf 1695943) (lf 102261695397895) (lf 1026932871938179148))) (node (node (node (lf 4630585349) (lf 1130496975964553252) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 57731139018789) (lf 1026904284635660312)) (node (node (lf 1187981) (lf 7305577260705321746440) (lf 1187981) (lf 1187981)) (lf 4161232946) (lf 811059) (lf 981879283881033772)) (node (node (lf 102265185861778) (lf 7010528441314304147476) (lf 102265185861778) (lf 102265185861778)) (lf 56630151028807) (lf 3178801) (lf 954868679756546112)) (node (node (lf 125906229436579) (lf 1071964470836527172) (lf 125906229436579) (lf 125906229436579)) (lf 1745107) (lf 126452897726536) (lf 1080983764853407834))) (node (node (node (lf 319495) (lf 1130525563401519142) (lf 319495) (lf 319495)) (lf 62126769446957) (lf 130857387704518) (lf 83569998037016)) (node (node (lf 1466515) (lf 747672311913824264) (lf 1466515) (lf 1466515)) (lf 864796144299262110) (lf 2056411) (lf 864790090944610356)) (node (node (lf 2214846487) (lf 7969885235038023893014) (lf 2214846487) (lf 2214846487)) (lf 57730333745161) (lf 83571943604235) (lf 8855392024062220468288)) (node (lf 12416508069) (lf 118761551708356) (lf 126450951569419) (lf 1130507969201946632))) (node (node (node (lf 80999653353768227677749252) (lf 1130514568956166192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 3959857203) (lf 16175177933) (lf 8412580074508629049372)) (node (node (lf 117108525703317) (lf 666609717644263436) (lf 117108525703317) (lf 117108525703317)) (lf 1597507) (lf 3260675) (lf 954862083492184116)) (node (node (lf 1318945) (lf 855785095410728998) (lf 1318945) (lf 1318945)) (lf 42336164282380) (lf 85768349646859) (lf 112157300195400)) (node (lf 90067113590792198824411146) (lf 1777877) (lf 6862999526919656341528) (lf 1130534357749841932)))) (node (node (node (node (lf 1335429) (lf 1130534358420930582) (lf 1335429) (lf 1335429)) (lf 792728653582860428) (lf 53332622901280) (lf 8855274908481676066840)) (node (node (lf 1695903) (lf 138001997692998) (lf 1695903) (lf 1695903)) (lf 4161159190) (lf 1974385) (lf 8043645201829859950636)) (node (node (lf 101715631349911) (lf 8191264172823892541452) (lf 101715631349911) (lf 101715631349911)) (lf 125907840311491) (lf 3277079) (lf 1026922976333332538)) (node (node (lf 15235063971) (lf 107764488405060) (lf 15235063971) (lf 15235063971)) (lf 14966972619) (lf 105557948628999) (lf 1026937269984690260))) (node (node (node (lf 4630683653) (lf 1130511269615927332) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 57181383196708) (lf 7822338305145354944536)) (node (node (lf 11879587985) (lf 6124994647185017716744) (lf 11879587985) (lf 11879587985)) (lf 12550824107) (lf 2056403) (lf 1080958476085887020)) (node (node (lf 119859250970770) (lf 909808495569223700) (lf 119859250970770) (lf 119859250970770)) (lf 12027736546106338197510) (lf 3162439) (lf 1035933474257174592)) (node (lf 12148056197) (lf 1794259) (lf 1080976068271767563) (lf 1035953265735155812))) (node (node (node (lf 1368199) (lf 138001058709546) (lf 1368199) (lf 1368199)) (lf 11216124826914795126800) (lf 1071983720075411622) (lf 1080947480969691160)) (node (node (lf 46732801122323) (lf 7305703361494888349704) (lf 46732801122323) (lf 46732801122323)) (lf 35738356162593) (lf 2105581) (lf 8855301945472603127860)) (node (node (lf 6375596055) (lf 7305649331493499338784) (lf 6375596055) (lf 6375596055)) (lf 58829174300739) (lf 864774695634010123) (lf 981890278997311552)) (node (lf 12416508041) (lf 14564352199) (lf 6862891440528599253016) (lf 137997836943368))) (node (node (node (lf 112710479093893) (lf 138001461477438) (lf 112710479093893) (lf 112710479093893)) (lf 12148170915) (lf 15906480301) (lf 8855392004271011168284)) (node (node (lf 117110136283269) (lf 7305631306099873546252) (lf 117110136283269) (lf 117110136283269)) (lf 13356277955) (lf 3211529) (lf 981883681256456244)) (node (node (lf 53330676293661) (lf 7305793449980110340134) (lf 53330676293661) (lf 53330676293661)) (lf 112713566560397) (lf 1080949679992307723) (lf 1035944469373550664)) (node (lf 102815948431523) (lf 1794139) (lf 7822230218754297856024) (lf 1130496974890811412)))) (node (node (node (node (lf 1597575) (lf 1130500274231050272) (lf 1597575) (lf 1597575)) (lf 1062946280693858444) (lf 7181475939) (lf 8043645190834743672856)) (node (node (lf 1140957193) (lf 1130534361910591562) (lf 1140957193) (lf 1140957193)) (lf 12416622745) (lf 7584202800) (lf 981879282807144492)) (node (node (lf 119307817394313) (lf 828744804740546580) (lf 119307817394313) (lf 119307817394313)) (lf 125907840311429) (lf 3244321) (lf 102261695709242)) (node (node (lf 1351717) (lf 882809987549134910) (lf 1351717) (lf 1351717)) (lf 16040845519) (lf 981890277923356683) (lf 8855473099850629562452))) (node (node (node (lf 13221568645) (lf 137999715991588) (lf 13221568645) (lf 13221568645)) (lf 12819226795) (lf 1062975421309026468) (lf 8412670144302153367576)) (node (node (lf 1543675923) (lf 7969669054559328321544) (lf 1543675923) (lf 1543675923)) (lf 4362592315) (lf 1728691) (lf 1080958476085968940)) (node (node (lf 2147721228) (lf 720658410730946582) (lf 2147721228) (lf 2147721228)) (lf 1035941177349128326) (lf 3293511) (lf 8412634137495366893632)) (node (lf 125906229436549) (lf 1744981) (lf 1080983766396960858) (lf 1130480481410842632))) (node (node (node (lf 79791760533807327459983364) (lf 1130514568553513002) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12953460909) (lf 62129454227529) (lf 810733701276532764)) (node (node (lf 46732801187861) (lf 7305793433487435923464) (lf 46732801187861) (lf 46732801187861)) (lf 106115691389105) (lf 901182) (lf 1026919677798449204)) (node (node (lf 12819112095) (lf 7305703374689027883040) (lf 12819112095) (lf 12819112095)) (lf 120410282221763) (lf 1026904286984699928) (lf 105560230592576)) (node (lf 101166882275492) (lf 118761350283414) (lf 8486204919017992585240) (lf 1130494775330652172))) (node (node (node (lf 918828891648401540) (lf 16845832296) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482805) (lf 7584211047) (lf 1080949679992864796)) (node (node (lf 7822230218758660702340) (lf 7453250294686092181516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 13624729795) (lf 3195149) (lf 1035926877187604532)) (node (node (lf 87045020344130017658339344) (lf 7231979454286396899370) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1695823) (lf 864790088797028363) (lf 125351037239368)) (node (lf 102266259726498) (lf 6308978762) (lf 8486313005409049673752) (lf 1130491477466808342))))) (node (node (node (node (node (lf 286727) (lf 138001058545686) (lf 286727) (lf 286727)) (lf 26941055082509) (lf 1826911) (lf 7527109335172172431384)) (node (node (lf 1302673) (lf 138001460822078) (lf 1302673) (lf 1302673)) (lf 101716973625493) (lf 7449927727) (lf 810742497369554988)) (node (node (lf 1253401) (lf 909828289194442764) (lf 1253401) (lf 1253401)) (lf 1613893) (lf 3260687) (lf 7822284280641524072506)) (node (node (lf 864779649611399312) (lf 882802290967740464) (lf 864779649611399312) (lf 864779649611399312)) (lf 7449731143) (lf 98963160465419) (lf 131948912394312))) (node (node (node (lf 872488965) (lf 1130525562998865952) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 15504007363) (lf 8855301930079440338968)) (node (node (lf 3288604689) (lf 6124985639985762959368) (lf 3288604689) (lf 3288604689)) (lf 1531963) (lf 17248952497) (lf 954857685445673004)) (node (node (lf 12550643859) (lf 7305631310497920057364) (lf 12550643859) (lf 12550643859)) (lf 1026937276495052932) (lf 3162411) (lf 8855473085556978401338)) (node (node (lf 12148056227) (lf 7969885260326791331908) (lf 12148056227) (lf 12148056227)) (lf 16107798672) (lf 1080969471201902603) (lf 1026940568922259546))) (node (node (node (lf 1105927) (lf 1130507971215212582) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 57731273252903) (lf 981868288764755992)) (node (node (lf 12013707411) (lf 720650714149552136) (lf 12013707411) (lf 12013707411)) (lf 516127) (lf 17181638840) (lf 7527136372163099492404)) (node (node (lf 88521223348365) (lf 101165136936982) (lf 88521223348365) (lf 88521223348365)) (lf 57729259986953) (lf 3252619) (lf 8412670166292385923136)) (node (lf 15503581351) (lf 48384216432660) (lf 1035953265466703883) (lf 1130496974085505032))) (node (node (node (lf 352267) (lf 1130507971886301232) (lf 352267) (lf 352267)) (lf 16174817457) (lf 60480320782378) (lf 7822284264148849655836)) (node (node (lf 117110136283283) (lf 891787499989942280) (lf 117110136283283) (lf 117110136283283)) (lf 1153027620231119008) (lf 3187075) (lf 8043699249423435006004)) (node (node (lf 12819095703) (lf 882793494874718240) (lf 12819095703) (lf 12819095703)) (lf 1679437) (lf 864776894657298443) (lf 8855473088855513284672)) (node (lf 1400875) (lf 53332287332377) (lf 774702703623634968) (lf 1130512367516958732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130514567211335702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 97318390292621) (lf 122610177917086) (lf 8412553050711841521688)) (node (node (lf 1433735) (lf 1130534361507938372) (lf 1433735) (lf 1433735)) (lf 101167217803412) (lf 131957436039342) (lf 837764095804915756)) (node (node (lf 18143619751945) (lf 7969885229540465754124) (lf 18143619751945) (lf 18143619751945)) (lf 55531042054213) (lf 3162391) (lf 8486367067296275890234)) (node (node (lf 11208532131) (lf 104465953521726) (lf 11208532131) (lf 11208532131)) (lf 1827023) (lf 102263641948218) (lf 112157300359244))) (node (node (node (lf 1409392645) (lf 1130500274499485732) (lf 1409392645) (lf 1409392645)) (lf 7449468967) (lf 57181383442500) (lf 1035911484024619032)) (node (node (lf 10805715081) (lf 7453151213295266594824) (lf 10805715081) (lf 10805715081)) (lf 4161232938) (lf 679987) (lf 8855419034664868462636)) (node (node (lf 119857371906194) (lf 765693307493105684) (lf 119857371906194) (lf 119857371906194)) (lf 12027628456416746422278) (lf 3211569) (lf 981890277923422272)) (node (node (lf 12148121765) (lf 909835983359918150) (lf 12148121765) (lf 12148121765)) (lf 14698586323) (lf 131950455947336) (lf 125351439925344))) (node (node (node (lf 581639) (lf 137999850209318) (lf 581639) (lf 581639)) (lf 62125695672337) (lf 130857387704486) (lf 1080947480969609240)) (node (node (lf 1728659) (lf 8781397851398063046664) (lf 1728659) (lf 1728659)) (lf 105565935485086) (lf 2056379) (lf 8412580087702768582708)) (node (node (lf 4228128799) (lf 891795196571336726) (lf 4228128799) (lf 4228128799)) (lf 1663051) (lf 126452897726475) (lf 981890278326222912)) (node (lf 11208532105) (lf 118761551708308) (lf 1080990361923141643) (lf 1130512367248523272))) (node (node (node (lf 81000833945388945089052676) (lf 1130525564072607792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3557187603) (lf 16175177901) (lf 8855301932278463594524)) (node (node (lf 99516339626117) (lf 7305586270103599759372) (lf 99516339626117) (lf 99516339626117)) (lf 4765294659) (lf 3293443) (lf 8412670159695316156468)) (node (node (lf 35736342749209) (lf 891813892429758502) (lf 35736342749209) (lf 35736342749209)) (lf 5167939596) (lf 1026906483658555403) (lf 981901273039798344)) (node (lf 90068884478223274941366282) (lf 14564368537) (lf 7084360455804573614104) (lf 1130485979774369812)))) (node (node (node (node (lf 1597573) (lf 1130493677161185312) (lf 1597573) (lf 1597573)) (lf 1062946280693907620) (lf 6510280736) (lf 864774696171208728)) (node (node (lf 1695919) (lf 1130534361642156102) (lf 1695919) (lf 1695919)) (lf 3355754518) (lf 62129856913457) (lf 864785692898099244)) (node (node (lf 119307280490633) (lf 909804097522712588) (lf 119307280490633) (lf 119307280490633)) (lf 125908377182403) (lf 3293463) (lf 981886980462428218)) (node (node (lf 11476983971) (lf 108864000032838) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 105562176553024) (lf 116555346870356))) (node (node (node (lf 9463472261) (lf 1130512369127571492) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 129757741859012) (lf 918817893310365720)) (node (node (lf 1319057) (lf 828744803935240200) (lf 1319057) (lf 1319057)) (lf 1126004372998078634) (lf 2056371) (lf 8855464070661142249516)) (node (node (lf 1286173) (lf 1071938082557460500) (lf 1286173) (lf 1286173)) (lf 13893165251) (lf 3211591) (lf 105560230395968)) (node (lf 15369412773) (lf 1728707) (lf 119853210615815) (lf 8855473108646722584676))) (node (node (node (lf 1630343) (lf 1130507971483648042) (lf 1630343) (lf 1630343)) (lf 11216124835161333678096) (lf 62129454243941) (lf 7084360458003596869660)) (node (node (lf 29139004497941) (lf 882806691161735176) (lf 29139004497941) (lf 29139004497941)) (lf 4362584112) (lf 17181917420) (lf 954862082686779444)) (node (node (lf 6375858207) (lf 7305658338692754096160) (lf 6375858207) (lf 6375858207)) (lf 58829979639883) (lf 83571943997464) (lf 8855419045659984740416)) (node (lf 12416589989) (lf 14967054535) (lf 7084252369413516525592) (lf 1130534357481406472))) (node (node (node (lf 112711552835717) (lf 138001998348358) (lf 112711552835717) (lf 112711552835717)) (lf 12148170899) (lf 1957999) (lf 8412697168098940895260)) (node (node (lf 6641530511650192507012) (lf 7305658327697637818380) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 13624713411) (lf 3227913) (lf 981883681927544884)) (node (node (lf 35736342700049) (lf 882796793409601574) (lf 35736342700049) (lf 35736342700049)) (lf 15906480325) (lf 837764092583575563) (lf 1080980466318344264)) (node (lf 95669055742114) (lf 52232909905995) (lf 8043591147639215128600) (lf 1130507970007253012)))) (node (node (node (node (lf 1335443) (lf 138001058627616) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 7181492323) (lf 864774697781821464)) (node (node (lf 2214731789) (lf 138003608305758) (lf 2214731789) (lf 2214731789)) (lf 12953526425) (lf 7584153648) (lf 94564443029548)) (node (node (lf 119309428072601) (lf 7305586274501646270484) (lf 119309428072601) (lf 119309428072601)) (lf 125908377182341) (lf 3162407) (lf 1080966172667281466)) (node (node (lf 29140078338083) (lf 7969885257028256448574) (lf 29140078338083) (lf 29140078338083)) (lf 16107815116) (lf 105559559241739) (lf 1080980466318524500))) (node (node (node (lf 11074117765) (lf 1130534359360454692) (lf 11074117765) (lf 11074117765)) (lf 16040452267) (lf 129757741613220) (lf 954846691000483864)) (node (node (lf 5570207763) (lf 675614717875765256) (lf 5570207763) (lf 5570207763)) (lf 4362592303) (lf 137454121795762) (lf 7084387492795500675124)) (node (node (lf 1946320908) (lf 7305658333195195957270) (lf 1946320908) (lf 1946320908)) (lf 57729259987013) (lf 3195211) (lf 918839884214009920)) (node (lf 8412526040113556504708) (lf 48384216547396) (lf 126452897726560) (lf 1130484879457419272))) (node (node (node (lf 9740205138888510980100) (lf 1130525563669954602) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686289) (lf 61030076604459) (lf 8412526031313100505116)) (node (node (lf 46732801122309) (lf 882780300735184904) (lf 46732801122309) (lf 46732801122309)) (lf 106115691389089) (lf 770110) (lf 1035926877187407924)) (node (node (lf 14966595743) (lf 891813892027105312) (lf 14966595743) (lf 14966595743)) (lf 981897982156300482) (lf 1035911486239457304) (lf 1080969471202164800)) (node (lf 96768164659336) (lf 122060287819926) (lf 8855139800492854706200) (lf 1130496974353940492))) (node (node (node (lf 385035) (lf 138004682702958) (lf 385035) (lf 385035)) (lf 3557179428) (lf 7584211023) (lf 7084360466799689891884)) (node (node (lf 7822230220957885309060) (lf 8191120057635816423436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 14161600707) (lf 3244301) (lf 98963160825908)) (node (node (lf 7084274890716363292816) (lf 7453340383171314171946) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 5302214727) (lf 98965106786356) (lf 126450683084872)) (node (lf 1417261) (lf 6107578442) (lf 810731502924365848) (lf 1130493676490096662))))) (node (node (node (node (node (lf 286731) (lf 1130507970141470742) (lf 286731) (lf 286731)) (lf 26391299309604) (lf 6510338139) (lf 7822257240352062128152)) (node (node (lf 1433745) (lf 1130534361105285182) (lf 1433745) (lf 1433745)) (lf 101167217918116) (lf 131957436235982) (lf 8412526040109193527340)) (node (node (lf 18143619768341) (lf 7453340366678639755276) (lf 18143619768341) (lf 18143619768341)) (lf 42336097181763) (lf 3293455) (lf 8043645209526441345082)) (node (node (lf 2617548835) (lf 7969885249331675054128) (lf 2617548835) (lf 2617548835)) (lf 7449862223) (lf 864793387331960843) (lf 954875277631717452))) (node (node (node (lf 1409359877) (lf 137999447556128) (lf 1409359877) (lf 1409359877)) (lf 3154468903) (lf 15504007331) (lf 918817891968155672)) (node (node (lf 9731940489) (lf 828743704423596040) (lf 9731940489) (lf 9731940489)) (lf 34638576115755) (lf 1153054011731837104) (lf 981879283209945132)) (node (node (lf 14698127507) (lf 720657311219318804) (lf 14698127507) (lf 14698127507)) (lf 1026937276964839556) (lf 3195179) (lf 1080966172667363386)) (node (node (lf 15369281699) (lf 891820485338775620) (lf 15369281699) (lf 15369281699)) (lf 6107603027) (lf 116557292929096) (lf 8855464095949909688410))) (node (node (node (lf 73735) (lf 1130512369261789222) (lf 73735) (lf 73735)) (lf 35737416622125) (lf 61029808136231) (lf 8855419023669752184856)) (node (node (lf 14161191059) (lf 7231871349203642138632) (lf 14161191059) (lf 14161191059)) (lf 105565935583406) (lf 1769656) (lf 7822284277342989189172)) (node (node (lf 87971467526284) (lf 7305793441184017317910) (lf 87971467526284) (lf 87971467526284)) (lf 48933166948361) (lf 3187075) (lf 8486457142587358347328)) (node (lf 1035923583015338118) (lf 117112149942421) (lf 125351439925259) (lf 1130500272620437512))) (node (node (node (lf 614411) (lf 1130511270421233712) (lf 614411) (lf 614411)) (lf 8855301943827497320592) (lf 58830449360938) (lf 8043645193033766928412)) (node (node (lf 86321931657349) (lf 8781541966586139164680) (lf 86321931657349) (lf 86321931657349)) (lf 1153027620231053472) (lf 3195139) (lf 918833286473154612)) (node (node (lf 14966579351) (lf 891800694129475616) (lf 14966579351) (lf 14966579351)) (lf 5167988804) (lf 918820090991050763) (lf 1080969471202246720)) (node (lf 58827026571307) (lf 48933972287513) (lf 8043555118842196099096) (lf 1130514566540247052)))) (node (node (node (node (lf 1106053) (lf 1130525562327777302) (lf 1106053) (lf 1106053)) (lf 95119232770189) (lf 53332690018337) (lf 8486340027006813945880)) (node (node (lf 1695879) (lf 1130514570432561222) (lf 1695879) (lf 1695879)) (lf 4228177943) (lf 1080995317645164718) (lf 864785691287486508)) (node (node (lf 48930482233365) (lf 891789699013197836) (lf 48930482233365) (lf 48930482233365)) (lf 55531042086981) (lf 3211543) (lf 864793390150582330)) (node (node (lf 11476967587) (lf 1071961177267748926) (lf 11476967587) (lf 11476967587)) (lf 1958095) (lf 102261695397899) (lf 981901273442500692))) (node (node (node (lf 2483134469) (lf 138001058660388) (lf 2483134469) (lf 2483134469)) (lf 7449600047) (lf 57181383442468) (lf 83569997840408)) (node (node (lf 11879456905) (lf 666607518621007880) (lf 11879456905) (lf 11879456905)) (lf 3959832618) (lf 6577340466) (lf 1026915279752134700)) (node (node (lf 119859250970780) (lf 792714905257377812) (lf 119859250970780) (lf 119859250970780)) (lf 98531217785703672605851654) (lf 3309873) (lf 105559559307328)) (node (node (lf 11611185285) (lf 972886378143219782) (lf 11611185285) (lf 11611185285)) (lf 14295916739) (lf 1026932871938015243) (lf 1080989262411497568))) (node (node (node (lf 1122439) (lf 1130534359494672422) (lf 1122439) (lf 1122439)) (lf 62126769446929) (lf 127008761233574) (lf 8855464059666025971736)) (node (node (lf 1220629) (lf 7305676339897124077576) (lf 1220629) (lf 1220629)) (lf 105015844126878) (lf 2105595) (lf 8486367063997741006900)) (node (node (lf 6375612447) (lf 972859989864153110) (lf 6375612447) (lf 6375612447)) (lf 58829174317131) (lf 837753097467133963) (lf 8412697187890150195264)) (node (lf 12416589991) (lf 117112082825364) (lf 131948912394251) (lf 1130514566271811592))) (node (node (node (lf 81000834017446539126980612) (lf 138000521297968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 483379) (lf 15906676941) (lf 1026906483658915868)) (node (node (lf 117108525670533) (lf 7453160222693544607756) (lf 117108525670533) (lf 117108525670533)) (lf 5033730115) (lf 3318163) (lf 954862084163272756)) (node (node (lf 35736342732825) (lf 101166210678822) (lf 35736342732825) (lf 35736342732825)) (lf 13758980293) (lf 1035913685262712860) (lf 116554675683400)) (node (lf 90068884532267569981440010) (lf 1777817) (lf 810731500642664472) (lf 1130493676355878932)))) (node (node (node (node (lf 1204359) (lf 1130494776672829472) (lf 1204359) (lf 1204359)) (lf 1062946280693907596) (lf 1859683) (lf 7527136356769936703512)) (node (node (lf 927837191354318982) (lf 1130525565817438282) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953526453) (lf 7584202856) (lf 864785693569187884)) (node (node (lf 119309428007061) (lf 8781559983183671934988) (lf 119309428007061) (lf 119309428007061)) (lf 125908377247941) (lf 3178785) (lf 1026922976333529146)) (node (node (lf 12013887651) (lf 1071965575314260038) (lf 12013887651) (lf 12013887651)) (lf 14966972615) (lf 918839882200645643) (lf 1080980466318442580))) (node (node (node (lf 10000343173) (lf 1130514568150859812) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 129757741858980) (lf 8043735262827291246616)) (node (node (lf 1450129) (lf 7231799291609604079624) (lf 1450129) (lf 1450129)) (lf 1564735) (lf 1859795) (lf 1035922479409578028)) (node (node (lf 18143888187405) (lf 828750302432985110) (lf 18143888187405) (lf 18143888187405)) (lf 15503777987) (lf 3227975) (lf 7822338327135587500096)) (node (lf 15369281669) (lf 1728659) (lf 119853210615819) (lf 1080989262411546724))) (node (node (node (lf 1122313) (lf 1130511270018580522) (lf 1122313) (lf 1122313)) (lf 11879702701) (lf 57731273498697) (lf 810733699665920028)) (node (node (lf 46731190542357) (lf 891813890416492552) (lf 46731190542357) (lf 46731190542357)) (lf 4362584096) (lf 7449862207) (lf 981883680853655604)) (node (node (lf 1319071) (lf 7010528447911373914144) (lf 1319071) (lf 1319071)) (lf 99739700883462732043010058) (lf 954846692946640920) (lf 1026926274868412480)) (node (lf 12416491657) (lf 122060287918278) (lf 7822122132363240767512) (lf 1130485979237498892))) (node (node (node (lf 112711552966797) (lf 138002266783818) (lf 112711552966797) (lf 112711552966797)) (lf 12550824099) (lf 62129856929895) (lf 8855419025868775440412)) (node (node (lf 7822122132367603810436) (lf 7453232280287582666764) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 14161584323) (lf 3293449) (lf 8855419039062914973748)) (node (node (lf 53328528744465) (lf 7969885243834116915238) (lf 53328528744465) (lf 53328528744465)) (lf 13758931085) (lf 94564442800139) (lf 1026940568519524424)) (node (lf 102266259734699) (lf 51683154083914) (lf 810731502253277208) (lf 1130514567077117972)))) (node (node (node (node (lf 1597587) (lf 1130507970812559392) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 15504023779) (lf 8412580072309605793816)) (node (node (lf 3288473613) (lf 1130534363252768862) (lf 3288473613) (lf 3288473613)) (lf 1581241) (lf 17248952559) (lf 94565114118188)) (node (node (lf 7969714099905612644488) (lf 675621314945531924) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1026937276964839618) (lf 3211559) (lf 1026922976736215098)) (node (node (lf 29140078338053) (lf 891817186803892286) (lf 29140078338053) (lf 29140078338053)) (lf 13826097296) (lf 1035933476472012864) (lf 1026940568519573594))) (node (node (node (lf 11074183301) (lf 1130496976098770982) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 1892455) (lf 8855392002071987912728)) (node (node (lf 5570224147) (lf 828750301493461000) (lf 5570224147) (lf 5570224147)) (lf 532543) (lf 17248755897) (lf 837768491569725492)) (node (node (lf 10805813397) (lf 747680008495218710) (lf 10805813397) (lf 10805813397)) (lf 40136939708425) (lf 3318163) (lf 8855355995265201438784)) (node (lf 6912598055) (lf 48384216547348) (lf 126450683084811) (lf 1130485978969063432))) (node (node (node (lf 9740205143287027277830) (lf 138000118644778) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 16174686381) (lf 58830516477995) (lf 8855247889082935050268)) (node (node (lf 83418980732527781374738436) (lf 8781532959386884407304) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106115288670369) (lf 2105585) (lf 98963160629300)) (node (node (lf 1302679) (lf 7305766425083811184672) (lf 1302679) (lf 1302679)) (lf 113263389532354) (lf 774704900767711243) (lf 1026926275271098432)) (node (lf 101166211170440) (lf 122059885166742) (lf 6641602569237720039448) (lf 1130500272888872972))) (node (node (node (lf 647179) (lf 1130512370872401982) (lf 647179) (lf 647179)) (lf 3557179412) (lf 7449960551) (lf 810742495758942252)) (node (node (lf 1237015) (lf 8781415867995595816972) (lf 1237015) (lf 1237015)) (lf 15235342531) (lf 3162383) (lf 1080962874132398132)) (node (node (lf 864779649745649816) (lf 7969849217236121141290) (lf 864779649745649816) (lf 864779649745649816)) (lf 6375989323) (lf 918833285130780683) (lf 131948912312392)) (node (lf 26941055131685) (lf 14967070931) (lf 8855247886883911794712) (lf 1130494776001740822))))))
set_option maxRecDepth 524288 in
private def p16505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c408580590002217c22181c093fb27f43f040999406026405280a3013e20643e287dd009e046451f4a5994ae1f844fd804b00560e04033817d044a13440fe8a1b14b208540eb885f0f8a125405189f30292052c4ff881894b313341074a5793f600ac505817d047e133452b820f1001295e22e8a548a5b14b41294a5589a2133c25884a7089a2044529c49508861ee23f0ca0b100a2894514809502b61f840a984cb081a21e23f0ca0b144a28a411d84cd058e0b440ad802b070205f44298a2713fe1f82528c11b07b11f660ff87d893f708fc4fd8842949f009c02c4a438996054c206884a93f708fc2668a4313f6205a521c02b047e05f450587ff00920e040338225099a02940a5808109fe1394295884d092a290a514c4cd145129364248447111d292e2a484fa93e727cc1294a49813e291e10887da948b111c22188929487284412a4a41858e0b4423d82548a3f0194025818b10ce07b428f85490a4d28fe01a8060947b133451c87b893af21243e788670146275a35bc6b708f21aea51dc4ff0a8e13e2518c095073d28be01a807889df133423c872280bb0094277805d038213c400584e50a660cba108c389042128061c08385111d13be28e852309ca13bc278853b000521be28180808007000c02e486d8a8a14da433c18b038108462658a0082fb28c410887c7014228bc40d4145828a05f2108c23f005621b40b082111462026443180351082214426884b103ae1134437882d086e0854221886700f528e60f4872490cf0ddc1b8886710d610ac22e87b2944b133c2668a2494670bc41994a3182c221b411f8841005628e45188a32842313341084a39899a019442882c9047628de00e81fa946728ac116804b099a020428184e90a420b3c11d8851031628ca51ac23b03f528be2668a2f058d28c651b8a2d93fe206a436c02b145608fc420822d009613342658a1b0fbe280c0318851146228d45168081059e0254502880302a610344364a37829628144014a35831608b4025850309d21484519c1c1088621ba518c4cd058e1f7c04e881b145f0b744314a2d80c605240ad8081013a206a515c4cb07020e1443589d910d11aee35c847f0d7528a60ad82ce944f0194100809f000914b62a4852c944b0ba41634a238a8a14423b2c76708fe1d92297c4ef0a5d000e001832e800b0894265825113ea14ac0028049009a1394400880b0a4a27640f6845d101908fe11f8a1294430584167482f905e07fc4294a1f8a8e14324f8c04900520284085883380b202044f884f08f8720cc3e1833f10690cae266819503f50b6e21f8332842308ec167402b805621c426682db058d00ae015832b09a213341228215041f08ec50f402b80560524510832b041e2184032821110e2087c0b4889f13da0594409804902b620a4052808109fe139429581fd04a21334508c2d1058d00ae015813513d127fe0a089e8805727fc0158a230fa900ae510832b041e2184508823f109e062c046821110e2087c03284cd058e0b440154a2383ae21f2510c1610656286c11a84cd05b60b2a50fc1fb003a1faa50dc4d1099a085c10d823b1435287610d8a1b831e07ea50cc5490a010cae195887c942f02940bd808113e2145a4f4c4cd099604ba195c9e90655285627284f100b127e6266815b05ba0b2a195c32b142527be0408503111b13a428881008fd70584164432b93de280c4308065099a021c048821d047e08d44278871031607fc100883d0fd600f403c8135058e0b4416e88290056075c3ea402b80560414086810b0ff2204c0608102805702944fc804b02f6145c28d84e509d213fc28e84f50102070402f8059087e0cac0158895138e2232285c5490a150b6e16d887c93df27bc505c161140928061b8836093df281c505889f102601240b08a0109960b445098095043a08d411d887110c201944f7815d1051284e0b08a11899a0b3a505c8130092058426689ed1416019c50382d1059e132c266812f1402025410e823510e227bc4fa8829013e05043f54a0f89de148a505c405099612cc5054a0d88361182505c89b141327641ef45078a4602042778506940f13341634a05899a132c4fb4a03899a08ec0fb4a0193f227fe414887d13fb13344fdc2dd058d27e60a484cd0996052c40989f7819204ca4fac25113e7020429589f18a8e13fa4f7c4cb014a094429584e509fe02044f6840d113d27b6265838306fe27ae44a89d9113527a6266808b011a0b3a164c4cd099604ca163c2c901220b1a4f3c4cd0486124404982ca898b0fac2624181816a06024f2c4df0985278e26f84c093c3064401143ed87560fac1f649df874e0fe214dc0e9053527760bc82d687db03c41e6429b84e20a6c14440eb87560fb407583cc874b138414f84c4873b0e7404483a493b70afc14849cb85f6272a4ecc39105f60d8a4ebc2530a3a151c29549d58a86144a4e9c271050d064e0478022832306440c984bc93a31384264411b815a013c08d8060939f030407b41858106022c0c0417f830a02140bf49cd871a0e8a4e5c39106b927261c683a3010a10324e3c38b138b0154179833a82bb05744e1c38d08192706027838b067526fe02780b100c126f60dd81ab004526ee1a883fc9373033409643b1875e0ec401149b7849612724dac26f05720aa24d9c1950472071a103c24b040d) (ReplayFast.packedGroup 6 0x8d416541eb80ca07aa0cac4cd032908e608687fa832b065411c81fa849314fc276421d8ca2024c0b1848d101e135c40941ef894212320f6c651100d0626083827e813f132c26681ef049213bc328825910ca201c024809f103e02940a581ed0122024c0b18883043a21540fd832b004221141b182211102019c1bf89f3092612340c48886843b0294032821f043a221c2468491092610fc4f9851f07062114224887e843b0e1c15741ed8ca20964403809f103e052c024886509961334099812f003a005c00f80c3028e087442a81ed05ca221c157837b07020d8c44042af843e019405282ae85cb12cc172839b07320f7a172c0ab012d07b64328855043e019405284cb012a0d8c44082e50482211428f818b087e07b42438527092614b2172c86510aa087c03280a505ca221a10ec651100e052c05280490996133435d81fb00ee025410e823d06c2221c440806705cb0e04157c9f303131254442409f84b21944403804910ca132c2668157026604bc4ff801d003e030c09a87e30fea018c04f802d00d613ec27c85490a8e1404292818903f6025410e823d06c6221c4408381010205740a9888283131f8c031886510aa087c0f6818b0312211441881cb10e5096626782bf04b20a7c171426b84d60aba12cc4cd04b1098e266868d05761a5a12cc2c10e1d09260f784ef04920b041318245110a0b5425881d509a210dc14f81cf0d2e1d7c12f82570ece115412c876284c70924160887284931334346825f04b6095c38782490fb2133439384b109a2073c0ea84370e3e0afc44284550e460966226844f07321232124c4cd02c20b2a0f7c4ef03de139426682490fc213342c684cb0e2a133c172825904c6055c04b871b080e0e3443c4249848a133412482df857e0b520f7c4e5099a13bc0f7886505be0afc38742df83fa1aec4288651100621943f484cf05ce055c16f828f039621020f7c7e9099a07bc124c29f0e1d07be3f482bf0492091c0fe86bb0ca213342c7858b100e21543da81ff0402211441887e30316075c28e81ef0f961fd429485210212151427a80588fd3133c26682e30fc31c3c3ecc2bf10e51ed60e581cf106207fc43246bb899a07e40fb801d01220b2216fc1e505be27fc0a287df040620b235bc15713fd0aae13782aa8ca3057c502451d8996133428e45218996133401280270fc61fd428ec0c3028604c2277ca130003090c11a800089cb09bc16082aa88a709ac155442b8962113c2484211871e025a02fc0490856087c4f9821111221f4402f889c885701243e2885f10b2017e085834500bd08461c1837f0f9a0844447400587060dfc002438581861faa1b9c7ef020e1ff214ec29d0486284a0b2c05102ca040a14ec245000108fe2a38524828b05143ec87dc8423132c4ec87e510160094107c10b00b10816265885b13b221620bec4cb06c21f941b2802500d905a6051809f0f7505161028201105502662a284f480f7012c5274005909227644234001899a0b1c000823f01322124015817d141601ec28e883f00ca132c4ec8847070a12c42298a490ffe05a426884cf099a0b4416e881702960014253884d03d21254220872480f7132c4ec8847070a1ffc2668a25058e056c51482d1012a08ec521883f144e291a000c4cb0002289451480950a42000404c88768003012c0b48099141600ac0be8225047e134426784b1053a01ec0eb84a7089a000440687cf1132125422186510216208c4fc823b10b628f44eb400183ae132c4ec8a4500021adc1088a1a80bb09ac13e400189962764522851d041e0894000849509de07a442f4001853a012c2e68651147a12043e288591002217c0008109068a20643f9805d02b627e416e87dd010e051203dc169013205f411f802b09a2133c25884a7089a01ec41b883b0a3a12542218215105628f435b407b8962134421b81dd053a219c272851d042a01ec24a847710be07fc35b407b8d7607fc10288590fba217c22380a7006a1ed403d842b06e6215a28ec4cd09961f82272c187009608942688a4d11321fa40e086b7092a147410a84e5047614ac5148253014a208a433c04f0996276444c87e9092a1aec50d80a7147d1fa60fe81ff1406216a274c0b50305083e051809f04221eea0b4c4cd058e13a404c8a0b02d2083a3f0c23b03f600841b18093059d05a62658169012a14820b4c4cb13b2133425982cf02d20f7a107c4cd041e216a274c09909d221dc2748a2514520254265852186c6007c3f544e980ca0264505817d047e00ac26884cf099612c416e84a7089a1f8452a8a530a42052c44c80a509d227641c288928fcb132c4ec836106e21f923f0c4cb109221344ec8495108e11043dc4765814a028c3e0409982fa08fc01589fb0fc2026422e8765014a281c16e85208ecb00ac04c845d14ae1f844fd838100ce05f4112823f09d205240a588670402148416e84d1099e12c4253844d0eca092c3dc844313fe1fa23b2c76308f61d92433c18b099a07b429284e50a562844128429d899a0a74163452189a2133c25884a7089a294c41344e980960894266808109fe140c27284e90a56148452088668133295c3f089fb009600ac1c0806702fa089452c8a03013227f440c814b0102140c274852100021f140eb885f1056110c0c381c08003012c0a580810a0613a429084ff09ca)) (q (ReplayFast.packedGroup 6 0x117427c838b111d1f6604a800309f207bc04a8003099613343288133003a1f5e0fd809f0f871c8c393845d0f6b21243b1c28f10191c9e409828f109d1c8e28f883e8e3f0544409880d0e2b117440042eb8ca20baa059c9e90266005c06180b3012d1c3e013810900b102ce05480b3028d07be1c781ee8d6f000c26584cd10aa1a3651b813282ab05440aa8651101d16360ae82e7041f0afc107458b8996133c015889f02ba0b9c414853f85a6083a29eca2b10e114e615f89f48a6f0e3c1c588948a670e2c42c452d8a9214f2295c4cb0a5110ae194842a8a53057440f452789960d8a292c393081901fe120807e89df011c277422b844608ac420451f851e20020f7c23703dd13e62658389016e13e41b1402b8056221a28dc38906c51466012806e8a13026429445078146026c3ef44f98036025a27ac0ab043513be21f821c871b08f40fd43318a120202197c4cb13d50cb608481008453011c085810083cf08a40f342eb86520b9625983de85b7280444a837d11350af627f8080847301f41118854845f132c1bf83831102276443f421f843e08b41178844843f213c1158886843b141c0e0420f8996133416087068053011c0144205826a05ec446851a805300a402c417d899612cc03280671412216a0a4c047106501f6114821f10c9016e02385248007000c03e815702c605840a480930122022c02384cb00b6212c4418825032a0284085885d10f2019411481cb107200a44f8805909e2151c299817d112e27641b1889100420bac17a81c7111610fc19f833082fb024c048837d0702224444f807f8892124202dc00300fa055c0b081490126024402384cb099a016c1728845102e042c002805f00fe20fc35d81fb03fa0074010813106c604d4424806702fa152427d806b0fb60e3442082d3044627d20bec5010a32020415e817a80ff01f402f80050006055c40b810b02c221141728149008e0194114883280bf009401387db0a3a1fc2002c4cb0009016e00181570126024426584cd032a017c03f837f070e0e0c4f6820509221234224888f112620841b083630fca042c1b784a1003e0094444886902620d24100813500b5017e001815702c2011c10e85330a8e13c402f802902fa083c40f417d80be00a410e85330a8e13c40ca800302ae011c0be8819041f028410741e7845e21820bec21d0a6e151428181570292011c02b806504520cbc04080a10eca073c40d405f843a14dc2a2850302ae05840a4804700be072c16d8831102a0194114832c80bf087429b85450a0606540ab81610292214c02f8065065e20c202fc16100060654429821d0a72150c28985370a8a140c299854709e213e404f815702c619440a480930122022c02b818d038e072411c887700ce1174277848d0892124c197881f02fa219405081e700bd0cbe0238229103a0cb605080808473058c32884cb0966282210ec0930122022c02384cb043a08e4196818d0396071c43b843f13b20d8c43d887505d60d14197432d8126011c02b84cb106e27641b1883505d60bd43e1832c85b7065442981cb105508e60238161043a0b6c0ca8093099613d442d820506c608e442f42db8126024404584cb110227641b1887f00420bac16d81c689eb019410e800302ae05240498047099608a44f8882313b20d8c413882104730bac1a2832c843b0654001809f02ae05840a48067043a117442a8819045e214c0e589f110550876023821d047210fc51984ef089220d40e5887489df20f40e5887c8473024c048808b038e12440c6883c843b019c0ca800302ae05840a48093012208e42488067032a011c21f8a33089221fc410821d10b108e6443882910c2087611489f0800701f404f815702c605843288149008e1ffc3fd8807101e065405084ef10020194114808109fe140c2a3854509e214dc10e880d08ba000c409421d812602440458047099627641b1880b00420bac17a81c7101210fc19f832e8007024c04880470922112421f880b10220d14001407d80fa055c0b08651008e133c26687fb100e0284115823905ce13b4169821d04ab0b042c3421d8ca2055c3fd8161100e0b4c0b1880f09de0524048808109fe151c29582550926087211cc65102c6203c2778161100e08ac0ab87fb0142027c0a480930122011c26584cd09ea020427f854709f2147c3eb80250a4e08e43f680c3026204d4036806b06ca07f41b086bb101a200422e81ef1025149e328851f0fae00940b1880f09de0584403822b02ae1fec0508149008e024427a88328a4b285427f451f8ca2058c40784ef02c2201c11581570ff602840a48047012213d404084ff0a8e13c428e87ed004e043402c44f580ca018c400838d0fad13be265837f070620344ec880a80fb055c0b08091008e132c266828f0a42207c050810b00b213c427985470a9213fc28684fb02fa01f4110822710ca215435d838d03f607f43f1801d00d604d4098417d82c2055c40f810b0292011c0be87f5017604020bec16102ae207c05081631106052404980470996133428e80c30fc604c4031813501020dfc1c1817d110113b6432828f100508d626682351441139600680811432139a24ac095074505960608164871b133410681f6865728ec04042e58142026c40b86b70fb508e6084823880b7011c04d806b00b60abe04c84fc84b3) (ReplayFast.packedGroup 6 0x133c171820f06aa00ac0ca81cd00fa00bc03e8863103a054402480a505a620bc4fa402f80ce19443fd8803029a0b4c03f402b8ca20764002c0030ca2000400287cf110220340e9828f1091001626584cd000a013c0e981d70056055c056811902660044030402b8ca207dc0028067005e07b4422881f10ca2214418814b044202940c38031059202440498163110608bc10e843f088612440154031830e0884033809f003e02e406187f50062015c10e81c106a605a202bc43f088a270443f402f899e0b9c32881f7000a019c04f822b041e0d541a8814d02ba0244042817b02a208ac32881f7005e147403780a505a602044fa84ff03fa151c35d8a2f0a2e04d40aa402f83ce02cc01782d3028a27d2017c7df105a2144101802f00ad057632881f7045605340ae817b851e205a0b4c00d0492148a0aec4cb099a04cc06189e9026a0544115865103ee01bc05282d3010227d427f81fd0a8e1aec28b815582f6041c1b981ff0fe5053632887fb10061ff40a680a505a627d40fe81ff0d762002002c067013e194400084cf0f961f1c3df806b044601240a882e70eca1f0400282d30d7607f40aa89f480d7019c0ab89e9027e04d44ff86510002132c3e387bf02d21eec3de82230092054401681d100d613ec2a4850101020dfc0ae87d083a300040fe82010d761f1203fc195009a1684405807f08550016033865100021f1c3b287bf0f8201240a882d3000a1ef405d810703a2058c3e8837f13dd074600086510f7e012410289e8800b00043e287c709961344266851d01861eec10b82c90402098c34981630d12117c00287d08007000400181cf03a21f220f7c15d14a1076610f880480b700043e440038002000c266805b015e076435d823103f6097c00e82c901260e8a0ecc05b03b207bc43b8651013e10ac10fc28f108507de024804b0ffd016e04f8001099a1f3c0f787d508ba1f1411881fb003a0b240b1805a83cf029404e87de80ff0e6403f415586aa14fa0a4c03b137d047e02581c0816713442668a1d03ed01be276884080bf013c030405b89ae1f4202bc32b00dd000e00187ca800b0a9c1fa400383b221ca000c0050002133400182cf000b000c26584cd000a04cc00f8537000a07b426584cd000604cc06187f5021202cc27c8521013e019c02b8845032a215403e845d0056016c0a48153029614a4441405b86f60df403f887e80af00140f6805702a6052c295888280af02cc00281ed09961334001813301861fd408484f900f613c42a3850d0172011c0804005800a132c4ec8003099a12cc3288133003e0d8c1c983de800b027c002805f032a194438f800500be065426584cd000604cc06180b309f2194404f81e702aa011c02b832f101a1fdc42d80270212019402d84810101015e002805f032a132c26680030266030c05984f90ca2027c11c81e7008e015c26780670856087c04082db06fe0e041aa87f9113e04240ae83d505ce20a408f82d30c35087e04f81950856011c27f854709e2087c22e870f0fe5087e27f854709e2011c38787f880bf132c328805f0ca21ed4002821f0166027c17583290a7a0dfc1c083550b150ca635d84f90ca20ca4033804703fa14e2194c803051e2102175c6510a661c9a0aac0050166027c0aa81950ca213e438f81e7099613340018133018602e4328832905b6027c02382eb00ce020428185450a2210ac277845d065a1fe2277c047065a1fca215c71510250bae023885b101a1fdc032810913dd08e6435885108ba21c20aac005099613340018133003a194417584cd012a1f5a002c003099613341c7800500a609044f48133012e030c215400589961944002805f82a205340aa815d0ff50016059838f0ca2000c4f484f90996133409980170186141c11e80b90456011c0028239107e1ffc3f8884900ca042408085130a86141402f808084730e3c2658003047219442668133002e007c277833b0d6d13be1c784cb00060014059865113d213e42668133002e030c283823d0456147c032818b09de1d8c02fc0b3013e132c26783550b190016059838f0ca2000c4f484f90996133409980170186141c11e822b008e1c8c41f805f0ffe1fc4425806502120014419472381660e3c11c8651000627a427c84cb099a04cc00b80c30a0e08f400f822b0a3e1adc19d876303160194277837f051e203a283c0030a0d1ade147880a87eb0fd42574239871e000c26584cd13d204cc00b80c304720904283c097085702d4055814684730e3c3288507016613e4215823d04721ed2283c003099610340aa44f9800602840518a2d0a0d08e6178837d00ce08ac26584cd000604cc06180b90ca2011c04084ff0a02140c2a385490a8a13c42738511047213e43ff832d0fe113e626584cd000604cc06180b90ca2011c0c5800d004e0a3c3f64239899613340018133018619443f9880109f220fa03ec07d0472214227cc10900f502ce04f8003099613340f780b3005604cc00f84f908ba14de28d888089f302cc35b823110a902ce00184f90a6e08cc059453789f2000c26584cd0a6e0d8c00f81328a6f07bc27c809f0006194405982310f8514ce328809f08ba1c8a175c40d05d502ce26584cd016513e604f8003012a1f640ca853309f214da299c095011e07bc26584cd000604cc00e81c709620ca422544f98a66))) (q (q (ReplayFast.packedGroup 6 0x24005819482ef05a41c1808f010615241d1805300a2013c176833d115e22f408b832d02a6231446586ed00aa014c02784510e3e011411684470b7a15742a6804d10da05dc43742e580fe009402a804f0ec6235a142c05500a6113a0b4c40500aa01441724159916e0cf445e407f8a92009424080550d6e00043da406188d2148a02cc08f01060e8a012c7230a8e120403f80810f76151c2408159068a0564027806106ca0e0c047808300a60144494891f06ea0dbc1bb83a302a624cc475806705e2009404d8059009a0e0449a84a1125e08842a1832d124d016604d806700a624a40468045003214d44368a4b10de016411381fd03ea24b20acc04f00c20d941c1808f0116020c0298045002e22941ba836f06ee0e8c45682f1115e11140b485350a5a05641f9812d065a051a0a6c331029a102a03fc081080a006c00b800f079201fc08b832501f60a1421b87c180aa014425b83de8f7f11ec3dec2bf09b51eee2a38481009e015403e83750f6b12fc26a472789760f7a32ec08f011a006c29389f900050d1e1a389a50696269a1a3c3470e4d0e860d0828086eb023c04183750cba0e8203fc3c90ec90016002807e8ecb006c007832508de0c823b1c8d9067a2352393c349135d1c8e0478083073d167e0bc859e86f711d402a8053088211442ae817906f6167a38fc8e9067a237a38ac41f086d1c3e0aa84f0865b0cb431d4543808a150c0a588328ddb127c26a463b8116020c31d46b78d6e0d2419f89948d6f26441a289928d130154028893902122492338c1870329197600d800f08d611a4191463b823a060a2e6c3a707791436134850c8b9711c426a458d81b20f12240c05500a216341ee4081890202042c645c580aa01441d583da8903014404084808b7f1234228458d811e022c02a8051081a0ecc1ed40818b1a02022dcc107116916862d0810b021a246a2d0c921021224da2c6c08f011610342a384bf0996162e26a8549811e020c1d1846b073d02060408547811e020c26184df0745020602780810447023c04184bf0746088c1cf4545857e13722a1c05500a60144085810d12322474222891e8a83107c22741958442065229fc089010e12421ffc3ff026514f61da8301097914ee0b782d68a730e54180835e8a6f14dc29c85d901b219c229cc0d501b618ea29bc5f90cba035c3764431899a13521e0c30d078212a42184533861a14c620d842c8a570ecc08c839107bd14a614f85048a47107c21a452188ae147e20c842c8a3b11e4506451984ea039414543f7880e0fda28bc47300ee085a289c2bf05ad14460d6828c8a1b1074257450984de141e16082a88a0b1384261450388d21352280c0db04fd13fe13480d504fd13ee134827e885f106c21744f9874e0f9406c83be89df107c25e44ed84de0aa21fcc40707f113ae1f789d089cf11fc26d42a983d20aa20cbc197033212f21c0c38105e2111c02644c982c20ac409544b3883610c210ec043043912ae1d383be8947092c16a448180aa0f7211dc03f01f508ae224811a8303026c0128181073e04d411540978476025a232c0cb0265056e0ad809687eb01244f742018402062c0f5439187220fd21b6c06906d9117e23182b703ca02e2215c077028d100e20c842e87fb0a6414440fd835a0a1a07cc0fd002203e21fdc47909b50b9e2df806705ce0ccc2dc437d87d60df2173c4cb00ce01942e582e706aa1732173c4df05ce13521fac2fb02250f5626584d4875b137c26a420b80c601940d0820a864f12ac218431f863e0054193437f84d209f21bec3ad07990dee2718265094d0dce20284d8852709a415f829286af0eac1e6435588f211921a9c42108690cee21180228667101c1fd411f80ce047a174c4e304ca0ba2197c23b05950cb627184d4865705e420a41c188460702194c24b04110bf606d813c85f3019c031836885d7019c03282da84b7096c171413b80c605cc09d42e780ce019423485c50b960b6e20d8466823f0e9c1fe4007809614ec4368a0f10de001c08f415580ce0e040aa42d3922e111c48542bd871e122a15ac3b302310a9e239837884c70ffc4dc42498112021c246423982be0444081423585fe0bf425e422f8716044a0b3c167020508ae1b2806c8453129425184d4844711ac26a421f81ee03f40628286843b0744192400d93aa0032107c38b073d0816278803083ef0bcc19041ef81c206940114191832206f201cc03900bd07b6060810283cf090c16540998132011a0ecc4f1143e05720e9c509008d074617c82f70979071e26f84c8838310840114195809608720bec03700bd05ee202817c82d30dfc519415d829608a202cc0630a31011e0238058809b01341994101809204020acc06706ad01b6031806c82ab151c15e414d8a6215020a2c54902890036275800c828b139c006411b80a6071a08cc4cb0805044e02a833a8207014408140b9899a0ad2002c34d000902ce0888164815b00ec08d409f80a626ca040c0010fa101fe00087ce80fb00043e6407b80021f1a037c0010f8101ae00087be80c300043de405b80021f4a02bc05102b2044c081403588121362018c0a300f500be01a804f014e0182015c0b50745001611a8003800a21dc001800510e5000e3288003005601ac26584cd02ae04cc00884b303dd00ae00288730006001402d8067013e) (ReplayFast.packedGroup 6 0x5f620b846682f700042be4177883a17ea0b5c1710c3d05a606d83c482bb00042d3415988b614ca0aac1790ba1054e12e821a828b0efc09bc4ad04fd04be11e848c822f05cc20a410d836607ba084c30b0a4103fe058817c81bf03fc0bd40a388aa100a050c2410455027606482388137132c2668131003e04bc049836302c2000a00dc4cd011a022c00d84cb011e0d8c1678002813309c405c402d82c600b2041c3eb0b89020615084ea80ff058c131406d87120d7a035c06b05f2019c032806d08d211bc03cc5b106aa16ca036c06d0b5e11ac2e485c700df019c032835480db082c037847300d901be175857880db0bac2d8406b85f215fc237858505d6160a027c0c10022007c1ab8324809b08f42454047861e12ca019c47b08f21e02018c6db0ee2036c337402d819a0ffa014c6af061e1a92012c4270045005e06684010265002e0c6811a8013121c04a8488800f09a4257400180a2002c000800700120d0c1a2894e8013014402788bb068222f2003c051009e000403585470016001c0048025116100261a28051009e01ac012893a800f00040058007019e05ac0048345002e051c028804f00d6023c041805500a615241d184d5093e23c449f895108a204dc223856e802f0cfc1a28051002e2522004c007000201440278009114204dc0b5800b019e023c04181470a920e8c027805100a622cc035805509aa127c45e8451088a15ba004c0010016013c028801702b1000601680010902151c0128029000e00b4084854b00160d1419f80090176023c0418053074602044b2897502a60e0c050803307ea261411684a1135500b624080070a8e00c4083802d044500c600480290902020401884050f8100c602783eb050a155c2a4855d086a156c186845711b900b6027865d00dd00262408547097e02040b483eb0011009e0a5802680530a8c2a34027814a0fd200bc08f01060ddc1cf400f81760402005c055001600a435b800b000e014402a8029128604240078027011e022c041801706ea0e7c1d1836506ee240c04d804709e6292c0368135030a138c218812a8053002c02a802d009a00a44c3834b131100a6026800f000e002c0188055011e020c014839e806301fc084808f0116020c02a8053013201e41a58979006213cc525828f133e0b740c040798212023c045808300aa014c4bb807900620b742798a4b03010266487834b121901fe02a805112960d2c4a6404d801e0154027804c80fb092c16c407980aa014c028894b12ee0a3c4ce404583aa10da016c055009e01f4047808304520e8a014c377068d003e005800700aa00b44ae807912b6003c3918055013a259a007c05500a224e405d805312aa033c3448027008a006c00788f300c6026c03f809909fa01b41b281d512a600a40c384f3028a142c18380df12c60eec190409980aa23cc04d80cf0d12026203fc05511e6014449c805312aa033c3448027026a01fc147895e80ff005c045812b054a0154264895900fe080c0ea895280ff014c02a89550316089c04d81d303d501e6003805500a200b449c805312aa033c00586890116005c018822109e208fc147895f00fe04d403c88f3099204ac4ac82a5040101e6003800b005a015403f813500a224e4067868900a62554018828f09ee14bc11080a30106003c03c81fd05ae094204ec34906ee258a03fc05500a224e405d80cf0d12014c4aa803109e6142c52580a3004e037c1dd807f12c60d244b3407f80aa006c007832106ca0ddc03688f2806702ec0ec8030805b00b40a5800b000e014402a810d0142009c0478083073e0d944a68349128e011c1bb84f311da292c03f402d8016001c0478083073e15241d18033005a027204cc027013102761b2810d0142009c02a804f00fa011426a8229093e02741a4804709e213cc525807f12022444484822106de0554485409d821a009c487898900fe0abc018402d811e020c1d18549073e0ddc1b8810d0142009c02a804f00fa011426a8229093e00b4116809d0692268c3878046813b08b408680a100aa01144d6898902aa0812019c08f01060e7c0058055000e014c01988f506ee25cc1a489788067014402a8053127a02ec0478083073e0d94013807f09fa288c0ae402d93520d244d8400b809e015402888b9000e235c00588c3029602ec08381010a2a14bc287804f00aa230c0478083073e0e8c249809d022e00b401988a306ee236a08bc3651496013c02a8051117202ec02988c9008a01fc451837711b60dc40bb88e1119e0bbc08b41778106003c03c81fd00a6015402788c9041a234c11080a504a501fe09b807e813b0d94525804f00aa014445c88c30176014c46480cf011a011400c813508560274451837706e2236c470803305de045c0fa88ce822f01940c58144813b00b403fc09d00d9002e02a804f0016238c026c07d004b18ec170858a80170f8424040098eca1352003c08f0106015402780810902009403f83a30a920b9400388ab009e015403e832d1186239408b805311920024026849f11ce110c005404d809e015403e84d4801701540298451094e16f42ae84e30b3d002602a804f00fa129426a40078a92023c04183a300aa014c028804f070605a40bb88a9118e22dc46e8117065a054c22288c1000e234425084510e3e0dec2de4007888a08840528007009a)) (q (ReplayFast.packedGroup 6 0x137c34d832b067e179a059c129021a02cc09481d100fa043411382770316137c184833f04f10c261f584c084f313cc02381a104f109de35082f10dc9089e36487390ea6089c396410d83a20a6c13b810d07da101c1af8309081618f41a4862e861305e4203830886bf104c31983a706be189a209c1790613104c1f0845c85430d44101410d84ee01f4094829b021a0b84322410d85420432170c1790a2509de14d807d03a209dc1f682e10e7a1d241a4873485c30c241a882e106c60f841f289e30c490b86170872a86131cfc150c4df061109de09481d10e721d4c1f68741061e066425941d182520064266836903a209dc3b081950f4d09de0e88019025209dc0ca84890f4909de3af84f70e9d08d620384d883a313341b4812900fa062c11a80eb032a13341b481d0846b04a4266836900fa062c11a81950c4a1b4c3b38699034212cc182838909f21d2a11ac4cd06d204a403e818b080e1514266836907da04a403e818b03a3101c4ef874a83171ab43d5810d05e21bda086c5bb099a09c414c828705120fe408687a9046a14f41da81d1084a0c0a03ec07d080e15140c5407d831604a403e84890d55051606c814480fb01f40c58129091202ce17886f481330eac1f5838906ae038c04180ef062209dc0118121032e026405c80b3098d01f60c583ed02520a6c0ca807d0d5611e4190869a80fb0a8403e81790c8a056431442a18f2211e4190876c831704a40c5869309ee1a5a0c5c129095a121c203818b054113de20381868543061c368874903420e2439a8305054112b61f68129090e062c3a4847906421caa243c75308f20c84396445d8532131a1ddc3ef090d081e103845d0775121e15184c68333066c0cc43fd853e13121a3c32b0c850c9e13880f107f90c8622d849685cb106c231428b81b20e82113c30b096606840948692835706ac19383470e6906ae0d5872907c60c342e641f58c3606ee06c84fa83570d241a882030d1d066614c89d28327033c113409987b20f6c1cb840c803304a400c407381260e7a02cc3e70db1006617284cd0a52064c03983f700b20c4c00c80990dfa1b2c34284c90dfd0266294819300e613341fb805906260064172848701321a0437786f109921b1a04cc529032601cc26683f700b20c4c00c82e503161bd434186f709921b2200cc46f033202640b081250356006417141ab835607d20c9c1bb0a520b9414581930dcd0a2e0dd852905ca0a2c0c986e4851706ec29482e505160654362428b8a52064a0ddc52905ca121c1b28279032709c40dd8487024204940c9828b0642006600c81f486430c844de843885170ed414541f5804607d404682cd01310a2e2668193097906ee07681bb05150c2614c84c284f309e436c86fd0dd61bcc18485cd07c20fd44f186fe84f30d9425686f50d061b2427b84df099209e2256c36509fa12b437744fd8692102c36f44f78dae1b24195833f0be90b9629482e489e71db4195863685cb04a427982e50739122623c87bc85cb13cc02c8313024a0484237848909720b92244c46f00e6066405c82cd011a122202cc07308de0162279c4cd07ed13c6125849885cb0b9421b44eb880a1512244c489047d13261258479093512be2028410895b102c37144a588d21c52250c4690879127e203841089030e9c4dd442388f2125a1bdc01300420c821a9c1b70879016602c837b06a608fa039c46f002a01cc18d845e832704940908129084610840c98481047d122e0008554833306640fac1f5047d12260d382e2890f0e2418a831d0756020c201823e838b113c22581c50919120620687c084f31ba437b840b0e0107d604681f484ef09dc13c802288bf146c1bc40ab86f202ac1d144518d62128c3ad440b86a20cca201c4cd04ee108c25e43ff8396130a195c3e906550fe620e847f08be136a1fbc46907590fd623c835108c212a44dd438987560e221f9c46f08610e562278395048212321e0c3e108210eee125849a87130fac1e54317862e0e0e2378434870311b4218437b884610d21bbc3eb13c50dd621181a7086d01b6234806c8353108c0d4843686e30104191436b808600fc1e7436988d60eb21b1c30f0b990c9e187830d0ed509f6193827c86bf0f8c18683bc869711fc26c434986120d1e1f185cc868b0e9c0034343834210ba1a0c38906c10cee1f383c085c710f421b831b0675099613282e2867f0fbc260433d87de278a198c39107ad091623a84a7048a0b7a196c17302de17da183c26913b50c061f089e2844711d43de4203861e0b6c1b58203008d01b6111806c80d301a41b442f183420dfa172c26905c90bb60b9851285d7066c122821485cb066c13e42e186160d9a09bc13707850b761c483a285b305cc0b78648859f05c420a42af880e13720b5c16b0cd50a9604982cc8543116c2194263818603d212ec0010b29094e11c813304a3007400f81fb012a0d8a11cc091012608e211fc1250045088e1808222833306640c78436847307ec0108362845b12dc1eb422b856e136a113c3e1077d088e17a8434841b106422a842c84171e7423d8798840b0afc361420188f211fc3c141fd88f211fc3cd41ef82060f7a0f5c02304f207661db84bc83a7036c06c85d4832b101c2a2418d874e0fda0c5c3a707f1061e23c84d8806700cc3c2418588f6136a0c0c0db09f5) (ReplayFast.packedGroup 6 0xa2142c00105c5097600089bc80470004011423f80020ec20bdc47300ee08620aec46d06f5056e040862a815302a413340e1819214aa047c00102b50236000823e81070c441e54055800203b4070400180020a7c2a3400180020a640bd808302ba01540dd848a8117036409b405585460002029c0770945014607883cf09760a22000c08d01160b3412e8001011e015402985a9057e0a141488050811f023c00089e50b590a4614885aa811f124c04780010b561154028408f811e023402a80530b7d0146029805107e90f1e23b849683d7133420181ea842b031c1e3848082630ecc1ec40bf933202fc4b740db890e177406d85fe825704ac098808b042a09921c9c0b707450ae60b183930592007c29341af80ee11cc22f4059857206bc02c86ea857317bc2fb83e30be506be1f483e50da9068e0d181af00450aae15c82aa82e7193431281730bb904c60658130842b0d6c10a401b899a006a096c13f0259057e0af89f6890300fc4f0409782c2025a1c6c0ef01c60092191c3eb00821312130c4590645070637e85290da2070413042e985d20062130c4c70a5212043684047808e09820c7c18f0719120637e82bf054627742fe41cb8e2a072c2a0442788e613521abc32704350c8e23d849685d311cc21841c187c20fbc20a81790bf9056e0d381c0816b109c0fd4047871e011c17480b502b5072623d848081830f6c060819282230724253404187560d5c1e580410646007c17983d702220f6a264c33f0c050ffe06a80d90cc90dee26f83fe864b0074010837b05c60c92096c0c302ae04b221cc265052e12f208ac02103f103fe08a80fe8383070421c44ad86320f3a04cc4250131128e239821a890f121c06b80d90cbd121e33980d50de1120622a849688fb02dc4e6424388b2125a0adc24302b51176052822510dd084605b8210846708cc08d4211846e0842228c19703f5113e15f82c10e15059e15f816688970f4c25e442f85821c22095c0cb025510761d584bc88270ae415443ff84be129a1dcc44511cd0eb620f844f07fe1c52171c46f05c509b623683ac842b007c1dc82150231034613680d104fd102e16084dc87fb0b0426d43f592de2514147898c84b70a7c12d43c38836001a1dfc1a100b90e9e0d88471086d0d4e02083ca852b11c41a94291931611144b5416785821c32088c11102cd08560b1812a836b11c421a40fb806e03ea080c387082101262368214801b0a5408080490019003e511800e806b11f401a4151853206d414384b90986134c21b410185220a540a88100873f132c1d643858a5219a21b1c03b00bd02fe2238443132902ee05f80bb077d098623684e304c2129a142c41f05090a9e03b82a6835311c40d4429b899a0a6a1afc25f035a078a1a9c1b10e290d3e048809309190d1e234831b06a50d16210831508690cee18e8352865705841974327828e030c11d430b808203ea17ac08714610b2e1da8302853b168445f85b9114d01ee14e807a854311a421b4073810a01ca021c0430869040e13882888193057c06481028037006c0a3829b01860e14020800305ea008a14dc021003a132c09987eb01260a5e293800284f30e5c0894247848e129a13bc087010a0b2a070c0e10045099613982750045091e1c7839e844f279c00142078762008c07183cc81d303a4146420385821c12063c0c5018e12f20c1c0890126060a0ffc2c10d790746179819387b6059c1eb4159810e0214166410f857e128a086c41d08c5026619b844a80fb12f4012c4250049011e2718264805306940d98022803314a4014807d0032011c3c983270df209a40ca827e808f00a403e8019008e1e2c3d6812909021e7a023c02900fa00643ab84cd06d21ebc24487ac805301f401486b1008e0bc437e4047816600a403e829b0c961d6c023878d02521e8404c83ed0f2902661d3830f0b9a0f0c0878512808f00a403e84cd06d21ec43ad82bf08a100a60868099025201f400c8029008e1a9c3518351141a0c2423c84df0d65011e1c483050612137c25981a10de61b9c1fa86fe8053011c35386a300521a941fa85cd06021aca023c1590326011c15081a10de5064e17886e682b30744375410d813204a403e829b07da02cc08686a70d4617a4352836307ce1a72086c159021a0a8431a8769061a0f9c2e6410d82b21d0c3c38351057e0b6c16a876f03fe04320acc74d0b6e16d43c482bf0c821e3c10184dd069e144c16a80a502da091c0a6409980fa13341b48193013206ac13b820705e21bac0ac86d88333036419d4099899a0da403e8199032601f4266836901320bc437f409983261334094807d0132089c20d84890e860d1436542778d661a940ac869c840f1bfc3cb81a104ed064e2668369025201f4059819303331a5424486b283270fb413884cd06d209e40cc8797074e0a641448193098d06660cc842f08b61cbc103851c84f313341b4874d09121e8a13bc4b3061a1dfa113c2f10de5074617886a4835713841fe4195819e062a03ec52900f9062e1f5835681670a5c282407d803204a40e8807d0166065435487a509921e9c3bb833d068d02ce3af873b08161d3a03ec0b3032a01f2086c30b096501f60e8807d0166101c086840b0e6a06ac3a4841101d60fa4311410d8e7e137c18481ab0e6d02ce086807d03a204a411380b30d5a)))) (q (q (q (ReplayFast.packedGroup 6 0x17d2109c0590bde03dc2f9421184220ddc2f942118be217e42f785f704220d242fa4211861e278c1f08367069a12bc15a414987560fac1e585ef060a116c29881c08073052401c843c8087010c21b420f88fe070205fc445017d082e26585028407132c1b440f184ea097407840c3805e030a100c5cd0be906b60d6801f0dd609a415f83bb05ae0b6431c41b5844605720d6c5290e85063e236839e8223002c120811082e70ac451a41038206014c0c7851680f70b34142807a82d705ac0b941a9836a01dc23881b1035206b40928256836b0c4c21081b483b7076c13641fd899a08e4164404983ca012202bc3d707ba0edc02b41eb8d9e17ec0bc86fa825704ac1dd86308257007c09586e083bf0eac1f58389079a0c541d880c0825706ec27d81950ee9011e14f804681f70a8c09540c3828e030c07d416b82d605c41ff875c83b712c41d341d187560c5418e81ea838f0b1c00141c5819e0e820dec21b04520e4a063c0c7047609741418020837314f41ae402b830600aa0d9c32f04b2085a0d6c1a9004606e403d41a588d20dd41a382cd0045064636681790bf1059e2038776805300a41ce41518106081c18c80ef07a103ce04480f282570fc426341158856030c1854103869e084201ec03d0379023e178868e8027004c047409985460262041c3af010503fe11b837a81fb007c0c840af815e086a07bc45b085903c623784b904ca0c6c21d40ed88f613c200fc299003d03a615f842e81cb070c0ee409987e2071a014c2dd06f1007e00f8271005203f400c4051812a0a92010c3b50979007e01480ed13ca008400f80b300520e7404c80f7059a014418280f105e60bdc074815101fe00cc072845b08ae1ee435c85090e4903a60b3844f01d2115c1c640ff82060fd2028c01f073a00a4095809901660b1c166802101ee01441fa8103131d0146028802101ee045405982c7034a00cc07f830d133625ec22b845b09261ee20d2c0b302a30b1c4c7412b805201441ce82cd013202cc1c6844f00ea059c18684510a3d039601980ff086610b40cd83e101c9040e23c832d0ebd03fe0fe820a81ef06b424040e9889e147c0b34099803e0262072c28d01d2030200fc0b3058e00a400f80e50006040c07680ff01ed040e01480ed003e0cdc29f820e81ef0cdc00440e585f603b200fc0b3058e039400f800301ee03fe23586ec81ef00a400480ed071e10940e2401f81ca279401480ed06b6007c1a7813281cb27940a880e5005203dc07682cb001103de1f6831e8113021c044848e81e708dc13340e58a7227941ca800880eb0afc10140298052131a01fc1e30466077a014c3ef005206b401f80fd096a12ec138821306be01d41ce403f805203f425a81ad097609c410982730a2203cc07283eb04e6117c10040298052040c263803f051a0a240d9812b034900fe07f8029007e06cc07b403f93ca00fc14384bb03a20f7c24e81e283a311f40f141a593ca0e7201fc0b3007e07b4141835903c500a64f28028806f021c24a4029805206940d9849707d6007c0d281b3047e0742014c2870a3212ec1398029006e07460e883ca806f0a1c139851900520a340798303006e09241398099010e046c0ed4303850e09cc28c8029051a0a1c0f184bb079212e418143cf812a0f3a181c39d093a0c0c1c94213806e00bc0578087042511460b38457089d0d66048808504cd080610081da86070d6418140378072017c01b828c8427114410943f58d6a0fd43db43b184f2044c1d883d880fb076403e80228763024c0f640f181e20ec2100c23303c500ce1008032892f099424b44458946110c2228996894725b4220897087730ee4464844111990ee622183b8893b0e2c1c943b186220ec224bc0e50511124e51c86b8807f0a1c144803f139d10b618683bd877a12a4216417b80a605ec11884508203125c20a8411093a0404112814f142d122e166825d00f50ec61d88288883b107c20e44878b8611de09d857287ff05bc0b541d383a60ffc30c432d8f6e1efc3d940db81b6121c31f42d983120a4a0a9c32d02a505ae33681790cf505560aa82d902d61d5a1d8c4bb08ed096e270825a859b10841d8421f80260b320aac66b0bb205e433c415382aa196a038c47300e2054a03ac473035a144407e82730902087c03a82578436095c10c448182f6014c12bc25703f500a607280290519064e00f83370325117e19b845e88ef09cc07284ad04c9040e08189d2859710941654439871e1232076c0ed0366069421c41ef82460ecc09381ee83270ed40c9445f897609d40c940ed850e0a340768264887301541328288862f107c18b440383d20ef4254846287eb142439043cf8112099a1d8c313070500f601e803f028d01ee237807a850b06dc0d3802283cf1c541ba81b700450016002800282c305840f3407b887a0c4c1424005800a01ea072c0f301c90d4e1a983cc81cb0394011407d876a01f2081c1b3020603de06180f6871b0afc160870283f3065c0fc42ab85561c4a1bdc0870482017c0ee41db83be0dec0ed403b83be076c01d837b815e017a10ac25f00a50006000821483d700040f54325800212020d1c00103450b8e000838c812f000404b40478002011a166c00106490096000802480fb000403e4291800210e2108c0010421081e000820684cb000413240298002) (ReplayFast.packedGroup 6 0x19447d81f303e205cc21c8907122e27240124009824200744e180f700ce018c001891300ca23ec0f98173120e0acc0908009099a0074136805507de008404680e7028e135c48b839900ae2412010c021066a08b2004c01d0682002204ec06300ca23fc47e84d711f100260018009013a060c0a3409d8006018c033806511f60ac44838121099a0074136805580c6019c03288fb025e103448b802589ae244a004c0f7099a000c136806700c60074096806511f60ac4483812503e60acc0048055011a03bc0358357120a02740e788ef002b0a3c47b400980c6019c03288fb002a008401282ff05ce0024169809f11ed03de1a0801d8252007c00e800308e6132c13681230366019c0318103022e042448380f7122d042600e840106b6042208bc0650b1e09ac0e041098996049c0d1817a81ef11e42d282bb0b210076265826d003903ae03280df8b0e09ac00f857a80f3167403289b50081000e00184df00ee007200bc15f13961c9c1ef81b90126005a00ec2f900ce019403c4003800603ac26a400380ce018c03284cd0996000c3ee801d0fcd000e14d84cb099a01dc06f817303f6000c04a836081bf194403380651002216c06f82b910b90076128801c81af035c06240f180c6019410440eb803e01aa071c13b0ac102be26681c680470bcc1b8401b81d60eac064818b01de038c0a1813f07d60e241ed801b05e602bc011832509a6065a056c0b7073a11cc01440a7815a017c0538146815f109c2e58322805f00bc057805e80ff01fc1a982630799037622a84570255034e00f80e881830eac060405b803e1b0a024c4cd04d9003602d860d001a007c06280490bc20d0c308404980b6183400f80c501a6184c12f815d08ea18441bf82e503360122069c0dd07c20fac0a980f70c0d016e084800d083e016c3098529074e18044db85e080b7016c302815b0081016e084800d08de1c54069861309be27940eb805b09a9034e07881a901a61782078c109062e181c06e83e1008200342e980f10a0a045c30040f188de1c5420f8383060a0b340eb816900b6031424580f103b104260b38041021208d430441098212181430781310406184a0b3c1670c1d0426307810902cf11fc308410986e6054c1b2860f0262184c0b3810900da18320b3c0dd07d6181c020815306920ad4304413184c2054a06ec0dd074a180206ec545008210142038609019204c2069c00d136e14a4300400d801a054c069860f08b20ddc30940d381a6183400683170c0a010406e861302b7056c30840dd887e007c062854f0a52063a069c0d302ce184a069c377001b05240c6860d0c22181c2a78269036a184c4f183e103b6178413f850101ba034c2e9837f0336067415084a1094a1084182860f02ee08bc2e683a90c1200340f7844306e506d62948611091218020c6c54f031a184c22a801f0a5203140c7c1370c0106363088607003e031426f89e307c2132418684b30b9a0684304818f0bc1059e22d815282b711a40ad839f0c11056e26f8351031a0c2430341538c5e14a430a815b02ce054c294861509be11a43de847508fe129c31681d50949059e29486150912279409541538a5218540a9815b891204aa0a9c615036a00c400f80c505e217920a8c3e907ce06b209bc2bf05be0b5c1278136803b132c0fe4013803a004a018c15102b600c439881530cde02cc36d81290e260b04229415b82ce1dea0a9c0310e6202cc0a986da82a30544018873101661b6c337815389fe056a0a8c77b02a2102c389415180621cc427082e908220544191877082a30f940ad40318ef60aac00f80310cde1514094816680631b6c09a854509f6059c067837d006104de13487bd0a8a0dfc4ed8387029e19c2074c5290d960afc07486ff07f60702074c6cb036a03a437f81c10a52122436540e9838203a402086850a5209bc20986ca81d3006426f8529067e1b2c0a985128083010419e80e9035a182c00f81bb0d81010638e81e9008204dc345829502a21c6209bc5290e1207a409b80ed0e3104de00f86c1008203a409b81ac83d303a40d680410e22116438c801f0d8204de0f48523060a04dc06c83bb0c1507a600f86c101d206b4269833f0376182a0a8c3c70e3503a600f86c1008203ec1f5860b0612134c27f8375068a0cec10386608083007c36087170e220eec074860b08520eac1f582f109fe1a2c3308389079a131c020831101c60c240a8847300ee068c2678197832e0862074c3bb0c1606b41f381e913c6130438e84e101d2116c16389a083d306b418683e10776182c00f858d0d8103a627080e883cf074c32a417782ee0064286860e82ef14342ed4149803e03160f485fb040217fc0bb8149061217e426984cf083a0d140f380c5031507a610085ff02ee10fc0a481df0bf105de0bb8201073905de02c81770bf217bc10085ff064211e40e0417788de070410881a90bbe00642f581e9040217fc23c85f308060c14231852302ed08460e0846f0ba217dc08b85ed09c210c410085ff08f20ff42f5420186ee17cc2fb84df042617bc10085f104220d2423483d50be9084e10b85f90426084210bc1c1042e17d4105c4df0415085e2fb85ef0be6101c1a485f1042e17e4030834b0bf508062f98301060a080426f8217041617e210bc377042717dc29485ed042617fc15f82af0406)) (q (ReplayFast.packedGroup 6 0x23a023c033003e1b0c0dd83bb02a500ce02380330042034a023c3bb05c2054a01ac033006a1ccc00f80210db900d60d580330ee602cc36e84e10efa00941ea8779010213e40a94033806a018421f804704b600cc1154061887e01840958033030a0adc1c6806303ca04343df873480c700d421f80330256009405c84b9074e00c406e80a305d61262030c03509be057423a84db07020e3201ac061000a04ac3df803480c300c40308035000f106400387bd09f60afc14982d705be02f42428483020e0072030c035003e19fc030812b01ba03b2030c01f05a2009426f8205048a136a01ac5290d1e00d4018801f05e21b0a01ac05b000a04ac23d802509b60dfc1c6819b086e12e41fc8734804b007c031812b08da00d400c8061004a134c3618657067e081429d815280c7007c01281c1004a018410283fa806b009403084d1006a09b4095801f0d86011624481c0806b0184012801f0d861afc33f82bb003e009427681c0804b134c26880630062172c03080450d1e0fdc095873504d2141c381837f033a067c23c84db058a0b0c23787290b261cbc00c80350cc6126c1b680d100d209341778024808b1344031803107ee0112031c06705e20184031869f0d1e09a415f84dd078613ec4ed82930f7a008416a82d713ba0e1c05e81bf0039019e03182f10d39018e03184d104da0112031c06109a61cbc19f84c102a60f841678663003606ec0244061853e134c26140458256000e3df8002800b00141058044800b058c00240459386001200bc3b9002d0016234800509be130c02284b107ed001626f8469000a02c419f8038800b018c4f1846909be0dd425380a103ba0184166822f083e148c1b780050896032c0d24065882a03a2030c1b708d2137c253824700ca018429f406587d607da031c06300da018c1b7806480c711a426f83ad00c5019626f8469075a01941518435096e03241ef406388d2137c2538065053e089c031406589be078408881e280c711a426f84a7071e0da417a849080431ef42a28387057e09a416a82d706fe276c052814f00410126024874b00aa1d1c23d82430e5501560d680550e8a1d24024874b0836061c23c84f708c210143a0834d0569015600f82950d221d24031872b0776186400c805480c71b1c134870500ea0aa2024c06300921d1c1a5874880c7137c02481ad080a101c3a0833f01c1015e26f846d04be13d41234049803e015c0328745094a066c024801900c61b1a032c0490d22006436381a100c7137c140833f03a5015e363870500ae1a440ae807508ea136a02bc05d03360684252874480ab06b43328151059d000621a8001086d000e0018136809b000c080402d80061172013c0030299009600184e48043000c338401d8006009a00bc8cb11ca111c4744015877e0032001c01f0006005c016801c8007007400a8003027615da001c06300ca0ca400182a3004227942e1402182760072001c01d000604ec2ac4003803e000c01080e301d1008600e816f00c6035409c401d8006007c2b085290aca00542af801d06fe092c2b9806700ca066c0d0856d054205f42b8401d80060054078855e802f000c29480630aca005c2bd4015803a00540108025035a00b603181950279009608f85b680430074001856a803b00540018067003a0ccc2b4401d8276005429480670666166a00bc2fd0b31005600a80170a52019403c813b01bd005e001852900ca158c4da8564802b000c00a8017003a008403785c080430be409d8566803b005c001809b003a09b42e7401d803a0084001809b04da026c033806505b6172c2e4402189be170a00ec003003a137c23b401d8766000c04d806700ca119c20b84bd04e201ac1ea4017802a14a417c8596802b000c04d852900ce01941b480150b460d542d240158006026c1b480150006121a00ac00300de15c409d85c0800714a4001400981b206b2001c00300320024001806700c6019405782c701d600542ba82bf12fa241c00b85910496260c11880a8802f019c03284df0a06162416d858e801303ac27580650012005c00e8587058e0afc4c0401d80ca005c00482c70582260200ac01500ca0ab200bc015002e050c004814100ca0b1c4ab892b003a03244a081070aa626d4006401d80ca0fbc4bf840f00f1005e004806300ca005416388f8802b0afc12a400980061aec129840103f1000e0168003002e018c033806511f6002400a890704ee025a00ac067002e018c0018015004a245a00ac055005a00740048003002e057c010806700c60584483801507be0edc0398132802b019c031815f11de019447d87e7002a09b4026401580ce018c224801480ab00b4033801700c6000c00e800902be008403288fb0fce06a42398369054e0cac4838055122e08f415e806700c623bc3f3801b051e23dc2248727043a06f202ac00300ce018c00b800900ca23ec1958907004b0084012402d803a0024001801700ce018c03288fb012a024c34640178042002400e8003005a015403180650fba005c1b48102802f019403187dd002d015600482c70006008404e402d80120074129402182c6007400480030a4a019c03187e708ca00b425e840d00c6019c03288fb012a0e6c1cb80b5122e242c173844112290026001801d001213341b4802106de02b428b82b30a7a06ba010c06700c6) (ReplayFast.packedGroup 6 0x5e00080e9020a03e40508923002705e40b880a8802300f4000801f09f60044024810f0d010046008801f09f6004c047810f0d0d004e01280228023007c27d8011000200ec07440118002041400984fb007a012401280e900e60e74015803708de01ec01c801b009e024c15e811b002e003c02d801d12d2042c008895080370154065801a807b007c27d80e905c2024201dc17900c21052017c00100ce0e72013c00100d9003e00f820f001e009a016c00100660122013c02f005a11fc23d847500020124019808d04f60cf44f1815d07c2009c1e2402f85e200b6016800f0776027400081bb009100b6007847b08fe0014046400f857e0b54241830700960a4c13484fb057e0b5c0a58189001e00b2013c08301b20202005c00b004e04740ab80ae804f002c4f182a30055002e00584c700230fbc064400b8016009c261841f099e00141ce80c700f5002e263800b07de00ec0cd84c707c2007c1bf80e901761052005c027000a131c00083ef0026130c1ce84d3059a01ec008802f007600f401f8037001500fe0f080b500ea044c05f403d80be07341178089017d00ee01384c309a6000400984c707de10f401d803f0236021c1b1402f804e06c4017803e804f131c1f7803d13ca009c0228085013a072404c4045807a2794013806b0c9a01142a2406b807a018e00f8003018900f60318027057e00f402284dc807b007c000803c80c7279400080270092018c05680a500d601f2031c027008a0f04263403d81d2002427d402793ca0e74000802713ca131c00f803d07de019a01ec9e5006e009c263801f00c60fbc01580c303c2078c0e1803c80c702dc051402793ca009c4f2800100a2131c1f7801f00c6017403b8536804f131c00f800107de009a03bc0351319019e015802980ee0454193802880c7007c05080f91262018c490404580ce011202ec2bf016602f406b8048809f271c027401d80ae10442028407003a0cc402e404f87160e44027405380a600cc28f40c7819a032c25e4013834e004a060c17907ca0122028c52900a102f629481e680c714a4031402b8a5200aa05dc52903d502e62948190816b14a407940b38a52074a058c529089d02be29484e8815b14a43ac40ab8a521542024c529009102a62948654814f14a433540a58a521d5a051c52904cd0286294817e813f14a430b409d8a52187a04dc5290ba902662948624812f14a430e40958a52188a049c5290d9d024629486d2811f14a4366408d8a521d9a042c5290c41020e294867c810314a42f1407f8a521a5203ec5290eb901e629486bc80eb14a41e7406d80da175a039c4ab00de0aba038c529057e07fa037c529057e0122030c02500c206b2036c1ad0a520bb402440278a52036c013406b80660832034c4070061004e10f801280cf101c00e4045880a101c1ef83910089002600480e8809f02ac1ce4027803e05fc0b580f91241008e01980350779006e00e84ee8003062c00083eb01f603041c4802307560fac1a98083079603ec060801f13c600041d2806707b2013c0b281ed01ea024404280930036081c133805f138a0a5c01380e480cf0fac04183ab06a603ec06089e300020e5c13c84c1099e019c00d820705c6009c0e1844d01fe1232033c3eb01f6007c03f400180020eec0ef400187760fac260841f0326134c26780010315018e0aa803502d501460ac80510745017600e8044804b0f9c012405787c6009200ec3b300390156265801c807302c401c405388ae0092014c47300ee014c038825f0051011608c801c80870d24012403182520072013c36b01f90076294801d004e00143aa80310ea2009422c83c70ea500c601380310982131c26984cf0e2a148c0e582f3083e010c1ba8285019601f2018c027006214a400e83bb0c360014022841f073a11bc1f982cd00861c541d6870703360ce41e982c700ba0a44364404587d6107c00284d3099e12fc02187150a46031c05380c900560a72013c529003a1d3c0138755067a0074294861b003e14a400e86c909be0094018830900920664145819b0d26085402b40278a5200743a78027003a14a43a7802508b6012418685310ea5009e294801d00620fb400d818b0d920714349401d803e007401380450ded009e00e833d0292015400e82bf003e160416b84dd05be136c0ba816d044a009a02ac33d057e00744ee8148803b0eec02a82e10039016e22c8024803b00743cf80050f4612243d0401d85e200c400e805a80c30fa4012405b8d4e0b8402ac0550bce00c402d81a100ba003600c800c80b7191432180050912191a02ac031003b006c13482bf00aa0b8431b829313b60b5416b85450442102420780bb003901560d681bb0c81009e1c38026808f068413e403588b60092019c30d004900c600f80330062196417680e8806300cc0188005006a19d4176879e806b00cc003c007004100ce2948031006600d404c861a806b14a4333801f09fe1b22019c033067a00c2019c529003e1b240fa8048806300cc00f80e9006213fc1dd8640806700c4294801f00660bb436440338a5209a417684fb0a02033c0c580488063007c32c85290cce000c33b40258a520eec01980250cc6054c27f805a804b00cc01a8025003e1b0c023805500c200c42918715083e066c02e81d10e05018601a8033008e015400f86c30036))) (q (q (ReplayFast.packedGroup 4 0x46001800100920c04008401389be000a007c001001e004c024400f80a6000400b8061001d005e00283bb00260272007c0050026029400784db09b202c403482cf014d004e00787bc80230514006c001001a0eec06280e902f2016420a400d81d2000402483bb018a0f940068083059e02a400c81c10a1201e2006c003000201241dd80c501d20f94002808f005a00262e68006800b0014001400780aa09b2001c3bb0012001c001801f018a0afc32984e70041001e001800900c5000e00180090132001c14a808500b6004a003c009003e031400080810092060404d80950a120032001c01f001203140088007000604d404e8097006a005a00dc0470101005e00080490156015c026401388460252003c009003e0314327800701310046004801f0022009c0c080c4802300242ee80630135002600f80010022004c004800100220364170804880270004074801300460f94082801100ba005c0384013820a00ac0748013003605e402889608037024421181c0802703a4082801302f2024402d8035017602e4157839d003601ea009c00100c20192008c4fb003e03a4008802307ca00740098414803b007c074802307ca0072011c00100dd007600f807100ca000407480c1002f00c424f80e88023014427d801f0022005c00f8105005d) (ReplayFast.packedGroup 2 0xa2004c00100920364003c001009200b41e240038006000400880490066001c4f183e100120004024800d00fe05a42e683bf070a00c40204007800200440248033000e00040098049001a0cfc045809e800f005c00380010086012200bc0010022012401983bb00020124006808b0035004600883bb0139)) (q (ReplayFast.packedGroup 1 0x3c01040018022000c006801300020eec05984c107c2001a001c013001613041f0801300060044174800d0776005c004800d002a020200bc0010776) (ReplayFast.packedGroup 0 0x7c0028001001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16505 : (runProg 6 (evenMask 217) (s16505,get4 s16505 0) p16505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h77 h84 h91 h94 h100 h104 h107 h110 h112 h116 h117 h124 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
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
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s16505 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6188,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1079,(R u77 Z2339 77),Z4813⟩,⟨⟨(R u7 Z317 7),Z6580,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u63 Z2839 63),Z5198⟩,⟨⟨(R Z515 u43 43),Z6985,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u65 Z1704 65),Z3384,(R Z5412 u117 117)⟩,⟨⟨(R Z808 u112 112),Z7657,(R Z808 u112 112),(R Z808 u112 112)⟩,(R u7 Z1993 7),Z4281,(R (R Z5698 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6324,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1135 7),(R u121 Z2541 121),Z4833⟩,⟨⟨(R u7 Z339 7),Z6714,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u124 Z1439 124),(R u104 Z2914 104),Z5260⟩,⟨⟨(R u77 Z628 77),(R Z7072 u28 28),(R u77 Z628 77),(R u77 Z628 77)⟩,(R Z1760 u100 100),Z3501,Z5574⟩,⟨⟨Z882,(R Z7792 u116 116),Z882,Z882⟩,(R u104 (R Z2079 u100 100) 104),(R Z4453 u117 117),(R (R Z5819 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6408,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1174 71),Z2619,(R Z4876 u112 112)⟩,⟨⟨(R u65 Z415 65),Z6785,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u63 (R u27 Z1566 27) 63),(R u124 (R (R (R Z3118 u116 116) u122 122) u123 123) 124),(R Z5333 u112 112)⟩,⟨⟨(R u77 Z680 77),Z7229,(R u77 Z680 77),(R u77 Z680 77)⟩,Z1826,Z3757,Z5609⟩,⟨(R Z940 u20 20),(R (R Z2160 u58 58) u170 170),(R (R Z4659 u112 112) u117 117),Z5972⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6492,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1223,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4972 u112 112)⟩,⟨⟨Z472,Z6863,Z472,Z472⟩,Z1651,(R u126 (R u124 Z3303 124) 126),(R Z5360 u100 100)⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z7459 u116 116),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,(R (R Z1921 u69 69) u117 117),Z4059,Z5640⟩,⟨(R (R u84 Z1021 84) u116 116),Z2242,Z4770,(R Z6064 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6204,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R u63 Z2409 63),Z4818⟩,⟨⟨(R u71 Z322 71),Z6604,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1337 u94 94) u122 122),(R (R Z2873 u117 117) u127 127),Z5222⟩,⟨⟨Z548,Z7009,Z548,Z548⟩,Z1723,Z3390,(R Z5514 u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z7716 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u104 (R u71 Z2007 71) 104),Z4399,(R Z5725 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6348,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1143 7),Z2560,(R Z4841 u100 100)⟩,⟨⟨(R u71 Z363 71),Z6740,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u57 Z2945 57),Z5286⟩,⟨⟨(R u77 Z635 77),(R Z7105 u116 116),(R u77 Z635 77),(R u77 Z635 77)⟩,Z1765,Z3521,(R Z5587 u100 100)⟩,⟨⟨Z897,Z7802,Z897,Z897⟩,(R u57 Z2091 57),(R Z4490 u100 100),Z5829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6428,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1196,Z2658,(R Z4883 u112 112)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z6811,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,(R (R Z1602 u91 91) u127 127),(R u124 (R (R Z3123 u116 116) u122 122) 124),Z5344⟩,⟨⟨Z705,(R Z7270 u116 116),Z705,Z705⟩,Z1834,Z3868,(R Z5613 u117 117)⟩,⟨(R u84 Z997 84),Z2177,Z4683,(R Z5992 u28 28)⟩⟩,⟨⟨⟨Z267,Z6508,Z267,Z267⟩,(R u57 (R u27 Z1239 27) 57),(R u126 Z2809 126),(R Z4984 u112 112)⟩,⟨⟨Z478,(R Z6883 u116 116),Z478,Z478⟩,(R Z1658 u94 94),Z3322,Z5370⟩,⟨⟨(R u71 Z751 71),(R Z7488 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z4091,(R (R Z5656 u100 100) u112 112)⟩,⟨Z1032,Z2260,(R Z4777 u112 112),(R Z6096 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6228 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1114,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z4822 u117 117)⟩,⟨⟨(R u71 Z330 71),Z6644,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2877 u117 117) u127 127),Z5237⟩,⟨⟨Z575,Z7021,Z575,Z575⟩,Z1743,Z3425,(R (R Z5525 u100 100) u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z7741 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2016 71),Z4411,(R Z5764 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6368,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1158 71),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4846 u100 100)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z6749,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,(R u77 Z1487 77),(R u121 Z2958 121),(R (R Z5294 u112 112) u117 117)⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z7135 u28 28) u116 116),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,(R Z1789 u43 43),Z3613,(R Z5592 u100 100)⟩,⟨⟨(R u84 Z903 84),(R Z7832 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u121 Z2119 121),(R Z4539 u117 117),(R (R Z5847 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6452,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1203 u20 20),(R (R Z2664 u116 116) u123 123),Z4895⟩,⟨⟨Z446,Z6831,Z446,Z446⟩,Z1606,(R u126 Z3197 126),(R Z5348 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z7292 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1879,Z3997,Z5627⟩,⟨(R u84 Z1002 84),(R (R Z2188 u110 110) u122 122),Z4735,Z6020⟩⟩,⟨⟨⟨Z289,Z6532,Z289,Z289⟩,(R u121 Z1268 121),(R u126 Z2816 126),Z5015⟩,⟨⟨Z485,(R Z6915 u116 116),Z485,Z485⟩,(R u1 Z1672 1),Z3351,Z5379⟩,⟨⟨Z771,(R Z7596 u28 28),Z771,Z771⟩,(R u104 Z1954 104),(R Z4107 u117 117),(R Z5666 u100 100)⟩,⟨Z1051,(R u124 Z2284 124),Z4788,Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6304,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1127 u94 94),(R u57 Z2509 57),Z4828⟩,⟨⟨Z334,(R Z6668 u116 116),Z334,Z334⟩,(R u124 (R u84 Z1435 84) 124),(R (R (R Z2900 u54 54) u64 64) u184 184),Z5244⟩,⟨⟨Z589,Z7040,Z589,Z589⟩,Z1756,Z3470,(R Z5567 u112 112)⟩,⟨⟨(R u65 Z856 65),(R (R Z7768 u28 28) u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2022 71),Z4431,(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6392,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1167 71),(R (R Z2610 u116 116) u122 122),(R Z4861 u112 112)⟩,⟨⟨Z387,Z6757,Z387,Z387⟩,(R u27 Z1554 27),(R u121 Z2962 121),Z5304⟩,⟨⟨(R (R (R Z673 u13 13) u30 30) u142 142),Z7195,(R (R (R Z673 u13 13) u30 30) u142 142),(R (R (R Z673 u13 13) u30 30) u142 142)⟩,(R u107 Z1808 107),Z3647,Z5600⟩,⟨Z909,(R u121 Z2126 121),Z4631,(R Z5863 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6468,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1213 84),Z2672,Z4944⟩,⟨⟨Z456,(R (R Z6846 u28 28) u116 116),Z456,Z456⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z5356 u100 100) u112 112)⟩,⟨⟨(R u71 Z736 71),Z7427,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1898,(R Z4023 u112 112),(R Z5633 u112 112)⟩,⟨(R u84 Z1013 84),(R (R u107 Z2238 107) u123 123),Z4745,Z6048⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6560 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1280 121),(R u63 Z2827 63),(R Z5036 u112 112)⟩,⟨⟨Z489,Z6973,Z489,Z489⟩,(R u65 Z1695 65),Z3372,(R Z5397 u112 112)⟩,⟨⟨Z777,(R Z7616 u116 116),Z777,Z777⟩,(R Z1975 u110 110),(R Z4239 u117 117),(R Z5682 u100 100)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z4793,Z6168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6192,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1082,(R Z2342 u110 110),(R Z4814 u100 100)⟩,⟨⟨(R u71 Z319 71),Z6592,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1322,(R u63 Z2842 63),Z5200⟩,⟨⟨(R Z540 u91 91),(R Z6994 u28 28),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1706,Z3385,(R Z5509 u100 100)⟩,⟨⟨(R Z809 u112 112),Z7699,(R Z809 u112 112),(R Z809 u112 112)⟩,(R u7 Z1995 7),Z4291,(R Z5699 u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z6328,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1137 7),(R u121 Z2542 121),(R Z4834 u117 117)⟩,⟨⟨(R u7 Z340 7),Z6724,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u124 (R u84 Z1440 84) 124),(R u104 Z2920 104),(R Z5261 u112 112)⟩,⟨⟨(R u77 Z629 77),Z7073,(R u77 Z629 77),(R u77 Z629 77)⟩,(R Z1761 u100 100),Z3505,(R Z5577 u117 117)⟩,⟨⟨(R u84 Z891 84),Z7797,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z4455 u117 117),(R Z5820 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6412 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1175 71),Z2620,Z4877⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z6786,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,(R u63 (R u27 Z1571 27) 63),(R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124),(R Z5340 u100 100)⟩,⟨⟨(R u77 Z683 77),(R Z7250 u28 28),(R u77 Z683 77),(R u77 Z683 77)⟩,Z1827,Z3823,(R Z5610 u112 112)⟩,⟨(R u84 Z947 84),(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4663 u112 112),Z5976⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6496 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1225 84),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4979 u100 100)⟩,⟨⟨Z473,Z6865,Z473,Z473⟩,(R Z1654 u94 94),(R u126 Z3305 126),Z5363⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z7461,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,(R (R Z1923 u69 69) u117 117),Z4067,(R Z5643 u117 117)⟩,⟨(R (R u84 Z1022 84) u116 116),Z2253,Z4771,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6208,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z2423 u43 43),(R Z4819 u112 112)⟩,⟨⟨(R u71 Z327 71),Z6620,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1339 u94 94) u122 122),(R Z2874 u117 117),(R Z5228 u112 112)⟩,⟨⟨Z551,Z7016,Z551,Z551⟩,Z1724,Z3413,Z5515⟩,⟨⟨(R u1 Z823 1),(R Z7734 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u104 (R u71 Z2010 71) 104),(R Z4405 u117 117),(R Z5732 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6356,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1146 7),Z2576,(R Z4843 u100 100)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z6741,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R u57 Z2946 57),(R Z5288 u117 117)⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z7109,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,Z1771,Z3545,(R Z5588 u100 100)⟩,⟨⟨Z899,(R Z7817 u116 116),Z899,Z899⟩,(R u121 (R u107 Z2112 107) 121),(R Z4494 u100 100),(R Z5832 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6440,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1197,(R (R Z2660 u116 116) u123 123),(R (R Z4885 u112 112) u117 117)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z6816 u116 116),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,(R Z1603 u127 127),(R u126 (R u121 Z3156 121) 126),(R Z5345 u112 112)⟩,⟨⟨(R u7 Z710 7),Z7274,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1838,Z3895,Z5614⟩,⟨(R u84 Z998 84),(R (R Z2183 u110 110) u122 122),(R Z4695 u117 117),Z5996⟩⟩,⟨⟨⟨Z268,Z6512,Z268,Z268⟩,(R u57 Z1242 57),(R u126 Z2812 126),Z4985⟩,⟨⟨Z479,(R Z6899 u116 116),Z479,Z479⟩,Z1659,Z3323,(R Z5375 u112 112)⟩,⟨⟨Z758,(R Z7588 u28 28),Z758,Z758⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z4095 u112 112),(R (R Z5659 u100 100) u117 117)⟩,⟨Z1044,(R u124 (R u107 Z2271 107) 124),Z4785,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6232,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1123 u94 94),(R (R (R Z2477 u46 46) u64 64) u176 176),Z4823⟩,⟨⟨(R u71 Z331 71),(R Z6648 u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2878,Z5239⟩,⟨⟨Z578,Z7024,Z578,Z578⟩,Z1744,Z3427,(R Z5526 u100 100)⟩,⟨⟨(R u65 Z847 65),(R (R Z7746 u28 28) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2018 71),(R Z4421 u100 100),(R Z5768 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6372,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1161 71),(R (R (R Z2586 u54 54) u58 58) u178 178),Z4849⟩,⟨⟨(R u71 Z368 71),Z6751,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u77 Z1490 77),(R u121 Z2959 121),(R Z5295 u112 112)⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z7161 u116 116),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,(R Z1791 u43 43),Z3642,(R Z5593 u100 100)⟩,⟨(R u84 Z904 84),(R u121 (R u107 Z2121 107) 121),Z4543,(R Z5853 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6456 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1205 u20 20),(R Z2665 u123 123),(R Z4898 u117 117)⟩,⟨⟨Z450,Z6832,Z450,Z450⟩,Z1614,(R u126 Z3201 126),Z5349⟩,⟨⟨(R u7 Z723 7),Z7404,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1883,Z3999,(R Z5628 u117 117)⟩,⟨(R u84 Z1004 84),(R u107 Z2217 107),Z4737,(R Z6024 u116 116)⟩⟩,⟨⟨⟨Z291,(R Z6536 u28 28),Z291,Z291⟩,(R u121 Z1270 121),(R u126 Z2818 126),Z5018⟩,⟨⟨Z486,Z6939,Z486,Z486⟩,(R u65 Z1689 65),Z3352,(R Z5390 u112 112)⟩,⟨⟨Z774,Z7605,Z774,Z774⟩,Z1957,Z4111,(R Z5667 u100 100)⟩,⟨Z1054,Z2295,Z4789,Z6124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6308,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1128 u94 94),(R u57 Z2512 57),Z4830⟩,⟨⟨(R u7 Z335 7),Z6672,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u124 Z1436 124),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z5250 u100 100)⟩,⟨⟨Z590,(R Z7043 u28 28),Z590,Z590⟩,Z1757,Z3471,(R (R Z5568 u112 112) u117 117)⟩,⟨⟨Z864,(R Z7774 u116 116),Z864,Z864⟩,(R u71 Z2023 71),Z4439,Z5780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6396 u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1169 71),(R Z2611 u122 122),Z4862⟩,⟨⟨(R u1 Z389 1),Z6760,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u63 Z1557 63),(R u121 Z2963 121),(R Z5307 u117 117)⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z7200 u116 116),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,(R Z1814 u100 100),Z3649,Z5602⟩,⟨Z910,Z2136,Z4638,Z5956⟩⟩,⟨⟨⟨Z163,Z6472,Z163,Z163⟩,(R u84 Z1219 84),Z2678,(R Z4945 u112 112)⟩,⟨⟨Z459,Z6856,Z459,Z459⟩,Z1637,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z5357 u100 100)⟩,⟨⟨(R u71 Z739 71),Z7437,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1902,Z4026,(R (R Z5634 u112 112) u117 117)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R u107 Z2239 107) u123 123),Z4746,Z6052⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z6564 u28 28) u116 116),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1288,(R u63 Z2830 63),(R Z5039 u112 112)⟩,⟨⟨Z490,Z6976,Z490,Z490⟩,(R u65 Z1698 65),Z3373,(R Z5398 u112 112)⟩,⟨⟨Z779,Z7652,Z779,Z779⟩,Z1977,Z4263,(R (R Z5687 u100 100) u112 112)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z4794,Z6176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6196 u28 28),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1088,Z2401,Z4815⟩,⟨⟨(R u71 Z320 71),(R Z6596 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1328,(R u63 Z2843 63),(R Z5201 u112 112)⟩,⟨⟨Z546,(R Z6995 u28 28),Z546,Z546⟩,Z1712,Z3386,Z5511⟩,⟨⟨(R Z810 u112 112),(R Z7710 u116 116),(R Z810 u112 112),(R Z810 u112 112)⟩,(R u7 Z1996 7),(R Z4299 u117 117),(R (R Z5702 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6340,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1139 7),(R u121 Z2547 121),Z4835⟩,⟨⟨(R u7 Z342 7),Z6735,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1447,(R u104 Z2924 104),(R Z5270 u112 112)⟩,⟨⟨(R u77 Z631 77),Z7075,(R u77 Z631 77),(R u77 Z631 77)⟩,(R Z1762 u100 100),Z3517,Z5578⟩,⟨⟨(R u84 Z892 84),Z7799,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R u104 (R Z2082 u100 100) 104) u112 112),Z4459,(R Z5824 u117 117)⟩⟩,⟨⟨⟨Z88,Z6416,Z88,Z88⟩,Z1182,Z2623,(R Z4879 u117 117)⟩,⟨⟨(R u65 Z421 65),(R Z6791 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u63 (R u27 Z1572 27) 63),(R u124 (R (R Z3120 u122 122) u123 123) 124),Z5341⟩,⟨⟨Z689,(R (R Z7255 u28 28) u116 116),Z689,Z689⟩,Z1828,Z3854,Z5611⟩,⟨(R u84 Z950 84),(R (R (R Z2162 u46 46) u58 58) u170 170),Z4675,Z5984⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6500,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1226 84),(R (R (R Z2743 u54 54) u61 61) u181 181),Z4981⟩,⟨⟨Z476,(R Z6867 u116 116),Z476,Z476⟩,(R Z1655 u94 94),Z3318,Z5365⟩,⟨⟨(R u71 Z748 71),(R Z7466 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1924,Z4071,Z5644⟩,⟨Z1023,Z2255,(R Z4772 u100 100),Z6076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6212,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1105,(R (R Z2451 u112 112) u127 127),Z4820⟩,⟨⟨(R u71 Z328 71),Z6628,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1340 u94 94) u122 122),(R (R Z2875 u117 117) u127 127),(R Z5231 u117 117)⟩,⟨⟨Z557,Z7018,Z557,Z557⟩,Z1726,Z3422,Z5516⟩,⟨⟨(R u65 Z840 65),(R (R Z7739 u28 28) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u104 (R u71 Z2012 71) 104),(R Z4406 u117 117),(R (R Z5734 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6360,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1148 7),(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4844 u100 100)⟩,⟨⟨(R u71 Z365 71),Z6742,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R u57 Z2947 57),Z5289⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z7116 u116 116),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,(R Z1787 u43 43),Z3546,(R Z5590 u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z7821 u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u121 Z2115 121),(R Z4502 u100 100),(R (R Z5839 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6444 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1198,(R (R Z2661 u116 116) u123 123),(R Z4886 u112 112)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z6817,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,(R (R Z1604 u91 91) u127 127),(R u126 (R u121 Z3157 121) 126),Z5346⟩,⟨⟨(R u7 Z713 7),(R Z7276 u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1871,Z3955,(R Z5625 u112 112)⟩,⟨(R u84 Z999 84),(R (R Z2185 u110 110) u122 122),Z4699,Z6004⟩⟩,⟨⟨⟨Z269,Z6524,Z269,Z269⟩,(R u57 Z1245 57),(R u126 Z2813 126),Z4988⟩,⟨⟨Z483,Z6910,Z483,Z483⟩,(R u1 Z1663 1),Z3325,Z5376⟩,⟨⟨Z764,(R Z7590 u28 28),Z764,Z764⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z4099,(R Z5664 u100 100)⟩,⟨Z1046,(R u107 Z2272 107),Z4786,Z6104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6296,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1124 u94 94),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z4826 u100 100)⟩,⟨⟨(R u71 Z332 71),Z6652,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2885,(R Z5240 u112 112)⟩,⟨⟨Z587,(R Z7025 u116 116),Z587,Z587⟩,Z1746,Z3428,(R Z5562 u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z7752 u28 28) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),(R Z4422 u100 100),(R (R Z5770 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6376,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1163 71),(R (R Z2607 u116 116) u122 122),(R Z4852 u112 112)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z6754 u28 28),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,(R Z1495 u94 94),(R u121 Z2960 121),Z5300⟩,⟨⟨Z652,(R Z7172 u116 116),Z652,Z652⟩,(R u107 Z1802 107),Z3644,(R (R Z5594 u100 100) u117 117)⟩,⟨(R u84 Z905 84),(R u121 (R u107 Z2123 107) 121),(R Z4621 u112 112),Z5854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6460,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1207 u20 20),Z2667,Z4939⟩,⟨⟨Z452,(R Z6840 u28 28),Z452,Z452⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R Z5353 u100 100)⟩,⟨⟨(R u7 Z725 7),Z7416,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1885,(R Z4002 u100 100),Z5629⟩,⟨(R u84 Z1007 84),(R u107 Z2220 107),Z4738,Z6028⟩⟩,⟨⟨⟨Z292,(R Z6544 u28 28),Z292,Z292⟩,(R u121 Z1271 121),Z2825,Z5030⟩,⟨⟨Z487,Z6964,Z487,Z487⟩,(R u65 Z1692 65),Z3353,(R Z5393 u117 117)⟩,⟨⟨Z775,(R Z7610 u116 116),Z775,Z775⟩,(R u104 Z1962 104),Z4199,(R Z5669 u100 100)⟩,⟨(R (R Z1072 u69 69) u117 117),Z2306,Z4791,Z6136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6312 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R u57 Z2518 57),(R Z4831 u112 112)⟩,⟨⟨(R u7 Z336 7),(R Z6704 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1437 84),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z5251 u100 100) u112 112)⟩,⟨⟨Z591,Z7046,Z591,Z591⟩,Z1758,Z3498,(R Z5569 u112 112)⟩,⟨⟨Z869,Z7778,Z869,Z869⟩,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z4443 u112 112),(R Z5783 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6400,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1171 71),(R (R Z2612 u116 116) u122 122),(R Z4864 u117 117)⟩,⟨⟨(R u1 Z396 1),(R Z6762 u116 116),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u27 Z1558 27),(R (R (R u121 Z2964 121) u122 122) u123 123),Z5327⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z7220,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,Z1821,Z3663,(R Z5604 u117 117)⟩,⟨Z915,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4654 u112 112),Z5960⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6484,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1220 84),Z2735,Z4946⟩,⟨⟨Z460,(R Z6861 u116 116),Z460,Z460⟩,Z1638,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z5358 u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z7446 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1919 u69 69),Z4030,(R Z5635 u112 112)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R u107 Z2240 107) u123 123),Z4748,Z6056⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z6568 u28 28),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u63 Z2833 63),Z5195⟩,⟨⟨Z492,Z6979,Z492,Z492⟩,(R u65 Z1700 65),Z3375,(R (R Z5399 u112 112) u117 117)⟩,⟨⟨Z805,Z7654,Z805,Z805⟩,(R u7 Z1990 7),(R Z4266 u100 100),(R (R Z5688 u100 100) u112 112)⟩,⟨Z1076,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z4795 u117 117),Z6180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6200,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R u63 Z2404 63),Z4816⟩,⟨⟨(R u71 Z321 71),Z6600,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2872 u117 117) u127 127),Z5202⟩,⟨⟨Z547,Z7003,Z547,Z547⟩,Z1713,Z3388,Z5513⟩,⟨⟨(R u1 Z814 1),Z7714,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1997 7),Z4371,(R Z5710 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6344 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1141 7),(R u121 Z2548 121),(R Z4838 u100 100)⟩,⟨⟨(R u71 Z361 71),(R Z6738 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1458,(R Z2926 u116 116),(R Z5285 u112 112)⟩,⟨⟨(R u77 Z632 77),(R Z7080 u116 116),(R u77 Z632 77),(R u77 Z632 77)⟩,(R Z1764 u100 100),Z3519,(R Z5581 u117 117)⟩,⟨⟨(R u84 Z894 84),(R Z7801 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u57 Z2089 57),(R Z4474 u100 100),Z5825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6424,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1184,Z2632,Z4880⟩,⟨⟨(R u65 Z422 65),Z6810,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1601 u91 91) u127 127),(R u124 (R (R (R Z3121 u116 116) u122 122) u123 123) 124),Z5342⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7265,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1833,Z3866,Z5612⟩,⟨(R Z969 u91 91),Z2171,(R Z4679 u117 117),Z5988⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6504,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1232,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4983⟩,⟨⟨Z477,Z6868,Z477,Z477⟩,(R Z1656 u94 94),Z3319,(R Z5366 u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z7472 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z4079,(R Z5647 u117 117)⟩,⟨Z1027,Z2257,Z4776,Z6080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6224,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1108,Z2461,Z4821⟩,⟨⟨(R u71 Z329 71),Z6632,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u27 Z1358 27),(R Z2876 u127 127),(R Z5235 u100 100)⟩,⟨⟨Z559,(R Z7020 u116 116),Z559,Z559⟩,Z1729,Z3424,(R Z5517 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z7740 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 (R u71 Z2013 71) 104),(R Z4407 u117 117),(R Z5761 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6364 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1149 7),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R u71 Z366 71),(R Z6746 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z5292 u112 112)⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z7126 u116 116),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,Z1788,Z3550,(R (R Z5591 u100 100) u112 112)⟩,⟨⟨(R u84 Z902 84),(R Z7828 u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u121 Z2117 121),Z4531,(R Z5840 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6448,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1202,(R (R Z2663 u116 116) u123 123),Z4891⟩,⟨⟨Z440,Z6822,Z440,Z440⟩,(R (R Z1605 u91 91) u127 127),(R u126 Z3195 126),Z5347⟩,⟨⟨(R u7 Z714 7),(R Z7288 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1874,Z3995,Z5626⟩,⟨(R u84 Z1001 84),(R (R Z2187 u110 110) u122 122),(R Z4711 u117 117),Z6008⟩⟩,⟨⟨⟨Z270,(R Z6528 u116 116),Z270,Z270⟩,(R u57 (R u27 Z1248 27) 57),(R u126 Z2815 126),(R Z4996 u100 100)⟩,⟨⟨Z484,Z6911,Z484,Z484⟩,(R u1 Z1666 1),Z3326,(R Z5378 u117 117)⟩,⟨⟨Z770,(R (R Z7595 u28 28) u116 116),Z770,Z770⟩,(R u104 Z1951 104),Z4102,(R (R Z5665 u100 100) u112 112)⟩,⟨Z1049,(R u124 (R u107 Z2278 107) 124),(R Z4787 u100 100),Z6116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6300,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1126 u94 94),Z2507,Z4827⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z6664,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u124 Z1433 124),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z5243 u117 117)⟩,⟨⟨Z588,Z7026,Z588,Z588⟩,Z1755,Z3469,(R Z5566 u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z7753 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2021 71),Z4427,(R Z5771 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6380,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1165 71),(R (R Z2608 u116 116) u122 122),Z4860⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6756,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1553,(R u121 Z2961 121),(R Z5303 u117 117)⟩,⟨⟨Z663,(R Z7192 u28 28),Z663,Z663⟩,(R u107 Z1805 107),Z3645,Z5598⟩,⟨(R u84 Z906 84),(R u121 (R u107 Z2125 107) 121),(R Z4623 u112 112),(R Z5857 u117 117)⟩⟩,⟨⟨⟨Z141,Z6464,Z141,Z141⟩,(R u84 Z1209 84),Z2669,(R Z4940 u100 100)⟩,⟨⟨Z453,(R Z6841 u28 28),Z453,Z453⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u63 Z3231 63),(R Z5355 u100 100)⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z7425,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,Z1893,Z4010,(R Z5632 u112 112)⟩,⟨(R u84 Z1010 84),(R (R u107 Z2236 107) u123 123),Z4741,Z6036⟩⟩,⟨⟨⟨Z293,(R Z6548 u28 28),Z293,Z293⟩,(R u121 Z1279 121),Z2826,Z5033⟩,⟨⟨Z488,Z6965,Z488,Z488⟩,(R u65 Z1694 65),Z3357,Z5394⟩,⟨⟨Z776,Z7614,Z776,Z776⟩,(R u104 Z1963 104),(R Z4227 u112 112),(R Z5681 u100 100)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4792 u112 112),Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6316,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1132 7),(R u121 Z2535 121),Z4832⟩,⟨⟨(R u7 Z337 7),Z6708,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u124 (R u84 Z1438 84) 124),(R u104 Z2912 104),(R (R Z5254 u100 100) u117 117)⟩,⟨⟨Z594,(R Z7051 u116 116),Z594,Z594⟩,(R Z1759 u100 100),Z3500,(R Z5573 u117 117)⟩,⟨⟨Z881,(R Z7780 u116 116),Z881,Z881⟩,(R (R u104 (R Z2078 u100 100) 104) u112 112),Z4450,(R Z5817 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6404,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1172 71),Z2613,Z4865⟩,⟨⟨(R u1 Z402 1),(R Z6783 u28 28),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u63 (R u27 Z1560 27) 63),(R u124 Z3116 124),(R Z5328 u100 100)⟩,⟨⟨(R u77 Z679 77),(R Z7225 u116 116),(R u77 Z679 77),(R u77 Z679 77)⟩,Z1822,Z3756,Z5605⟩,⟨(R u27 Z935 27),(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4655 u112 112),Z5964⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z6488 u116 116),(R Z166 u20 20),(R Z166 u20 20)⟩,(R u84 Z1221 84),Z2738,Z4949⟩,⟨⟨Z462,Z6862,Z462,Z462⟩,Z1649,(R u126 (R u124 Z3301 124) 126),(R (R Z5359 u100 100) u117 117)⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z7454,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,(R (R Z1920 u69 69) u117 117),Z4055,(R Z5639 u117 117)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R u107 Z2241 107) u123 123),Z4768,Z6060⟩⟩,⟨⟨⟨(R u7 Z310 7),Z6576,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u63 Z2836 63),(R Z5196 u100 100)⟩,⟨⟨Z493,Z6981,Z493,Z493⟩,(R u65 Z1701 65),Z3382,(R Z5400 u112 112)⟩,⟨⟨(R Z807 u112 112),Z7656,(R Z807 u112 112),(R Z807 u112 112)⟩,(R u7 Z1992 7),Z4271,(R (R Z5690 u100 100) u112 112)⟩,⟨Z1077,(R u77 Z2334 77),Z4796,Z6184⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16505 ok16505)
