import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805696441352220) (lf 1071961176328224810) (lf 57349)) (node (lf 1008894837821505680) (lf 864790088797044788) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113812943986883) (lf 1130494775330652172) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449960551) (lf 855775198061051916) (lf 7449960551) (lf 7449960551))) (node (node (lf 900799099506311300) (lf 126450682740747) (lf 118760007336024) (lf 900799099506311300)) (node (lf 101166882275464) (lf 900822184887795766) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713566560397) (lf 1130514568150859812) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195139) (lf 6272631656766815633428) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 123152416636939) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333661712) (lf 8412724206189379584058) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 794713) (lf 999917872384557144) (lf 794713) (lf 794713)) (node (lf 3260721) (lf 891813891356016662) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897410068490) (lf 1008892085552283676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583406) (lf 8412724216084984234060) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504007363) (lf 882809989696618504) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 882806692772347936) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597573) (lf 94567328809004) (lf 104465416650800) (lf 1597573)) (node (lf 12013854883) (lf 8486340042399976734772) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 1130491477466808342) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 891813890684928012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293049477) (lf 900825487650652224) (lf 8781560015069509140550) (lf 95118293049477)) (node (lf 26941055131685) (lf 109956800512054) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 138001058709546) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 101165002522644) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 6641602571436743295004) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1008911876090396736) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 7305577260705321746440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473723) (lf 882787997316579350) (lf 3473723) (lf 3473723))) (node (node (lf 15944730714125) (lf 8486313016404165951532) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272032) (lf 125351439925332) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029942616135) (lf 891787499989942280) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408231) (lf 855777398694952996) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409392645) (lf 900818890849321012) (lf 107764488405060) (lf 1409392645)) (node (lf 125906229436579) (lf 8412616116499787612212) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 1130493676758532122) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666395640378834994) (lf 8781559983183671934988) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 647199) (lf 1026932871938015243) (lf 1071975465952673872) (lf 647199)) (node (lf 792728653582860428) (lf 131948912214070) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461164236816) (lf 1130525564072607792) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3326223) (lf 972858889278717972) (lf 3326223) (lf 3326223))) (node (node (lf 810733704834072708) (lf 8855247889082935050268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363716796102272647188) (lf 8855464081656258527296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 778319) (lf 828750301493461000) (lf 778319) (lf 778319)) (node (lf 3227975) (lf 6272631660065350516762) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 8412580083304722071596) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 8855464099248444571744) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 6493920523659648335884) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375473) (lf 104465954029606) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7231862348606289805445) (lf 1080962874132037643) (lf 999906882167226436) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 1080962874132299828) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 1130496975696117792) (lf 120410416439491) (lf 120410416439491)) (node (lf 2015448) (lf 6272586620770541846548) (lf 2015448) (lf 2015448))) (node (node (lf 1695919) (lf 131948912214027) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 8043645209526441345082) (lf 11745452199) (lf 11745452199)) (node (lf 6376071239) (lf 130854635348078) (lf 6376071239) (lf 6376071239)) (node (lf 3309861) (lf 6272631657866327261206) (lf 3309861) (lf 3309861))) (node (node (lf 2214764553) (lf 900805693018800156) (lf 2214764553) (lf 2214764553)) (node (lf 1531963) (lf 8265123239698251857992) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 8781397851398063046664) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260753) (lf 891817190159335450) (lf 3260753) (lf 3260753))) (node (node (lf 1318945) (lf 94565114216492) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 1130496974085505032) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098538) (lf 675616915288408076) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3416479) (lf 8781559997477323096102) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548869) (lf 1026906486276390940) (lf 8191264189316566958122) (lf 548869)) (node (lf 1335331) (lf 981883680853508148) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 138001461116940) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 110620845065368920025317422) (lf 855777397084340236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 352267) (lf 131950724382774) (lf 130854635290728) (lf 352267)) (node (lf 58827831894059) (lf 1008908577555300406) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713499443340) (lf 1130496976098770982) (lf 112713499443340) (lf 112713499443340)) (node (lf 3260675) (lf 747678907372978196) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 1035953265466703883) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 1035930175990972474) (lf 16174686383) (lf 16174686383)) (node (lf 5973385289) (lf 6051162634893771505672) (lf 5973385289) (lf 5973385289)) (node (lf 3391797) (lf 101165136936982) (lf 3391797) (lf 3391797))) (node (node (lf 102814874558611) (lf 1035913683316555804) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844126878) (lf 1035940071595622476) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731139018789) (lf 999903580008464392) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375457) (lf 101165808025632) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597575) (lf 1026915279751708679) (lf 96764003221552) (lf 1597575)) (node (lf 8338730055520019054755) (lf 7527136372163099492404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1130500273559961622) (lf 48933703852101) (lf 48933703852101)) (node (lf 1657386792661942320) (lf 1071957875780075532) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7526974222789667537028) (lf 1035933476740448320) (lf 1071965570347958342) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 1035937872303685686) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 1130512369530224682) (lf 14966972619) (lf 14966972619)) (node (lf 3326217) (lf 1071957876316946452) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465171) (lf 8264916049926136627228) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 1080969471202066496) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331868874) (lf 828744803935240200) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408193) (lf 7969903249436533407766) (lf 3408193) (lf 3408193))) (node (node (lf 1279038238836817932) (lf 864785690750533676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 131948912394324) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 972852292208951304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3228009) (lf 855780697229885476) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630683653) (lf 98961684070411) (lf 1071965575314260038) (lf 4630683653)) (node (lf 12148056197) (lf 918833285667848244) (lf 12148056197) (lf 12148056197)) (node (lf 110514207752328) (lf 138001058578458) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 112157300195339) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 119853881704502) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745555) (lf 138001998348358) (lf 745555) (lf 745555)) (node (lf 3162395) (lf 8781623037976501747732) (lf 3162395) (lf 3162395))) (node (node (lf 253975) (lf 981870486713974812) (lf 253975) (lf 253975)) (node (lf 101716973625493) (lf 918844280784126024) (lf 101716973625493) (lf 101716973625493)) (node (lf 123160269373646) (lf 8191075019440519381000) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162443) (lf 8191102050933888303130) (lf 3162443) (lf 3162443))) (node (node (lf 6375596055) (lf 900814489111822380) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1035953265735155812) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 7305577262904345001996) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359091) (lf 101166210482214) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 105557411676171) (lf 972886383914582086) (lf 319495)) (node (lf 12416508069) (lf 981883681927544884) (lf 12416508069) (lf 12416508069)) (node (lf 981896882577490058) (lf 138001461280800) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1769656) (lf 8781343814799604269076) (lf 1769656) (lf 1769656))) (node (node (lf 2214731789) (lf 1035947767908483083) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 8043681238323460374586) (lf 16040452263) (lf 16040452263)) (node (lf 6376022039) (lf 138001997496390) (lf 6376022039) (lf 6376022039)) (node (lf 3227943) (lf 855775198732140566) (lf 3227943) (lf 3227943))) (node (node (lf 1261056276323024916) (lf 8412634117704157593628) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 172627285327898) (lf 1008916274808094792) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101313184) (lf 7305676339897124077576) (lf 15101313184) (lf 15101313184)) (node (lf 3424597) (lf 8191246166121964421146) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293661) (lf 8486484153190006341676) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 1130511267736879112) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177933) (lf 828747003226963980) (lf 16175177933) (lf 16175177933)) (node (lf 3539325) (lf 855780697632538666) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 810742494416699403) (lf 101166881570864) (lf 548875)) (node (lf 6644080675) (lf 98963160481844) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177349128326) (lf 1130534357749841932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957436235950) (lf 765688907835981836) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1400971) (lf 102263910203450) (lf 909834882237677636) (lf 1400971)) (node (lf 102816082665643) (lf 105558753935414) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 138001461329958) (lf 1695823) (lf 1695823)) (node (lf 3326211) (lf 765693305882492948) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 1080989264223535204) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 900825484228100160) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 855760904141242376) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 104463671623702) (lf 3522869) (lf 3522869))) (node (node (lf 6862900449933387776138) (lf 6862999537914772619308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 1035947767908483156) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604255219358924836) (lf 7453367386077380771848) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3514795) (lf 7305793446681575456800) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 94567328989228) (lf 111063426596938) (lf 1335443)) (node (lf 10773132750418740527108) (lf 8412580087702768582708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 1130512368188047382) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507124990128) (lf 104463000535052) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 139275) (lf 109960223162440) (lf 8781650087062056714310) (lf 139275)) (node (lf 97318390292621) (lf 981896874993221686) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 138000118644778) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 1071961174851829780) (lf 3260685) (lf 3260685))) (node (node (lf 5704687637) (lf 7379508363183486566428) (lf 5704687637) (lf 5704687637)) (node (lf 12148170915) (lf 981890278997311552) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 675614716265152520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522881) (lf 972859989864153110) (lf 3522881) (lf 3522881))) (node (node (lf 88521223348365) (lf 981879282806997036) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570650179) (lf 8855446081551400173658) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526567) (lf 972852293282758664) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391851) (lf 101166076461092) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074084997) (lf 1008905281637974068) (lf 12348883024) (lf 11074084997)) (node (lf 125906229436549) (lf 8486421107193269551156) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 1130514567479771162) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 7453160227091591118868) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 123154362794068) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 123152416636982) (lf 7449485359) (lf 7449485359)) (node (lf 119860928987282) (lf 138004682702958) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326235) (lf 855768601662275606) (lf 3326235) (lf 3326235))) (node (node (lf 10134634630) (lf 8264979100320919928860) (lf 10134634630) (lf 10134634630)) (node (lf 101167217803412) (lf 918844282260521032) (lf 101167217803412) (lf 101167217803412)) (node (lf 123160269275294) (lf 828752500516749320) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375437) (lf 7305676349792728727578) (lf 3375437) (lf 3375437))) (node (node (lf 14966595743) (lf 918828887621337132) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 137998776573974) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960349040712) (lf 8191020978444014092300) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506547) (lf 1071957877524906022) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1368199) (lf 5637586955) (lf 111063425744970) (lf 1368199)) (node (lf 12416508041) (lf 1008905279691817012) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 1130525562998865952) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056429) (lf 828750302298767380) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 1080983766665396314) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 918836585679126586) (lf 35737416622125) (lf 35737416622125)) (node (lf 1540282755513466902) (lf 138002265931850) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3195179) (lf 6494019608349008805910) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 85769021194268) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1035937872572366920) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 104465953783816) (lf 7181475939) (lf 7181475939)) (node (lf 3359063) (lf 828753601639006240) (lf 3359063) (lf 3359063))) (node (node (lf 106113677910173) (lf 1008900881645305900) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412634141899923931268) (lf 1130525561388253192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906480301) (lf 8781343810401557757964) (lf 15906480301) (lf 15906480301)) (node (lf 3441023) (lf 999900283755282474) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 837764098019508268) (lf 891817191635730480) (lf 1106053)) (node (lf 11476967587) (lf 837768492375031860) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 138001461182484) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407076245678) (lf 855780695619272716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 102261695397899) (lf 999906876395864132) (lf 81000833945388945089052676)) (node (lf 837765199746654346) (lf 1035933474257109046) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 1130525563401519142) (lf 7449747535) (lf 7449747535)) (node (lf 3482023) (lf 792714903646765076) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 1080990363735162982) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 8043699256020504772672) (lf 16174817457) (lf 16174817457)) (node (lf 1558297154224275482) (lf 630578719991365640) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522871) (lf 1071961174986047510) (lf 3522871) (lf 3522871))) (node (node (lf 8043618172539877081226) (lf 810742496564248620) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389089) (lf 1035951066443415636) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909249589412) (lf 7453376393276635529224) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457381) (lf 87967910199328) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 837768496066019380) (lf 130854635896942) (lf 1089541)) (node (lf 11611185315) (lf 7527172400960118521908) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 1130525562327777302) (lf 57730333745161) (lf 57730333745161)) (node (lf 958547) (lf 7453376395475658784780) (lf 958547) (lf 958547))) (node (node (lf 385035) (lf 1026930672914726923) (lf 8781623067663315697738) (lf 385035)) (node (lf 97318390243469) (lf 123151745450038) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 138001461411888) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211535) (lf 7969885233938512265236) (lf 3211535) (lf 3211535))) (node (node (lf 810733704834072708) (lf 8264952078723155656732) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 837768498751226002) (lf 1008911876761583680) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 794719) (lf 855768600722751496) (lf 794719) (lf 794719)) (node (lf 3227973) (lf 6125039693076896153626) (lf 3227973) (lf 3227973))) (node (node (lf 86321998758028) (lf 7379562415175108132908) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161584323) (lf 8855473103149164445786) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 5903624713299868942348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244399) (lf 828755801064947750) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221601413) (lf 1035926879670681652) (lf 1071978769453793374) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 1008905279020630068) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 137999044902938) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958549) (lf 675621314945531924) (lf 958549) (lf 958549))) (node (node (lf 1433735) (lf 126450682986507) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 1080989262411497526) (lf 11879702699) (lf 11879702699)) (node (lf 102762974708232082422267924) (lf 138002266832970) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3277089) (lf 720658409120333846) (lf 3277089) (lf 3277089))) (node (node (lf 5972877333) (lf 8412580074508629049372) (lf 5972877333) (lf 5972877333)) (node (lf 12953526453) (lf 1026930672914825288) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 855775197792616456) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539277) (lf 8781415875692177211418) (lf 3539277) (lf 3539277))) (node (node (lf 12819095703) (lf 918828889097732140) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 1130488177992351752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076801099) (lf 6272568601973985820684) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 7453376409769309945894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899086345) (lf 123154362794038) (lf 118760007204944) (lf 4899086345)) (node (lf 12416589961) (lf 8855464075059188760628) (lf 12416589961) (lf 12416589961)) (node (lf 12248998395249496195084) (lf 1130496975964553252) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3129438) (lf 7969714097152671875092) (lf 3129438) (lf 3129438))) (node (node (lf 5436219409) (lf 1026943869671735392) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 1080966172667183162) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288981) (lf 1130534361910591562) (lf 6510288981) (lf 6510288981)) (node (lf 3522861) (lf 792716003158392854) (lf 3522861) (lf 3522861))) (node (node (lf 50031738740763) (lf 8486484144393913319452) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 1008918473160163404) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181459491) (lf 972878683709308936) (lf 7181459491) (lf 7181459491)) (node (lf 3490135) (lf 792721500716531744) (lf 3490135) (lf 3490135))) (node (node (lf 123705863938193) (lf 8855464070661142249516) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 1130484879725854732) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 6272631652368769122316) (lf 7584211051) (lf 7584211051)) (node (lf 774704907143184412) (lf 909831589742592042) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 90117) (lf 85767544340491) (lf 7453367404769078444074) (lf 90117)) (node (lf 1008911880453079196) (lf 900818886352879668) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007083520195) (lf 1130496974353940492) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960527) (lf 7453232280287582666764) (lf 7449960527) (lf 7449960527))) (node (node (lf 1138699) (lf 126453166161974) (lf 1071975471321563224) (lf 1138699)) (node (lf 101166882259080) (lf 918836583665713206) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886871693) (lf 1130525563267301412) (lf 130305886871693) (lf 130305886871693)) (node (lf 3219847) (lf 6493992585651732906004) (lf 3219847) (lf 3219847))) (node (node (lf 11879456905) (lf 123154631311456) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 8855446063959214129210) (lf 11879702701) (lf 11879702701)) (node (lf 729161) (lf 138003608305758) (lf 729161) (lf 729161)) (node (lf 3309873) (lf 101165136740374) (lf 3309873) (lf 3309873))) (node (node (lf 87421711769747) (lf 8855446047466539712540) (lf 87421711769747) (lf 87421711769747)) (node (lf 105565935583390) (lf 1008918473831350348) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504007331) (lf 891817188951375880) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 891813892027105312) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138823) (lf 981879282806915079) (lf 1071961176730878000) (lf 1138823)) (node (lf 15235080355) (lf 837768493851426868) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 1130493676490096662) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454063665) (lf 909828289194442764) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112710479093893) (lf 105562176651328) (lf 972886377069412422) (lf 112710479093893)) (node (lf 26941055131661) (lf 981894675969933366) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 104465014104106) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 972878684514615316) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 7084324429206577840156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1026926274868314176) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 666607517010395144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522875) (lf 891795194960723990) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 810742498040643628) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624206496) (lf 1080989262411497556) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616103) (lf 8781541966586139164680) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457383) (lf 7453250307880231714852) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 918833285130780683) (lf 108863999836230) (lf 2483134469)) (node (lf 12148121765) (lf 8486403092794760036404) (lf 12148121765) (lf 12148121765)) (node (lf 119310502125705) (lf 1130494776270176282) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056439) (lf 8781650055176219508748) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 1026932874555457612) (lf 122052770775120) (lf 647215)) (node (lf 1062946280693907620) (lf 1008926169741606966) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 138000521297968) (lf 1728595) (lf 1728595)) (node (lf 3408153) (lf 999880487445594132) (lf 3408153) (lf 3408153))) (node (node (lf 98966516703364) (lf 864776894657511452) (lf 98966516703364) (lf 98966516703364)) (node (lf 1387172460461588500) (lf 1035933474525855808) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 778271) (lf 7231844327605877866504) (lf 778271) (lf 778271)) (node (lf 3293511) (lf 828753601236353050) (lf 3293511) (lf 3293511))) (node (node (lf 6375612447) (lf 864785693569187884) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1035951066711900256) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 828743704692031500) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408241) (lf 882806693175001126) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1105927) (lf 1080962875944468532) (lf 107764891058244) (lf 1105927)) (node (lf 15503581351) (lf 8265123228703135580212) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 1130500274231050272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2015416) (lf 828747003763834900) (lf 2015416) (lf 2015416))) (node (node (lf 7600842271574581133446) (lf 1008926169741606923) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 8486367067296275890234) (lf 12819226795) (lf 12819226795)) (node (lf 6376071191) (lf 138004682752110) (lf 6376071191) (lf 6376071191)) (node (lf 3326245) (lf 6493992586751244533782) (lf 3326245) (lf 3326245))) (node (node (lf 5972959253) (lf 8855337961075482624028) (lf 5972959253) (lf 5972959253)) (node (lf 32439015923739) (lf 8486484168583169130568) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179297) (lf 6494019600652427411464) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342673) (lf 999903581216423962) (lf 3342673) (lf 3342673))) (node (node (lf 4362346527) (lf 1080958476085788716) (lf 4362346527) (lf 4362346527)) (node (lf 125907840311491) (lf 1130500272620437512) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545428901930) (lf 8781325796003048243212) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441021) (lf 999890383050244134) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286727) (lf 1035913685531148316) (lf 909820590197129258) (lf 286727)) (node (lf 2617548835) (lf 1008905279020384308) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1130512367516958732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058063) (lf 7231889365801174908940) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 614411) (lf 864793387331960843) (lf 891820483728162884) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1080966172666970166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756131049612) (lf 1130500274633703462) (lf 129756131049612) (lf 129756131049612)) (node (lf 3285391) (lf 8191102047635353419796) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 125351439925259) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 8855473085556978401338) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288969) (lf 6272523563778688778248) (lf 6510288969) (lf 6510288969)) (node (lf 3424565) (lf 1071957876451164182) (lf 3424565) (lf 3424565))) (node (node (lf 120407060603027) (lf 8855473069064303984668) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 8855473095452583051340) (lf 1581121) (lf 1581121)) (node (lf 13134604255219359170628) (lf 104462732296200) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3408225) (lf 1071957877122252832) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 1026915279751708683) (lf 8781623053369664536624) (lf 1204363)) (node (lf 1351717) (lf 864790090139303988) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 138001058545686) (lf 57729796874309) (lf 57729796874309)) (node (lf 1657386792259289136) (lf 882809989965053964) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7527046280383705464964) (lf 105560230330379) (lf 8191327255104513048646) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 109958276907062) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 1130514568553513002) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 104463537405972) (lf 3178765) (lf 3178765))) (node (node (lf 3557007381) (lf 8855211860285916020764) (lf 3557007381) (lf 3557007381)) (node (lf 3959873587) (lf 8265123235300205346880) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868826) (lf 855766401699463176) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3440961) (lf 8191264178321450680342) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397525) (lf 900814488306368556) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 8412724223781565628506) (lf 5033730115) (lf 5033730115)) (node (lf 13208364209916567371846) (lf 999873890375827464) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3309929) (lf 882806693040783396) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 98965375320116) (lf 111063023091786) (lf 4630814725)) (node (lf 15369412773) (lf 8043699249423435006004) (lf 15369412773) (lf 15369412773)) (node (lf 118760746303624) (lf 138001461231642) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056419) (lf 6272568606372032331796) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 1080976068271767563) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1080983764853276726) (lf 1433647) (lf 1433647)) (node (lf 680003) (lf 138002266783818) (lf 680003) (lf 680003)) (node (lf 3195163) (lf 999880488116797460) (lf 3195163) (lf 3195163))) (node (node (lf 450583) (lf 1008892084880850972) (lf 450583) (lf 450583)) (node (lf 101167217918116) (lf 8043699260418551283784) (lf 101167217918116) (lf 101167217918116)) (node (lf 1008928926708908190) (lf 720650714149552136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 828755800259641370) (lf 3195211) (lf 3195211))) (node (node (lf 10805829787) (lf 8043681230626878980140) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 8855473108646722584676) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498697) (lf 7453151215494289850380) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391859) (lf 972878685722574886) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 105562444922934) (lf 999907981678854214) (lf 581639)) (node (lf 11208532105) (lf 8855419039062914973748) (lf 11208532105) (lf 11208532105)) (node (lf 981897982089117834) (lf 1130512368859136032) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056411) (lf 6125039689778361270292) (lf 2056411) (lf 2056411))) (node (node (lf 3288473613) (lf 1035947770391609434) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 8855337977568157040698) (lf 16040583343) (lf 16040583343)) (node (lf 5570617367) (lf 1130525565549002822) (lf 5570617367) (lf 5570617367)) (node (lf 3309863) (lf 747680006884605974) (lf 3309863) (lf 3309863))) (node (node (lf 1261056275651919880) (lf 981870486714220572) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1414162721943142426) (lf 8486529204579442917448) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101264032) (lf 7453250292487068925960) (lf 15101264032) (lf 15101264032)) (node (lf 3473749) (lf 84669375315994) (lf 3473749) (lf 3473749))) (node (node (lf 4362346513) (lf 981879283881033772) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311429) (lf 1130512367248523272) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177901) (lf 855768600991186956) (lf 16175177901) (lf 16175177901)) (node (lf 3359103) (lf 104465954062378) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 810742500255236140) (lf 101166881767472) (lf 548883)) (node (lf 2886000675) (lf 1080962874132054068) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1130485979774369812) (lf 1646665) (lf 1646665)) (node (lf 1080995317645164718) (lf 8191120057635816423436) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1663115) (lf 981886982677020730) (lf 909834883848290372) (lf 1663115)) (node (lf 102815948431523) (lf 981890277923356726) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1130512369261789222) (lf 5436465227) (lf 5436465227)) (node (lf 3350935) (lf 7969759133148945661972) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 126450951569419) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 8043681241621995257920) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 7231754255613330292744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 972881983183716374) (lf 3359031) (lf 3359031))) (node (node (lf 8043492070650799079562) (lf 7084360466799689891884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 119853881704532) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497435301) (lf 882780299124572168) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375461) (lf 882793493264105504) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 1080958476085461003) (lf 12752191568) (lf 1597587)) (node (lf 10773348923200854310916) (lf 8486367063997741006900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333810761) (lf 1130514567211335702) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507124990128) (lf 999903580276899852) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 253969) (lf 109960491597896) (lf 1071965570348154950) (lf 253969)) (node (lf 95119232770189) (lf 1008918473160097846) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 1130534359763107882) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293453) (lf 7453367392674450538516) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 7527082315773431414812) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 8855419045659984740416) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 8191029983444245594120) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 8781623039076013375510) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 1008900880973873196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644392003) (lf 1026940568922259546) (lf 6644392003) (lf 6644392003)) (node (lf 127008828350631) (lf 999873891047030792) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 882809991575666724) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221568645) (lf 1008905279020367883) (lf 130854232637520) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 918833287144243252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 137999044706330) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 675621313334919188) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 123151745449995) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 1080987063388209206) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 138001864179780) (lf 48933972254741) (lf 48933972254741)) (node (lf 3440925) (lf 6125039690877872898070) (lf 3440925) (lf 3440925))) (node (node (lf 10604437638) (lf 864776895999770652) (lf 10604437638) (lf 10604437638)) (node (lf 170427993702438) (lf 8855355999663247949896) (lf 170427993702438) (lf 170427993702438)) (node (lf 122610177917086) (lf 7305649318299359805448) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440973) (lf 7453250302382673575962) (lf 3440973) (lf 3440973))) (node (node (lf 10671579287) (lf 8265060173910305767468) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 16845881461) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621353597059760200) (lf 666609717644263436) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539315) (lf 882809991709884454) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1630343) (lf 9328820278) (lf 972888582937837642) (lf 1630343)) (node (lf 12416589989) (lf 8855446060660679245876) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 137999447556128) (lf 42336231399437) (lf 42336231399437)) (node (lf 2048236) (lf 855771900062990356) (lf 2048236) (lf 2048236))) (node (node (lf 5435957257) (lf 1026943867054456839) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 8855355991966666555450) (lf 62126769446959) (lf 62126769446959)) (node (lf 1540279456575832086) (lf 999910175803162698) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3309867) (lf 828755799991205910) (lf 3309867) (lf 3309867))) (node (node (lf 32437539397651) (lf 1080949679992766492) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004372998078634) (lf 8855473093253559795784) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6778806339) (lf 882806691161735176) (lf 6778806339) (lf 6778806339)) (node (lf 3408215) (lf 8191102054232423186464) (lf 3408215) (lf 3408215))) (node (node (lf 123705863954589) (lf 8855446056262632734764) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026930679425286276) (lf 137997836943368) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080994217999302828) (lf 6272613637970259607564) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3473791) (lf 1071957877793341482) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 864785695783780396) (lf 909831590145245232) (lf 1138821)) (node (lf 12013838499) (lf 8043618184630142189620) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 137998642053140) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 7453277316283856453644) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 102263910383674) (lf 909835981749305414) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 105560230330422) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 137999850209318) (lf 5302214727) (lf 5302214727)) (node (lf 3514795) (lf 104465953882132) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 131948912394247) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 8265060184905422045248) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224209946) (lf 5534689829625983565832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359035) (lf 7305793441184017317910) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 8043591158634331406380) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 123152416637012) (lf 106115691323553) (lf 106115691323553)) (node (lf 1062975421309026468) (lf 891787498379329544) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506533) (lf 1071944679627030560) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 864790093830291508) (lf 891820490707484740) (lf 872488965)) (node (lf 12148056227) (lf 900818887158333492) (lf 12148056227) (lf 12148056227)) (node (lf 99135754527527676485877768) (lf 137998776467478) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 811091) (lf 8191246158425383026700) (lf 811091) (lf 811091))) (node (node (lf 647179) (lf 1035937874518523976) (lf 8781650089261079969866) (lf 647179)) (node (lf 130304007577765) (lf 125351037141046) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 1130512369932877872) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244303) (lf 891794097059708948) (lf 3244303) (lf 3244303))) (node (node (lf 85771907383428) (lf 8412526031313100505116) (lf 85771907383428) (lf 85771907383428)) (node (lf 1482805) (lf 8855446067257749012544) (lf 1482805) (lf 1482805)) (node (lf 6510338079) (lf 7231817306008113594376) (lf 6510338079) (lf 6510338079)) (node (lf 3342661) (lf 6272613645666841002010) (lf 3342661) (lf 3342661))) (node (node (lf 87971467526284) (lf 864785692092792876) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235326147) (lf 1080983764853407834) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 6051198665889813790732) (lf 135805189808295) (lf 135805189808295)) (node (lf 3285391) (lf 7305676356389798494246) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 98965107064884) (lf 130854232637544) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1026919677798547508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 1130534358689366042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958517) (lf 8781325800401094754324) (lf 958517) (lf 958517))) (node (node (lf 1695879) (lf 7114227723) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 126450951569462) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 16845881424) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178789) (lf 7969714098252183502870) (lf 3178789) (lf 3178789))) (node (node (lf 2214780937) (lf 8486367050803601473564) (lf 2214780937) (lf 2214780937)) (node (lf 12953526453) (lf 1035937872303784008) (lf 12953526453) (lf 12953526453)) (node (lf 53332287299617) (lf 7305658325498614562824) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 855780696558796826) (lf 3178833) (lf 3178833))) (node (node (lf 14966579351) (lf 981879282807242796) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 1130491476527284232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030076801067) (lf 6493929530858903093260) (lf 61030076801067) (lf 61030076801067)) (node (lf 3219847) (lf 891803991053746214) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 123151745204235) (lf 122058542137424) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 1035926877456089140) (lf 101166882275492) (lf 101166882275492)) (node (lf 1495239061920104460) (lf 138001058660388) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 25636487262) (lf 8191075026037589147668) (lf 25636487262) (lf 25636487262))) (node (node (lf 9731940489) (lf 1035951068658057312) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 8412697184591615311930) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973385289) (lf 138003608223824) (lf 5973385289) (lf 5973385289)) (node (lf 3178801) (lf 7969786155846221561878) (lf 3178801) (lf 3178801))) (node (node (lf 85231410240267290920763402) (lf 8855419025868775440412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 1080976068271833164) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 999900281473581064) (lf 15504023779) (lf 15504023779)) (node (lf 3539287) (lf 792721502327144480) (lf 3539287) (lf 3539287))) (node (node (lf 123708011454621) (lf 1035922479409578028) (lf 123708011454621) (lf 123708011454621)) (node (lf 4899528771) (lf 1130485979237498892) (lf 4899528771) (lf 4899528771)) (node (lf 7584211047) (lf 855774098549407756) (lf 7584211047) (lf 7584211047)) (node (lf 810733704162213916) (lf 972881984525893674) (lf 810733704162213916) (lf 810733704162213916)))))) (node (node (node (node (node (lf 155653) (lf 85771235786780) (lf 8781541985277836836906) (lf 155653)) (node (lf 1008911880453079184) (lf 918833285130797108) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007486189767) (lf 1130500272888872972) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927759) (lf 8191102043237306908684) (lf 7449927759) (lf 7449927759))) (node (node (lf 106507) (lf 9329000502) (lf 122058542219358) (lf 106507)) (node (lf 1400875) (lf 102260219002934) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 137999715991588) (lf 130305886822541) (lf 130305886822541)) (node (lf 3227907) (lf 738671708118220820) (lf 3227907) (lf 3227907))) (node (node (lf 11879587985) (lf 1080987063388209163) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 8486529196882861523002) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332425) (lf 1130534363252768862) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326257) (lf 972878684648833046) (lf 3326257) (lf 3326257))) (node (node (lf 102815008792731) (lf 8486529180390187106332) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 8855446073854818779212) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876069) (lf 909831587460890632) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 101165807829024) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204359) (lf 981879286095626284) (lf 882802289357127728) (lf 1204359)) (node (lf 12013887651) (lf 8855274923874838855732) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1130494776001740822) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657386792662138960) (lf 101164465651724) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112711552966797) (lf 105562445086784) (lf 999907975236288582) (lf 112711552966797)) (node (lf 24741897609229) (lf 1008916274136809526) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 138001461362730) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 999900282278887444) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 774704903452196892) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 1035933474257272896) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 8191020976244990836744) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 891795196571336726) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635348) (lf 8855247897879028072492) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115221553312) (lf 126450951569492) (lf 106115221553312) (lf 106115221553312)) (node (lf 57731273252903) (lf 909801896888844296) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178857) (lf 765702101975515172) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630618117) (lf 918833289358835764) (lf 999907981276201030) (lf 4630618117)) (node (lf 11611185285) (lf 900818888634728500) (lf 11611185285) (lf 11611185285)) (node (lf 119310502109321) (lf 1130496975293464602) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023651) (lf 5682272796012252938260) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 1035940071326973963) (lf 130849266532432) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 1026940568519524406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 696403) (lf 1130534360165761072) (lf 696403) (lf 696403)) (node (lf 3424537) (lf 81370840432660) (lf 3424537) (lf 3424537))) (node (node (lf 1237015) (lf 900805692213346332) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 8855473088855513284672) (lf 101716973740181) (lf 101716973740181)) (node (lf 123710025195727) (lf 7305631303900850290696) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342663) (lf 855775199000576026) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 8855301941074556616748) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8855473106447699329120) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 855765302456254476) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457393) (lf 891813892429758502) (lf 3457393) (lf 3457393)))) (node (node (node (lf 73735) (lf 102263909990454) (lf 1071964476205285444) (lf 73735)) (node (lf 1035923583015338118) (lf 8412697181293080428596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 138001058627616) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16510550200) (lf 855768601528057876) (lf 16510550200) (lf 16510550200))) (node (node (lf 1187857) (lf 1008926172627337306) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 7527172404258653405242) (lf 16040452267) (lf 16040452267)) (node (lf 5973270551) (lf 1130514570298343492) (lf 5973270551) (lf 5973270551)) (node (lf 3162407) (lf 738672807629848598) (lf 3162407) (lf 3162407))) (node (node (lf 5972860937) (lf 918820091528314908) (lf 5972860937) (lf 5972860937)) (node (lf 172627285393450) (lf 981894677043822664) (lf 172627285393450) (lf 172627285393450)) (node (lf 15101313240) (lf 828755799051681800) (lf 15101313240) (lf 15101313240)) (node (lf 3375445) (lf 882790194729222170) (lf 3375445) (lf 3375445))) (node (node (lf 4362346525) (lf 8265123224305089069100) (lf 4362346525) (lf 4362346525)) (node (lf 125907840344261) (lf 138001058430984) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630361895557480490) (lf 6125012663782550487052) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473789) (lf 91266445082662) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548871) (lf 85769020735499) (lf 104465954111536) (lf 548871)) (node (lf 2885984291) (lf 1026919677798301748) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1130514566540247052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192058031) (lf 7305676342096147333132) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155211) (lf 864793392365174842) (lf 8191246189211708604484) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 900825483422728246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 101166210785318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293443) (lf 6494019607249497178132) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 125353654567012) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1080966172667363386) (lf 12953460909) (lf 12953460909)) (node (lf 15101272265) (lf 6493884492663606050824) (lf 15101272265) (lf 15101272265)) (node (lf 3473717) (lf 882809990636142614) (lf 3473717) (lf 3473717))) (node (node (lf 120409073885339) (lf 1080949679992946716) (lf 120409073885339) (lf 120409073885339)) (node (lf 21475369008) (lf 1008926169741606996) (lf 21475369008) (lf 21475369008)) (node (lf 13134604255219359170596) (lf 1071961174046523400) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3440993) (lf 882809991307231264) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 1035922481624170540) (lf 107764891713604) (lf 1335435)) (node (lf 29140078338053) (lf 8043645206227906461748) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 138001461198870) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192107185) (lf 891817189219811340) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7527046286980976582794) (lf 105562445267008) (lf 972886378143219782) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 1080973869248479286) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 138000118448170) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 999903580813770772) (lf 3195149) (lf 3195149))) (node (node (lf 5704491029) (lf 810733698457960476) (lf 5704491029) (lf 5704491029)) (node (lf 3691405347) (lf 8412697187890150195264) (lf 3691405347) (lf 3691405347)) (node (lf 1126021967331803290) (lf 7231799291609604079624) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3473729) (lf 82470352060438) (lf 3473729) (lf 3473729))) (node (node (lf 88521223397517) (lf 918828887084285996) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 8486511200076538052698) (lf 5033746499) (lf 5033746499)) (node (lf 13208364209916567371814) (lf 74773770665992) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3342697) (lf 891813892295540772) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9463472261) (lf 981883680853491723) (lf 118759604551760) (lf 9463472261)) (node (lf 15369281669) (lf 8265060178308352278580) (lf 15369281669) (lf 15369281669)) (node (lf 118760746287240) (lf 1130511268944838682) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056371) (lf 828744804740546580) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 1080976070084001868) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1026943867054456886) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 16845832272) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 1071938082557460500) (lf 3244315) (lf 3244315))) (node (node (lf 86871553228934) (lf 1026906483658768412) (lf 86871553228934) (lf 86871553228934)) (node (lf 101167217918100) (lf 8265060189303468556360) (lf 101167217918100) (lf 101167217918100)) (node (lf 123160269373598) (lf 6272631650169745866760) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260747) (lf 855777398023864346) (lf 3260747) (lf 3260747))) (node (node (lf 10805829783) (lf 8486403088396713525292) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 1080989262411546724) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 666609716033650700) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424627) (lf 999900283486847014) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 109960223064118) (lf 108864402686022) (lf 1122439)) (node (lf 12416589991) (lf 8412724202890844700724) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 1130514567882424352) (lf 1679437) (lf 1679437)) (node (lf 2056379) (lf 6272613642368306118676) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 119855827992666) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 8412634134196832010298) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375923735) (lf 138001997692998) (lf 6375923735) (lf 6375923735)) (node (lf 3326247) (lf 8191102048734865047574) (lf 3326247) (lf 3326247))) (node (node (lf 1261056276323024904) (lf 1026906483659014172) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105015911276715) (lf 1026930673317609544) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 7305703361494888349704) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 8781650062872800903194) (lf 3490133) (lf 3490133))) (node (node (lf 6510092321) (lf 8855419034664868462636) (lf 6510092321) (lf 6510092321)) (node (lf 1026932878649893058) (lf 1130514566271811592) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676941) (lf 7305604284502109274124) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 882806693443436586) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 94567328563244) (lf 1071957878195994672) (lf 548899)) (node (lf 3422871587) (lf 7084387492795500675124) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 1130494775867523092) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957436039342) (lf 765688909446594572) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1155085) (lf 1026922976333217803) (lf 999906875724660804) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1008911876090232886) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1130514568285077542) (lf 5436465223) (lf 5436465223)) (node (lf 3416479) (lf 828759098391920660) (lf 3416479) (lf 3416479))) (node (node (lf 12013707411) (lf 126453166194790) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 900825485704495168) (lf 132503030833297) (lf 132503030833297)) (node (lf 50033349713947) (lf 7305541231908302716936) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408183) (lf 999903580947988502) (lf 3408183) (lf 3408183))) (node (node (lf 8043618172539944263818) (lf 7379508371979579588652) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 1080983764853276756) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757741859012) (lf 8191237149027105013768) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391845) (lf 891800692518862880) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 1080958477897957420) (lf 122058542874718) (lf 1597603)) (node (lf 10773348927598900822020) (lf 864790091615698996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852041) (lf 137998776270870) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175186096) (lf 104463000731660) (lf 16175186096) (lf 16175186096))) (node (node (lf 385041) (lf 1008916276754251848) (lf 999910174259544138) (lf 385041)) (node (lf 130303739125925) (lf 1026932871938015286) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 138001058758704) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326221) (lf 882786896194338836) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626131) (lf 810733700471226396) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 8412724209487914467392) (lf 12550824099) (lf 12550824099)) (node (lf 6510338139) (lf 675614717875765256) (lf 6510338139) (lf 6510338139)) (node (lf 3178821) (lf 8781650060673777647638) (lf 3178821) (lf 3178821))) (node (node (lf 87971467575444) (lf 837764094328520748) (lf 87971467575444) (lf 87971467575444)) (node (lf 13356277955) (lf 8855464095949909688410) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 5534689831825006821388) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506539) (lf 104464611147812) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000375941) (lf 1008905281906409524) (lf 999917876880851032) (lf 10000375941)) (node (lf 1368103) (lf 8855355988668131672116) (lf 1368103) (lf 1368103)) (node (lf 58829174300739) (lf 999883787524096026) (lf 58829174300739) (lf 58829174300739)) (node (lf 1126035161941164210) (lf 7969669061156398088212) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695883) (lf 125351037141003) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1035953265466703926) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623812) (lf 138001998397510) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522845) (lf 828750302432985110) (lf 3522845) (lf 3522845))) (node (node (lf 2214780949) (lf 8043645193033766928412) (lf 2214780949) (lf 2214780949)) (node (lf 170427993702422) (lf 981894675970031688) (lf 170427993702422) (lf 170427993702422)) (node (lf 1843297) (lf 6272640657369000624136) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 765696604417376282) (lf 3457357) (lf 3457357))) (node (node (lf 12819095707) (lf 8412634126500250615852) (lf 12819095707) (lf 12819095707)) (node (lf 46734412128261) (lf 1130480481410842632) (lf 46734412128261) (lf 46734412128261)) (node (lf 1621357445551800392) (lf 8781316788803793485836) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3252619) (lf 999903582021730342) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 119852807667723) (lf 999910180702109770) (lf 1122313)) (node (lf 11879620745) (lf 8486529193584326639668) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 1130534359092019232) (lf 44535388872717) (lf 44535388872717)) (node (lf 25636487262) (lf 7305631310497920057364) (lf 25636487262) (lf 25636487262))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 981886979388637242) (lf 62126769446957) (lf 62126769446957)) (node (lf 1540282755110715414) (lf 1130525565817438282) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 3457325) (lf 7969759134248457289750) (lf 3457325) (lf 3457325))) (node (node (lf 50029725442067) (lf 8265123215508996046876) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078618) (lf 1080973869248757832) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 891813890416492552) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 7453250305681208459296) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454623) (lf 8486529189186280128556) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878448541828) (lf 1130534357481406472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 828750301761896460) (lf 1957999) (lf 1957999)) (node (lf 3506559) (lf 882809991978319914) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 900814488306286603) (lf 104465416454192) (lf 1204357)) (node (lf 15235063971) (lf 8264979113515059462196) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1130534358286712852) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856913489) (lf 792710505600253964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017453136398098442) (lf 1080966172666970123) (lf 8191264204709729747014) (lf 81000834017453136398098442)) (node (lf 837765199679471754) (lf 1080969471201902646) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 1130534359494672422) (lf 6375989323) (lf 6375989323)) (node (lf 3547567) (lf 882806691967041556) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 131948912394251) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 8412634137495366893632) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558295504352788506) (lf 828743704423596040) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391803) (lf 7453367393773962166294) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 8264952087519248678956) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1080987063388209236) (lf 106115288670369) (lf 106115288670369)) (node (lf 129757741613220) (lf 7969885227341442498568) (lf 129757741613220) (lf 129757741613220)) (node (lf 3539301) (lf 1071944679627227168) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 900818890580885556) (lf 909834889216999492) (lf 2483101701)) (node (lf 15369281699) (lf 8043681235024925491252) (lf 15369281699) (lf 15369281699)) (node (lf 99135754527527676485861384) (lf 1130534358420930582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 811059) (lf 8781541968785162420236) (lf 811059) (lf 811059))) (node (node (lf 647175) (lf 109958276907019) (lf 1071967769371410506) (lf 647175)) (node (lf 130304007577741) (lf 126450682986550) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 1130514568956166192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260687) (lf 909808493958610964) (lf 3260687) (lf 3260687))) (node (node (lf 98966516703378) (lf 8486313007608072929308) (lf 98966516703378) (lf 98966516703378)) (node (lf 1387172460461703204) (lf 8486529200181396406336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510338079) (lf 693629114774667272) (lf 6510338079) (lf 6510338079)) (node (lf 3162439) (lf 828750302701420570) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 8043645201829859950636) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 8486529217773582450784) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 6124985642184786214924) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3309935) (lf 8781415882289246978086) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 98963160465419) (lf 891820491110137924) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 1035926877187506228) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 1130493677161185312) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023655) (lf 5903651739295679725588) (lf 2023655) (lf 2023655))) (node (node (lf 1433759) (lf 9329000532) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1080990361923141686) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486509076) (lf 138003609010270) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195173) (lf 8191075027137100775446) (lf 3195173) (lf 3195173))) (node (node (lf 5972959255) (lf 8855301932278463594524) (lf 5972959255) (lf 5972959255)) (node (lf 1515701) (lf 109958277005384) (lf 1515701) (lf 1515701)) (node (lf 1585320401457315920) (lf 7453232278088559411208) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211601) (lf 101165405175834) (lf 3211601) (lf 3211601))) (node (node (lf 14966841503) (lf 1008900880974118956) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 1130493675550572552) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61030076604459) (lf 7231799293808627335180) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375485) (lf 8781541983078813581350) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13490004101) (lf 123154631229494) (lf 12751536208) (lf 13490004101)) (node (lf 96768164659336) (lf 8855473082258443518004) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495237412451287052) (lf 138001461313572) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3162371) (lf 720657311219318804) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 1035951068926492768) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 8486484160886587736122) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 729173) (lf 16845176912) (lf 729173) (lf 729173)) (node (lf 3211569) (lf 104465953898518) (lf 3211569) (lf 3211569))) (node (node (lf 85232590831888008332066826) (lf 8412724189696705167388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 8265123241897275113548) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 101164197412872) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 8781442900588476366880) (lf 3359067) (lf 3359067))) (node (node (lf 123708011454609) (lf 8855473077860397006892) (lf 123708011454609) (lf 123708011454609)) (node (lf 6912811079) (lf 1130491476795719692) (lf 6912811079) (lf 6912811079)) (node (lf 62129856897071) (lf 7453223273088327909388) (lf 62129856897071) (lf 62129856897071)) (node (lf 85771235541020) (lf 999903582290165802) (lf 85771235541020) (lf 85771235541020)))))) (node (node (node (node (node (lf 286725) (lf 981870486713761803) (lf 909820588586516522) (lf 286725)) (node (lf 1008911880453062800) (lf 98961684086836) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127007486173379) (lf 138001058463756) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927727) (lf 828755799320117260) (lf 7449927727) (lf 7449927727))) (node (node (lf 221195) (lf 131948911968267) (lf 1071978769856446558) (lf 221195)) (node (lf 58827831877675) (lf 981886979388424246) (lf 58827831877675) (lf 58827831877675)) (node (lf 129756131049668) (lf 1130534359360454692) (lf 129756131049668) (lf 129756131049668)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619))) (node (node (lf 792721505079361672) (lf 1080987065200279648) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953460911) (lf 8855464078357723643962) (lf 12953460911) (lf 12953460911)) (node (lf 6510288981) (lf 5460866824533992112136) (lf 6510288981) (lf 6510288981)) (node (lf 3375413) (lf 999900282413105174) (lf 3375413) (lf 3375413))) (node (node (lf 120407194837147) (lf 1026906484061798428) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565935485086) (lf 1026932872340865100) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139264581) (lf 104462732099592) (lf 57731139264581) (lf 57731139264581)) (node (lf 3318163) (lf 999900283084193824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 1008900880973791243) (lf 891809488611885104) (lf 1335431)) (node (lf 15235113123) (lf 7379562419573154644020) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1130496975025029142) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657386792662138928) (lf 101164465848332) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 6346382602072256233604) (lf 1008911876090232843) (lf 108858631127110) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 1026930672914726966) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1130511270018580522) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 101165002719252) (lf 3293449) (lf 3293449))) (node (node (lf 3556941843) (lf 8043555121041219354652) (lf 3556941843) (lf 3556941843)) (node (lf 3557187619) (lf 105560230494272) (lf 3557187619) (lf 3557187619)) (node (lf 120410684874907) (lf 666607518621007880) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375425) (lf 909809593470238742) (lf 3375425) (lf 3375425))) (node (node (lf 1279039888305635340) (lf 837764092583657516) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 1080990361923141716) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 909801898499457032) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211625) (lf 8191120070829955956772) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483200005) (lf 98965106884660) (lf 108864000032838) (lf 2483200005)) (node (lf 15369347237) (lf 8855337974269622157364) (lf 15369347237) (lf 15369347237)) (node (lf 118760746303684) (lf 1130500273828397082) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023635) (lf 6051207677487115059220) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 1035940073810214988) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 1035947767908483126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 16845881528) (lf 6107603027) (lf 6107603027)) (node (lf 3522841) (lf 1071938082557263892) (lf 3522841) (lf 3522841))) (node (node (lf 188435) (lf 85767544553500) (lf 188435) (lf 188435)) (node (lf 99517816152213) (lf 1080969471202246720) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195679) (lf 720650712538939400) (lf 123710025195679) (lf 123710025195679)) (node (lf 3539273) (lf 7305658335394219212826) (lf 3539273) (lf 3539273))) (node (node (lf 6375596059) (lf 7527172396562072010796) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 1080987063388291168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 7231790286609372577804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 105562176487478) (lf 108864402489414) (lf 188423)) (node (lf 11879637157) (lf 8486484157588052852788) (lf 11879637157) (lf 11879637157)) (node (lf 981897982156300426) (lf 104464343015456) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16510550200) (lf 7305604288900155785236) (lf 16510550200) (lf 16510550200))) (node (node (lf 1140957193) (lf 1026940571136852058) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 900822185693216826) (lf 12819226791) (lf 12819226791)) (node (lf 6376022087) (lf 1130514570432561222) (lf 6376022087) (lf 6376022087)) (node (lf 3211559) (lf 828753600967917590) (lf 3211559) (lf 3211559))) (node (node (lf 5972959241) (lf 8265060165114212745244) (lf 5972959241) (lf 5972959241)) (node (lf 172627285393434) (lf 8855419050058031251528) (lf 172627285393434) (lf 172627285393434)) (node (lf 123709958062240) (lf 855777396815904776) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391829) (lf 882790196339834906) (lf 3391829) (lf 3391829))) (node (node (lf 6509830173) (lf 8412697176895033917484) (lf 6509830173) (lf 6509830173)) (node (lf 112713432342661) (lf 138001461084168) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175177957) (lf 6272586616372495335436) (lf 16175177957) (lf 16175177957)) (node (lf 3506557) (lf 1071947978161913894) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286731) (lf 85771235967004) (lf 891813893100847152) (lf 286731)) (node (lf 3422855203) (lf 1035926877187260468) (lf 3422855203) (lf 3422855203)) (node (lf 1035941177416278150) (lf 137998105378828) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131957436235982) (lf 7453250294686092181516) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1269899) (lf 900822189384204346) (lf 891820485338775620) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 918839882200645686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129756131000460) (lf 138001058676774) (lf 129756131000460) (lf 129756131000460)) (node (lf 3318163) (lf 7453250299084138692628) (lf 3318163) (lf 3318163))) (node (node (lf 5570224147) (lf 1080989262411497483) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 7527172407557188288576) (lf 11879686289) (lf 11879686289)) (node (lf 15034163400) (lf 828739306377019400) (lf 15034163400) (lf 15034163400)) (node (lf 3506485) (lf 891817189890899990) (lf 3506485) (lf 3506485))) (node (node (lf 120409073868947) (lf 810742494550982700) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475368992) (lf 1026940568519524436) (lf 21475368992) (lf 21475368992)) (node (lf 13134604253569890156580) (lf 7305793433487435923464) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490145) (lf 104464342712352) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 94565113888779) (lf 108864403341382) (lf 1597579)) (node (lf 55528894341157) (lf 8265006135112823734324) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 1130511268676403222) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175186156) (lf 909831587729326092) (lf 16175186156) (lf 16175186156))) (node (node (lf 7527046286980775231620) (lf 918844284475113544) (lf 8781623065464292442182) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 112155823800374) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1130525563669954602) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 104463537602580) (lf 3244301) (lf 3244301))) (node (node (lf 3556941829) (lf 7084360458003596869660) (lf 3556941829) (lf 3556941829)) (node (lf 12550840499) (lf 8486484164185122619456) (lf 12550840499) (lf 12550840499)) (node (lf 1126020317460381850) (lf 7305586267904576503816) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3506497) (lf 1071939182068891670) (lf 3506497) (lf 3506497))) (node (node (lf 86322065875085) (lf 94563637575724) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 1008926170412744794) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526599) (lf 8191327221019652587528) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359083) (lf 101166076264484) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000343173) (lf 981883684142137396) (lf 122058139484240) (lf 10000343173)) (node (lf 125905692565637) (lf 8412634130898297126964) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1130512368456482842) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 855766402504769556) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 119852807913483) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1035951066443415606) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 138003608961118) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 6125012669280108625942) (lf 3277083) (lf 3277083))) (node (node (lf 86871553228934) (lf 1080949679992520732) (lf 86871553228934) (lf 86871553228934)) (node (lf 99517749035156) (lf 8486421118188385828936) (lf 99517749035156) (lf 99517749035156)) (node (lf 1008928926708908190) (lf 6493992579054663139336) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342667) (lf 7231889373497756303386) (lf 3342667) (lf 3342667))) (node (node (lf 12819112095) (lf 900814490588217388) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 1080990361923174502) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 7969660049559096819724) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473779) (lf 101166210678822) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1237127) (lf 9060384822) (lf 1071965575716913222) (lf 1237127)) (node (lf 11879637129) (lf 8486511179185817124916) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 137999447359520) (lf 44535388921925) (lf 44535388921925)) (node (lf 3113076) (lf 6493974571253223391252) (lf 3113076) (lf 3113076))) (node (node (lf 2214731785) (lf 119856096428122) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 8486421110491804434490) (lf 1450033) (lf 1450033)) (node (lf 1540282755513466950) (lf 1130534361642156102) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3162411) (lf 8781397859094644441110) (lf 3162411) (lf 3162411))) (node (node (lf 1261056276323008520) (lf 1035913683047972892) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 105015911276699) (lf 8855464086054305038408) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 792708306576998408) (lf 6913040483) (lf 6913040483)) (node (lf 3539285) (lf 6272631663363885400096) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919820304) (lf 8412724198492798189612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 918844288368394372) (lf 137997836746760) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676909) (lf 7453178237092054122508) (lf 15906676909) (lf 15906676909)) (node (lf 3408255) (lf 891813892698193962) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764092583575563) (lf 882809992380973104) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 7379535397975390371892) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1130496974890811412) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317645164718) (lf 8781415867995595816972) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 80999653353768227677749252) (lf 1035930178205564986) (lf 107759119499332) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 1026926274868150326) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 137999850012710) (lf 6376005711) (lf 6376005711)) (node (lf 3449251) (lf 855780696156143636) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 1080990361923141643) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 918839882737614912) (lf 12953460881) (lf 12953460881)) (node (lf 1558297154224275530) (lf 7453115184498247565320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424567) (lf 104463671820310) (lf 3424567) (lf 3424567))) (node (node (lf 8043618171440365453450) (lf 7527082324569524437036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691389105) (lf 1026943867054456916) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757741858980) (lf 882780300735184904) (lf 129757741858980) (lf 129757741858980)) (node (lf 3424613) (lf 891800694129475616) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 98959670804491) (lf 12752191592) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 8855301945472603127860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 999881588500840470) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175169712) (lf 7453367388276404027404) (lf 16175169712) (lf 16175169712))) (node (node (lf 647185) (lf 1026930675263766600) (lf 111057654382666) (lf 647185)) (node (lf 130303739125901) (lf 119852807913526) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 104465416757296) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162383) (lf 891794095449096212) (lf 3162383) (lf 3162383))) (node (node (lf 99516339626117) (lf 8043591149838238384156) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 8486511185782886891584) (lf 12550824083) (lf 12550824083)) (node (lf 6510338139) (lf 6272586614173472079880) (lf 6510338139) (lf 6510338139)) (node (lf 3195205) (lf 1071939182069088278) (lf 3195205) (lf 3195205))) (node (node (lf 87971467575436) (lf 8043618180232095678508) (lf 87971467575436) (lf 87971467575436)) (node (lf 13624713411) (lf 1035947768177016922) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 5682263784414951669772) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539307) (lf 104464611344420) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 1026919677798285323) (lf 122058139566174) (lf 11074117765)) (node (lf 56628540137507) (lf 981883680853753908) (lf 56628540137507) (lf 56628540137507)) (node (lf 99739700883462732043010058) (lf 1130525562596212762) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 8191029990041315360788) (lf 958565) (lf 958565))) (node (node (lf 1302663) (lf 126452897726548) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 125351439925302) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623764) (lf 111063426048074) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178785) (lf 855771900197208086) (lf 3178785) (lf 3178785))) (node (node (lf 1543675913) (lf 8265006121918684200988) (lf 1543675913) (lf 1543675913)) (node (lf 170427993604118) (lf 1008916274136907848) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332690018385) (lf 828753600028393480) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490125) (lf 8191120065332397817882) (lf 3490125) (lf 3490125))) (node (node (lf 14966579355) (lf 8486421102795223040044) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 1130485978969063432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621357445551784008) (lf 6051207673089068548108) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3449251) (lf 104464745562150) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899020805) (lf 119856096297014) (lf 111063425941578) (lf 4899020805)) (node (lf 12416491657) (lf 1026919678201331764) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104516) (lf 1130494776941264932) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3129454) (lf 720657309608706068) (lf 3129454) (lf 3129454))) (node (node (lf 5436088337) (lf 1026943867054456843) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 1026922976333430842) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 138002266128458) (lf 1777753) (lf 1777753)) (node (lf 3506477) (lf 828759098526138390) (lf 3506477) (lf 3506477))) (node (node (lf 50031738724379) (lf 8412697168098940895260) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 981896874993287244) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181459523) (lf 101164197216264) (lf 7181459523) (lf 7181459523)) (node (lf 3473751) (lf 828759099197227040) (lf 3473751) (lf 3473751))) (node (node (lf 106113677893777) (lf 1026915280154820652) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026932878649892996) (lf 666609718516678668) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129856929895) (lf 855771899526119436) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539327) (lf 891817191233077290) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 94563637493771) (lf 999903582692818992) (lf 1335429)) (node (lf 11476983971) (lf 8412553066105004310580) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 1130488178931875862) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856913457) (lf 882806691430170636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479126669) (lf 1080966174479351866) (lf 909835983359918150) (lf 112710479126669)) (node (lf 1417261) (lf 918844280247222326) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1130500274902138922) (lf 7449731147) (lf 7449731147)) (node (lf 3383707) (lf 891813891221798932) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 131950724382826) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 981890277923520576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12765570287405265141786) (lf 7231790284410349322248) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440955) (lf 882787995705966614) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 8412526040109193527340) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 1035953265466703956) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 8191246156226359771144) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 828753601907441700) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630585349) (lf 900818886352863243) (lf 107764488208452) (lf 4630585349)) (node (lf 125905692565667) (lf 8265042163909842763828) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 1130491477735243802) (lf 119310502125765) (lf 119310502125765)) (node (lf 679987) (lf 909804097522712588) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 1080973870792310856) (lf 118754235842640) (lf 385055)) (node (lf 130303739076749) (lf 7114227766) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298454544) (lf 138000521101360) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293455) (lf 7969903248337021779988) (lf 3293455) (lf 3293455))) (node (node (lf 98966046916740) (lf 810733701947621404) (lf 98966046916740) (lf 98966046916740)) (node (lf 1387172460461703188) (lf 1026926275271098432) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 778331) (lf 693629116385280008) (lf 778331) (lf 778331)) (node (lf 3211591) (lf 855771900465643546) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 8265006130714777223212) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1026943867457142880) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 6272559594774731063308) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342703) (lf 828759099599880230) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221798021) (lf 98965375500340) (lf 107764890861636) (lf 13221798021)) (node (lf 11745419427) (lf 98963160727604) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 1130494776672829472) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577667257) (lf 6125012668180596998164) (lf 16577667257) (lf 16577667257))) (node (node (lf 1695903) (lf 131948912214023) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 131948912394294) (lf 16040468655) (lf 16040468655)) (node (lf 6376071251) (lf 16845881448) (lf 6376071251) (lf 6376071251)) (node (lf 3227941) (lf 720658410730946582) (lf 3227941) (lf 3227941))) (node (node (lf 5972877321) (lf 7527172387765978988572) (lf 5972877321) (lf 5972877321)) (node (lf 1581241) (lf 1080973869248577608) (lf 1581241) (lf 1581241)) (node (lf 1585320401457315872) (lf 8191102041038283653128) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244369) (lf 999900282681540634) (lf 3244369) (lf 3244369))) (node (node (lf 8191210140627843104918) (lf 1026915279752036396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 1130494775062216712) (lf 112713432342723) (lf 112713432342723)) (node (lf 1630363545429098570) (lf 7453160222693544607756) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391869) (lf 909818391173873702) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13490069641) (lf 126452897726518) (lf 130854635290704) (lf 13490069641)) (node (lf 101166211170440) (lf 1080962874132480052) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871749) (lf 1130512369127571492) (lf 130305886871749) (lf 130305886871749)) (node (lf 3187075) (lf 8781370836397368541204) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 123154362876000) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 981886980462428218) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510288969) (lf 138004682096720) (lf 6510288969) (lf 6510288969)) (node (lf 3244337) (lf 882806692101259286) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897477251082) (lf 8486511165991677591580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 981896876067078220) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 1071957875511640072) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 104465953980448) (lf 3391835) (lf 3391835))) (node (node (lf 864779649745649808) (lf 1080958476085968940) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217785703672605851654) (lf 1130493675819008012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 828753600296828940) (lf 7584210991) (lf 7584210991)) (node (lf 837755301926486044) (lf 104465013997610) (lf 837755301926486044) (lf 837755301926486044)))))))
set_option maxRecDepth 524288 in
private def p32219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177428989ea9907019c60885dd190627fc2fd89fa990717743358cd1054231046418c850a26187c5dd4cd198c6056c5f1400d801a309a608c2d5011232f46408c6d19ea0a8407a84a522e100366308c9f188a32bc65580f505a2021c08684a50a2600324dbc66d23210a26338866d0512304404689b7193a0b9c66882c32323087c14e51778cda465a64ec9b7051219c43368c9d037a45dc63a919b058633161718388993b32746628cd18cda46441c04c9d936e3274608808d05120a7c338866d05de0b0c171829d006233fc62d8087234632cc07a8c75232633428d1c66d05c63044046829d004e457c248916501c607746824cb3859e01a4336917d22e126de4db81bd18220a241598cb301120ae466282cd03ba34148b281d9187a019c0e78c7501ea031435b867f0df60a7c17d866d22fb0e2c1c047018e021b925fac1ad233126de8be89b723462fd24dbd18f01b226da8d1c27719a133e63ec86e4982330440688cf898230a248d0919b18ea19c460882c719f2076461e815b234533e614491a105ba19b467c51a384ea2fd267cd1910709321e3ed86ca9823304414491a1233631d4074917705ba021414f866d0cd60abc14e8c87006200d40218cff18b6067c04b86ab0cfe1b248d1838501be07740ec846b1a0a30f467c810d0a2605f28d1c28923224686338866d058a0b2404882e304320a728cfc4a90aa546763ec873c8e9b125403581c7018a1adc33f875b0a6a12ea345c7db0d7100360be86cb0d9e1a0c34586b90e9a03140068456a337073c33682dd07360e12144c28919a14666336866b22ff023c0ca4c1d87120b741d24289851201b406c8bf5232645fc63a42898cda30748c98289198a465e1cb8380a32719b40e7839907090a268c48cb305120a846438c1d18ea09dc5fa917fa31e07648b5c15b187933fe0ea8718983b0a248c48cb30cda037416e8cc50542321c1c0839918ea26dc13b8bf4936f05840ad8c1d187a208e088814c8e031f6435042898cda33fc380828907011c063358825104645fc8c48cb3019607740ec81d5039e341461e8c5b021a45ac8c942898cda0e241c59189196619ac3368cff136e27ac1448825104645fc044870099ff462467f8cb28e03033407082dd198a1c0463a839919a146563f687c8a32733e488484ed19dd46461cb8cd0a31319b48c0c091230133fe0449183071646248bf866d07120b2c17382dd193a33140348cfea2d303842a94cffa2d233fa8c7c66d0711463634786eaa31715c42ef869f8d3e1eba8c4c1dd0a7e34128c3c7ef0f631f843d851858dd6031434786bea30719b41c051738cda19ac8b9518185c60a628bfd17722fb31d4668917b8cda45e61cc8380a2ef06f4336866b037e070462d8c3d22eb023c8b94259842609628b9c119033145c617d916f818a45b637d87d90d6d45a633580f905f61bec33f86b7018a124c24a91628e0319b433580f505f61bec380867f0d161adc36c80c522ca34142a7855503de066c8b4819518b545ae62d8c7522d24594043866d0cd6144c4f589b7051205f436586830d72031407b8cfea2d3066c0ce819f183a30448b3c055014d459633584a1093a458e677910919f1458633680d701b20e228afc66d01961f1606683888d331a643e2515d8fd619da8adc24b1b511c66336866b0707023c0cc4381870603741c0469d8d3a1c6289dd13b0e35456611082230ca9455e8a5855ca2ab0d7c331515380fe11228a8c1e70abd453e3f586788e131f84384514d87fa13ba3f5c7eb0d3f1a7c3eec7dd0cdd452e34a878aa27f44fc2af51498d3e1c9a8a3c55f0cb213143c6912f09ad1a6e3c7869b0e5e0e3a8a2c1ed071d450e39387138fda1c4a3b4c6590d2f1da434b87e38fc619ba8a0c55d227f1d9c3f0878a8e171c2c1c786970e5544f63f5913b8fda1c1a89cc33f21f719bc87d870aa26f07a489ac38f0fbf1ca434ac6950fbe19ba899c4c5223544c60a583548f9b1f34320512f8fae1da2896c7650efb1fb43be512b83f615aa894c6970e2e0d52893c7650ee31fb43b851258cda0dd41bb8335052d1b4e36991238fae1c2a185c31d0616038a890c09f03f206da88fc22705ca0a5a88ec1f7013e06da88dc5012233052c27851178c9619ca88ac2e30529444e1708296a2231fac3f687c0a21f196427d84c509a9443600e803307dd086e10d821906f1442e1ba8379012208641718296a1cf0ef487351098126129c1de846a9b530d641a54423884636a420f8d9c884710cc6d684231b35441e17e91058dca1f6437d43798cda0de2881c0cf01be0802219c433083a3682204c073081144060368101010143fe197834aa1fb035406d80368b23195c2c887978cde1e5c87dc7d70fc5087610d821d0ca943e603984a7081143de03986610cba104287ac4b101c543ce0e8854a8ccf197433350f1820201b42228080840f044409d4203840e032c10150ef8a1a19a2876c105063d43ae3ec875aa1d30b7c30b50e78126129c231454d849616722a4c54d01be1522872c66f071a1f7c3f08728a1c709441208036a1c3114c28b90df8cde1df486ec7ed0fb9436e1728298a1b3087c14a47958fc21e5286bc5f10ce54356229851ca1a71fb43f550d18242064a867c2f50c5543361958364a197421c83585a91fa9432610f82e104c9431e29a84c90a2d) (ReplayFast.packedGroup 6 0x1ae434186cb02fa144c2a98caea2f7462407c8cac9907462464181c122f63182641c06905a2320c8b751c5a3d2153c5ef80690512127c0458c050f720b44338829f23424714161827719622f8430f80f122de06f40e08c2317ea31828e2d1a1011a0a7c8f48bdf0512127c04587b9001a19c4336866b0c96190c171829d23c600c467f91eb196603d461f86310b7e31cc30f85a3177247145e78453014a2e2a8f5c1c1038a30fa8f4cbdf0512127c0458c050f72003433691e9184e02441718299053a478c14f8031184233fc07a8c1f037e32ca8f4c5dd23b1479e37891a5a34a0bf28ecc6710c96190c31885bf1876301e30f85a3179d153e6028c2b1976478c07081cf0cda0e0460381c5039219ac624854f199d301e6028cbb23c60b8c33683810716073c144849f0f7232846088c0717ea31241448cbb23c60b8c65085dd17be127c04587b905a219c43198ccd01f218848ec51e585422ffa8ccc04f22012f7e0068bdf191d45e633581c50392310c64c854f8a9e46625efc00d0cda2f7c8bc8c5e97bf0a2400687b9180a47946448c2500ce127c04582d101ea070464d861f22de0a8463b827702b62f7a8f2cc2500ce127c04582d10cda02441718299053a0a7c0188cff188607148f18c5f01ea45bc30f8c9aa3c719b45ea51e1992a16a467351df8fb61ab28b7d16f05f947762d485a319d9476610980690cda19ac5dd91d90cfe1bec8be82fea3b703e464b50dd8c8219bc86e87c8a3b31adc37780c502f20a3a8ebd0d30f25465632091950f2547563cb858ca3a7015c05351d1811201a41098cc3051a1b9c3ed86f0a34f469c374517383f60e92629c06919851d162568cfc85ef0b443358621238e0bdc1438bb7011245cc64b8ce918a6330c25187450dd1473e33691b9179d473664a8bed198603c488349fb93f617e405e51cb81d60a9c17e51c9811a013405351c78cda17e458451c58cda19ac5dc8b0b02ee262a8e1c04d009e06e239ec03b234601ec12d86a1002a19fc39e83fe8e8b1a1c0bc91c08d271d1406286930d81468e37286eb0cfe1a3c35087432345470635d80c4a37f31ec168866d0cd6465c6228ca9195a2f84251862117722c2c0bc91bb818a1adc35d867f0d0e1a843a091a3a34601ea8dbc7d50e8146a60ec918ea33f1bac3c38742a2e701a40358c9299e30224168866d0cd633c424c8621179e2ee4585828705fa1bec33f86b70dca03146618179188533c63358c9719d2330c25186eb0d1e1d0c1ff83ad233e33c2662c2090539330e109825a980b07645f1c06f02a51ee660287b917c603bc8b98c62996b06c40ff47b9801a0a248d48cc5196a322c64f8213236e0b5c03486710cda192c32182770c6216fc66182c30b46096c37486870f7232fc30e89fd0c1246e61438b0aa35330140e78c6301ee32fa65dc66d235131762768cba980b30140468289236e003464582d700d219b462e80dd037a07546238087018a1aec34386e91986168c12d820904260a7464f4c5d980a02340068c8b051246ec6628c9f231e03848df8c5d237146fe10982d700d246fc8d98c47236e0b5c03486e90d0e1aec06281c719fa3302662c66d198946f62d483fea37719b40438089188e327c38c82e300620a728dcd1b705ae01a433680c50d761a1c374838905c6327c10991bea2e719b48dd838098bb02348b98c5d17ea318a602c289236e003464582d700d219b433591a1180a46240428c9f070246f48e091b9018a0e2406980e122e6318c8e18c2918ba07248cc8cc10a9f07ec2a75173837e070462391731851470e33591b3188e071c2a98cc0a383084c16b80690d761a1c37491bf84b6168c66151bd8cda0e0460280e918c646ee1cc8cb4a37302140de81cf018a03a463151b78cd6127c2518cbd221232ea8dac5dd075a144c22d51b3811e45ca67ec66b0aa5003633682e7001a33460de838893ff188430f8cfc817b27f430089fe801b0a24668800d05ce19b405e8bd5839e0e2205ec66d235246848c482e70cda09a4138838107120e2c0ee81d9017a46cc6088bfd17f6056c5ea51b398c62f8c0ad8c289823022415180eb001502f633580bd093e12942518c11236344246754cd1801a46848c482e7051219b46688388a35f04240868cff188946b604b82fb23571ab48d2c7db0df9003600682690cda46940e791a9874a0e025a2cb470c022d128d3c7d50d754696173918e8e071a3c38151a380120ffa005c2d10cd60bec8b886fb0016019c035867f184e30c43779109051a17746195197810e02246224c7b81f203c45f7400d85ce19b4006838898bb311c0e28c28984731140e28c2697bb02340d89166801b07640e7800d184631740ad8c7b04e22f72006c1cf03b200346318c2902b62f8c1388cb4801b0a24173808d136e0034668820d05aa02240e781d903ba06f4038866d0cd6192c32182a123220e04132838b05f616f437d91090cfe1bbc14685dd1866019c608519181ea03e46374cd1839e07540ec81dd037a327c6228c27195e3184168808700ce129407a80c50d6e19fc37d82d10cda0e041c582ff1907187c65846cf8f761b3a006c03119fe00d400f867105ce02344db82c3051219b433582610702457c1c4838b0156029c06f81bd03ba07640e7846d033611ac1d282710c6200346418c291846307c6198c390542)) (q (ReplayFast.packedGroup 6 0xc441818b470b9231245a1471b871a452438d4c498b7e170c257861497b331248cd8c3f196209e48d48bd9183d45ee192833d8cb60cf2654c5390cf131066548c4099a3331c134826d18fa0a8465c4ca98f720a7c8af8ca5196630b46638cd105420a9465c8c0904f232a45f34c0f981e33628bcc15b18d1459e66c849f19c5457e047866d22bd3346663808f053e19b463e827704e62f9c65c8cd118120a8c6528219053533466598c2d195332a4668516183aa0e22620c29f0cda312c8c48cb1071231140ec81cf183e30fc6248c4117b3056c5ec515f85360a6401880dd0e3133de104829a99cb072c5fa4c4184f209dc62382a1188132ee65d8c69039606640898cd182ae306265dccb3196b056c6164cb383a646ca654c08f0cd619b408981af032d1ee6658866d03aa32a43dc838499630bac16e800a8f73075433687b9060e0e223dcc1d50f720bac8c74ca983aa19b4177800b194f0bac1c44c9386560d9a5eec0fd17b9321662285dd18a1320e31b86148d071a0c5eb4c7b8c96190c5efc5c30c312f5e177800b05d619b48c1868f97aa0e92341d18905de2f7c00582eb232646a48c780df037a07540ee86190c2a465c30d8c7b04e216e43418c83184e2f5c6108c39059a0194347916e99071a0c0338c8318c231c463582cd094245ba641c06719060b348b7868f02b62fc2641c15b17c11a3e250849d17d61a3c6734c7b8cd6192c3218c251912317c64c85c300ce0b3407a910922de127464a40bd8942127405e4c5981f6472260bc0cb01a2459a5efcc1717be0bac8c9918923220bac167825500d2192c321918f01be077430c86150c3607542e1919707f231648b7867f093a32ba63cc06f03b2053262cc2eb059e01a465984910c3218542cf861b220e330a60bcbdf05d619b46684bdf85de002a5e5c399020207fa4ffc325182d27ee0de8c61037e070462291b3184d1a963ec86ee8a9f153c8f28c028d1f19ac884868782b630c233fc66b1956442465446038faa1ba22a7c2a7054631e217bc7d50d4902f664a91091925002e3368381017a00342a78c9505121ee4602860317be3224044866b2212324c25186430c96171c8ed8c2505ee19c4336838b0732317c0e0800b0c62326c143861f0b422c2a301c66b2212324c2518c2500ce476c168866d19760e040e791e30716038417191791912022406286b7192e19fc31086fb05fd02f660282890f720b443358069017a458465d915f23c6034c07082e30c064424235802100660e9c1db8cff0d0e30c46178c27094616a466186eb0d1e1d0c1ff8413083602045eb4687a32e19ac884806905a232846648c490426128c2d481c504b61ba434386bb199a1b9607c80c48c0702f42a78cca817b01a417b854f180a0a243dc82d1001a19c43258643017a09dc31885bf0c0630cc5f68cf70c3e168c0ad8c6d23260b8c65591cf2399180e13b822b00d20b44336866b221231ec8ee86e513f6091c12189ff122e2ee45858bcb14fa180c8b78657064a05e460bc33d22760d9a39ec7ed0e351b96335910923ba2f7c63d82d10dca187c8e3828719611b9603491cf0c062f846548c271962056c0ab842718c2305c39e81cf23260e6460180cd196902f617b854f0f72003414486710c96190c31885bf017a32046428bdf0c3e168c1618c79239e27ea05ec64b0ce2165c13e8c590dca2f7c16180bd0c3e17dc65882a113f502f604980bd05420a9c6548c03196216a407d804d179602ac2c48481194d2f7e049866d0cd6320a372c20b00d20b4433891e119ee2f7c12d89fb0c3e1b94161867f05c61bec8f182fd01ea31b262cc06d0cd6442467b8bdf0c3e168c05e8bcb2342162407d804d19ca11040404bdf853e0a848c48caa85ef19b41c0854f180a19b433582f717be30cc613809319052f7e17b854f0f720034144866d0cd6192c3218bdf012644242e38c591912320e171829d006a11ac639c0df07113166335910918b20b8c65485a915b7052c56d4c598cd64424049866d0712037c0ee846b006a0a746548c2389da32ba5efc66d1956325404882e305320a748f1829f006231b467f80f5038231441c4808703ba32cc2528cf485ef153c5ef8ccb001a2f7c65d91e301c2034c14487b90cd611ac0198cff191e190c325866b2212171c338863305a233242d48bcf05ee47425efc0890a9e30143dc800d051219c4335864b0c860e6431885bf17be47646038c73038233dc07a8c232212128c6764c0f8cd644246744bdf8cd6325464d91090c3e324c2d08bce8d0703d40788bda8a9f1ee4006828917be153c34185dd181e03d48c1839918e5303e14486830bba47a42a78bdf093e022c3dc82d1001a308c0de81c1038a320c1518c73073219c432586430c6216fc5a282f5179e168c6078bf518b12d165a185fb1689320e109866d051a1bbc33f86fb22fa0bea639c6710c96190c31885bf180e31ca611c06905a219b406286b70d7619fc34386fb0dd2330c1c0838b0bf60bfa341d1e90a9e2f7c0348289093e022c3dc82d1238a46248bd868318c2070406286bb0d0e1ba40ad8be104ee32c463c85a30416096a341c2890f723014045849f17be153c8f491c522f6320c8c491af00d20b440e791930732033407081ff03361a0c5fa81ab1806305c1538c7904ee055c5f04683811619ac6118c45018a) (ReplayFast.packedGroup 6 0x31435c87db0e96307c23583a722121aec3ea87411842317c6378c6b084246f2610c6bf01a219ac06f81d9094a06f40328087018a1ae43ed874b183e119c23691090d6e1f643ad8cdb19aa156421084ba983f021c252866b0cda2f4c66c85130bba2bfc22d836318252fee35f81cd168b03bc8ff46bf98222b8437781bd01ba0344032866d183e309461c8087168a47a435f8c27053a00d45fd8c3d05ae30845e880f101ce47ac6144c2181be035c2cf85a9082230c25fdcae10dde307c6088c3901a2037c33680dd0d7e309c612829923d22d1404381bd00ca186430a859f17f62f44167831118512f468c2825a8d7f2b846088c3923d230945a286ef183e021c0de80df01ba01941698bd1187a18642cf825b0dd61e1c35f80c517f703cc61a4bd195c230941698c11187247a43778c1f010e2f440de80dd00ca19ac3368bfb1866144c2ee8aff06c630b48f18c2101de031435c87db0e96116c609c3b1076643725fdcb450dde307c04381bd01be0344032866b221211ac618803300420e9c1db85a9185e00fc20d83ff0e7e1d043ed87d50d021aec00b80c5021603bc0738c1318422fec0d8813a98232b840ed81dd18592d1606e80d10cda0824109829d184d2b863778c611896056c63491fb1062051406e920523fa30fc0328cc718222d146718ae1197203c46314ae181be037430a861901a219ac32586430cda170c8848cd90a262b845988311053226f41438ca4968b1bbc6258087106206f406e80650cd60b5c2528b4519721f8412d86eb0f0e1afc062914901ce33646048513239e2cc42ee8ca4968b0b5c03280f1018a1adc35d87d90faa1bec37482ff04b6186c2fb859f168930463778c4b010e20c40de80cb01ba0344032866d03e20e7465c80f1059e318c67184a522e20a7c14c8ca518220a8460491d318f9318e16780df01ba186430a859f0c36096c88282fe98c303740ad8c3f23f6037c8f1918319860b3c16982d718c6318463a918906261852661c0df01ba0344032866d18ca0e5c63180f1240231d430c86150b3e186c17f86ff0faa1ba412d8cc3198948062fa800a987f056c37780dd240a480462591e3187d48160e881dd18d1480606e815b23fa0e2c8fd80df01a219b48c192011062043404381bd01be037406b80650cd6336c0798497018a1adc35c86bb0fb21f6c3ea86a10d021b2c3a586e904b6167c30c8ce30b5233548848cd90a2605f40cd9205074e0024205841300f5481606580d100ca005c22b8039007611b40548c08a29319ac8a447e18b46337a3e5c7e10f961902901c0f319b5480616782d305ae32e46528ce305320c4430a51ff81e631ba8feccdd23c631c28fdc15b01ba317c8f18c90a3f30bdc37f483181ba03443368209042620c28fbc5550a9147d62cf86188cff0224045867ea3e70b3465c51f181be037424d849f19d634148f7c5b90c3102f633580bc8cff13b433f5149a21245228f6c559097d33166628c60a34f056c6385165894a45928bcd1a704b91bbe8bc81d50ddd47ae8e78bfaa3d319ac24e84a1186644246185179839607548bc51e585ba4582345c017018a1a2c34046f38f0e1bca8eec11123b1476e16f8618a36708648d951d980de076c0a747398faa1ce28e8c11118f1473e046866d05620a628e6c6b9018943ae06284bf21d61ada8e4c2df0c5d2f660488bd8a38b0f8487151b38cda0244157829aa35f0bdc35751a98992469629a85188517022414551a18e32044c0dd517d85b20a725ecc66d17b1315e3f7871d8fc21c72624c7630e4a1ad2620c08d01fe0ae48e94bd9843e0b8414e468d8f0e1a324ffc65b13fd2d0e3f7877f8fc21dfa4dbc6bf01891d9e62586ef996630b2347c7790f221fd2341c7e10ecd0b16192833e832b19ac3368c4116861a0c162868f196632e461680670dde31a407a81c1032a037406f81d719ba2f64652829d136e00d4648846b059e3364045849d22de186c623c61518912f6607a8089059a2f6467186150c32186c2cf916f23a2128464885b919a92f662528bd8832b32cc61686ef18d207040338cb9058a19ac3368199032a00c401981130376315c6528c4722fa338c5ec8491093e46462358cd897b30b3404480f517b145f66168c7b096212bc66e914989da335263dc6711905311e65c8ca5059a022407a82c50cd603842358cd9188e0ba464891d10426167c146860f0de2186c8d24c4799723294166808901ea311c6714c57996630b40e080f500ce19ac336915f053a029407082cb05ca119c6718cd90116311e24f8bd9988e45ba377c2c5197219ac33681cb033206545fa80310226066c6048c19010a03ac02080970d5a1aac3ed87d90dfa1bbc5ec829d05960b9417e8c4999c6311e3108cda97b330240428cb9194a0b341468213041a324463e8269198d2f5e65c866b0cda0e2c1d181cb033206545fa80310226066c6048c19010a03ac02080970d5a1f6c37e82fb05960b34418c29d19491a3e3418c4a858b19c4048808d058a20c2341c66d07022d0c62087b9188e1a0c0058cb10cda0e2c3478c43059e01a4658866b231e464c06f81bd03ba30fc63d8c5701ea4424628808b093a45c2341c683234202346588671136e2f5c13482c2968731045a187b918822f645a1ccc705de2f4c66f90e50c9609cc338859706be09b432189c3167e))) (q (q (ReplayFast.packedGroup 6 0x2f4261ac6710cda1884319860116192d1616c91ce8d0f14fc66e86870a7e002c05e866d05ba2d141c244519846025c228817582ea005a619ccd5070a0e5c66442898512338a611c03b01352fee2498065075a2fea609c06517f710841ff4b45872e333a418c0bd231d1d363ad84bc8d0f1a1c3a682eb19b91d3605e866d07123372378c38919b11a1e043866b0e9a024c255846708da20c416582eb19b61a1c37848318ce21d34049866b0956119c23583b7091e00a405e80e301fe31ea3a6c513017a19b46538cd88ddf19b404882e5053a00d433584ab08d51afe2cf8bd08d0f03cc210874c82e7031401e8c98817b05cc0e792030179077e61e8d0482e72d1405ec0bd0dde037c06e866b02e6077c627910923de32120efc1730dde02f45ec9197037a037c06e80650d0e077c0e681cf03a230cc61180c50d721f6c365874b19aa47bc3358cd5221232946718c2d021a06041b18bd319b2304c22d41df97f602f45ec883103be037406f817318660a2416a86bf185745dc650483183be02f435f817318461a1c3778bd9232e06f403280c5106245dc0ec8c6502b630aa418c6b90fb61d2c3659197037a19ac418817d0026329466a8ce32212116c66c483181960344335819b194a338c66a8c69221206740cf8cd9183230242ee805508b211b405441df817a05cc61186ef17b2465c0de80df01ba019441881df0ec607643928c330d831b04062468782e61a1c0e781d10de130ce61782d519aa47bc6714c2f97b23292343c68717f707742998bfb18d11a1e6178687234e30e2343cc2f0cd6144c343910918da056c619468782e61a1c63541df8d7e02f437781df22ee05cc06f80dd23de3322617c17303b21bc2611c0df01ba19ac611916519d647c46234c23a3de33ac24b8ce8982f19ac8b1483182e602f406f80dd0c2a47bc30d8ceb18d633b46308ce88de319ac66a8cdd2212144c66c41738dde02f45ec9197037a019461a8c3b02e6316c6228c4d05aa03120b9cc35017a2f64335866d106205cc60b8aff184607746528ce30de2177466c4c238cd620c40b9866d182e2bfc6118c3507f21bbc325864303be0a2430085bd15f9305e6118c1703ba32d49024c179062308c61d8c350dde02f45ec9197037a019460b8c5f0189305e617883198460784418417382e6308c61d8c350dde02f45ec9197037a01946208c5d018a31d460b4c5d98461afc37780bd17b2465c0de86b90fb61b2c0be810d18ba30b2620cc23187630d437780bd17b2465c0de80651882031462f8c7583ba31c665282d519c5317e05e8bd90dde305e0ef8c1705113106617853303ba2fec9024c2f98461afc37781df22ee31940ad8c2301be03443358c390a2630cc2358c75076e30ba611cc3b186a1bbc05e8bd9232e06f4032814503b2317c6528ce305aa031435c87db0e961bc48da8cd88de31bbc05e8bd9232e30ec0de8065186a338c65282d5018a037c068866b08d631d41db8cd282e705cc37881e1039a20c60e78c9b18e11bc637881dd1061305e16a8c2290631bc40ec86bf22ee30ac2768cce8de3066c61d8c350d7e1bbc05e8bd9232e06f40328ca519c631a416a819d033e031460c8c090d72310460b87db18fa0a7c34086f1106133060628c998d6e1f64350807a989b30d437780df01a219ac642846b18ea0edc6264c3d89da30f2642c0bd17b21bbc0ca8c8518b5116e2ee845a9847308c6134c758d6e1f643508065007e106c03d4c3b986a128c2508d0503a2076c8b58c74986b30ec250849519f607440ed8c6f02b630d264bc55921d530ee64b8cdf03b2077461d4c97992e31c464c8c69039a326e2768c2c99331afc8bb81cf18c931c69028cdd039e31c264bcc970a6607745fd4c978d7e325c66e9177199d325e21380df01ba185430d86190b3e019464c81d909da325a64cc0df01a219ac66d8559097e1d7c3ea874107fe0e9c1d69190992f078435f86ef03be31768bb8c2a98530bdc3af46bf817a037c06e86bf197207640ee800d185233048f78c5c9877340c2768c3a98c7109c03291ba988f442467a4c0f86c64372418c0bd17b23294377919701be0344032866b007a083400b828d074e17748c846bf906202f406f80dd0c2a003435f80df01ba311a35fc0bd01be03744188615001a1afc5ec8cd119491afe05e8bd901be03744188615001a1afc6718c630932127c2518c0e98c71bbc05e8bd9232e06f4032916e98bf33740ed8c2c98630a846524c118d6e03125fdccdd03b632d2418c6710c6d1afe8f98ca4817b1afc0e6883118be03bc3778c43010e30c40de80651822326405e80c50d6e1f643ad80df01ba2fec30a861b1936325c630c559086e12fa570d16d05fd20c661880df01ba2fec30c859f0d7e07340ec8c1115c206f4032876718d220c466e808701de2f4461fc66b093a128466c910919a930c606f80dd17f6185435f81d901a219b461f82cf05a632946188cb8987f1afc0ec8c9098630c4414c4bfb8d7e07645fd8c2199c60b5c6484bfb8d7e076467186bf03b230445fd8cdc983f46c467a4bfb97f61afc0ec8c1f1842324461881d9106130c625281bd00ca021c0ec8bd10b52167c06f80dd01ae03443368cd5194a0a7401a841098431afc0ec86ef1895307e35f81d90dde312c5fd80d101be19ac35f81d9039a12940de8065010e) (ReplayFast.packedGroup 6 0x19c431983af1971077e009825902e605d41fc86430c96171c3388633017a19ac2a98cb90dd2077c03786868dd318846154687817a054c0ef425982e6004c3388687002605cc35d80bd0cd62ffc12c46bb8ce2305212cc1730842004c04380bd00ca2c248f980c50d761f543748c9113f609642cf861901b2052c0a98c2c9613176c58482cf19212c260b9808700ca031465286ef05ca47d458445db802632e20b9c01302ea19ac338817317b2300400686331972176c5ef8289194a12a4310874199b217745dd45db82ea004c0b98bd9180200343388633197231c41d7c421010e019433580c50d6e1ae435d87d90fb61f5435086cb0e8232945fe836305122f4c3108bbb0bb6180460983af21b92ff60ba808700ca2ff2600c0e1017a19b42588c1f01c202f4336838909560384009808700ca19c460091f3181d3006617817387f2004c0ba864b0c8619c40b986330b8e0a246158621180232e2615c66b177618045dc417381c202f433684b102e6307e1c48bde82e7038405e866d071205ca600c0bd01c2463a0b9c4b119ba038406a84210026021c032866d1802329414e8219192232e463e82cf02e5303e0628b090b3e302e31b8610980312ac07084210026021c03291f3018a1adc58487d90b3e1d6c308861b10612ffe2a98bde968b0f7c224401380260b6c05e866d07122d125fec181000a01ea5efc1c719b92d16663826d00252c2635d87d50e822fec66c4af1817a0b743368385072e466c63246f1a2f2031222dc2d304b1004e00980bd05ba463a009ccdb0026116c2488bfe88b7324400980bd0cd6154c0ba8087095a12c42548cd5051233642d483ad17f6116c39f86bf8fb61d2a233c09105b2038a1d9c09308cd004e0ba808700ca19ac378801315de33746488cd5038e01cc8848cd90766308414480c50d6e1ae43ec87db0d421d2c22d83a7002a317420986be876702f416f86150c320ecc2cf8cdf194a10dc16989fa95df19ac24b8493183d1afe35f840a93f7019406286b70fb21a8403d800717a10ece336809105320c5618a80e28763041410040138de205d404380650cd60354070849119ba2f4c66a81c7221212bc66c8c210512031435b86b90fb21f6c35586cb0e96116c004801307620ecc0c089fb181e32924fdc66d168a0a64604829f08e2026a22dc45b08ae32942388b4518111bc60ba808700ca19ac325864307f2125421086f117be30842e38cdd19220a240e389fa8de3108424a83f902ea021c032866b0c96190c66e8c91038e1bc41448c210b8e27ee2d480c5176e1adc2fc87d90eb620c629c84be8de312540ba808700ca12ac66c83ad0de22fec2d28cde8de31cfc3a087db0faa1d2c35d8457018a11c41698c09168a32920bac17501de03c40798cdb197e466c637469385d620c2343c2eb190505d6343866b017a05d42a9446b8cd61146049846a82eb1a1c25684b102ea335400580bd01c219b434384ad186605d634384b102ea336c00580bd01c219b40ba8cdb070a0e5c66641758d0e12c4299845102ea00345e9914e82eb1a1c258867108a218cc144817505aa108425484ad0922021c0b880650c96190c33685c70de2177434980c502f21ab42fd8b0c8de302f40328cbd23c233c2349c6bb0faa1d0435b87d90eb610843358bfb0b52322c2a486211871114634384a908a233648bb8cca88a3114434384b1051205d425686710cda17743498b090bf618bc58646938c96190c2de44518d0e12a407080bd0cda1bc424880870d0e12c4144817505aa01940bc80c50d761f543a086b70fb21d6c210866b17f615242aa85fb097d05d634384b102ea11445ec800d1949114634384b10ce205d43198421051212a4256849101c203540b8864b0c8619b42e3869305320a7c22881790d5a16a461a8c8a8d5b19b48e38b0a88a31ab4043806508a232f4310916e8d5b0b4416b8c8a8d27019403a8c9f191216a48df417582ea2f646158ca482eb1a1c2588289095212b424880e101aa021c05e80650c96190c2e386ad15e22bbc0ba8b45194a32248cd82d7189a27ec3494175981205d48cd81bf17f92bbe338809508e2122c5774af18cda32ac8f08cd90532471c1c2831316152bbe3368af10c022bba356c6870922038404380bd0cda05e40bb8c0b0d5a05d45a28ca5070a0e5c65041758d0e12c414484a90922300c0ba8c0098171a1c2588289095212446558c9502eb0b5c0ba46ad807611c404c86ad0fb61d746054c6b80e20b6c0714bdf8c96190c5ef4c6185d247ba62fc0650d7d3176032800900f530e62aa84be982b0ba46414bdf85be2f7a605c66b084247dc25d4bff817a33f2228c08700ca031405e866b075a11448b480910d721f6c34086b70fb21b6c04380650cda0a6414e829f003e00c4104821918ee00f400b823102160cec09f8c1488a3024403280bd0cd619b42d4855301c20a741048bd082eb02440438065018a1a1c05e866d05b246cc5a28299053a0a7c10481750e8a339c35c87db0d021adc3ec86ab010e019463f8c0b007a11420bac08700ca031435c87db0d021adc3ec86ab17fe00f461c8c9518020eb40ba4c3980ca30e25ffc6b90fb61a0435b87d90d56021c0328c8117fe0eb401d817582ea025a626c5a917f632b2623c67105ca320a620c66b017a30ea61ec66b187712c42a94c398b52)) (q (ReplayFast.packedGroup 6 0x1cc41c747e787760ee432a47e5838e1d223edc7130e0d0afe15f86728fb31e3c2ae47d7a33e0ffa3eac08523591f360348bd08de301a437847c780d6468a3dfc49723d91ef6336910a8f7702146114433886a10ca03dc06500f5163e32b858e82f7021c0bd409b810a026a146c089051905f6043817c8303021c0c043ff80d60ffa04bc085012d0976034825c88af022c22b4099810a026204ec08501390d0632d8340867f196c19f43438cb60d0a26cc65909b1137632c84dc89b7196426d44d78cb2135a147c089051d135632c84d48b17195c2c5458d8cae16323d4c7d70f991dd63eb87748e2f1f5c38b46c58fae1b12342c7d50d091e463ea87a88dbf1f5436f47498fb2304233ec7d90cf91cce3ec87488e631ccc39847238e661c8a388c7330e211be639986f88dab1ccc36a46c78e661b1a3c7c7910f1d1e163c887848ef31e443bc476d8f221db23abc7910ead1ece3e387b28f471f1c3d147558f8e1d523ccc7c70f311a463f686908f5f1fb43d7479f8fda1e7a392c7250f7d1eb639287ac8ec71c943b1473b8e4a1cea3c3c7870f791eae3c387aa8dc31e1c37046d98f761b62340c7db0d011cde3ed87368dbb1f6c36e466f8fd219ba3e9c7e70cdd1f463f2866e8c831f4c32047cf8fa219023e4c7cf0c811a463e48640802f1a4400b46898d12005a342c685002d1a0634080168cfb19f400b445b80d2116a162c65b05892f2e0e78bca97c3024488f4bdf8122444a5edc0912229118e0498462815f023405740ab811a02aa232c09308c911a6049846884cb01c4132429d81220a7214ac09105290a5e04882968533024414c4bd78122436214dc09105350dd633683748a5719ac295452d8cd614b2297c66b0a5d14a63358528881701cc205408180da0202054c08d0151029e04680a6815b0234056414f80de053a1bbc66d06ed0dce336837297a7023c8684193811e064a0c8c08f0321065e04781968a6319ac298440d80e61032207c073081d1b9604886e4961319743304afd877a43e2578c05321e12bbe03890c895c300345f84823801a2fba3f0c00d17d91d9e0068bea8e9f00345f4474b801a2f823a2c00d17b51bee0068bf28deb17b433946eb80de208a374c11102a301bc0a846c98f8e1bd20a6c06f0299054e03781cd02a51a360b28f288d0f07442b18200882301cc20845db8ac617660e885508a9f440c2a844558e4a1d3a0ccc7d90d9105e666385db02f2066466c425b810a03ac1538043012d0666047866b0ce219b422c806d04e209dc12d81cb17ea04040cc82c9003a457c0408cb90a9e2f5c321820505131434330425b99661a1c04581710ece32446348cb919be31f40e082cf01ea082c12d871901ba037c0eb8cdd187e2f442cf85a30c320a2212dc20b059e022c0b881950212044c60c80470bb22f4412d84550d19176604585a30b4a0a2466a84af0bb2336a346c0170d1a1baa372c66d22f91ade0068be48d0f019c0348c2482f305e40068686829b07340a646ad839a038a343cbe704e2331a28ac4af18c105e60bc8c4a842b024486d41798bb619c40438cd9192232e410a85150512459c34381d119b618cc07c81790d6e331a0bcc2891922192c32187450b8e335437485a902f21ab235bc00d17ce09dc63e820b059e01a43f08bd08d0f2b8428ac51503a230f22ecc20b01f2124c16780690d0e2f4435b859f0fb2183c30c86fb0c360b9461882fc8a2b32440438bdf19ba12746638cb9001a2f9c13b8c7d04160b3c034867119b603e45e8859f0a2a0b946054515997203e463e8ca5054245bc3118cde842b176c66c8c690dca459c1448cb901ea06fc64882cf00d22f4c043864b0c8619c431885bf19be1d2c2d18c070a2a2f442ec821521b92b8666e85130e970a2465c864b0c8619c431885bf19be187c615474185ca1862372c5f517a64572062c0c50c422b82365c51521b91af65638acb0b922b1235cc06904b51a4e35e80c48d0f124c37245db88b209e46634459801a2f9a1d7c30701c5096618480e2817b03841c4400d801a32c433680bd071200320efc2dd071100360068767189619ac336808f197505fe31084bc82e74674350400d801a03c40798cbf02e600340778af082eb1ccc398839482e7480c00640138b862bf2006c013001a002c349800d99b6003424a849909262bbc6208c16801b004c0b9800b002619c40b98633001a05d42ed825902fe02f43358bff02e630842ed80130ce218cc0068175010e019433682891922077c31086e90122167c8b78bd1053e33da0bfc5db002619c40b98633001a05d40bf825997b2077e335828919aa329431091090e8105fe2ed80130ce205cc319800d02ea05fc2568bdf0cd605d40068173002619c431985db02fe442461080e101aa021c032866d051233643108bbb22de177414f8299194905fe325864319de171c3744173817a19b4653800d002605fc0b986ba82ff003405e866b02e62ffc00685db02e6004c0ba808700ca19ac66a8c912212311c1678cd9194a031410986b918be1f6c30c860f0d961d2c06980cd0c3645bc14f82a30542302463e80570156029c236819b08b20a1c0bf4173895e3352006c01302ea19ac32586430ce20fe412c863302e6003464e85c70dd230ac64585a90bf22eda0b9c173017a19ac5ff825903be2f6463881750026) (q (ReplayFast.packedGroup 6 0xc8c095833ea41b0c8c19f520b811a023c0dc51fd811a023c8fe520980360234015808f240f04fc0dc5205850e2212901ce35054a3eda70cc2a5054238627d4d0fb22f537ee6fd82a31f514806049808d091539b62b8858c9bef034c06883891bed39860488e612402067c0d08e6ca403398404680911b7e06746f951ff81a60344049838902f147f60fd81b6a3f7141c8fbc4c709ad2016402812d0256212a402c7fb026220128fac32b0e2644c28f9c4c509fa135a8f8c14b09fa04b4278912709ad47be19f87110edd47b6046808f036d47ae26490d4a3d31f4434c8624a3cf1ecc39051e38fa21e642c54e61811a02440478de71e76068c7304bd389362f4a8ddc7d10d3218a26fbc08d011e37ae6f591bb1ce606846fb51298e3a1c5279fd1290fe137ae6f58f3ea3c3131c8e9d0df0a31473e046808f1e7a37a40d18e62a38f0c9489c51bf805603440a751bd8f521fc2732c69709a937ae73281a31bd546ee0ce819f1b8946d602c80aaa367196c34a51b18c0245728d7c28706cb1f7439e8364844b08941138654a35b158c2a851ab80d2082c33e51a7811612743a451a388de11d471742b181fe0ac4055519f820a466e0e780e288ff11fc3395197820a07440715019895e103a14ac2d9055e086414a4ef5873a0e6480c4ec980a20202749c5710b1d396e238846f1b8d392e17a90e48d1b1a34725815702ca3ccc2ee8ef49c973a4c0af8e4b0bba396a749ce930bba3b228c8cdcf02be36d25a1cb430a31463e07e8dcc85170a841454bf18bba2fc28c4c51308ad461602d813ea30716e4132517d8d9e1ac404c4c29985212f28bcc09105c6038a8bbc3b500b2121405585ef07e945b6394838e851b0b3410682a1051945ae25185a107fd45a68d582fca2cf074c8b2c119029d43c625390f0a2c707541b882e306fd45261b88bdaa23f1e143fa91158bf219d2889c2bd221703fc0555107a2461caa882c2870bf2400287cc0a5037543ae86986749a0b15bc2c64cf5898a13e426b479f8f3e1e4a474c4c511d133c629c8cb99952157c484c78f0fe923a627c8ca909ae44bc3f848d9861a0e92462c35d069922061af86688287090c1a5413d8286007409e47838bf219da28fc7830a3e32e44844783918a23a4043808b0f0a33d228fc881118a23a4043808b0cc2190c264853f0a3e1e0c3d98cf10ce5220646288e909ee021c04588d9098a14fc64f87810eea220248bc66f0e460da2489c2e3070d23163358913118a245a652c7b31961244e0458089122633bc3d990eb11b1231604580850ce6179c65285e912121ed446287571a0943d62588616a1e30ef420550eb8cb21f4286dc65921b31a5c26b50d18cb21a5c88750c98d2e137285ac3410c7a163a84dc5e70c6d0fde32d87d087db0fb401083f68c571f4434c862a9ec70edc1f74f298cc219142cb4f1586463b46388833c910313c40a588809d7f0cbc1bc4e1d8d061e542c5863b09a9341646c83d308f9340e042808919a933c604580890bce33c448b4cfd8fba1ebc2f14cfb86460d5267bc7d10f66179267acc9f11b133c64898cef8bf2178a38fd12f0e3d33b60fd83a099d71e2c2ae4ce9831a14aa673c57f006d146e29b851a99c7021c0458c9f098e337e3c0912f09ad337618c83a48ea707b42b043158afe15f401b4305860a0c5223cc3cd08f21d4c897910e99b307e40f980e299ab0bd41544cd38d921c82668c1330351333e37c82aa9997092c1a54cc98daa19ba662c3130c65330e192836a997f195c3ee4cbd85ca32ee10c8296994f022c0428ca69973195c3e94cb5811602246504cb18cae1f42656c30d073d329e25b847a994b022c04485e71212244c650c5710bc9327e263851c993b0b8c1b89160993701a43a191b7231a470400786b89933023407e80e2992b0ed421f84088f931e8c3e44c91992a07146484c959da207247b14c91838e3c52645c0f301ce03c470e4bd3875a109c0b9c3ff02e601ea291c4ad03962f4c29181f90a95322601f80f1086201ea642c0eb08e6011404d4c839c8216a471c4c81809a02a2246c5f109192f4e2918bd298ff033c06686148c1318742d0860898fb044c0e581ab03212fc6150820d17e131ee0e7820498ef31dc24b84a1213531de85a8495213931d60198115022e1044638c5af0b6a1952637c62d063d1a3663781570d1931be728815f1d7d31b61e083bf0ca91c0638086b898d319143314c6588860202630c4970e911bce8d78098851f0b4c109808900d226dc379828e8d5b01bc3564c5f81ba07fa62ec5e90ce531360e781fe98970df40714c4783ba30d2620c13b028604541a54c3f8ab612ea61ec7e707e530e616785a30c3e182261ac2eb21e930ce256840e986312b42044c2f864a0d92616c475013130ae1f985ed0915309619e8c238e121ca41c64c2182c23dd260fc3b5081130661da83ee982f0b3c2d1861f220e1ae23a6c7490e9930561758616982704d411d8036982343ec19e4c0f876a1042147c28f06c20dfa605c5630cc130261b0817a843b08741294c0785ee01ea600c6910e0d2ffe2c48e3e8faf16943eb8c5297fb0ea41ff4bf585d62fce25780e297e30b348f3828c97df1d6c25d4bed85d60e1a5f5c7970b1d2fa6018811b069a094a5f3c3e50bda445c2ca4be58d3a19025e8c6950e291fb60cd8c588fd3) (ReplayFast.packedGroup 6 0x429603686fb0ce5428e00690451e3642360368daca0ab36942398d189e37104c03680290032107c20c8d9310463c6a822c00d082601cc036802900321d9c6cd904508563c6c6c75045801a01b40398da0801b203c006841b085a01cc03790a51e46158c92c500f884e41427c9c437208d0036006880e9f2310dc8474d25805200641f985ed07dd00360068413005200646928f1b87e61bd41f74d2580e601bc7c88421211a3c6c2b18d249f23425478f856302b63e4a21acf91086a10dc8564f91a14610e48534f818832364a79cc57b0b2d1f663ec86749ddb106c84b4edd80e6429a2e2c5c50c8a17026d7c1c11e71352677f815b1f0134ce7f782a3201d34960ad8f90916b17c4052848e9147082c925486f81b600a443748a1875a115a43fc1550abd21be2f4846490cf01cc0368d75083e35f2407c80f0296219c0ab815b116a13dc039806d0a1e11241e4887910de131489f84d8901f219c69280d710fe032410288b509ee01cc0368d331142058422488a30792131440784d89a67036c06b806f1a6505ce00a800702e534ce2a88edc90cf219c037806d01ae036c2a88d3290cf052c06b887f0192081406d806d10ce15446a4486790fe219a692c0d710fe03241028d251dda36bc7f1814b10cd3f8e039806f00da34d420f8d2e9ddb01cc037843708423c940ad8f969b5f01cc0368d4b083e35126afc5e70b29235e037806d1dd921fe039806d1b5e11241e4835f116a13dc331865d24d641146af905510fe235c262814b24ad36be6d7835f1a4a01b493590450842107c6d94daf90da052c6d74edb8bde19ca6d7c06f06be49ac78348b5916a349476d926b00e601b46d7842121553b6e93688b501ae03240378fe306be0814450886d02963b6a937c4c509a922d645a926d80e601b42254c258646309245ac5010a0622d2935c0db01ae1542934c6150b8941562d290569fc7036c06b806f1fc641540af85511e0d415606d80d70aa241527f1c0db01ae01b42a88d7a9ddb3b547768d1d00de01b47b9c1551a513bb60378ed500da350276aced502b605847264ed59ce2055c76a4e8b9a6205546914e7b82b63e1a692c0db01ae03242a88eed1a4a3dcc72bc35f0409349606b80db0aa2009400c8d25027e0d6c7454d2580de01b472b8d3302aa349272bc06f1cf6058472b4e8b81ae036c2a880d900de009400c83871fc639ec0b08e8b1cad3f8e0368d889ee701bc0368d491cf63b72776c0d701b615446fb8fe301ae036c2a8806f10fa21fa73dc0d70192009400c815702b60d7c1028e7b1d170d7409f4d5f81ae0324038806f00da009400c8d5f1dda055c0ad8fcd1d163dcc09f835b04093f8e0398071218642942d28fe2a4cf43ac3c4504580e64112932c6790fb31f643fa52638cf249861c687310fed497e0c681b490cf21e40f68866a4bb1c2419f48a1916a07b4450525b82b60584729525982b63e52451c8d103da228a92bc4f124ab449c26a52538bde1672928c57b0b85493e262924d224e446a926c13119e9492e16787cc8f8f1f1c35c5143a2860e3a924c20b248f0b5c35c52458976301e603875ea487013407d8080a48312bc205523f81be033c102523d819e033430c523b876e118a91cc513030126de03381c9136d48de02e83f4a46b04740a75233a25e1caa918c4ab078a1192917ccd90ad148b6916812b026225b2916c93b025a296a915c66d0ce542d61e890b509b218ec31f858f24260cfa85ac76b0ede1e6438890b4a4530f44913c5710b1541660e791789ebf14dc7af863b0bbe3ea68c386749ebf14dc88f8ed09e9706dc0da805501553bce2bd85949da314dc28b4e5187c20fa401b4e458cb63ea2472ced10f39226e2a5808d01220c3412182c090ef090c1a847ff8e0201ea2a5c54b06be1ffc33180d501a6197443b8549112e239444d86190c02416246ec6011e15203e3b2877109e11ffe43291bf012600ac00d808f23fa1ffc448813b098a04b40a591f11c8a394429985130a5a224a2a5d1bf0a963d2c8fe880f0ff2024c015801b011e04ec41084c5025a052c8f88e451ca214cc289852d1049203e1af91fd237e237440782870122052c77948dd86be0354068808f11ba14440bb85530a7e3d7a615c093011a00bc00d8c2b091123761af9227050e024c04788ef0a5a14bc46e8533098647c2913c0d301a202441c48feaa44b04b48f952238aea4372910c659240b0cac8d751ad86be034c06883192359473e2b7865721b946b61c4839e9e973d2c29988e50126023c2964ddda35a37842378ddca35b11c42398f1e9e970d7c06a80d301a20e242a890349bef197433148e58a7e14e4472487d82963c1a43bc0d501a2024c04786470aa214c22a5c35f0126023c6fb887d0a9621dc4398f4b0a6614b27a5c6590fa61db4046808f09f2131462a81e109ae04940d987fd033a473a62ad14b0abd152e2a587fd10fa023404788730cb206e4092869719e9152e0bb887d0a220354068808f0a9646a429a878518aa1f4a6fbc35f1bee47f43fe81771e9620526fbd1fd0ffa0d7c06a80d1012600ac00d808f10ee14b429786470cca46b409d8df69e97024404792051e95487e86986768f9f1f3c90ec76d09a9486e2f38672a433114c8635217863218da731ce711cc6067c6e152158bd24802909c7990e19484612382c0a41f))))) (q (q (q (ReplayFast.packedGroup 6 0x330a37bc0cd019e0a5c01a84648173069c154847b0116021404480b907ef24741fb85e7121608bc15586f70eae22aa05cc2a9034e196c042808910ba230405c8811045619bc667880c9023021c04580891ea6075c0428e0f0bce196c23d881108da020c7d188c901fe444c8059007236a006402690031ad610b42c488b908920c2425680e291930224045865b0c6a17d467e40b991820aa40d3885d0cb620445ef80b9019a0a5c14c821906361706043808b010a17046f7870186e2232a2e0c0fb04f902e6154865b034e20445ef88c110ba179c00780b901160214464872f0b82386c470821904a60a5c71f805100be0b9468b8e371c8232242d187008b83021c042808b1bde075c5ef872f0c5a0b6471f8e41052e168c01382270a3e119c25685c091c3021404580871bde075c041827d00da18d446dc4b105ca038a465c08b010a38ba464cbdf08f611b4055801f009a015c14b82d904f9230615481a70cb611ec408846d0162004400180bb010e022c0428089095211941d9803500420edc1e283bd0a4a23046f38f4f1ea202ac07d8f551a6e105403d86a1233a0ffc2ba8cf69183021c0428bdf05360a5c06682e305ca02ac1ba8df11bda379432488618b52171c28f485d8cb611ec408846d10a720cc2f987d1105f022c04280890d921d543d982ab08fa179411583c90ada1662415c4ad19291b4e369833e902317bc2f58853121d203623d808b010a11e441985e7105632d43da8757118111e623d808b010a17bc2f5890f196a1ed43ab847d07a623821fbc91d0bd620ba0d3c2a907ee2044043885d08f6196c0428ca7120211e42b581e103f6069c406485d902211ec32d808b010a218442e87d10eaa22ae23e83d311b52186455881108f6196c04580851086340c43087d10eaa230623e881f87a6207a455c8111155069e66481a687ef1d541fb48bd810a022444a8817045e0aaa23cc81108f6236c23c850d117911e60458085096a11e2430c82f10bb17bc485485783f615a2408c08b011233bc34fc65b0d3d11ee32d808b011211ec2f385ed1192232c34f8cee88f711ec32d88c10bd2243c485869f19611ede65a822f199e1eda23dc65b10ae20442f8847a90af0224042822f0556210e37c865b0cdd204632d8810907f04c48f9481190a620ba23dc85311910aa615488430bda2042154c08b010a0aa441f8ca510c212d423d87510f5e425c42e42a985522046408885690a71a7c65a42a9994a2184154808b010a17b442e8843212e1ed43d987570fe6329c23d88530c4242b485fc50d0ac942b62998674a12f32944308cb1811602246774ca590ba179c42b8cb50f6a1d5c04580850bd2210c84b847c902321746528cb4855302140448cb110c217ac2f3881110ba215c65a87b70df20aa2658c08b0112217467787b70df21ecc0428089055220442f78cb110ad42ae32e9154a12f0f4c424508d8f86189a845c6510b851f1e197837482e705cc3e34fe383d239ca7c8c3d31d253c8e682858d0ae22e2277ac42108b52dc62fd85f916e1395e2bd85bc855f0de415787bc986b01b407d8c34990303ec6404207809e081a701c583006d367e1d5846f08ad36761bc838897bf087c5ef4d9b809610ac2c483d88233046463c4611842e0992307c60f01c21842698c059014d10d619190dc80c716a4923400d80de01b400680631fc634c21a4c6af0dbe08ca031c063001a01bc21084271e590036031834908361084213800d212d0d260068348884b131c26a400d886a003420984248e8b14ac2284425a15601b42128744801b05540064d1ba296158268ac52503251cbe042808b1c0510ce3c7872e80c70034031815700e601bc2194c6f85ea0e5222dcf91085a10c485344339e4610dc792439d834603a404c406380da01cc6cd806308663672031c06d00e6366c68d800d00de34bc6ba8767082600a400c814b02aa05246a285631b3e19cc03185f10bde0fc41a44063892e01c4039806d1ab60364064839d00c60b3c16b8d6d1dea31bc6d140639cae01c4039806d1ab6036403180272382180c22d8d149caf0364039806d004e022468ac2971ad10e7606c80c900e601b400c80ed01f234546b680ab0bd20e7418f4d1b80da01cc0068d7500da01cc0378d2f01ae03240aa8e571a890d26039806d0692363c6cd842b1b410d2603683491dba365a1a4c419082a4232006cd1b069201cc036800d1b1e3684039806d1f0310ac6cd4edd883e3e02006c00d0692346c276806f00da34b420c8d349a37422c218842d1a363b72852c2a70135422e68d834900e63e467c8908a9a4b179c7794d1b884e106c006834900de13b47904349886a104c01480250032346c69283f3027e0d242cb864b2155346e03690a5001a01bc2768d1b084e3962852c07300da1d9c20990aaa01f0a1c8664f938bf616aa433c5fb0ced10d6036843510ce403c6bb4867886a1084433443580da01cc6ba8f932085109606d80d9005211ac8c98178884717c418f400d884610d40068424a147084c3e64425884a109c21090be886b003421a84229b63168c9244c5385a6314a21ac0730869108e006807300da108c6d0807300da108c6d8807300da108c20e8dac8dfb1b7437e50458bd619ca78dc37f1b05003600690451e36104c8518415214942ae6928672a14b01b48528d251b2d) (ReplayFast.packedGroup 6 0x3ce284bc22f068517962ba86010bbd17062e085e5016206349034f159e2a19ba2e0c03100661702805c5f505de18c21a0d213068140263e990fb067e1db431f84daa00f17d43175003895618ba734ce691cfe067c6ea418f899e063c2954fa78a72451a6f2c4c51bc93e9632d8fa3898a43627bac3d324dd3dbe29c8c549ebf0ef425384648fd31fa43fb4f538646132486e4f518ae243727a7ce3f14c53d0632d8c209dbb14dc8a74e8f8ae24752189c3130c6d390632e85c690fb14e443e4e3f8a7e453a71cc1e718a938de0f389589c37037c1c34e19992a171270bc03100660a7407084509c0f037406f8e06870b0b8c0ea838481b71dfc67540298052036a70ac1e1071d384e0198021027d384609281710371036e06d84509c1f08140db4e0da27630ba705c65b238d37ce1e28df2986b089c61a4e07853a00d42284d6b94ae35ac52f4dfda27a19da45ec7090d0622f26fdc53518a937e6385920c9be70edc2ca4df18c3a346a6f7c57b19ed37b629f85169bcb1a5c26d48e1861a23826cfc5fb0ce935ae530881114b1333e6678ba89a6f17ec681d0ab14f533f6287866899ef19742de4cef9d5218847504ccf8bf62e925b9c5f90c022dca664c14b1e15330e2fc8601178932c62fc8601174d329e2fc860114f9329626a84ef082a1572641c53f24c531d62558c5b862218d2628c4c7193e44b426a47df81f21d32319c4ab0c650e463ef8390989f03741024c4587a2443a5bacb7116e9310e32c87d30eda20fa61ac2190b2d30b63358672984314e48a74c138ede1c449064bff8f661fcc33b4bed8396038a5f4c3eb091d2f6632c813312392f5e006883c923b43ec1a1490f848e1672485c3d11d25238612382c891ab003445848d38b9e48a2170c21f05c20a72465c76d19e905060898140919319641e484c51cc923062878660917b135c31f833e917315c467b48ab85ca1852437c0f3248921861248c1290bb04445f447d581d61f52429ce191bf518262518608906712bc63a482f811a30d240fc043214920762138edc902317e47af480d838e48e23dfc0ed18591eee16e919e8f6b13148f847578bd218da3a8c0f70f7d1cbe2498d9e873b01041ce47018b923412377c2e923051a7e0ee8bec88fb039c3dd447b810e19ac0458c512212313c0448c4517b2310c3778c5b0c96190c43041978cd619b40cb803322fe037c22881d502f10fde1978372856b0b845eb41a78cda47fa05cc483056e02c637b85e5015502b602b82528107069c154847b08da196c1fb80ad010602c442980850112022c707847b0bde0ad44878dfd196a1ed43ab8bff08f902c60568087010a022c0418def0112383c2f580b101c20a641b88e2e816302b404180b1010a02b4044808b0106383c2f580871bde033438082988163021404580b9016238e205dc29705ca0b6431a40b180e60214044808b1c1e021c6f780b10c6a119c0ea8e2e81730214044808b1c1e17ac5ef83f90e5e022c04280b11906171428f40b18bd6021c042808b1bde022470787010429020e15481a707ee11ec236865b1022214c15481a7102202b423d846d010a02242f38083019e1bdc232803500420edc1de82531c1638346fc8e11082a454c34f40838552069c05c8811015a11ec2368085011202ec3a880830956129c70680850112385c708880d0162004400180850112108403d86a1233a45ac70a4083815a02240428087055211ec23680b9034e204405d87511bce21bc1fb80830766061c071830911911d46043808517be0dac07084ab094e0a5c14c8035044e11a40c6852b1bca37c46f6864710c10dae1d98465006a0f0c674829a81770dac15480ad034e02e404280891c2611ec2368e110ea2008405d84648ea302b404280891c220aa40d380b91022384c23d846d0ea202ee25584a71c1a02ec406cd0b1c0e1ede13c8634817702c40018421017601ea3a8c0850112179c232803500660edc1298e0b1bf2385409c8589245a36fa34fc8b9045e207205dc0b10176021404486a90ec612fc3df8555220637ca2f2c01f0042170614b80e108c90dae15481a710222f7c1fb847b08da170407082e508ca0ef41b545c197be11ec2368297006a119425584a706d7022c04485c50a3e1a7c2ba85e4815f16a40b940ad8552069c05c83f708f611b432d80af06d6214c05680fd0ad203fc1fb836b0116021404485e70b8240248038f750ab2209c3db88f68b8303345ef8297053208642e040ad87ee0dac23d846d0156015402680ad010e022c04487511ea635ac74781ad18411d4623680ab003e2f7c14b82d908da02ac026805704f911e60c6852c86d711ec338808b010a02242f785eb057e0adc4878fa3196a1ed43ab847d0b12402a057c2a9034e02e41fb847b08da021c044880d019e03ec1d98465006a00841db83bd08f21bdc057875906d60aa423d846d015e179c1298750901b0fdc23d846d010e022440891b5015a02ac00f8021009a015c234846501c2129c14b87590ea20dae41985f3113a20bc192872106d51d660c6852b0ca60de23a8c47b010e02242f387510eb23d047d38fa5035a15a47b7855911ee0f4c469475988921d6445c83cd11a91d66117881e8ea3021c0458085011211f47a787510eb2063439e86f9101a22f2408c47907ef11ec045808501120fda406c0870112)) (q (ReplayFast.packedGroup 6 0x35ac99a927888ef141423b5345948a14dc2298811230e291c99a8a42a687295c51e9141879a12cc28285392282443a9a0c35b19f94cfe32c8edca67b007c018813ea67711940109339827e4c22803c539200d4cde1af8cdc82f70cec0bd53358bce197469293239e724c8c33143eb831a0faa999d32d155d4cc6984932f80b206e2996c4c90a6a446a995cc43163d4ca65bb8b8515614c9e1e68e64a64b2e544ed8b1f256f17e495b5301a58e1e0c5dc402997d217b40149300a647017c2bd83ef076a09a42e153218c92198a98fd1b1172105ee7a0817a91831974460531d8a72203a98dc3752633244c06581cf1e95244e1bc891306e949f63c2927ca62f0bd431352e7803e00c4973520787d216628ffc1311f452e1619191ea87d7194c2679291003e4b9a0bdc17b07d6240c5c2865b0d2a1fbc6219206970b196c5e386950fde455432e88671785240e2f3912d25ed0fae958817b0cb60fac34a87ef23fe240c90387831206196c5d88b85098e4bfe29f90e0a40f1e0c5ce417582ea1fda481d2ff0cb6179c97b8597064208ac60843eb82f6196c3f1912f07d6240a8ffc5c10a6619e2481c65b25a50fae5cd88ff1206179c3aa920723fe2da204fc09f0a66203c10dc5ed240e0fac900821aa3d704c489c417b831a05c432d92b10fa61e140bd8c43171a47ac5bc417b8cb61f4c3c28b9b175e131c0bd5315a3620bd498a857b11f64b7a98ac5ed0916165c04a822b05594c4e87587c0a623033c2a8530f8952119297ac125036917060c685c10a594ba61e49274a58317e496051fb82e2437e86f91a4a1ab29c442888550fa61f743c290d325d21e0c0b8875514e533ae09891fa8eab179c97b9207066a0cdc728468984c2170a2bcc77f234915de2f38f3882f714fc28c40478cb61f8c891913b008e0c8c3e98785086a15e40bd44d58bce16720bdd0e10f5243540e38577021605ea23bc4c7079a12cc23b842508a61a0c97a8cea81b714dc06d8ed088ef0f3425984d508ee1d543b5417b82f61b3c34450a58bce4292986d1a509ae05c40929291003e4c22985d2ff0f7a4a4400f803507de1662984c1b5037203f40555307898e4352982c01f006a0fba981c05304f9469626391a4a603165496fc57f0afa4b7a10dd2ff0bda16542cb83e304364b7a5f4c5ed01462fa297fc6510afe4a42973c13f25cd4bf606892b8813f17b404f8478a5f713147324023811e008c97252ed8a72493a61acc351e0b4bb496f4ea3811e00b49484d799e0a35e40ab8ea2805300a424352f7a52230d41bc52c98a6a4b242ae84530f1a1dd497b52f9a35214d406d52f794224bd4264911aa5eb14d453452f389521542978c5c30b7a098c30a521994aa29ac90c8a7ea23f114c88f52ef9dba29aa976c0d9052d4bae1d0827307454ba65318a4d21aa29c2973d2d506ea073c0da50bb8a6e180422990baa5cb0dd41bb809125ad4b8e047809106ed4b8606380d1040a47b296fd2d7006e4b760c49290a5b7196c89a52d9864644e296bc335066e00da8a2c6950e52451296ac1b5037203f410252d3978e27c47258b3897c30dcc5f08654a5a317e43ec52cf876e1192966c45310214b2e1348662a59314d406d90c6a58f180433b52c58bf214e496052c38cda486a960c7eb0ce9481e2ca92070b394afe3ee90d30f054af62e185bf257712bc20452b981ba077489252b785ea329288fc4c90a7e447c28b451d82e214726f6c4c91bd94ad629f8678a56706e40da80b108ba3262958c5ed24553e9e27c8fa68eb315ec2cc45c18eb217042f6809ea55f14e46cf51518a724542956c7090ee54aae3c0877522354aa63ee85fb21a648e2953c7750f014a965dd8b3113d62ecc56492a385ea489a950c5ed0b294a7e117926f15a14a761178f14a53717ac91552998c3218d289cc65b22714a5e0958df983ca37e294ac5370cf14a4e117926ea5230de41ba928f85c60a5a369c5e9245506a6191812b0da606a2946c57f047a165a11fc57f047e165a8edd1db1d252ffe17790e48bcb18045ff85e4a517179c3175289a24644ea93cca5714b249e452e4cc58bd6331293cc537230d37ce2f38df308d148a61c38372a44f08bc61251878bca461c93c479b8f36489a90ec3d124521e6e90e879aa50f17a431750038bce400a942c6590d294a0e86e832315654a061e983d116a1401e8038674a4ff0f4c732527d8fea49e293dd0ad14dd49e63008674a4ef141493ac4c71cc949ce1c3912498eb31d41d940a781fa029a801cdf320061142938c4ed1ba149be191865b182132861428ca0a16b142485a526ba3de137292cc7ab0e85491e1e990098cb240226f2c1330cb23792922c3190c6948e629c867499cf16742cb83eb19cd484e18c839ea3b7484c1a151c98cde1cc40f2838ea0b3472431b418f8a0a063a652d2610ced166e31791db0c6d063e3e9878f0ef21db426285391949027e0c7845d031a1d64295864f0ca61ef41ba859b05c612041f58297036e027c0139058a40f19443de4c13982633d27d1c6591f4547fe1e4910e9ccb196473251f1864625328e3c22f233f1964337871102620d0a1cac1ed0729460e18c8756813f027c90346c78ede1b1c0b751538296452e3b786c702d1096618d8258a28f13dc584513f845e44ee191833ca25b19248aa50ad8fa21ecc2f250a58456) (q (ReplayFast.packedGroup 6 0x14dc88d87790fea32a2637cd6b02ea2c6454985390a022c7c26283d324aa446a528c50714a11be61ae86648af3113c17a86570cde1be415680950fa21e6474983c909110e5634a872918dd05d62bc81710cda31746b5802921c614e40ba91a5176905d687180291ad615e40b8853921be05d48a083950c72279e3c2851882eb14e44f38bb305ea07b42fc81750ce9437e29c90df1659450629c9141234b46a43c2c785228f1fd433c51418a7227ac0f685010bf244f6933855ea1c7195c2bc81711ad6451487151258fd232a2883c1ed0a023152871c66d18ba438c29c86570d2a1fbc86f91151661438e29c8b33099246a43c0877522362a7286fc4c923521e043c287750fea19d42fc90d5a2362a6a868c679227a44ea867c657229d3cae32b86948af300a486385790cda31741978f2aa18f195c6105007836a4b5406e81cf224915e63de85791821400e2b885e09e573d04518899f14f214e417a92629ad735ac058cf050ca602c2782c18d19d214bc97e92f2816306341bc80b125fa244a6f9ca5f0bca29726b5c5c107d6357e0c6852f19d2117497e85509a03063419787c71d46244c95c81cf0a5a120c0db4ccb86be0e8227fc2f5219e13fc1c64ca18cb2455a423c847163d3146883833e986b1c2436145c1865e06342e04c11a5ce4a425f9d2a709e12fa60398bf297c308bc6084b798b9634125b0caab139e4a745224b49970a2a4a568c3d11471294622983d3084a31443b581710f6632841bc49f793ee0bd459f4a3f94ca292c481c3d325f523fe3e9876d249923b60a58aba908f2a442648846902319b4948837900622042423c535255646a2408c03509a20892396c6571d1d1bde19785c18f7a15e61ae90fe8a37007c018933884830cbc1ad824088ef04c48f7436b836a06dc10dc055027d05ee098926a813f19b45f04029813e00a40c6817b06d6211c10d409f86d605ec04f802910a2063410dc21b0b810dae014818d065e11dc28d8028816314b41b580b10dee037c707409f805206342bc809f0af200a42e0c18d0b824bf439689130ca61d56979852e8e5b17040c692fd0aa2035407080cf095244947a5852f0732191c33145798052063419787bd069e0494474451b865e06343de87c706f243fc28d87c7065e4c6223bd291004e11da28dc18d06fa0e647a580cf0dee154423c44ff8d321cb21cac2f504a31a543948394831f04740a840dba54e431a014c02902f6036c0c78a7111fe2ebc5cd832f0cb20944969835b15a20d2c2a487bd0a7e052c8b38f06831f4ac406d802902f6063c5348b9311da2dfc32c82511776141c25b853922ad063e014817b031e179c98e825114be217c3aa81710af213fa0c7c17b147e294c52f8a7f096e141c96440db82f6036c0c78a3f14c5063e95880db02f628fc52b8a4b0cb2063c53585e70d2a13fe3f79006831f17e425b85390a0e1f6206dd2b101b600a40bd8a3f14b2196426390d481b74ac427f817b031e14e428d854901b629245038df31206114c0a591671e55146e29c866d098e204490d851a902320442298a05222a1a3c88d451b94264aac90c418f865e0d6c1a586690f7a13dc0b885370cf21fbc3f8877f031e1dd428d8453266513fe958853702f628fc27f8a4901b63b7422990030a9233ca27fc65909fe19243288a5125de19846af84f725d1294629b92c089ff13e432c8537031e1e2c2af81e123f613fa51fc32f14a109461978ea304a24b7c2f387551abe28fc2cb4b1789520eca528c35d199528fe0c491c4907b092c2cc44ff9e96032c4894477865e17b497b818904a23a8c96f85950b2e0f8c87142418f7a0d2a0c7c4c70d061dfc98640db9492295c52f84531ad500a60bd866d08ee036c5f485ed2436480401483e3031e09045388a2f14b226744288a6314e6196410d87dd0cde05c43be86f9193e113c98a424188ee036c5f485ed0cda486c900802907c6063c0bd82411332297c51d8a6114ae28ac25c85f905ea14dc9898628848311dc06d8be90bda19b490d920100520f8c0c783c902f619641208a69133629ac51e8a2d097217e417a91ba848349dc32c817b107a47ec10d418f8bda30d419783f706f207540c4818f19ce009c528418f8482294206dc0db02f6063c5268b7916fa0cbc32c84c726161f740b8853f0efa14620c7c0db08ee063c5bb8b49162e14dc27f85490a1e07b46808c54831f036c32c933f031e2d2a06dc5490a1e036c51f8b9b171a2d5c29f84c90a0634048704a3f947e2d845b4c3cd21a128fe32c84c7147e0f3427d8e64947f4bfc5b440db88da05ec06d832f261605c43368a3f1e0a437c25984ff25f1437e5ae84531022486c5af4f0588da05ec06d832f261605c451f865921bd29461978ea3006e3c1406c838707ed28fe23b8a3f163e2e4c5aa81ed0966142c2b0878921a64b1c4608b90947f11dc8a08a3e84a304dc128834e947f196458985070a0b07b47b740db81b628fc5388a5914c60f34229865924ea451c93d40db8a0a4cfc52f8a3b08a63b7425992790c72451c06d450594ae28f432c818e88ef05ec958934108ee28fc5268a5914c60f3427d8a7108a61094628876502e2434c481878314e511de23b8a391496292452985370a0a294452a84b925a1294629b8a531492240c99a817114a249f48d24477a6864d1423b8a5f08a6) (ReplayFast.packedGroup 6 0x14fc2648b430ce91176336802918ba11e40fd845d22aa19745a6857916ca2e4c5dd8bb707a2173c1fe856f0bf638743d085aa8af315e44e58bb916ce13145be49cb962627a44e584c50b9248725a6c50d0ad52c4e2fc8b4d0ef2173c1af90ef16c515e62bc89da93d7033c2a94579972a2d348558b9088bb06341ba837b06fa117223cc66d18ba19cc32b8b9b08f219742bc8bbb176e23163f588668af3195c34a87ef260111e6014866d0ce62e6c62e8657162611e44f58e4b177511e6014866d18ba19cc5cd8b1308f2195c46286950cde1fbc3888579227e19dc2fc89ec8af326c4565822f0bf215e2462c4c50cda317432b87d30d2a1db43f784d7024a23143c18a6a96272ccc59889bd0bf21de42e786610a1a2c4a23cc66d0ce6317432b8bbc88bb3a8c014818d2522448401380e308ba151423c4bbd97362e5495f8b92973728bc014818d1a02244c0f9836a970714cc2b448118cae20425c0cb9313b62adc5bb8b55045e0c8c1e788e496a70f4c5a94b7d87a2172c3cd4a3f947e295a5a9c3d116952d362e485f70ef10d0611783411d252ce6190865717c12c862c08e028d13160c3444ab38296293633c868f8d1e13c2472c8e51d2520461178323102127c611d8249006d279e3de81ab069927961c382eb05ce17123c0c781225e33aa47ac657098e3d42479c5e9091d1f2e0aa815d09ad1f0662484ba8efb06bc24447798cae1a543ee8e8f0f861ebc31382a120051bde26285710cae10d22e3c17125e9146618d863489b7052c79840b1829602c21f5c779223505d61e983d116a5011e1e9804681632fcc28c404787a22d32014c0b102ea00a45cb80470b8e06341f5824109b5171e32c80b102ea00a40238acd177e2eac26385c714da0c8c91190ab1779171e058817500522eac02382410abf05c44f343eb82ea00a4058866d18ba2f040238acd177e06341208a6d0bf20c8c014818d223a19645df88f51abe1314323864f0ca60dd41bc837d17be45e433b845d0fde11e43e584ad096215d42e38bbc808f02c40ba8029159a2e5c05881750052157c5c08bbf11ee23cc0cd83610cb21f743be83eb1756131c98381710dee29b4191804722710fae0ba80b107d5170690f87c08abf02c40ba8029166a27bc3368c5d17820bd428d8bbe87d717041f5451b8bf232921f5c02914da0c8c262818d11f20fac8038ce9024a13f40a58533067e4ab427844db805248ac28d85f2816305d42af89f101624a7c53840b18abe05d4058824102e206344f38bae8163157c0ba8b3913ca2e0c0588baf1736195c3f1912f0d2a1ca426383d324ea136c0b1838e93cb157c0ba85c1167205d45d789f10cda31745e382f519051e3609890b48af3195c2bc918a8abf157c0ba89e50f1a2acc2b88657099214fc870928314991e364f2878d00520cbc1ad8241069a06ac91583a5063217ca4f2c1750abe27945598b198cae38fa559c57114c62b0c191865721ba13145c649e58cda31742af878d02ea0cbc1ad8241069a05c409289e513cf132429f89e693cb2df45c689dd8fde1a0c8f9478d82ea157c32b878d1c7e27923c6c1750cae157c4ee878d1e9e08bc59087dd24de1df455984531bd91e360ba89dd0abe1e32517c03125b91e363368c5d0ae2195c5178b19133a27944f9878d13652c662b88b1905ea320c5319227158528be5958a2f16762a543c6c4c90a7e1e325bec78317612c865319293158527760ba855f13ba195c71f8b8d16fa131427e927e93bb19b462e855f02ea1bdc590817113ca27744f985f90cee131c29f8b42964305d42af832f1d4619b462e8b210cda317432b87dd21a6392c95a8bb096432cac5908b3b098e14fc2fc86750fde1a0c3bf91f30a3204940b89006963b0cfc0aa83549633195c5698bb114e608bc19184c91023300489d455f831a05d40148811048248ac28d8f050be6193c329911d1d460dd41bc929106fa0dec1428bdf004e038c22e84790a6612c42568e411986157a408c81106760fac7824811831a15c432b8175102217041f58c11141633a40a584c509fa0c8429987cb0ee613c2408c6f714b11e161918131067d05d63368029218e20440ba8f410a721e145324175a18e05d228dc18d1e0a194c948866d18ba146a56bc22f2511294619187a890fb14cc8a7478d86461e323c2ca77141a132488d87730ef21dfc3fa8ed1222a114c53c8c5d149d05d60ba88111e0a191c32984cf031a4a44013801f06ea0dec1be837906d61e1409f81e10cca4acc27b84790a6632e2408c17500520d6c120881102e206342a4887d0a72469243ec87d158920468b3815100620cdc948478da37a44523c2c37525220e64018836a8c7313e47ba455f9f52400a0bac0291ad605d440885491632157c29c878d163a18e43c28a5122362b5a3c2c63908a61e147684b1d805235ac0ba88110a922c64637855e8f1b1324528911b1569157e29c81ed0a0231542af86390f1a1dd488d8ac496332cfc58e8b2d08a614e476e8cf3230e0ecc873846909560f1467b8b3c9023204429b90ce902320440ba8d6b151e195c5168b19166226f411787d10f323e4458f4c6f8a6a441a408c811151f195c8a2481198de14dc40884c921aa294629b88478ef2451a408cc6f02ea0cbc547845314a214dc8c3832f1ad6211c59281710cba2042547ca8f0992)))) (q (q (ReplayFast.packedGroup 6 0x16a42d190469e7f3cfc33c417f81f205fa660c06519813fb631686729f5311bc6cd4fa78042119220bc3a9082e134c1eb4e7b8e720f626bdcf3f195121467838e7b1af50d9e192836689df1314277480f901e14e44284ed78b4a3cda724c155071d23ee2768fcc91a3055c0aa8d4a90f318542e2485180e201bc012801911f621e44688ed706ba214409f81311c913b5e43c807100de23ec7734879829621e247dc87902963b5c428835d00e601bc7848f010b4a37dc47d4ed790f23e9c1af80c901ae081443c832301b201bc036838719f634ac76b871502c249727d3c07100da09fc11587da9ee7400c115828505851236052848c921f17bc487482f83ba20ba40fc0eb103d08fe2f7823e980319b460044358cb610d27a9c659219111de41f832508ed3d4609690d89e9f091c79c4f0580ba0fba76ec2df232d3146628838e945f037406f86148c1b023c04680c701a228ba184c3090c1a18d2011c0d101a60e1c0114ed1a22e165a751c0fb01553a3e0fd8cdc9c8316742cb857d07dd38fe06885509c3b16dc32a4e0d83f606ea701c5330acd37ce0668c4e9bdb072c1c14d6b80ba04fa6b2c03703124b926afcdfd22f5350676a8d411ee63472319c63302f13406150838c99ff023c048837899e7179c2cb4ceba47a18d2429c8531fd238241538fa09897024c62549e78316279a674c673234206da652cc4f0c311efe02287be9907086414d4c6f865e0d32625c3b7006d3046171829c980300d4018866b070633fc06f8bf388d605e25f0cfed1aca106c7f749eb819627aa5e0c2eb0c31060e0c181b5039a048a3edd13b0fb633ea5dec1870a5518ce31983b295a30a1c5684bb9823a19525cdc41f086e35d25c6c135006d0cc61988333006d2e06174826496732ce496a4b7d8a722df25bfc67918ae0da25bec53f17192d9638b87f096c7045408b865496c304c47d34b3983a206d2568ce0d22f528be10281b293cf133c295437b86f6312a469c9e70695204602b80aa869f090427b8ad1069d1de6256844a87ef13f41fb434f8da61de4120834f11a6278432b881109f6273a469c5710cae234c27e8999135e3d4c4ed48d3805219b43398b9b0c920a2427e8b388ef30d3c12084fd0ef12046014866d0ce60a2485f86490a6628bc5cd817115464784952477989ee23d45b088d30cda19cc5cd9325102229843bc8a3a9023140c4084b6191a600a4336867305122d3485f86490cba07840f98a2f173606b42a980e109520e1c244837307920a145b0822f1d261e4c3d78cb120052d865308a2b16a717e44e54b398a0627221fbc50316b90d3e12084f7005215ac197802903e62944489834f031a0fdc07085530ac90fde1c38cbb07ed2c6626484530a7e0d04953851695a344ac014416b883605aa551ce3f14d129460f981ab122528fe06680cb070d28be014891325fa27b60f9856893d30ed420647cf85023b2413d43418a7e0d0237bc35919b9117616e83868683132488c424188ba0904014866d0ce617cc5a987cf005219243368673048217cc144832113d20d0437b8b19250211dc21246f7848200a433686730be61f3c1a089e90c920a2419786f7145d0d061978337147e05c41b58029065e0cdc0f9834113d928fe0148649051227a45b28b8091eb192433047cf848200a433686730be62d4c19782410f9e294c4818a5e8f9f00a41208649051227a419783210cae15c447a8a2f098e1f3c1e98ad093db49cc184863505d60b941bb49e9865e0cdc3298029031a33a42978545267523d6120866d0ce617cc1978a3f065e212c01486510ca60634674852f0a8e113c7af92731be6183467b47a186de0daa1a0c01b027e482a120c029066e09041a080290da60cbc324828911a60cbc3d048d3964e2ea44f08a5f25462afa3d0c4c513d10d060148337068209060fd824106de332a1a0c0290da60cbc1908b6316c223d41a046f796721bda1a0c5710cae234c3d08341136227b42628bb891a71e8446946f7898e15c432b92750fc60f4452889aa86831bdc55183d102620d02469c5710cae29ac51e84c5232a234a5b1c57100521b4c19786490642195c5b1932516fe2df426489e3135e2ee652885f9176f1fc433b4b7d8cae15c49928b7f176e198428688110b9e2df25dbc22f0ae2195c736879309921a425bfca610bf213248de8676902315c44088aa096fb2b04408c4c910212d8e0148b618cda19cc3248653031a33a42978483181606da3bcc5cf0bf21de24f4c6571cca0f445b0445d88ba00a433686730be627a45a9c1fb266d27a632b931b031a27a471f8b7f12062e4a58ccb9316a64bea4f4d31b031a27a451fcb19145f15c451784c50cae28fc21a927f156128be0148a5713b608bc55b8b8116c643424f4d31b031a06140b88029145e053c4f48b658cae132429f91d293d327a426286571cca453c5b18b5293d3195c55b814b13d21434584931e93d32ddc1f68b55079e27a25b1c533217d2d0e347867496270d6c1d049e986ba3bfa4e5c7e90ced1e863d086010bf21e6c5dc47a1a17e2d340e88553095a12c425484910a1a104c23685550f4242e486090af01f20eb425d84570d7e1d723d0c50d217e2d340e881f90aa60384258831f20551e6e32e8288848300a40fd824106d502c629f84c90161117658c845c8af30f442e7879a88f3) (ReplayFast.packedGroup 6 0x20561af8d628ff31fe440a480b81a603442a5837e901317d48ae47fd8c92422a3fcc80b01aa034c3fc835d0cc6192432e86190c6a09d41a547f99016006c06380810826186c06a80d301a200b43fe866321de197413286190b36491431a92e10bd63ec413a87f88ffb00ac3fe900324151ff60488279011a09dc160835f04e2202c00d80c70102104c30d80d103fe1fe6402801b005604e4068814f11121ff440487fb0ff208bc0a58e46911302340478e611bd237d42d28c530baa1eb4376488385423702431cdbb0b12371a41ac093011e191c297480b8126023c4418647101614bc6a9480b91060244063808d0036230c334827904ee0d7c1ae82c1010242fc047809101a603443248d9d0cba183c046802b1f62400c0d98805106a23f44548fe3101520d646389111112218c9498834918f023404781b30b9217ec73488089187024c323808f0a62034c016865d04ca024406886491b3a031c00d865f1ac6230c87780809187034c063802b003600b446192010be20c7c13d8253069a4b8409d48c38c1e231a441c6630cc2455406a80d301a2031c046802b00360244047827904ee0d7413882c1010235b430a8289088a3ec480181b3100a230c44188a910b237e440548c38126023424480911cce230c72d8e851d2237344a58eb4918f231c47388c39186172446648e78126239c483891f217623c2473c5c911f2243496688e6918f246447e891511d64b3446348159ad2205406980d11ab235542d289151aba4b8c8aa83869abb034c06883891acd355606980d50c32034c0168265012635740488d551ac2168448a4d598c92034c016826501a202440478d9d1ace24542d28d589acf034c06a80910c32359c71f4d559aaa17746b04d679ace17746c64e3f812636126d1c6491b3935b606a80d324d135a66b480d113cb42ac4f24d69902a46fc6b48d2b09da36226b4c0931b0a0234688802f003635a43cd83f3103a36042448473115d35a606a8e3e9ac74b8c656854a9a9b02440478ebe9a17342c6a682a71ac5205640a8da29aa703540688552902b1974331865d21562054047809101a603442e1865106f23c6a40ac0d10056053c69780911ad2023413682691ada0b046a982a1029620526d1d15b01aa034c016861904ca356e6d185a31ab5456e068802b029e34bc0a588829b3302446b480931b32368c2ee8def1229339e2f68ce6a28f00d40198338a283090c161512b82023b22890c63d06794476105911b859e1ae288cd19d0e694456238886e882f3b7431740498092105a062c0f90189441e1ac9212a1cf0d7c656458d85de16321e1c3c30a421142871c2470bde165a76ec4b11db9423633984850bde46d27f0c06500ce01ac6974f4f81e2188c8464ea38ab207ba347c4c5195214e427c868e809b013475146e197e60edc0bc45738bde3d3a0cecfe10dc206721e5c2a7002a002437391df0dba207c11985730796478a85ec5ed0b39427e08981170a553f860d1819c9fbf40bc2d28fc093b316944ec40af894602ba574c28715ca114c574494b854a11cc4a54fd981ce01ea79ec2e505391c6e38d90cc9ceb1c5c3ba8e6b86aa18fc2794e679cbe3f7c84f85a92179397e72f8fd90b423f8272fc5a50b4642826facdf51b9137a66f48dbc9beb39d40cf8e669bd3397c0cf8e6a833b37d40ce8de88dc3068479e434980860a9c1a4881e8d671b8435950e185d6185286fc1e10ad54366086817ca1ab12a4292923a9d9712a491d4e599cb23b2c2768ebaa19f14440c942fba3f20bea864c15b1cb1431e1ad8668a18316940b950b983b62f8a6f3c089010e379a062c2d101891f9e01a803306721f9a857c089059a0a848b8508d859a0bfa4bfc73b0d69256e4bf81ed12b540ae96a81cd0369400e027813e9f6304041024f1597c60544065801d0101326e25383bd082130fe2d192490dda1eb42e849d999360ffc00880150f99275e20e8c3e93a70edc98744cb89961a124c0c13124b9259e24984bc92af017c129494b9296265c4e88b851359252e3ca89d506ba26b433186690cba13dc4eb85cb138e43bc4e989d10a72052c2628b430c0227623cac35d04961b1e990834a8cf71b1c26e44638952118a2d6c9571f6219ec4a587950b5a260a3cac35f06323c522d6c35f12fe17ec2d682ef061a24a480189670bda25f44c085c90f2a4232801c46d12fe16b418685fb0c360d7c2f986630c92456c49c87f38cb645722d6c35f074a219c3f985ad12fa198c33482830c8a2bc42cc4f1599ba484c1418e6d839e25460808200929742ac4ab47958f2a1ec47369003045e0a1c49c90ff12a119ee4ab822b1e2a25f433d90ab12fd19ee32b856f216a260c4c0860106be40ac49c894b064619ec19e502ba1560c6437b921322062f0431a47c98f9216aa617c285185d401e3d187f28b5b17ec2e4856f0f4616b412a827a9f63255c80389292056485c4c190ab06be198c4bf86490c8a36a42cb893912fa08bc2e48fb0a05740ac90b89828cf71c1c86987130d2219ec2748354a05742ac4bf822b1e2a42d44be4f158456092c49c865b1e2a252a803c30d215e25f4815822b215625fc80390b590ce475c380502b861a40aa857c30d048e40ae7b982c2a00f18dc4c14f73a1560d7c577827a8b1b15c43cc87b31ee6163233ac78b0fde157430e86749fdf)) (q (ReplayFast.packedGroup 6 0x1c943ff85dd0232372a3ffcc39094a2fdc8a7400f8c3e168c3d78089010e003c6df8db7182e0dc4171829f05311ebe16780690f9a45bc1048213053e4a3c6df460984ee370a08ccdcd002237248848dc5037a04646db81c517c636d208cc5251ba2072408c8db483b737342cf82cf00062fe44fd84950932125c6e48dd51ba21e1c6dc815b1b6a076c30440038006003c3ff47878b3e074425680730b7236f46e982cf01a21ebc0718dcd0202341c21b88cd1b961e1c57e48cd8116124c4fd4787820212b42ed878708991ebe6e985b91b7a0b3c2cf82e51b7e02241098c530f9a1bb43b187af1b9a231e24988c395fa372a3d7c1d1095a104c2a885551b9a188c24984c11b9611b47af478790560edc0e884a917f218248c88d0708821022304c14f246a046c638453b829e36d2008c5a1083e0b4431080f9092a01ac5fb801107fe1d0c8db87ab0f0e1d7c2e88609097e3cac3ee87ef0f5e32d48e0853d0cf10046008862105a203e420f849500d62fdc461875f238212fc29d914e91870054004862105a203e446182fd053e168420f82f70c0601ec35c8d071b7a09ac6dd82a117be36fa461c41f0c4203e424a86ff0e0a46dc3b1916b02fe12fc1d383ad0a7211b46e5930f1ba122ce6e082d101f210840578dbd116609a46e148b39b82374c2d084210c4203e46dd803d00f622b635387ab0ba922a624a8dcc914b459c6db489f8bd23d2a44dc5eb062245020cec19d1cc5225e30882829127224c15282a11bb5224e6eb82a31dc52246448892502622482448c12b025a2662447cd491ae5223672d8eb4910b221475e84731b99221623a846f1b9521e60798c07109d088e01a822319e60fd2432c4950ab6107425f485580be0fd2427c46f12cd20ee1bc81d506e520e64b781311279145e2638cdf0a2d064608f8190905b1314559482580a60202402c421082a365a3fdc01f006a0fca3f4c31905051b2e263812d09ad0d963f4867886c735342a540d186ca035401784112156210401186cb105a03440638205003600ac09f808d011e06cc402882510720c9442a87fb03d239841b18e5c907320e46218890905b20ec45284771119209606880c7040a0234047801b005604fc0d9880522722154474884a90370f4c7a947eb854a0a8c74146cb86ca035401784090f361042011c02f0036008a346c657231515de33b8ce10fd50d96427868d1a9a034c068802d04ca1fe41bf8365112e0d747ef43658d1a1fe4427836500ea1b2c2bb88a88ff3353444d46cb909e1a341b280750716206c2bbc0d301a235341bf802d04ca03540498091011e0d7413f82430ff2198c41a85530c32399c2bb90cb0a261b2c412481b81a603443468d4d07160dfc427802d04ca0d9403a835d04fe206c121882d050e2452427c68d10830d746fb481b811a0244704803b01ce024c0488ff917a63fda40ac2870e351a36346836490273dfc0ad8efc8ff33d842d28f448d1b204c8f6881501aa034c068802b005a053c432881b0cc2197441a82650aa61a343fc480b864a3142346c01b005604fc06980d50c32024c048868d122a202c456481b805e006c06880c7040a008c2868c2b07de116c447884108ee22ca22dc42708b5204e40a80d1018e07fc409481581a60344048808f22aa368c40a4813900a006c015813901a6034440d814f070e204a40dc0d100560d7c0a78ed4902739cc0ad8e4e9017168c2d289cb1e1e057483447f98cba3f5406980d50c321fe429f88ea8ff3024c04885771cbe1fe47ee84ed1ddd1fe604785a10bba3d1c28988ee8d97224c14388ee8aef15dc2d185a11f7515de80285a51f790d963fc80d501a60d94365880b04ea09bc2bb8878901715ec87188131036034c063831f101615dc133884e903715ec06a80d301a2024404792e31b3a192418c92f0902715ec40990e30a95204e2bd80d301a20dfc871880b81a6031c18f857704e635c2365c81b113e202c3fc8365110a035406986190d96204c6cc489f8ff2031c069881b06ca227c961831e913f206c048808f0a9644b41bc481b8ff217bc1b2888501a603440468091011e238487183110ca20de41bf86cb1035221644290e304f231a2442c27504f2034c0638885063e179c63485969113196c87248858122023c2a5932106f121ae32d88c486cb034c0688091011e0d94432912d1b39219606980d1070d21666998e20909f034c0688091011e1ff46ce48199a16206468482a11a19206615182a51a9d0d963fc836501aa034c40c86190d96206c410c5e70c611b2e06980d50c3200b413286cb1ab5206e06980d50c32246448a85f91b19206606a80d31bde15d42f386149027359c48a86cb8b4a35522bac57b0cba170c9658f3886cb0d940498091011e204c40c832b0f2a208413b881b0cc640c442f865d106a0a1c42788591e9a328c2ba86ca904302340488852903708ac13b90d10fb613b48174819811a024444282871c123fa41538fa104ee3faa409c7951112204c621882086cb22241b292e31032206c2f3889f05ea4b8c43291bf011a0244806827702963b8c77882a51bb5206e97180d3005a206c331865d04ca3f7c44b481b818e006c4634365a5c6230c44688c3115a21ac195888910360a1c0488ca306c9231e13b80811e5211142ce48c3811a024497192110a95222604680912421) (q (ReplayFast.packedGroup 6 0x167c1658db5038a021c12e8dc90186370c1388c631a0d10be2178dbc84bb0b2c6da814b059636d403380c30066097424884ad094e12bc6e88dcb1b9a37540e4808b11e21b043b184e31b9e1cfc2068413087e371c6e9861d109d1cfe12e84ad1ba20b2c6da84910392373447880c3094e372c04580670d821d8c2578dd5019e007420280811a0e374c21b861d10610976019825d0811148e15087de84bb104c1658db5006607645fc8dc50f0e02cc06081c9038207146e88db91b6e0a8408f81211a0e148c6de841104ba31c48c781198232375212ec73f1b82030c01981d917f210442cf8c7104ba375437686210ec612fc2aa85508a470b9c29147879b8a104c1658db5018600cc012802b12961044683859f2322056c64a8db91b8e37346e987bb007e23c43c389b71b8236f431185b9198218d444349b780061bc24a5c2a10886301c6dc473f8e7e246616e8dc48e7f0b2c6da8025005607644734523805600940ec80e3059636d40198bf9039207040e28dd11b7236dc291811f0e7d23864528dbc901b0384132473f823a104208cc1191ba50c6e6e5859f19350c164788dcc85ab168c6e942cb83b22f8a08ec5b30b761952061c3050186375416888e081870c14165803104ca04742578dc90956372c1d684b11ba2373418280c3021200cc00e802500562fe42cf8dd3083e0ffc39f8c8705aa0d8496b880d0b6204846db42d5859607641c48dc4823b0c141658025005600c40ec80e3023a0a746df82cd1b820c6c16a894a86370c6c309411d80560b2c0128305006600740188bf925ae047448ac2650b6316c470e411d860a0b2c01881d9023a133c6da82650b72372427685531ba10c161658025005600c40ec8dbd05ae0b3c1698dd51b8236fc48a8297060a185248acdbd1b8a0b2c0ec838905ae37542558dcb095e37241d684b11ba237341698dbf1b8a030c084836106e236dc40686cd236e246448a49678386259a29ec5a305ae1ae437687630a79009e01881d90a76167c01382611b79009e4db802d004e076461f8089011636fc6e582d9094e239e49080e31a0e04144734c3f85ae126447882090f9926de0168027039207046e88db91b8a12b43dd48c3859e0a846dc80f5095e070403484431186167c20590f118660e9c1da8dcb1ba2371c8d38e5b0e6a366c6e948c3859e03d410586b90dce463439b8c3f1ba2125c4db808b118530fe2578afd105610246e58dc7074e3ea46e94bf587f217123efc15d1b7107666e281d903ba36d46e887df09c6373a3efc7df1a0e2fd46e4844301be032c2048c3980420202603c15d1b9d23c607980f711e11f7e3ef8dc497eb2fd42768dd103ba37125fbc22505392fd66da81d91b8923f607a80f111e336e41508d0685ff0b4417f48e782b636e2470cdc1114b09b46e142ff8c3e0bfa3efc1cf03b22fdc6dc411980e60344071917905ce0b746df8dbd1b82022410987df01e20464925453d85ae124425684a71ba237346e5843701e6233429e84be910703cc6604863895e10423ebc1050d591bf625786128ba309bc4738dc085430a84217c2711b850a866e981011b7a10bc1508dcf15e217446e48443114a44047648dbf004200e46dd88630426220a2e8c2a11b9e1f5c6e88af11b8e10bc6de8dd301a204042d28419075212841ff8743236e46343af8c531b7e0b942e88db50d5a12ac6e68dcb11e2370407c86098c46213a2e8c2a11b9e1f5c93842a19b9a17442178dd301a2040403688fd1b9212bc4528dbf0542038c35681d11b6a138c6e842a1885e36f46e982df1b8203e4311860904260b4c6e38dbb10c6012c15088e10dfa08ca441d2410b3e314c37386dd1b8608cc13c8882885f10bc2e8caf11b9e014c6e98101010211046e688fd1b9110be6e98dbd1baa371c60385d11b9e10bc3048bf48ba337546038dc71ba636f42e88bf5085637322e8cdd302023b242218dcd0ba23722603cdd30c3e23e25facdbb10c630fa48fc4130862102c1da8dc6914b12bc080806d01220b9407186ad03a236d46e884e31b9e110c880802125751f7e06885a50b4637245fa8dd485fb18843ef42d5811216e46e4806b1ba6039406780cb019a031c16a8d07020224846e68db91b82125431182cd0542247c8b742d58b7237246e980e5007a109c03d86a10d4e0b543818dc1059a0a8417e86231b990b566e682d5092a12646e485b91ba90b560828db901ca032c0448bf9114a0b546ea85b10b6e2ee45fbc15b1b692ee60a7811b17712296032815b0e9236d40df88a4872f0e5c34f49fb89da14ea4b3c497192d252e6e182691b752486036810301c51e1e05b80c1092a124c24b84991b92372c6e88dd50126326c76e87871b811f5e036810115e207442b18dc71f6224846e48dcd0752125420a8dd301a2174425880e305960b941748dbf0fae36f2490c443215630ca48fc1bd038206fc6da91651b6d246620f8dd2922b0ffc488c5a51ba524360e481c7114a36d2483c0f300f5174647e8dcf15e2371c1d48dd5002218746e082750ba123f606888fd020201b42708dd1188e371247ecdd5002223e66e088f184f2370a477c0f90c4612fa475c5a50d71239e0088dd291c30a8417e45d18b42371c431841922d649642e843c389520f0a3ffc089214502be07c82d7084202ba392c525221104662d18c530dda) (ReplayFast.packedGroup 6 0x2dea454c317074922960db81dd05d612c42a9818d0711227e095813112a5221e1f290bc90f3364c2388d909073377478e47ff80ba384c1f947df812a224c77082a71de11ebe63684088f0f033462f4751806200d49828ce707e51d0e520874194720f4c51d473f80ba30f2381c79b0cba490c8cc866306ba1bc609e86c1a006044c0db46b188ea11cc838453d907204b40958a5c8a7712748c4453780b6015c0dc45238e822f041b941938226064a233c1130396064a054c0fd00aa02a222ad321069910be0958169186a48321ccc53722790e5e01a829a81d30114074819f22fa05f21b0c5eb113d0c6e18a8598862737f489d43058bd60c4a180c57b240d0bf62f882c885cb0b94096813112810b964b9812b14c10b5616a896b0256295a16ac12d026224da169cf031d42055c6bb42cb8a722eb2150c53917610a3e0e5895084bb35e412e8e4d02ca34a212ec15f02b23472109c2d30ffd07660a5835682e70d542718678823307742a840c585d6466a061c13d1a8102be07a82a0807f013c6324027892e03b4238851302fa1b4436784550d62115c0048098802303dc630400f89da3b0a001cdc500060b2c6da800f1a0e056c6dc8dc3073228fa001c0af1b92000c00884ad121a3742008c0af1b92003c6838003059636d46e2817303b207146db808f00e607246e88c470231000e6e68173015e372401380111b7a0b3c0078d0711fa030c6e3803f085a3304001808b0635030e0628dbf012205cc0578dc900e6009c0088dbd059e003c68388fd00ca07641da80c32382022c6e584a701c60b946ea82130b3e000c2098afc842700446de82d50a3d030e0578dc9018610240618dcd02e602bc6e48027002236f447e84af094e37546e58621011610342cf87af1b8903166e68173015e372401380111b7a0b3c0078d0711fa01940ec80890ffe47042cf82f703b6371c1da80c321e249042058dcb1baa03842ee80c507160a3c6e240c3801e341c6e682f703b6371c0578dc9087e030a0edc03f085a241a0b9c00f1a0e0b2c8c881731ba2125c6e64173815e37244158dc71b9a003c68380c1015e372401380111b7a124c2168dcb03b6326a057cdcd004e00446de82cf001e341c47e8421092a24440b940118de23734038802705de07646e980d101c602bc17e8dc900220d82057c00f1a0e374c01388fd015e07641808dc90b7212b42538dd51ba2372c130814f04260972180c59f0922003c6838437004e188c47e81d90022375425884ab1ba2372c5fd8743236e1c0c3af88ef0ea215546dc820507163d3c1808dbf053e2f7a109c1c91b69018e01f842d10f1009e0138dc08073108448340279ba6238401380d103b2168c2d28dd51b920b7c5f44027801e341c013806f00e201cc6da83051b7a37242138dc51b8609cc6dd803d00f61a840318dd5072e49c2013c42f1baa03440ec80271b7a084c48c80e2804f119c2178dd501a2076463580271b92099c6dd83050a45009e05784071b9a14ec01c802721f914ee0078d071b9a10dc30e88ad120d119e23388e08a47003c683803d015e07645e98dcb095227ec6e84467885e37540078d0703b20b5c10984671b7e0c146298cf90d4214ec6e484a30a4514ee0078d07123e003c683807b007e0b2c6e39191076a10fc205421385ae003c6838491060a148c6e484ad094e37346e88dcb0c3a10dc466853d038e084c6db8dc51b7e0dc414a820b1b75148e2138172885f03440078d0703b20b7c6e680e311e212bc2558dc91b962fec3a1918d17a600f46dd82671b7a314c6e28dbf052a0dc41b682ae85430b448e0400f91f2373421780af03b214ec16788fd1ba60a846dc81c1001e372424a841f13b1003e1508db90382374c47e85231b9e110c4638dc51b86003c13b8dd5118636ea2e8c495082a2ff21b0cdd509621cfc6e842fd9b82188c47e84af094e37546e58265042e087c6dd8bf11b7d097621b806501160b4424882fd1982396c01c83b521f9018e67c919d00c600548b541db91fa076a061c0af03b2053c8c840af806609746e483611b6e02bc24884a10936221c6e840af860a09746e482cb1b6a13946e785d11b7a1e1c6e880250056030c0e08db91b8a0a842b186c11a0e37543ef8dcd015e37048cb839b247d1f7e07085da81871f7c2e88dbd1b8a09746e489110ba236f41b08db7059636d403380c300621ffc3e68dbf04160dc48a491631b760a5414f838b22e237023efc7871ba20d846db80330116372c25487de910f372c3efc52508a117462e886f185ce37122e8c3611b6e048408f803117f21bc46e685d11a0e09746e488a511651bc648a8dd48ba309742e88dc88d8312c42ed436184ba37241658db524e209746e488a91b8a00ac3608dc10de200940ec88fd0fbe038c1658db5038a021c03380c302124734643838906c20604418c51113d51b063608dd5059636d4012802b03b20b7c47387df8d8237541658db504ba372425892708f0f09746e4873f859613b46da46f18d8237541758dc48d830c141658db5029609746e484a3059636d40e280c3010e1b046de85a90de11b0601886c10e7e23f46e082db85b6099239fc6c10e7e0b2c6da81c5010e09746e480c30f0e37546e182711ba6341c2d08c628f0f1b040188b808e7f09746e4803109462e046ea46c19ba609746e488a9060a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144c7b3431b81fe0c7a09cc337065e04e212ec3d31621032698b8f2b0f8501ce34d856080e3003418d406f836204f2036c37122fd009600681371719006643c8d12801b0034038802506b600641a8880f11c2143427b81251f4622c2012c07106be01c44408c6100d90066038835f18be01bc1158071004a0064036880f001a22c4262807311ae04ec6fb88bb1d1e1e5445f90b5116d01ce458807103f618bc400406f80e213dc440406d91aa01c4064807300de01b40128019027e2f5c40788d704ba04c40fd868718c921b6086851102f9166e32c859a8367196c3f140d9815606ca038cc5100e20d745eb88d5001a2e1443640d7864619dc3f787f113961c2438b8b1c80e33184038800d161249b445d407181b2035c1c3800d00e601c4037926d10da052c7748f0f0b4a3c5a219cd0121990bf605282fc872710cc1c94c659c9a3a7c2768ea48ed31da48f94c63864644c2630c50d101d31466288c5fa1de203a628c0d901ae0e1c0398071001a40dc331865d1fbe22ea624c56f0b92162a579c05d265d20164028dad1dda429a511c2e31445201677a88051b412bae5798ae5096e2baa579c4b309722bca622d0c52032429a61fc3e5254130f633086450b3130d684490770bba3ffa607d057208e13b47844bed811e2fb23a1c74314b60f345274a638a7214fc5314c0b888227a21f7c3f307de17b479c4c07876a1104067840897fb3e243118f768ba311d402284150752174488c83d897f7124c23884bb1892026a5fcc5eb0c6d2c7e2648b1e97d319ac32a84cf899e133401b48399bba20e46ef84751e4d2f062f8848e897f126431084be970304141cd831e96f715ac0e8856495c32b840df81c51da52b866d78ece9547330c5e348db89561192304c0f908561822048c09111b51f9604387e491d7082c47547eb83aa0dbc0c844878fd6000a127c637091603fc243423f8bde093c11f8e5089530d64747446b83ae12a438c803308d529fe32486510b7d121e2458d31090d29ee06780df03fd29de38a91308db719f436d823294e30c4484d424f849e165218ac5f923d1093e18a824f0b39091611c8245006d04768ac8339023929a6209807a94bf07847014a539cfa234476f4a45948a3de430f8f9a948b188c30e8f7c9473196432d8a2a946b08ac4ff4a238c9219343298bf69423046c63c491f8b92247a432c0f710c9201620f880482ff12640bf434f8b0a0d3a120c5850481228624d88a093f717a424349d980763f62054c1b10151119e0d58466936f02146f341d383a645d24d1c6430c96183c2e184af0cd64424870817892ff19742df48d3865e234a42ec01d10b9225e44b828092a70b3c47543f180b20edc24083f0812f03ac8b48096927f14e4932487d8f4600a227ac53909e906560ca8a710a02284443e84c514bd21f60a5819514e214e4526482d862e07dc1d247bb829613fa3bac65d1e7209a49284625889a303c225454f83a2153a27fc32b1af513d60f48364832b13d40ca84ff0a66198450884f7105a297a0caca4509fe065453f865d0c1e29ec61985fb0b9a0ff485944f5969a13fc299819514fe1eec32e8a110c1e189453d8679029617ec3f88f3f0e2e1dd431f83571dae13d23ddcc0b09fd1dde19591308c4b42e427fc7bb09ee1ddc2868a5f148a131431284ff264e294a27fca35148a065453f887d0be217b427f487d90fa19ca27fc9a314ee173c27f487d8cb219ac551485f8cba15ec79c92cb2579189652f8625250a1f0a312c19514fe1eec2868a4510be1ddc312485f8b9a340a312cd370c491eee3dd888114691eee0ca8a7f0f76198432e8a7b10b717ec4e547bb83c2159a3d1c5f124551dde52f85650eee294c27b87a30d2e24fa3d1c5690f46268c0ca8a7f0ad207ec51a82f503c219641c847a38be222d43398af10cd62b8429f8a688eef065453f84b50a1a291234bc4c50c5f19647a8459b825a1a5c8f941958eee2914281819514a61ddc5228a5f098a4c9a0cac62f0b36159453d856903c213dc2f48777148a1e8c51a8857032a19ca3d1c3fd1422052c73a872b071d18be2cd85690bd2297c42d885f0c5e416431b860b0fae1eec917893f027a2844096814b1c9d1dde2cd90be863708f418d4195927e19b43358195144605dc534459b90fa14cc4a9850d14be29142cd862f0bea43ac3b28c45221e29dc1e48d248b37254c52f84c50a1a291427b853314f60ff48a687730eee1a0c3d1859b2516311453b459b94f61434522887d0bea166c2b785cb0b55254e584887d12a5166e53b859b2515254e317859b8962166a43ec5e714ee195c43e49518cae44d2409c8f115de0dca0d2c13303491a061f683f300b2122a1e5cff31c520a8c80a4329902635c2118cf8b1e16056c6bf4129841601a41538043010a1b9c1e591df0dba1a0412d8231065204a489c494b8cae19645ac491f8ade367c8038f92923317043124417882e18da48ac50109fa140c5ab489380ba0fca3efc7df11263762488c105040924368a38c6c920f079c217c14b085d23fe02e910d027d23f60a58f1291f33dc4773815b1aad23c6173826491cf07541c348e186b60d2c3248664919b04ac96c48c7892a12f2461c4f919e122ce02283d712fe0262456c06700ca05b21d1c65b11fd0c2e18583a28b6f16dc2d89159067105d60ba8b5f079e) (ReplayFast.packedGroup 6 0x14fc5a543f786b60e920bbc17707ee15e437b83590d2f46641a8457987ee05dc1ac87e887ef05dc1fb8277225633721fbc35907ee090c0bb91070632339c14082e717a90fde37b817782ee0d643318cfd0c9207f4764834a82ef4d0434c857919ce0d641fb86690cc637dc3ca86470c920d2c1a6822b049208ec09d88050066044c34b8b130232077c0ee87450a5e05da34bc3f70ac614ac0bbc1771b8e1a5c4c34177931a2b7c5d48b0d02ee2eea247c48f076527d606680dd0401277e1758d5c900b0a04478839e88b7116c40247c5874a1f141cf49638b9a173c5cf8ad513ea4884582494d84d24af2485cb9b121524662fc89188253082c094911a921735f48288421208d237632883c68d3746e44fe45798af213dc863457986b60ccc34d85791bee183c5b88f0b20b60d6c6fb87950296224e55485c9154d15e634d835b066642ac3ca86630c920d2c1a68249027600cc449840d11ba242c262814b0af21a5c4a6490b9e123bfc20c8f0091bb183c63988ed0b9e17e482d476b95ee0a1c4ef469b86b60ccc3b58963155a2d7c912812d02961ed43b28e4d0a6614fc3898b67213e04ec02d869b22611dae1ad83330ed6253c0a590ab0c1e23744c5476b9b9248943b2873d0ed61e641ad87950cc61a643248ce7069608ac4858d529b930d6c1998ac1029642ac639c60f19623c2a150c53f054104660708c72817b077405e81189b8f2e9485a8ba09b8b41247e885a520b5370e27c8ba09b8313e45e3d0b5174923a65e388e9175136fe02e88931b7b00cc09d4dbb98660f1a6d1cb9b1b4536666cc83509b7319643e8879907a2162c31d8e64930f261c85a8988891b3c2c78186211ded10968fb8425024a123212ec3cf04b92c7e2628b1e9b6f033c3124db588be14ba4dfc1e7137d36a60f28958970305446a04b35979a219c5e444f396f607fa0b5c16b09e5288e09681311261275e3c388788a9b06ac29544d98bce15320b5c16b09b103665f191670dd2032c0e680d893072f8c85c81cd0ad1060e0a88be30236060a4aecc330ad125664ae81ed13051d464ac81e51c6e2cd225fc0f9097d088e0168750842f085c11146e581ee275a265c0f71b5101b60ea806c87c70b745c0436d8afa0f8a164c36d14450b1e33882c90dca0b1a087c10f099536be21390c08ea3007c3a8401183860042111c01f0445009e0e380269b5b03f484649d7892a275a6d4c1c31d4525664ac81ed12f9368e8209047082a41426ccc05d18810cce374815106660d3241dc83b2451189e31382fd06060a7220bc5e9242a105a2d8d103040204042d882808147028c03043db87b62b02581c73d13e727cc5e38ad3201e2c0a6c9c14b1cd508a61308228891b0f242464b6596ca1e0a689c0cb1a250f6e5d489e3201e2be2180c18d1225015e02b82b98572442a149cbe3180a07341d04229852608a2126c24d0601005e00b873b07b52a2e1918a8a9aff14e468b4d7b9ae23dfc0b08e9a9af32df48a74d7395ee2aec5d0900f13bd0b2e29f82ca9adb0c64308c28305021844173839e9ad30cc4124823b1ad10cc61a58351026e0cc26b4c02506620d32185c0cd0196033c0fb83890615359e1ef8d6588061122473c32f21fe359447387bc9acb0cbc87f8cbb06e5358e02d80369ac314cc1b240a18bde0bf416480a11c8120764f5856888b7116c40e8f811b1d2e6e5cd8d77084e410a6aeca2f0711356e3c28a409ab3033413187ce960f48845834d5583f600a26a9cad913f2403c5834d4f93e216fa6a6c0cf063d352616f828087c70f8c9504d3796c604ea02bc05700b606ea699c57b24a20ed495e4d3191761662694c30d22e534968c28d6b0b3134760f2895a8e3f19b438f4d178a7e2eaa689c1f1030e3d2a686cd6b20061132685c0cb262116c62d886348c731a0c31c46bba46e11222d8c6bb0b61093e2f4824e9a133c0c0ad8d769a0f17a434089fa882f159420b856a9a07017c9814d018aa615a25fcc31117f133ce22990ac9847308c8bd4c658d2a43943f78c6483fb07f44544ce7865e36a41ac824919c31ef46378cdf822604ea66cd1f50e0d330e8a781e11705326688386f70f8b073c3e28200992f02940db4c79829635ea635c14b0a7e3cfa632c61f0ced31863f78782844b089414d4c5f8cae478a217c1e70a0210ba187c303061e038a628d0ed112d11ce2398c5108e211bc70f4c51a07a11d471140198032415423784751a2d11ce712904b08e640fa625c2cd1f71311e894877697db450c3bb4be984fe09ec081808097af451c3d7492184f6248413f451d9f1235f40ad8f08875f037428e4091862e0eba006c00d01212e360068bec964300345f444cf801a133a122c00d048908fe006823e882f003420b4259801a09623a8c00d0ea12c76006922e93e30034590430b801a0c2a062c00d01890ebe00683ae91c3003476e48d7801a359246ac00d18950dee006837a8663003419848bf801a27c245dc00d1ca122de0069196916300348bc4879801a3262430c00d19b1203e00688609003003462340e3801a038a01bc00d006d1c7e82282408d9744fc546434f8f460d3a28ec00d01be48ba246c0a5091a06e4227851c82ef05dc365871f19251a6e190834a8d330d6418682430d35189e2f880a5058d163634c858d0c4d1a6e43b828323320e92343d0992126)) (q (ReplayFast.packedGroup 6 0x24c6b4845f006612ac30a8c7f145e0ba42ee89a30ce517761c184831c1d034e012838100aa17743ca86690cc6191c32486450cba050c1a5834d062e08ec12481350a1e48f406983c7088a0ca491f8ca481a735a487e80d30c311cb606680cf0c2d0c7e16f831e8ceb4c840a145dd8bba01540498d69006a3cf444d81430c9248c425592f10c1d177602a80931ad20094990834b049600d414d85f5070245741b1c65706c516c6010803501262c841d9459196d623145b7453192962d6c4628b5e8a3b2f1c5d443638cb2328c3b58ba085b70a0c16d827e80ab0154877836289e713cc2b543638d8e09241218363065e33821b1c8410d8e115401283810496080c37483630652147413a88090c690d8e12582490276045c66f802506c614ac2998381229e1476101851c86c70e042a483628667195c19981df229d147632b875118cd123e188889b05c209ea02ac05506a200940678a3f019a040c4208ceb091d12a620a9062894f107c20c905e891f103c30b830b86162bdc81c405580aa0cbc63790ff0492050c09d81130f79101606e8307112d0fde1408d591025015602a8668873341cc7fd85dd21050156012838119fa0fdc0a1824310ee194c3268c411b32008402a839914f6158c63e90d70a561144420840d080a0e041184399873221da1fbc45507ee1e546df80250f0e210453d838117ba123c2538c5d18a1129e0128cfd108229ec207838117ba31f42b18da30cc6191c29586f7076611ca202c4730ded0fde22a83998dd200941c0832886f715a458b8dba86c740dc0ef903486b303846a6434786a2490c08180cd11510cce32b91d4862f21740a8430ba06e40bc20f9032860f0374065831e852b459c8e8837483e31cb42c88f231a0a0f4c5d241df87320a82012c02500ae0d64877402586b21154457824306b20d8c012831919ba484c0ef802906160464062863483bf0d64012921319ba073c18c88af068e092402b8c9903be19b4323864f1a6d077e10089f50b6201fc44b4025915e090c14a8029115e090c1b1823b052a00940ef8249060e07c4267831718fa0fda183c88106b20ccc14a88af04860d8c11d8025060e077c092824b0456015c27b866307ee20141cf86470c8a0784222844302320f1c60a844f06f61014253851c880b1014254437b8a920a841bd8c5515a62a8c0a58f348a3b35fc65c44a9972e2eac6bf8516894f32e485a82ca880b42d45d68b990596145a1bdc6570cb22e8a18bc7550a550c1e1ac8df6852b22bc124813b0226077c1a3824306b21ef43e2426797324a545c841df915e090c133802903bd07c626681871b6a344a0efc7f9115e099c4078317060e0d643318647052a07c40ef80e318fa118429741f183e22ef40ee8b12852b0d64457805704ce198c321824304960c1c19987f9101e0c5c13a837b052a038c339840108090a561ac88af0a92092c6fb827503e219d414a437b86b222bc02b82670cc6190c19987f9101e0c5c18382750496090c1bd80e30ce6100402b8405968a17ca1bdc35903e21472133c8af062e09d43fc824b04860d6402b890b117e217408b811304ce12a43e3839b06f6129c20284ad0a620a5428e867587322142254c26712160d646fb84a90821099e457827500ae112c457824304ce153c9758ce70179099e457824319ce099a1ccc5390596172468b429585422142133c359115e1fe448580571bee13dc45f8113022e090c125885d04ea049414a84a921d211241e487450a62303c13381e107362754476861d0cea1b847a98399171d19d632b85c91ea61a545cc8b7d0ce9275615086970cae31547a98b9c91db27544f789f90dc2455c65088ed186d27e632b85c90d2a346c3b98acf06822eb24f7c9ef0a721b824f7c5c90595275615086970cae455c58187dc84cf099c13a88510d320b2a485c8af049236f2457c3590d8d0d467648081009e0d42454cbf705810236049808d08e622ba446caed156a2e1c91089d4808f011c5ab46978d2e27e2370cb01177e44144f746978d2e2b62359cba1079a2e1a34bcba3160e2f32247c66b0ce205e4370848e83bf077c1fb4633955a2a9454f41df83be2c4a254c11922062c4a1c4c5131b4d0d6e7cc84211f2d0cc6529816121910abe3358632846308c4586841b085a419a118d05f1b02108482e41d5969634d20d7c885111a3aca0bbc03307e504de895869680af04dc1ac805715be0d4209bc35900ae05dc09b91991152020202bc177218e0d6c28781fb22e633b402b8c6f23ca06d202bc177218e015c1ad850f03aa0d1c676917305ba08c40d782af0712096e0ee89ec846305dc25490c706b6143c1998ced03f615a44528df71866242c57b823083ab0d6c676917323fa07ec19890ff0696194c32686510ce647940db8485090642ac6dd856880af05dc1ad934100ae1e540ea4057a2e607ec1a880571c1907560bb813726820d6c676917303f612a412d82b9036e075467482bb0be5096e1ad8ced22e607ec87f834b0c9a19cc88991e5036d08de02182a704b61acc11b44a982ee431c254850e91a3234469a4b4b9e5a10b47904b0d9b0610546c34aa5896e2a92582cafd08b52bde5b98b7495bf09d489583a4930f191c1e348839f96057c77347e9910633040738e248def15e481a46998d32168c2d290488d333f142d08fd08af3) (ReplayFast.packedGroup 6 0x55c41c413584c209f2071c7df02ae206206ac15b1b01023619888d11a4d01569018ffe805f111416d40278cb22312012c02500aa00bc0468027065e43fc94d87bd11ce234c0c2818d01c23402013c025011a0e04363802718ba116413a8756804f00bc877802f00aa1b1c125824304922104334866301c6191c324864507da0d340138205106a35a41e380d50ac6153206ac1b70a4a15a2013c025005e0154363824b0486092418b88410cc619241a6813507da191432380e30cd208ec1c0819b026e009c87e840b08d2061a013c3ed09ee0e041bd85631bda035401383b3160a12ac5b58b6d0c0240e206ac3ed024a0e0406a8027a06e40d423980270dee10c421b905e81ab0fb41c08b050dee206c5ae8b5516322a82046c02f21de023419790ff047631bc02a8295004a00bc528814311ce03341a8832905ba0fda046c02f21de01540ef8d69005a006c0d380d5018e00941c0884108160d443ca867307e6099c0f882310119099e61585f283bf00bc87780551082077c2668205004a0e04307830a840b1774619852883bf11540178795004a0e044208055026e4c840a184590ce617cc334840503be17741da8c33091206c42b441df80660e0c0a883810c1e066c81b83290362158c81a903915ee129c1db8027086e109c83340279b0a34ac69c8d871a220434013413786a204dc40e4187865206c42b19035046211cc2bc40e3857202ac026875481a731fc18f402f80aa00bc19781430051011e0708e1a805f015401286ef008e00bc121848e805f011c67e818700aa034c28c80250cd2198c27b86470c920d2c1a68125070200d414d83631f4600cc0a88035053600bc1c0914f0a662df42948bbd08c20814071825905da09ac194418787c213620bad08920de109c6c64047806a034c012838100aa011c42081f1072e0db40ba83df06c60f6c34a87ef03be099c57b83bb0b9e172c5e789fd1616488456e417581a6011c02a803503e20db41cb8841004a0e041b1844b030e1a543f7817503bf0e6434b4175804a034c0238055006a07c41b68381072e0d8c420844b0fa21e6434a87ef03be17741df840102ea08ac15083470cd10a8661a8d0519522f0a0efc36d078215240ef908520c216242c3833283bf0a8443382ca830f0db41c0908903be117c266852f078214a40c384010aa1077e0ef8549210d0f0622f84cd0a5e17f41e0444b804a0e041b6803503e20e5c1b1844b0d2e1a543f783992071112e01a81f1072e00941c0844b15ee099c1e890631fea172c2e7869b179d112e01283db870240e21e0c77d06990eee57b8267122a36e21ccc5f91669099e6588cce83e3090c3134047806a099c1dd804703e2090c0ba41f1806a099c1da83c1107a0eec023802500aa034c2ee8401077e0e0414d836303e21a5c370866f0e4635cc44684b707320d1c226804d20be1ac47184399986a27dc31541f1804a0e0413383c1076a20f401a83bb008e015406985dd08020a6c1b183bf006607c40ba822b068e1be4324834d02a204941cc858f07b60f4c3f186950cde44bc3f78723089617243c18b88889733d44f943db8a3a1a5433787ef0e461e0c1ed439987323c4c47485c915b50d1e22184050aa214a40ef907520f6421c6c490610c3a018a0bac175069507c601285dd0702418c83b87d10f320d1c37c8649069608ac0f8434788860b6c83e822b08de3c8a0bac64905b6110c37c40478776099c1e083b5107a015401283810bba05e41df803501a6011c0a18243068d011e1c0829b06c605d457b85310cde419483f85910a5e1c8c023863302e2324c5754175889605d434b85cd12c62f220bac5cf0b962e2c0ba8bc50966417a225d063211230d43599281199d0eee13384030ccd099e01a866504ce0eec22581430486192416d84450df1112e33280d304ce0eec0198035005e22ec1e484a9004a0e0414d84cf0df219241a5834d0456054409283630cea112c13a858f0d2e1b846e18c350bf241fc31190228b1f1e5c2c78e930ade23a46e08bc28ceb42048418f13073241a42d08ada899f00cc01a8665005e099c45d85f305360f24012838109ee0d8c990834d024a30b47a98d788777099c1dd80d319ed099e25482670cea1be2133c4a90bfa0d2c012814301a61dac125834d024a08ac27b826718d20f1a133c381006a0a6c1b18021005e130c26786950cde1f4486d87ef0e461e641338d730e020f6a3b5c581130e16f2332c79507da19923aac0cd112d1996254850f0cca19d63238645078d17f632988dc8a630e041b18af70bfa41fc83290010a621644940846f15d2271a254c675095116362e4858c89530edc06983c519ee1d5422487950be600cc0a88055185a12a23aac0d3078a33dc3ca83b7004a1d521a3c649068e0b6a3aac44f0702129c2fec94b07022bdc29885910d1a41941e98b508953152401283810336013425481df20d641ec83090871c66168430e8475171512a62a4908920da41f48318e35210a3c5c03584a3010a03b43df82cb0542072435585fd0e91129e25484a720ba10ac83344a9a0da12a483e40d380aa009406986efa5c235a2069c0d3095e00d437786690cc6192432e834d247a186401f8d488ccf143c33345dd81260ef46b440d3804a0e0406985dd02f23174420860e8bbb034c2ee8c5d0c86198a2eec055004a))) (q (q (ReplayFast.packedGroup 6 0x10a603a80cb0f1d01b67e48497019610a43af875d05ee1afc8ef806d1f7e03fc08281031bfe3dc4238839d0c251e3e37588f880db10747e482cd1f823ee43c78dff00da3f0c4ec8c071aad01b639787bf0a22144c0cd806d1e851e3e07d80fd1aae3dc40b088f923a23a1a3bcc1db1f8510a620e8fc901ca12ec2388dff01fe10a47df407b9f923f3424b841d00f637fc07d80ff01fa3efc2148d5700ca3f2424b80e50eb61f9447c91671e85110620e84291f9101ee7e48fcd092e107407280cf010a01ec773806703921d243ad84bb08ea3f0c2718167992a3f2a03dcfc91f9a125c20e80e5019e033406381671ee204043eb8d571f7e00ec03d86a90ec610a64778fce8663355c01d8fc9092e107488a4167810a3f247e68497083a03340b3801100ca00046ab81031f7e10a47e38331053e0a9c1518f9f19763ee2214c0651aae01fc57e4167883a3f2407280cf0eb612ec23a84711f863f1c64a8afd1f9611040b38d56883b3f2406784130ef23f2c214841d1f86307c7e2477d9d0e1d547e347799f92033c3bc8fcf085632547e147799f923f1420f8fce8ed73d0c8b38ee68eab066c0cf8f43022634523a6ccbd1f711cce47c816123ba3a1a309c61311f11cb61ce8e868e033dc46ab86f991f218ee0b086138dd63a1a1fbc0a507ee2f022cbc60f20b5002e855830521ce183c005457f804a296a2bec5bf0b8612bc45544d585ea3092239c66d1c0e1c62231c2910c250bf605282fd0e521c2438e82c51c220d9a17ec38f071a07841778c9705fa05c451a445f8cb219ba12fc7e32246483a11dc23b126204b451d423b944604ac4b042218a721f6210bc0250329076629284628247193c328812283ab052c20981d90a3227a4206803302a207520eccf2502a61ba478a8f971d7605846d0414385421592050c35f03b202840128175028628cc6328a7c8287009412a81750fa61a543b687150fde08ec2e48a13146e29841a991350c7e1f2c1ab40a1804a076413484010142183c1af80d102862bbc10b88130ca20cdc698421784be088441d41d9814209b43ab82710c6a0ba428a8265042e11220bac65708e502861368255004a0284205817508be283c31a85f50cee1fc438b81d888bf009426a85cb08e6117a26ac025148618ec012845fa3620652205c40b14861724520440b8b9e173453a417594f2117c33a40a195de09a401281950142494c2cc84d50ca215fc30786f9102623c432c8701144a284c90289a4814309a4111826505d209b4410826906be088c13282e901c2037406688f1004a0654577826d04e2095437c85970c8a15f4330840b02ea1cb40508787027a143c2b485330e66173450787b512791cce57b8a231d611cb6328822311e20994174819515de0dcc380c7010b9a26548828a168e0326848828a2082eb29f433a860102e9165e01286f90792165c87185ed236a44340a78d6b09fa1c0237cc6f914b91c0632c8e650d2a18fc38a80e306a6263a37cca610b9a28ea22fc5cf0b9629f211dc86714f1038e071845f04751bde3d685d486b70d6c37b8427083e351a37bcf95086e3512377c82f11491b8630e84bc8d8f14442a446c183ba22c2359d28522d91ac60a591311e7e1c5c299872b1c2a159a33ac67516be2e14556469b83da2d8234bc57b0cba253233ac025148d199e880801f10261f3a332cb6506a518ee32b865b14810a5600d829486b70d6c6a54633894215e2315c98114ed189e36081ba80e3256c03881e7166d17f64ac81e71b522cea2fbc0290531177635891a31c61171e0148c828b83086401282528b6f3b6c32590e28b1b17dc2c6459189f214e4262923916861fbc3fa86830f1e21fc8f9458f870205e22c3cbd70811160e32d891c8af303c41678dae8aef109c2e9455386de0ce22a8c415118d153607c916f0e9a0a7c236804c8a6f0afc1854531a47e1cb4627861686030c042a944a9837612a40dc4177803a05da28ece771a8e055c76c4519881e10340678c3888373884687841b1c3d13666778e94868f0d1c7d544cf8062007412944cd85ca17ec29e44ad948a3e647ce86211ef512a60e58910894f0c5c48492ae891f449c8fb448b8cb2196c530448783da28c2239c6590cb6296a234c8d509151186732863b18bd117e0018487054e3a3222ac3d1149111363ab83ed08b5112e2e09316880b016c1294401994e06521ddc7090e3a0eea1fbc0a521f20f1c0db43e183120de21efcc1d07410f6e20484ad10ad0f1e0898d6a8783190c33943bb858a171c1b343af84aa2fd20ebc1d7075d0e6694989b8872f0bbc3ab437b8e662fba1b1c325151505ce869871302e50d765e883528453160c114402d803e00b208ec02502390d4601285b6821f019c087421d804a08721a6c0f712cd08a619a822880e30e2c68e402d805a01c21a5c19b05a903a60df80e8868f354420d8fac866712ac430433181da2fea194c1fb1e95002e186800a862f14048a8430b8a6e4c22165c5cf1b710ae65f2877685431de43124295818e0202133c6591645092e32b8bea8493496c745424382aa34b201cc03d007108ee2438e80840b07b410242318bf64c5a102c1e5125107c60f6912483bf09cc31a407383da01ca012c35d004906be623900e834f0bd40c3d26110cd0616942872882870e042bb41378cae231200cc1af0032) (ReplayFast.packedGroup 6 0x13c000815d1f96014c7e18fc9007e3f141d48415004a03dc04c8f43021a021c24a81c100ce005c07d809d018e1fb207dc0631dce055474380111aae013c000815d1f96014c7e18fc9007e3f141d4802501323d0c08680871f9e019c64682751f3e012c6cd87350cfa083c10884eb21b9005e7e7800108da02ac14f80c704ea0ac400b8f9f1f720f4c1ea820d0db5031e7e78fbf04f6188c2a682b31895005e13a82b11f3e3ee40258589041a005a04ec0871f9e3efc13d86230a9a12f4166875d1f823ee46438219056630245ed4099822604fa036c4751165018e6028fc080a711140298be904ea1f3a024c0250279010635489d8802301d40f081611d0e1ba447c4001819601240008dff01f61c02000c06d1f9a01247b88fc90ab2125c20e80e5010a018c25d875d0eb61d848ef86d90082132c04c8001008600ec0088f9f1aae09d47df82f1013901060208e8700923dc407f80cb0336067c06340419f9201b47e680491ee2156424b841d01ca01040d1807b1f86040c3e08098820703fc7e480cf08da11c491d8fc68093040c74381011aae01240ab81151dcd040e07f806d1f9a119c7a181c70092032c06680cf10f237fc04281011aae00ec0828fbf1f9201b47e68497083a1fa41668fc105923ee207fc06d0092194c288852b009203fc0cd87eb1f8103fe024841d020e37fc07f8f710202355c08181151dce059c86c8f4302723f020b3c78f0d9904e60808d5700921fac0d581571d0d045608d814c820701b47e681c705ed03fe0838dff1f9201b47e684970092107407285591f822844773807b1f8601b47e680cf09da138c0b38fc480f711d43e087be80db03fc081807b1ee2012406580fb1bfe01b40cf81a31e863a1c0c8804f027101b60368fc31f9203ec6ff8103009201ec7b881150f7e1aac0cc8fc114221fac4f58ee710da3d0a0b2c0fb036d040e07f819b00da3f0c03d841d1f92040c07d8fbf1bfe11d43df86b50ec605fc7e886ef1f8101b60248fc1142201b4773411583823f045088ee681ff1e5c03dc0490ca2192406780cb191e04046ab8bb90bb6220a036c04900f604040368f7080f7012406580cd1aae01ec0ab8e87022a017409d813f03ee0cbc1bf406d82aa3a1c01281151ad5018e0368fc908da0f0a024c0491aae018c7e5888302ca3a1c06586ea8093018c7e5806d083a3f2407280cb01f604046ff8f710ab601247e1847501fe066c0d1819f1d0e3d0c3aa81931f8e1444249837b0e5d03fe07d8dff1f9201247e1847500c63f2c0808f710ab6040c7df841d01ca1efc35a876301fe1302024c049180e3f12024c0fb1bfe02140808f7102063efc0318fcb00da3f2407280491f86074c23684711f8e0edc76581d90a223d0c0cf81bf03de05f4084810d23b23b9a0f7c49500d6156c36886cf03321d8c34986d710ca0bcc0f741d39f9204047b880fb1bfe018c7e580cb0dca1d748ef839d1d0e13943758ee6818f064c7a1404982023dc407d8dff1f92039423a80450dca1d7c3ae873923be139402480991dce3a1c0cd820680c701b47e480e500c63f140838dff018e040c0808fbf1ee2074c7e18475008a3f3c31185510eba1afc8ef88310661074e06381071bfe3f24029844503a611b42388f631f8d074e06381071bfe018c7e2806d02023dc47e48495083a03940658d0b13d6155428884bb0eba321c35f91df066222841ce80051f8e3a1c292875523ba3d0c570817c818f041c6ff8fc900c63f1424a806d019e03340638d57075a3dc445b8fbf03a611b403681071bfe3f241e1c4711f8e11d44e98fc2875b078403d433181ca032c1ce809911421df2083c06d01f603f403dcf710e66355a031c06300f637fa031c0cf00da3f3c4158fc3083a3f24072847500c63efc08281031aae041c1a68fd10662326c7e3884f0c3643a21a6c4990dc10cc67e18fc908ea01b420e80e5191e31c41e18fc7092612ec2aa8d0a820f3dc43ae91df08521cb2031c06d10563f0c7e48475012a323c0678fcf083a0bbc31183310886355c08381d30ac643cc03184991f8e3f4464d852118e10cc661987af0cea16d431a41d3883a3f240728fcf13b2188c614406d80da3f247e685591ee20404082828080db3f340368fc500f637fc0e98f7102020d341988fc6869b04046ab803b1f92125c20e886f1f92033c2368475259e3f0a0e9c08500d63f2420e81d3069a12fc6ab810301fe3efa0e9c4811f92125c25f8d5702063efc1668fc11f7211043ae86bf23be184c7e383ad08e214ec22b84ed1e861444773837103a5184e7e480e5019a18ec40f8f9f043232ec79e829f06e2184c04e463b88da11d47e183b711b512fe03a81e101961be2240cfd109023efc0828f710206355c06584ed0c763b9a240c08500d63f2424b841d01ca0b4425f875b0e921f9417bc1c90ed503fe3118fce80f703fc07d82808073355c01c8f9e80db3f247e6849700f601b47e383bd0f2a37fc07d80ff1aae3efc16884411fa21d7c46d82f709021de23cacfcd1f92125c3ca86b50ec611047df810502061e5e7b887971aad1e567e6807b00da3f1c1de80c70f2a355c08181011f7e3dc416882cd1fa23ee446d846d2212207c1ce8f9f1d0e427c10c8d628f2b3f2424b87951f7e04147b88797885205847434795883a11043af878f85ee2762309c19f1e85)) (q (ReplayFast.packedGroup 6 0x143413c81428503002c3394259a1560e02129c65b1112391433782ef04561c8c61782c2839b15ec0e6423b8bf2035a0edc6950fde1ca43f1871721ca0e3c17c81da8473052c72a41918396064211ac66b08e508a61dc83f28433047c2a9411b823605420e2c1c521b1083e11c8228805b00c4016411d8b760472103c07f1b6d07de098924680f719b41a786f503dd01be0f7807b0cea29c49618aab150226ac192806e80f701ec55541f5a222367a0f7caa712962d643f19123004a356a0edc3230cee19e49378353094a070c45141bf832a075453981bf14da076632b92be8277195c09d41bf83b229bc2b981be83b3075453988670fde4a1404b41d5837e17ac04b84c509fa30b45318ab31415074e2c687d083a317ec22541cd8cba34cc2cc41bf832a06fc0d0899d035e282a0dfc097005206fa0e3c68d23d211bc62f41bf8b3624e209dc13b22b9068e421822f05ea0ab432d90fb0686068c1ca41a1804a2874544819f970a025a0cccc490f26434c433419387fa17340ea400f9d6e003c7294191835a275a0c1c5f90441036e06d932c82ff46cc3c541678a1a22020a0c221027717e40ca41398272127425290a08273427424f90b0822b08ec1fe853c821b055469741078bce18dc083827304ea1adc90d410b84d234ca083c5e71da1032e06f80cb01ba07445c6874482071ba40c7818281ff009450940fb8cb2196c50340f385be3fb430a40e99d76406476640c7825a04ac50340bf809a189a059d2430c4d029e2bd8595192a1dd204ec4c70849026e01a802104a5026632e93231de5025e55c802514b2196c048c14b17a233ea03dc5f90fe501be32d91ae80db01bc444806c80df0bd45ce802514b22ae432d926f21ca457411782ef0bea20845cb406d804a2962020d1672172010202dc05b0001019e7f290c50b52429a031cfe70b4a42a202dcfef1b89014e1b88c1080a314442284041831e14aa01cc2a705a2187c04b4017890a0fb200ac13d0276016c87f401186c219ca000cfc9008200540088f71191e01440338d5700da000402080111ee201440ff8053016602fc1c58c8f002a019c00b8fc5053e19cc15f82bd1f7e0bec01c4051802e3f1400880511ee1014e0318041002a00447b88c8f03ea019c6ab805300db2f740538e87003a055c0a78ee680a7323c00a804100ce355c079838b002e3f1424a806b057e19cc7cf82b7057a014a033cc8121ae3162031c0171f8a00447b8800100820804028c1cd1dce074447d4041802a00447b881b11d0e014402040539f7e42bc7dc4051802a00447b881b11d0e005c7e280631dce05647e580510ac623ea028c0171f8a00540088f71036201440318ee7035a2ce447d4051802a490c20980111ee2005c028839b1f8101467e78f7107163f1424a806b1f7e03e431180511fa21a6417f86f70e0901460d681b104f63efc07c8e871e86042c0cd8c8f073e14dc417846d1f9a071c04e4017802a00447b880512486110c0128fcb00de3a1c0ac801680a300540088f7100a23a1c0548bdd0be2323c339405180223dc4020cd5702ae005e0a98ee6802b00547e18063002e037c0208d57110632540088f71002e07447e68fc500c613b4773404180223dc400b81d11f9a018c77380151f862bc42718fca802f005c0088f711f820b741cd8386807f04446b54017802a3f0c14080111ee22bc43344015802a10ac7e740159bfe11d402283c9002a005c01f804101263f1c24483ab07ae0094015801b108a04fc0988e868083355c23a80ed00223dc403381db0d461aa48ef876308fa12f414f861b07c63f0201fc0151aae37fc39d8040802f00546ab8fbf1bfe1e3c23a86af0ebe11f440f817f053e0a8c7cf874d1fa100566ff8475008a005c00d801d00a2013c7cf8e871f9e1624029803f1f7e207c1a486af002a39ea01fc475008a00447b88067007e01b47e2873908860f742698fca80a73f3c2c48475008a00447b880010f9e019c03686df0e72366c02983dc80db11d407680111ee21abc3af87bf0976066c0d08555051e3d0a01fc0111ee20fe42e8869911c23f34276814d1dcd005e6ff847501da3f3c00b82751f3e162401f8fd10c3a0d343af87910bad00fe0088f711f9e03440008081002e019c6ff82751f3e00fc7a18589004a01d423a8045191a323c4708fcd00da1b7c39c8d9b07ba00541d482351f8a04c42218e8710663432036c47501da1abc3af87bf0976068434a85570d8605ba033c499092e3f444708fcc807f3f3c06880111ee200040e5803f09221264187825901220c7c7e8403f80223dc40e58fcf0b1211d402280ed007e01ec3df85550d5e0ec436f87390356366c1ee8e8700a700540988234807f00447b881cb004a00040cd82010aaa12ec0a0875f1d0e1ce409683dc802f3f3c0128dff08ea01140768fbf04f6188c00b8f43007e12f43ae91df0f7e026c0cd829f05463ee42e0814121360b94743403f892a124c24b8fc51f8e1c947e640178c46034423a80ed00223dc4000801702fe12f47e88491018a3f0200bc75d23be1efc0cd81a1027a3a1a008c0010022355c0318ee702ba05547e58e87007e014c0278fc51f863f241d48415092a009407b8fcf01323d0c08680171bfe067c23a807b0f7e01b407480fb0ab21ad428b8fbf0ec6182200bc0631dce055474380111aae) (q (ReplayFast.packedGroup 6 0x1ec4e7823b135501ee048822f05ea068c26a8c23153e2a0403d8944812307dc32d8331012226aa198c22f0cb61f443f18799224644fc5558f91154103262fd80c884bb1f8c89186ca838f15c40e341f78ce2411433a85f1055207dc54f8b5104762c3a0fbc671208a0aa40fb834d066209721a6c2a906620acc0cc4331863e19d20fbc1f715410aa602b833121560d7c133867516e2011415485ed03de224c20582c9139a2b5c5db42a984ce19d4855835f16e2183c02280570be61614154829319910d26095858286630cc413386748663186c1af90ab15ee165a197c86705390c7e32d88c5010502b61dd8c6080cf02b4202800280c7018c033431d926604b4524431ba27645ec54142b7a47e1ab215ac1cf08b90aae6b58b8080c7018c2d185a11fb50aa60378a02853b19dc33c84a506461cc4388869d071a0e3c89d835301ea070c112426786be033212cc6531225066612c8b29164e17e40128a3922b901060208b250f3600945488a2b064631e404b404195220094515832304b22ca42fd8b230b9215bc133814b053a025c2868199123e1f2458f84df00823cc20ccc3f904b22ca459181990792111a14ec32318f109665fc8107164626ec0128a2b25262a4211ac27103990436124808d06b610dc20f810d1a41076e5c985f91729020e04181da815f020c057410f8106043a113c0830d15089604188a2843f020c8d5421581061a12100c0830f9906ee041916e83531d041e78454832f2e541e88acb064614240bd418b9886025a0c1cb8508ee2a1a0bccb85158505ae55b82f112d5053e487802881fb052c3c289810e1e1b0c3b9876d02d502e609888bc808b236402280b881b718fc526404581b60c340228f73058101161868025110204040228df7060a3b2413590ef0886183c02d80fd14fa2e9c56e92ed178903f607e90150c46414a07ec61d0c3e404206dc6630c92190c05c8cad061a03f2022c0b911b2198c3248643110237dc1c58af1208232b418680fd1c4e011406d40fd839e490c8778e6d0ce60afc0d682b704f60b9c6ce40dba0260a7c71380db11e2087c13582c081b7040400087cf059e43bc3ea819b1cd902e66fb830d0c21022e04b8b77096e2e52044c4b70305021624281b7078e06ea041c083032e036a041c08304020212043c131012d02160bc8029017205e4045808501120bec1c080fd010e205c7fc8e2f19ae053c44e82f520360b6418d414f8116022490d889511722262043c0b90702022c66b80870112245a07ec0871116229c4348c930e461fdc65440b9810e02e429980fd111621a46498c570cf103f605c853301fa06840f6836481fb021c0448b7e817303f405c808907023ff207ec17901fa14e441340fd81fa14e40d040fd81fa147c0bc8087010a02241b487210d921ecc29c8259120232d415590a511ed03f614e859f193602e41c080891fee16847ff40b981fa05e4042915f056a08541c285f7035203740c58527044a19740a78c9b0a3e02e411a82271c0216a471642279c7a13b46f140b982f2457c05c867281fb05e407e821502f203f415a80870536089c4bf851f19360aa418e829d8a720a7218ed181056a021c18e85a91e890c768c080871ec10aa67b68f490b523da212cc087010a022412c40fd810e02247ab82a901f9096645381a1104e24141b48cd319a903f604480871eb203f448086011e9a096428f40fd810e02244db81791eaa11ec2ac8f3b01fa19cc24180ab004248fc23242a9810e02247ab8179095617d44db847b010e02247aa829d0ab23cec07e867309063e9c055429d810e022c04481a112020da48f385e2840308040bcc17901b508d67028e430b5238ea0d4ce071c2e0e0a0bcc08b010a0224336866b08f605e460181a9181905e623d8c010cd619b4052823500a60a740bc80e1076508d623d8cb3011602246138cab0cfe11ac65742018116021404480db08f6457c6018cab19ca11ac2b440db804a036a058c0a90ad5020e05888810a1a015c04181fb0166022c04480db0cda19ac23d874b0fc206a670b8234810702c4440850d00ae06a40cb8083055219ca041c8810a1a015c27b8082832f065c23d4083810630b404380850262338c8f988070ede1b5466841a9816222042868057010e02144248803035221c206dc0830ce502c60588201004a0c7418f808b01b621c218fc31f0116036c41b431f8116021c3c08c9e863b2134467883f0ede1c443c2887481630804471887b110213dc04380b0840330b4012808283fb009450a40cd8632033466e921306fa07f4182863500520804855923c83fb03340fe8cdd063237dc33190ef1ada192433340cd9bee46b418c80cd248a0e941cf811901890bfe2fd859085f719b42c74165a332059404042498492147217cca4316b62e1455442f7829613fc50f42f382a642e42b3411b831e046c32a42f1885e067a170c2c5241a269a063c0c7128e04c449640cd819a033c18e929885bf1034207803510190b36280893e859317242e5867485870b04170827c857b1e2c3a94015822631f40d58014840b08144df892284cf195c1334243849210dc21582431a3d092e32b866f04961c4489042b382624022158c025144d0a8e942878b062d0a2e0128a5c81f3322c07c80eb1a310836166820d051506460c881ad14f50a3e31b90ef0f36) (ReplayFast.packedGroup 6 0x2e145c7401382f2051c3cd806f0026032455b401380262e145ca82f50a362e4a0a3c01318862e540d38b90819304c42848fa480db004c117806d0302060c0cf878d00de14340a380c8833f004c5ca807b1721060e0c08013045e1e6c037878d172a135455b4181802608bc03b81810f362c2403784f70f1a1c7c57a8ad117250606009822f0302060c286806f0f1a2de45c84183802608bc32d814721f60d0c0988ab683031e4c3ce90d30e220d0c0988b91258e2e4a0a3c147227d03262c2801315961af40648ac680db004c117919f00d9004e0098181002605e60bc8ac2830305e434d8ab682df142c03740138302060c009850d02dd065e2b5856503c235820b7d0df25b5004e03b833b0716067c0cb85f121ae0d3c17e83c10c960bec1c0816f089e442422c8cc70bca09c40094197833e0e2c0cb904518ea0bea0cbc06f032e2b2c5588ac90b9e12d448c4197863e065a0cfcbb3158a067c2f5823b1769067e915825315f5060e2db818193622e144ed41799e82067a0b7c07715fe0bf40ca416b845e092a0b4c4b500dd051e383870921a61ca433c8a5f071d04de1e8806e80ef05ac012814700ee28b40e1814702d6009403b8a2d025604dc4de822f06861c3c3b69225033101de0a381e500ee01bc0bc850d1ac215920a3c137004a24dc493814712f6041c4bb92931291051e03b806f02f21e6c4bc816b034e255209bc07700de05e43cd8bf90292051c4bd8977026e25e20a3c02502d605e403b806f17f21e6c0a38a2d14ce29ac0f2885a828f05e403b806f028e05240e192971589052628685ef048e3ca20a3c16b02564b64549817900ee01bc3cd9297197e434c56392c7159101de03b81ee81732b2c0838ac480ef07640b581e9169200940f4850903b204ac0f2816b030604f473c8a7b0a1202e4361812b02de01dc0b488ad0826489423b91eb028e05243b783270daa06940c086cd042a0e9c1fd84091d7107a6012813d03b204ac0c1816b033207942818e7902a608e455b4183830607a40f281ef92d607645c2894883d307640b5932a830705ac0ec818309ee07a4361872902d2052c1c78a9283d3060c384920d0d0620fc55b41d9804a140c0b58a2d126e0794504814b14ae0d2c8a5922482f300940ec810703de05e449b81bf14ca07a44a8417982f23d044ba4179850e05e45614287a52e07ba12fc28703a107be0b58a9312aa00944668a2c83b307640f78bb102d62cac012831f037d0766012825f032a097c149865b226e0762149c16b1661097e0ec81ef02d600944668a2d14d607a45a941ef83b205ac0128a0915262b0c32d913683b32524012893702d6255418f897a83a713dc7d241c382d62cb40cc813317b237947d2822b079213dc61e4183825604c44b5416b804a05ac0e1818302d62e141338aca830705ac1338b9482d72204012813d02d601bc27b81d3030607644b58ab70696052c1af82931c9907665c282cb1589060e0e9865b030625ac12f8ab6830705ac0378b6903a64ca42f6922b0305074e01289370b36295a0e1c26714d505fe0a5835f05263c1a0bcc17f062d05ae440850d038605ac2a4802505aa04f41c5835f02f214e4752417982f216b20e1c025038624da0bcc2a302f1070e440850d14ae0a8c0df40f581ea070c0dd417382de02e4361410b88261752048c5fb131901be012806f012242ac17c406f8216074c0ec8131021601bc91581731501074e037922b15cd042e15482b1021607bc0e986750592076419289810e2a1fbc898878315550b260ec8aa104762d720e9c1d900de074c11782c9062226ac5c289c88593076432d806f101218c2158c1d9064a2a343158b108553024417c41738646131419f87070e1e05cc3b684d685030c8c358410b8cba198c0378f3902163bca118c1e5244a48cc1c741d9940601bc9158a17065631ac6168a3c83a7308c8058d5e83a31a5433787ef053902460488bf903a6074455541d381222fe433a806f03a607bc88b90e283a7195c0e941d1804a06540378675063e0a0458a409183b2041c33a81d1034e07640e881070cea16140128091132907660f7823103b226ac143c6570d2a1fbc38a856f086a33ec12ec4e90cf108c60f781d91e5608bc3f7926f0cee180455541d983a2009432b89951e561f0c3f781d90cea0b2411841d980de19dc2fa8bff0c6107460ec805703a228ec12e81ef00ae01bc50184c5239e0cac9158a1684bb076402b81d11476220427b806f22aa1914464859483a3076413381d083b326e40ec81ef0cae009412e8a2683b30ac408381d190d619d20d1c4f723fd01ee2e481d080df009403d81a30cea041c0f7865700de06548d88a4280f700940d186751612041c0f7807b09ee1c7c154865700de289c8e4893083470094037819500de0aa4513867103b207bc76d92b7132901ee037867100f641142f7867503de009409d407b80f607bc32b806f004a285c4ca802500de06549028a0280f719c490d8675055201bc0128a27142e26540ca828705ea1c6c501406f80f601bc15481a303ef2e140cc41a38ce201ec0f7921b0cea024618f806e80f70aa403d8a8d055201ec0fb839880f702440fb867100f619d462e89c7045e2d445688ae5034618045a78b0909ee1c7c1a4895e83470244338807b0cea31740fb89c7045e0c4c54f407b83ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3a940a5837a873f0e74012893506be00940b381bf1bee129c52e439d91020e6e020850e80bb01741f74399804a4cf21cbc6f51e09021e04381be870b039c53440b58f4a1eb467c86a90d7202d4534434d8062133c16d434b95fa102405c80330699027e327809e86930d2415a82ad0596363a1a4c3851b2e0b546d043378df61d3c156882285c70cdc37d40b986920d2c05c838905520b8c69e4389a122144c7b240b9856a0ab405c434b86960ad41568d94869736ac154909486930d2434382b706950e1615b82c9211d0de64f48385064b0c941bc9046870b0c946ba4383804a080c2fe813d1ce10af615a82bc82e704c40b9437f83e228da1bec9e9205a0adc819437b8a722b3a1bcc2b520850dd60d5820286e3140427e809682d7076c0b543698d8e413a1b2c4fd091e0d021b0c659098a1a42099c13706c103b609980ec86c3096c230435ba6621d62192c32505620b2c6bb4325864a35f2113c227002508e611c930f00250d4e0c68012869b072c867434b9ed6430c28990b68527348c76082931d890d0e6918ec505623ada0afcf03209a057c0ae8d7723323e12171cda50a2636aa114c1931cc902c60c68cff06ea0de494882e3003e4c2405881b710c208a42b2421b8abe06320c1c343209504ee0c68242812302444c440ed83023e8a06dc18f0025021607680eb1d3101060b390ab06be0094042804122aa191418c813d1a4a20b409d81130435010606d816706be00941a581fb030602cc35b8673008217ca1a5c16721560d7c0128085027a0c6675383191d3a27a474f82cb1d410c661568ea081b7059c855835f004a021408383191d1e04f43ab8d6d1d4e0fb428c8e9d05563a7a042c35f019a021401290ab0a7a0d7c0b384cd05ca01b42cb40ab81b63cfa042c1fb0ad207ec665812503f606d43dc8673004a060c706835f1102059c4168041248602ac8da8084869336cc1c48d3e868f3c0c0aa8f848687413c2898f5c866f1d9c1658822840b080c10284ad1bd624aa09ac23d02690cc673a87f0865300945194327831a0de2192c2c920a10c5e20983d88627104c2e942fd8826175a17cc41307fd01be21d806e85df10f403742d5882a01ba165c41f00dd0b26210806e856f10b4037407980f201ba15ac43700dd0ac6213806e855b10ac03742ab883201ba154c43100dd0a9625c806e852710e403742878a0601ba12fc3fd00dd096e2e7806e84a71444268424b8a220e0a009c52b0025090e2968012847314bc00942298a8a004a113c547002506360c68012844319ac009421d9be60ada01cc0430071086e0c18328842b0e6c15a40f985de03e2108c44d00dd07de2d2857683df0f142d841e9a0363d6c289901e83b70f3c03741d98296031a00dc01b0a9604fc30641d7845e476c84b83c90e1a23cc3648095072e0ab20eac33707c1070e2e5806e834f279c00941a5a27645ec4d3419f995206fa03bc52900250106037867103f60104059807683270f34037413998ee126c09c418386be34a20c0c4fb00dd05fe108822682f304b491284fd22a5023692f801280ef15a4209807708b600940468c3080ef104c8ec803300ed0236709808d0492090c21b842b1a850436086806e8293340c13e8229043903f62578586817334ec2898d9080bf0fb402f81770be211a2045c45b00dd0216286806f004201de618845a80af004c33590d6808319cc0fd80848027004c0208a93004a07dc516404180ee010402b8103017201bc07e8ac30296022c25a8267176103f602b85490172010403784b30a720d7c827405780ee0d7c69480b908da20b419481fb23fa01040eb83df031233b464e810300ae02cc0378d410556384c10d9185111e0f6c20d83cd17c20d1c15289da8173010402b80b901fa2ac45258b8516ed03f6440807709ee010402b806f02920d3c9588a65158a2e3c19184c5026203f20a4c1fb06be33b412d83de828f368c037413b8dea190c8aa40b991020104287408b86be3c0a020c04102762f9c440850d110213dc08380b9028e16440458220828f025c5618025170a06fa05cc10701722ec42fc8bae8173220427b8539108e14e40838585028e05242fd80b922662e520a4cac722662e420a3c5f5020e37bc1fc84ef03b504ee0208013033204ec5958591020e004c59985f9166104ee00980410332041c599879b0a1a2cbc2fd8a9305e613f40a5860f1e65010602090ef0082143444080130f3604ec54982f30296051c5bd90bf02f20a820a3c013165e2ccc2fd85c90c1e3cda020c025027601dc020888109ee051c0df8a6314ae28243dd814b098a286c278834f0ee618e452541478082220427b813b00ee051c5618ab70a7216449268477238e17d43418a8713621e2c1a7855d198a2ac425b8aca828f010419181470c562df20a3c54902fd01060098b2b145a2a4c29c924f008104ee0098b2d110214345d58b8f004a29949768ac480270094009814700de04ec532810714d628242818a57098a05242b9899b032a0bd4993881514964ac450d41498026051c0378a09027629940838a6b0326299a0a3c0130276299452b86591412041c535814b0d1e06fc7258149133504ee0128013028e04ec535417998761eda0a3ca8f0026195c01281d519862542064c65b04bd004e7a0801280db1734037401380da004c30d81070172) (ReplayFast.packedGroup 6 0x3ed2031d07d05560ac482f8af11b0d008e0058015009206040278381147e011c01180670ad22c740f980c505ce018c10d891280c7002c02383810ca60c8419a821914fe004c207806318d6283a033c00b0702011c51f81dd0ac61b0401d81d50f41013e83c856516f623d401d4049802a14343308649011215945bd803b09fa41e201dc00b0702011c1804015802a00ea01fc0f712690056005850d16120014503814b0aca0bcc1508f2d1e2209e434f80148077002c503814b109601e41438935015614cc29f8569034e05340fc8f2d1e22011c0628215002b3cbc77c86350c3e2982008c25f0bf601b46224009890a19ca002c0111aee00140048afd064900260048f85000a00ec00882d302be00fc2b180150306090a01fc00500760044169850f02bd00ee0248009800a00940088d7702c23424750803f028e1bac06f8e13081100160058025002243bc0028009247e054c1698e131bee1042004c0111aee04ac7c24005804a00446bb8449000a3e140b08d09007e3a82002c00b2086414400285a120a6169400082e90b3e43bc03380d1247e14c4083929900761f5c7814005801643bc00880672086112482880d11aee013c2c283e506261e943d6919d0d52001417c8009070a29a471280e501de46d47c2823f21c6087405481ad0245001682890ef0022019c027858506261eb435487a7190e11241f2819b208635dc06080b70942126c534904f2096001436390d502fa3d72033c00b004a00446bb8203027a3e140b08ea0809f004422480251aee00ec781803f1d420584024c1531f0900ee0cd8011004a35dc0a2815b05a63e140d88e130d76389423680e700761bcc1c24011804a3334080811902723c0c1a38ea1009e43bc03f844508864144024903f20064cf4821819b0212044c7ae80951c4a00440a0816504d600042d2815d0b0a0afc03341659eba066c82890ef1f5e09ec2c4815d0b3e168482982e90c2e43d42558183034d057618987a7190e0714276836882830ea4828827504de3ebc00085890096169410f87a50625025604a8101004a04e41a386f11d41013e012810102720d1c750804f200604f408981648273002c01281111d4205140808f851e2a43bc04381ed0d1e0662088c111200504660808f85209a05740b181191e050406080813921de02044128021207e05048218df70819050615590508273002c7d881cf206504ae03a81611a1204663748ea0822f002c0b78a37054a050207bc00b0332003c27a809681d303240cc400f8112003a069c50d0f36081a044c00b0a1a1e6c10384f2801f003c03c800b0332079494b812b10162a143368abf011241144d74089820e2aec0eb816b155d01e600580250332281c0a581e5050e02ac1c785410a861cac39386c50e2e39d4869816d06aa0d5c12f8078801f002c01281990112003c503814b03ca0a1c055838f10b615042a1872b0e4e1b1438b90d302da0d541ab80798cee01e419682d70401003e0058025011206640f292970256009409e800f157a097c2fd806d01d1003e0058025027a197433080d302a629ec2b180f7019a3964165800e81a7002c0cc8e7d04b62aec2b989af157e0bd42fc8e6f01a639fa07bc00b0cba19840a98a7b0ac6033475d800f04b605a455d8aaf0bda15d2066cc1f15fa102401083bf22020d2c03b4089801606640448a6080e70a9403940bd8afe041c0128a6081134a5c560404180160b941c1400b86be022444084f723fe010404b80bd2156002c044865b019a4aa44b740cd804a002c02080cd012e02f409e90ab0112196c44084f70256079c7538e71220627d430b8df11d5102f606680410016022444084f7017a025c560890712e502f60208267017a03dc1518ad281ef02f4044804105e102f6133800b011204c4020838b0b5a304c4a7409186863b1469189e905523ad2022c859079602442d485f91315002e02280bd1aaa002a05ec00b03f60784044865b110213dc05e8f6f012d02f60448477001607ec044865b18420682016c2230059002e05e88d9001620b47a540bd874a0c3405e818922ce37dc0058025017e35041cc918505b502f61d091e50749002e1d083a505ba0e740b3887d22c200941ce920907420e9416e800b02ce17dc43e8be71bee099c44081b7036a0dac7098399022e133c47882db017a046449089df08860bdc3a281bd0272000402d853f1f0e3fc410980f703050bde11086730906090a044c02501120dec1ce8167037e05e65248a0502961a3a044c025073a059c0df839b0112041c0bc8a0d060a00a417b4089873e131432c8025073a059c0df80890a721f4c1f58a12811300940ca839d02ce06fc44084f701110e7e1cd8025032a0e740b381bf110213dc52d8107011229821cdc025032a0e740b381bf110213dc32b839b0a72022453083051c7224d450380290f7628621cdc88109ee240a0d4c1a90e850dee440839b06f600940b381bf10fa460c1cf8a250f76284a1cfc02502ce06fc5f38175258a0652005c00b21ad0dee1bd839d02f20f941cf4179804a059c0df8a5b1276079c0bc8a0c873f455432292a086f7460c012839d02ce06fc1bd8a611282079c0bc8a1286f70e741cf835f1bee009409e8167037e0dec49e85c91d4e13342c8437b9bee009409e8167037e079c0968e711d4e054c2a785c91c9a)) (q (ReplayFast.packedGroup 6 0x63e00582fa8307002c0c84071801601c20bec00b0a6105be005848682db002c488416b80160c1a023c00b008d059e005889e82cb002c3a8415f801629ea0aec00b21d9056e005878682af002c7d8414d801640aa0a2c00b147d050e005923e8283002c97041398016244a096c00b0d3d04ae00589428247002c59f411b80162a6a08cc00b0331042e0058b1a8213002c5144101801624ba078c00b070103be0058b4081d3002c1c340e7801607fa072c00b0405036e0058a32819f002c51b40c1801628c205bc00b168d02d60058b3c8163002c54c40a1801626a204dc00b140102160058a968103002c54e40658016264a025c00b1381010e00589c4807b002c4e1401180162a52003c00b15c5000e762804b000e3adc001804308860dc476040038016001c75b804b1a46000c154803c8007002c0328003016a1892001c06501623a6469180071d6e001432f8011087e3ad464486a10d4e1a9467c87ab0102000c744826901421624742400381623a646918c890d46477c0038eb719363af40128c1b04aa168c13e8ec710c6026c14f8c85057e000a040c0071d6e02c474c802518360c4c08585890c36187c74280811d8e3a24257886318a6243404d84631d21019600580b11d32348c0788065000e3adc0028c1b0b3e19742018b09087e3ad464486a10d4e33e43d583130216162430f8e851d8e09a42d78e8902360b3c88d8c531ca608247488eab0d3e3b0c0e491a71d7a236c65e87a31e79001e0588e9907f202140038342810b02c474c800504e209dc0218e891d0a0b3c2d288eb0dda1eb418985891d6a11140428ec0809702dc021850d1d82012c75b808589ca138472990b91d85012e05b80430f3600141388e8904ee3a141058ec51936302c75e8eb50b120eac02580850dce1cdc36e8317046611b4442829f0099021605b80430f3600141388e8904ee3a1476280b11b623b1c2578eab05d64a6460a4043800a09c474482771d0a082c0588e99059e3b149218003010a0a9c60b8ec7008644744a9859f20323ada021c043054e1b9c30186dd0dfe08cc12d91ca816f002c69180b70a1a3b141a182a91d6a307c05ac0471d5502c60028279016202d405bc2931612050a05ac00b000a02c413c8d231d8a0044286834305522bf475a83b5183e0fb434080e1019e17a421140b18162301475540b1800a09e47558249020a008a01eceb5183e037c91f8be30491001e0058ec508923adc69180071d1218cc2bc8ec309463b1c34f8eaa800f3b1475b800701e200141348e85007a29a435086a5014202042cf826102162f4c30f8ebd1d8e0edc0588e911e7a2f7c3d188da81631a341464081800a09a40408e84814300141348e851d8a0c4c2cf808181422bbc705820d1d21004608380111d3216147628d2301623adc1a180070626167c2d08080800f03c400287a50f5a33e43548a69000e00f44a98e8504d23a22058cd23020e00140088e9901e23b1432f80b105522bf475a8ebd13d234cc2b985b904d22f7c7638e851d22187c5f840b1820e004474c85851d8a348c21f8eb519121a9c3d5831305fa167c30f80818c1e3b1a008cec5000a004432e8081016209e469182a91a663ad2058c26d0009020600880050027197413682730ae649443ac8091087e100c87b40118b0a3b1400280110026348c13682731d123a1401e820b010202448748ec70b4602d4189409180160d62040c00504da3a241398e85041600f414f830304661b8c3d6831303ee168c75b86fd1d8d004e13c80048023001413c8090801f00440078107016e004c560400f859a025c058800f010100461668097001e02c400880819576004c4b6401180160b3404b819901020044584866101b619142fd90e3063e26bc17a85650c5214cc0fa401180160b3404b80050332143406080110ae6031481482f512322782008c01101b70b3404b800f01b5030616680970a1a003c03680c101b72af4009896e8183002c16680970a1a00140cc80810ae6031406880c105ea0c7c4d740d184ee08d2062c26d04e60732060c00b1ade0ac41549027204a307c023901c816f03dc4b940b1801602c416680970102066406480b38cb62b040548315157d02a612d85c9015102c616680970102196c5fc800f0166251c4d7822f016e1b4c38f8aaf09ee2afc3308b090c922af467980b0816f002c002808107022a147da8d5f0bea077a059c00b01d20202009c00b0332020419182cd012e0cec0a58c6b0d62004c0248f10801f066c00740a98f362af204ac0f712d9022607b894681030b3400a4067831a0dda031c00b06e9008e0058c7a802b00940df80230029013e2b4807700c62bf48334049a2ce42e406d401380160e04033818d0ad2004c0f98258802b002c002813d009200540278c05147e011c626824904f2490c13b8271010220940108409011207647628eb505563ada044ce531df237847728eeb1e3e04b41058137046d013e09e80150092060475580c702963c44055916717c6063c29f8226804700540248181009e008c04490b90ac63c447c7815b0166361a044c023002a01240c0804f0ad241ec0a981f91e22018c8338afd0112194c29f80768113018c833800520fa336c32f819b0f5e31b4257907f00f2361c0ab82a91d56417c1cb87fe80f3001483e827924863b2480e8e310072) (q (ReplayFast.packedGroup 6 0x940a240118052435a002c005002200a462e401180022c24012887d0286176401180190052004c0ba81b109ee19740f0815d0c2a004434a8c550fde00ac00d803125e216fc21f844304d2098408e80370986028c09290db00b500c6337871113e20f9c03e84490b6609f4115803300620d8c8cf8045034900c601280308067009419e8031832a1e0c005402b8a6a069a00cc0010cba16042018018805300040a181b10cba192c0c7919317e60ef400cc5c304e2359a002c001028606c432e80050c9a063c8c981ef17e5001600c8033003a00ac018802500262c240ba814309ee078401185d911ae069c6fd8004803300940098b0902ea050c27b81e10032193c2c0802908ca17640028dfb00ed00160128005037e11dc0d040199612054c012801302ea13dc32e867300ba007c010807d00320f2421f88551ad6016457985bd0b8606640b885f3017600a41a884c3004a1f7473280e30e7a26d41b389988033017403e80130cba0062008c02500220012016c02502ea00b200cc021003e054c0128175028600a423283390caa1764129824302e2018c0d6801900c10176339802502a6004c0ba865d027e4c240b881cb035a05b40ab805d0c6a00a403384490a2a3d7c13e801984560094038801902f243ec18d4067804a1f9c1fa405d802617ca016c0831a35004e0008b090cba15ec0128573005a1e6c61f824d01ca050c05386710282017469293090026072c0ab4013800209340838013026a22ec6b2803680bb2d8c08f9308805b041c584857b0cba01d42b1802d02be0334978402d80022c2432e8075008617b433880d1018a041c4c18573004a15ec27b81f3005a026495e869704c62f7c3ac805d01d2019c1e48dad01c6132403f8e6513c6447c4f040998bda15cc012865d0042384c9848171031a02643ac8c190102395a04cc0010af6197413485bf010317d423c407f935a27440fa8364808702641b6885e805b000403a802d0ae60a6c01281f901a20314083898303c219c42f6807f03b2022c12a826911fe36b4021933080ff00042f68671005a15cc14d802501a203142bd81070cba03f448685bf0d2e09543ac805d06b645dc021c171007b038c01e838f0e521cc4384871d0086117c4cc404386ce0b8409889b4807b02840218065007a0c8c3324075800215cc012857b020e2c2432e80e50286029c33880290b0e4bc2038c1bf13fe068202dc1f10231011608c82f5196e0e42008c1bf008a2e140084045837e1964022870b0f0901165698395136500162868096800319a4000800502a2054c37490b90a1a37dc012804500b614fc0d3853d00e239c202dc005180a42e481a4045800a05440188df717c6037413280df0066104430c805a800300046fb8107000a009478a8be302a20d3406e8311112d010657e8c95005f02e41214001800a054c60286e91af6001433480250222459c0178f15180a054c5f181510a1a110c03e807f01ba037c0b580310cc6191432e82650c2e09ec2678cbb187e036440881b7033a0114000402f800a19a48b3802502223c54286814d000a19a478a802f1bee19a40028f15004a05d4286815100622f8c06f80dd0886099430b805b0fa6079429e88cb00e900d6262853924ad00be222890e800b31a404081150cc6191c9508025006a00bc083822b000a04946928e130226160c11c81bf001605e488f8194800b00940408107006a00bc12380c3022a4a846fb860f000a053c07885c7061601046a081b1039605b444b404180fe09d413580bf05da050c5c64005804a010409e80e51a8209d4002848d09b205545fe4115810200bc2c98114805f00bc061c03519f900be0408df7020e00d43348025110e00bc2f786630c8a16641f4844505060b6c0b5911302da4cf40cc80c2805f02046fb8669251a00bc2ce4121957a04c450740818102009401a8121037e021c96c4121804a02160ba8c20810300d4012808115760214566869b1419020601a8025024202040a2c18b037d020601a8df7010200940ba866909ee1412040c0810162004417f8118824300d401281210022046404d8591238e17d462d80a0824300d40128121037e281c0f688c2824300940ba80350cd213dc282818a822b0f043314083824212dc0ba817901060e8c557408381060452090c00b0242020434d8ac0824305d40e88115a5da046203ac097004a021c01281bf03a619a201acdf70cd2143401a8519081e011c1be8d70806b19a4012803500ea143408a80351e0240bc0a281b502aa3e0a03ac0250cd200d409e850d063100d603a81e71bee19a42868075006a051c286895c806b01d433480051bee14341a48035008e103a01ac669000a07e40f985631bee143433183490c8e192457e840d081e0b7c0908035006603843e7827f0172092c915837305760a5a03ac6690a1a490c012807515e2189a03ac6690a1a37dc28c9243004a189c0fc800500ea0b54156904680eb01d4334850d03ba0b2c82041f5932e04c44e841e78cd214346fb837883cb046455e828b063e2e9a0eed03b104a35d2011c1450045048657e8c3300ed047e090811f0ca9076632e925083af03dc4b7402d847a00b20eac65d0d1107363ff83450e7d07161c490948017002c1bf41bd80160ca20dbc00b040906d60058c4c8363002c6f94199801612a20c8c00b03f9) (ReplayFast.packedGroup 6 0x9453080cf14f2010c512823109fa13144a0927f069e2952021c037004e00944d280ff035e0652013c0250086005401b8175008a1da408c899905ea009c12881be804f266408c807b004d0116060899f05ea01140c38026808b03040ba81bf02de0e42013c79b004e036a021c015004a05d401b80430232392c4cc4043802a00940ba803700860304725899e808706040994039804a052c04d4015804a00543b48118802b005401b803903e206fc3cd802780860bd44cc80271341010e0c3838d030a297200ac037007200540ca8041256e2662020c9dd0f05005601b8015022e06fa00ac0370232026c01c855502960d94024803d01b6010c2f6810902d2005201ec59f005201b412f8f3720323c9201cc025007200dc00581be807300dc07f8037007200f40128a6106ca08c427e814b01562504299818d06a627b43298138807b009406740398b0a00dc01c850d0512191c01280bd01fe00ae01580ce807300dc012848b14c2033c5128181098a284c078814b06ca2acc118832b0572012429989410ada393c0d38d24806f00e401b8118807300dc01c92d9012e2b0401e8ac10cb601044d782f51111010633687a31db62abc55d8abf015217e40e3403d950a0b1438390d30f062afa007c089158248ac0078abb069e02cc0b48aae801f17b40078aae8073196c8a2403789fa3e92019c1ed07261d4a018c0f712e100b60c9818102f5007e28690bf003e0a82014c0250c020654014860118862afa014c0290c02085a015c00b037e052c11884fd098a250455985330a7e0bcc1a980f11e2500a619191b30e2a1fbc1aa825d005215bc21a40298c0200a409180290bf6180401540298646196c01685a7006233ec0d987a9005213a493140298052181401681b3224644ec11680690b4e095c0188cfb0646196c3d491350382043c05740318cb62f42016c3230cb60d72014c6010bf617d4014802b01de316c025402b820e02da014c3230c0218142fd86070bea00ac0838c5b105200a2015c91b005344c434e87170fee1cac33c838f01ea0e32010c3230fde1fc43fb87090e2e1cc419f8e4919f500060e68000803f1edc000401d8cbe000200cc2790001005e13b8000802703dc49240118892022a004c7dd21a647fc0cf40038006002416582b51a41002600c8d26800b2c24002815b01ca005c32e8289002600241f68c2b02ee2bc40af8563019a07544c1801d04224bc4008805913e100461f680250022017c4ab401d80021974584800501ca004c144800907da057c2b180cd02b609b408285c50b86039c30a864f0b02032c6834011804a084430a80110f460b0a008cfe1052e004200cc2c91d75005e0e780e8802304f442988911d623ab474b80031c9e3abc252861d05a2072407c81ba8013000432e8b09000a0394144815f0ac60334012801302ea167c00c808b04e209e413b8bcb005500160008013161219742cf80050512002400888b517f200a4921870304e209e413b9101058200842be864f002e2bf446d85c4802f000492181b92202007c13c82770582014c00e82710ac6005c012817503f207cc0cd807704960a44430802d095e00ae015802f805e0ab41559066805f417c165905c805b000413b827904e2490c0128175005600b41568e2b1f66419401c9016805b01e483f402b9fae38d47db81292041003e0b4800e80530044584865d000a0a242b18009002e07cc19b808b15fa00bc0b881ab035a00a41078189005600b420390fd048a0182016c65d0512022c57e802902762c74187826305220204176402b808e0dbc3d7402981e2006e015801b055a0adc6c5401b9b0e0aa483e401180022c2432e80050512158c0048017004a004c00880f10052063c00d808b0b0e12bc0708299005e06ac33981ad091200ac2f985dd0c6a077c13680611a9e069c03f8055055a0aa46c3402ba0be360415a906280370004014818f000a0044078800903e62c244c185630cba0a24012859f248609c413c82772202122400f801d00420a6c95e864f00ee092c648802b0d0e0714165801b0b0e12440f48fd31c563ecc0758224805703c401285dd10a601fa014c001000a004407880091612158c32e828915fa022c13891010b8a170c01084ab0c9e0144014804f05aa0ab4836402981e2006c01482cb009d00a60789062803703c482e40118002002400281f30cba0a240088afd0116279413885c50b861ff404f401180122c2400285630cba0a2409d801b0022440405c401b800200149158b090cba0a242b18009002e004c0d581ad031212242f9830910c2182c3db863503be09b40308d4e802f023c0498295005d0026002865d0512004c00487fb07da435c052805f058d002632e800500260a241f680170036002200bc0170cba0014144801302ee1fec5848af103e61c640148bdf052e0b640a4402980021974002801305120fb40bb81f30e323174584847f15e2260c2b181e1005209b404880f31c3100a60bb8719004a0fb43fd89570ffe0f2427b814904aa05c40128029027600f2014c24b24ea0d3c08c8ba30afe2e8411d8aba802f19740028013051200943ff8029002e06e2014c6730372006e1f8818e800b001446040198306490c020808a8023470c05c4005800a004401180190bd6411418882ae80332c240028011002613dc2cf81e1005a)))) (q (q (ReplayFast.packedGroup 5 0x7c00d8519005d007e00580f1020e00340d483ed004200147c68103017e0354786400d801a005e01181f1037d0036005802301a61e6c286828917f2007c14784170c92159409684b10c5a15ac5bd82a1001a148c0f08017009a214c4c78bed1321000600882e30ad205dc0008027a3b20432011c00b0232009c0c0802b0136008c0df802100ca00540608033037a00140ca81af03221c7c0808b830f6900ce2b781c30052097c2c5879f0b55009e01181bf0a1a1e6c0058039004e007c2b2812d21723c4a015c023037e00540608119026e0f4c2868109082e002a011c0150182046401183d30212002c94385f50b21008e08c8507007200d2010cbf900150056083800a801f13140c082288017009400580150262003c5608c63002a002c0988119004219dc0148ba7000a0a743bd8679094a0c8c46f82e5024a1c5438b87090e3a1cac19e838f071a078c0b181eb05a206ec2198341011a2be2007c00b002a04c408c8127025e196c011802b006607840aa816103c6058c0f5800f0646008433b8cfb0cf21f6c19785ff094a1c5c3a3872b071a187c310806f05de01ac27383a902fe1902007c089001e2a140568abe80670054005813125b60462015c087122a01ca011c00b002a04c408c802303e2021a011c00b002a04c408c879b0a1a034c140811910e60484014885b05e607840aa81630ace3c4c4008f328017005401e804103c2002c0118027005617d44e5402b804e056414486490a1a054c0f086b3000a00fc52e81f30052159401d8f18804f13f408c4023806600f4005850d0512191c0158041000a008c0238215182a009a015c02b14c1009e286815309b614340a9814b1df6187c7994023807a002c28680410066054c47e400b808200cc0a98005002a06fc1b8802302fa002c01b8043004e052c78b404382a6052c78c4041802a01040df837103e200da020cb4d007b00cc0a58041050e00f45c180aa807b00cc0028043080200140f0803d139606f201ec153029600f2021ca7d0052097c0a583310ced010648a81bf002a01040f68037806e0462020c915037e002c0df82a50ac21e248698783032900de347815519e100ce019898f142603ec725809a8067281c0ca80330f06284a019c4fd002a1fbc34180331426281488f8f7504423b6c50640338fde031c3bf8683013a015a00ac037004a065400a8a130082281a00ac025006e00540ca803314c200fc2fc87830fde1fc43d887170eee44c450c863d06421e8c2ef85e11492114c14283268067009401b819509fa052c8f9876521a61c4c3b8867706ae364c2fa83af194d009e30f861d006500560138015006e) (ReplayFast.packedGroup 4 0x25a48f8802c8007006c008800312fa003c4c28005000e000404a8181245a04f40b281731cfa0aa400640038016003c008801b130a2c2400285690eae002400c922d0005006e0088017812a03b400040118016003c00881d7026e003c0eb80010a7a4022001c13d000500460028b0911821d5c2b48019027a00240088177004d00264158afd13f5001e00b8119001e00040038023000204640048b85023500262b881670cba198427b8119003618fc191862f0255001e0048017069e001c002801e8037046400d833e803f002400b811900020fdc00f91c70141007e5c28118800f04640078001000e02c466c87848013008400b80290232000432d801f07a6042c27c80088053046400780010f36008e5c280b08043005c08c8137003f046400ec2b30001005e00780b50232197400b91ff0001006e1b08706802f13dc330400f8002196c014915c8003000400b400d83da137433d8683057900060058107001a0a1c000803f003606a400e800f063900767a9803e8037000409e80210016003401192870eae093c2fa898300322bf408681e1139500060058107001a007c90a85e9250e105c3ab86d320b2007400c80f108b2006c3f380fd0d020ccc000401f801a0a1c0058107003e1c7c2bf800f149d007e0058107001a06a41f680f120c6)) (q (ReplayFast.packedGroup 2 0x2afc5688a84801b000432d800f03a226ba004c0070002196c00781d115750016002800f173e001c00080c915790016000800f001a2e1456a4003800a000400180f7026e3792001c00b000a000c00380010012003609b801c80132594018808903b60c8c06b88e50bea08bc62d8012800b000c0008095002e) (q (ReplayFast.packedGroup 1 0x14340cb4003828a009400a80848003009400a8001000a000c0d18b0880070014001800b0cba198427b8001000e196c007800917f2090400681d1045e) (ReplayFast.packedGroup 0 0x940008015000d000601280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32219 : (runProg 6 (evenMask 217) (s32219,get4 s32219 0) p32219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6221 := (m.poolC false [10, 46] [57] 0 0 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h43 h46 h54 h61 h63 h64 h76 h84 h91 h94 h104 h106 h107 h110 h116 h117 h124 h127 h128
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s32219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4074,(R Z7659 u31 31),(R u1 Z3 1)⟩,⟨(R Z806 u76 76),(R Z5314 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1792,Z6052,Z1792,Z1792⟩,⟨(R u63 Z2836 63),(R Z6962 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4351 u91 91),(R (R Z7792 u31 31) u116 116),(R Z189 u76 76)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5419 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1957,Z6380,Z1957,Z1957⟩,⟨Z3319,Z7083,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),(R Z4659 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1208 u20 20),Z5566,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6689,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3548,(R Z7250 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z625,(R Z5038 u117 117),Z625,Z625⟩,⟨(R (R Z1601 u91 91) u127 127),Z5732,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6848 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,(R Z7445 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4216 u106 106),(R (R Z7703 u31 31) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z5335,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z6176,Z1825,Z1825⟩,⟨Z2888,(R Z6994 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z290,Z4422,Z7822,Z290⟩,⟨Z1077,(R (R Z5444 u91 91) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z6456 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,(R (R Z7132 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),Z4921,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5610 u106 106),Z1235,Z1235⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,⟨Z3594,(R Z7270 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z657,Z5203,Z657,Z657⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5775 u106 106) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2619,(R Z6867 u116 116),Z2619,Z2619⟩,⟨Z3786,(R Z7503 u31 31),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4268,(R (R Z7746 u28 28) u116 116),(R u1 Z40 1)⟩,⟨Z899,Z5357,Z899,Z899⟩,⟨Z1848,Z6240,Z1848,Z1848⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7026,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4531,(R Z7845 u104 104),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R (R Z5470 u91 91) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2056,Z6524,Z2056,Z2056⟩,⟨Z3390,(R Z7163 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z491 u106 106),Z4949,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1312 u28 28),Z5640,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z6783 u28 28),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3645,Z7308,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),Z5241,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5840,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),Z6890,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3826,(R (R Z7588 u28 28) u31 31),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z87,Z4303,(R Z7773 u31 31),Z87⟩,⟨(R u84 Z947 84),(R Z5379 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1908,Z6304,Z1908,Z1908⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),Z7056,(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4579 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5513,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2194 43),(R Z6597 u31 31),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3495,Z7203,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z557 12),(R Z4992 u106 106),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1447,Z5680,Z1447,Z1447⟩,⟨(R (R Z2480 u46 46) u64 64),Z6817,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3692,(R Z7363 u31 31),Z3692,Z3692⟩⟩,⟨⟨Z758,(R (R Z5273 u106 106) u117 117),Z758,Z758⟩,⟨Z1741,Z5984,Z1741,Z1741⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6912 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3875,Z7622,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4100,Z7675,(R u1 Z7 1)⟩,⟨Z811,(R Z5319 u91 91),Z811,Z811⟩,⟨(R Z1813 u107 107),(R Z6068 u31 31),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2848,(R Z6973 u31 31),Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4360 u91 91),(R (R Z7796 u31 31) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5424 u91 91),Z1038,Z1038⟩,⟨(R (R Z1972 u104 104) u110 110),Z6404,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3323,(R Z7102 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z387,Z4675,Z387,Z387⟩,⟨(R u84 Z1215 84),(R Z5577 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u12 Z2257 12),Z6717,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3564,(R (R Z7255 u28 28) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z631,(R Z5047 u117 117),Z631,Z631⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5743 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2576,(R Z6853 u31 31),Z2576,Z2576⟩,⟨Z3758,(R (R Z7451 u28 28) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4229,(R (R Z7725 u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z859,Z5341,Z859,Z859⟩,⟨Z1829,Z6192,Z1829,Z1829⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7000 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z295,Z4452,(R Z7826 u104 104),Z295⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5449 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6468,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3359,(R Z7136 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z446,Z4930,Z446,Z446⟩,⟨(R u57 Z1245 57),(R Z5614 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2342 u110 110),(R Z6754 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3615,Z7279,Z3615,Z3615⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5209 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5783 u106 106) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z6874 u104 104),Z2632,Z2632⟩,⟨Z3795,(R Z7513 u31 31),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4275 u106 106),(R Z7753 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z5363 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6256 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2957 121),Z7040,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4539 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R (R Z5484 u91 91) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6544 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3441,Z7169,Z3441,Z3441⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z4958 u91 91),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1328,(R Z5653 u106 106),Z1328,Z1328⟩,⟨(R (R Z2448 u107 107) u127 127),Z6790,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3661,Z7329,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z723 7),(R Z5248 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5853 u117 117),Z1712,Z1712⟩,⟨Z2667,Z6894,Z2667,Z2667⟩,⟨Z3833,(R (R Z7592 u28 28) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4319 u91 91),(R Z7778 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R Z5393 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1922 u117 117),(R Z6316 u31 31),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),Z7067,(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4631,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5524,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2202 43),(R Z6636 u104 104),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3501,(R Z7218 u31 31),Z3501,Z3501⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5006,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5689 u117 117),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6822,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3710,Z7380,Z3710,Z3710⟩⟩,⟨⟨Z774,Z5287,Z774,Z774⟩,⟨Z1754,Z6000,Z1754,Z1754⟩,⟨(R u126 Z2812 126),(R Z6922 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3879,(R Z7634 u31 31),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4191,(R (R Z7692 u28 28) u104 104),(R u1 Z14 1)⟩,⟨(R u1 Z821 1),(R (R Z5323 u91 91) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1817 u107 107),Z6100,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6977 u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4384 u106 106),(R Z7803 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R (R Z5433 u91 91) u106 106),Z1051,Z1051⟩,⟨Z1977,(R Z6416 u31 31),Z1977,Z1977⟩,⟨Z3327,(R Z7113 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),Z4684,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),(R Z5588 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2295,(R Z6722 u31 31),Z2295,Z2295⟩,⟨Z3570,(R (R Z7260 u31 31) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z646,Z5194,Z646,Z646⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5763 u106 106),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R Z2586 u54 54),Z6857,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3763,Z7461,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4240 u117 117),(R (R Z7735 u28 28) u31 31),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z5346,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1834,Z6208,Z1834,Z1834⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7004 u31 31) u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4474 u106 106),Z7831,(R u7 Z302 7)⟩,⟨Z1105,(R Z5456 u91 91),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z6488 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,(R Z7144 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z456 12),Z4940,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1270 121),(R Z5628 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,(R Z6759 u104 104),Z2347,Z2347⟩,⟨Z3619,(R Z7288 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z689,(R Z5214 u91 91),Z689,Z689⟩,⟨(R u1 Z1677 1),Z5820,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2652,(R Z6879 u116 116),Z2652,Z2652⟩,⟨Z3803,(R (R Z7529 u28 28) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4286,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z64 65)⟩,⟨Z910,Z5368,Z910,Z910⟩,⟨Z1876,Z6272,Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z7047,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4562 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R Z5490 u91 91) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6568 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3449,(R Z7179 u31 31),Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4972,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5659 u117 117),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6796 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3671,Z7336,Z3671,Z3671⟩⟩,⟨⟨(R u71 Z740 71),(R Z5258 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,Z5886,Z1726,Z1726⟩,⟨(R Z2689 u20 20),Z6898,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3840,(R Z7596 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4331 u91 91) u106 106),(R (R Z7782 u31 31) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5399 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,Z6340,Z1928,Z1928⟩,⟨(R u126 Z3197 126),(R Z7072 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4640,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,(R Z5538 u117 117),Z1184,Z1184⟩,⟨(R (R u43 Z2212 43) u59 59),(R Z6656 u104 104),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3519,Z7227,Z3519,Z3519⟩⟩,⟨⟨Z599,(R (R Z5017 u106 106) u117 117),Z599,Z599⟩,⟨Z1487,(R Z5698 u117 117),Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R (R Z6839 u28 28) u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3716,(R Z7413 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z787,(R Z5294 u117 117),Z787,Z787⟩,⟨Z1761,Z6020,Z1761,Z1761⟩,⟨(R u126 Z2818 126),Z6931,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3883,(R Z7649 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4200,(R Z7698 u31 31),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z5330 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z6136 u31 31),Z1821,Z1821⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6983 u31 31),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z269,(R Z4407 u117 117),(R Z7815 u116 116),Z269⟩,⟨(R Z1073 u117 117),(R Z5438 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),Z6440,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3335,(R Z7123 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),Z4700,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z5600,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6726 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3579,(R Z7264 u31 31),Z3579,Z3579⟩⟩,⟨⟨Z651,(R Z5198 u106 106),Z651,Z651⟩,⟨Z1638,(R Z5769 u106 106),Z1638,Z1638⟩,⟨(R (R Z2610 u116 116) u122 122),Z6863,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3780,(R (R Z7481 u104 104) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,Z4260,(R (R Z7740 u28 28) u31 31),Z35⟩,⟨(R u84 Z891 84),Z5352,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1838,Z6224,Z1838,Z1838⟩,⟨(R u57 Z2936 57),Z7016,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4491,Z7839,(R u7 Z309 7)⟩,⟨Z1114,(R (R Z5466 u91 91) u106 106),Z1114,Z1114⟩,⟨Z2047,(R Z6500 u31 31),Z2047,Z2047⟩,⟨Z3384,Z7154,Z3384,Z3384⟩⟩,⟨⟨(R Z487 u76 76),Z4945,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1282 u91 91),(R Z5634 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6770 u31 31),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3635,Z7294,Z3635,Z3635⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5235,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z5829,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6886,Z2658,Z2658⟩,⟨Z3821,(R Z7568 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4296,(R Z7767 u28 28),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z5375 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,(R Z6288 u116 116),Z1895,Z1895⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7051 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4571 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5496 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2160,(R Z6580 u31 31),Z2160,Z2160⟩,⟨Z3472,(R Z7197 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z550 12),Z4985,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u84 Z1431 84),(R Z5666 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2463,(R Z6809 u31 31),Z2463,Z2463⟩,⟨Z3679,Z7342,Z3679,Z3679⟩⟩,⟨⟨(R u71 Z748 71),(R Z5264 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z5968,Z1735,Z1735⟩,⟨Z2731,Z6905,Z2731,Z2731⟩,⟨Z3866,Z7612,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4342 u91 91),(R (R Z7787 u31 31) u104 104),(R u12 Z159 12)⟩,⟨(R u84 Z1013 84),Z5405,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1946 u46 46),Z6356,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z7078,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4652,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,(R Z5548 u106 106),Z1202,Z1202⟩,⟨(R u43 Z2243 43),Z6672,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3534,(R Z7243 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z615,Z5031,Z615,Z615⟩,⟨(R Z1498 u94 94),(R Z5710 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2525 57),(R Z6844 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3722,(R Z7439 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z799,Z5300,Z799,Z799⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R u63 Z2827 63),Z6947,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4056,(R Z7654 u31 31),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4083 u106 106),Z7661,(R u1 Z4 1)⟩,⟨(R Z807 u76 76),(R Z5315 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1794,Z6056,Z1794,Z1794⟩,⟨(R u63 Z2839 63),Z6965,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z194,(R Z4352 u91 91),(R Z7793 u31 31),Z194⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5420 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1960,Z6392,Z1960,Z1960⟩,⟨Z3320,Z7084,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z366 71),(R Z4660 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),Z5569,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6704 u116 116),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3550,(R (R Z7252 u28 28) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z626,Z5039,Z626,Z626⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5734 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6849 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,(R Z7446 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4221,(R Z7704 u31 31),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z5336 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z6180,Z1826,Z1826⟩,⟨Z2897,(R Z6995 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z291,(R Z4430 u106 106),(R Z7823 u104 104),Z291⟩,⟨Z1079,(R Z5446 u91 91),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z6457 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,(R Z7133 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z436,Z4924,Z436,Z436⟩,⟨(R u57 Z1239 57),(R Z5611 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,(R Z6743 u104 104),Z2334,Z2334⟩,⟨Z3596,(R Z7273 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z663,(R Z5204 u117 117),Z663,Z663⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5776 u106 106),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2620,Z6868,Z2620,Z2620⟩,⟨Z3789,Z7506,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4271,(R (R Z7749 u28 28) u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5358,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1853,Z6244,Z1853,Z1853⟩,⟨(R u121 Z2954 121),Z7035,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4532,(R (R Z7846 u104 104) u116 116),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R Z5481 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,(R Z6528 u116 116),Z2083,Z2083⟩,⟨Z3433,(R Z7164 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4953 u91 91),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5643 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6785,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3649,(R Z7322 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z714 7),(R Z5243 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5843 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),(R Z6891 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3827,(R Z7589 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z88,Z4304,(R (R Z7774 u31 31) u116 116),Z88⟩,⟨(R u84 Z950 84),Z5390,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1919,Z6308,Z1919,Z1919⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R Z7058 u28 28),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4623,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z5516,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2196 43),(R Z6600 u31 31),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3496,Z7204,Z3496,Z3496⟩⟩,⟨⟨(R u12 Z559 12),Z4999,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1464,Z5682,Z1464,Z1464⟩,⟨Z2487,Z6818,Z2487,Z2487⟩,⟨Z3696,(R Z7367 u31 31),Z3696,Z3696⟩⟩,⟨⟨(R u12 Z764 12),(R Z5274 u106 106),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1744,Z5988,Z1744,Z1744⟩,⟨(R (R Z2743 u54 54) u61 61),Z6916,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3876,(R Z7624 u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4104,(R Z7676 u116 116),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R Z5320 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z6076,Z1814,Z1814⟩,⟨Z2857,Z6974,Z2857,Z2857⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4371,(R Z7798 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5428 u91 91),Z1044,Z1044⟩,⟨(R (R Z1974 u104 104) u110 110),Z6408,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3324,Z7104,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),(R Z4679 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,Z5578,Z1217,Z1217⟩,⟨(R u12 Z2260 12),Z6719,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3566,(R Z7256 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z632,Z5048,Z632,Z632⟩,⟨Z1606,Z5744,Z1606,Z1606⟩,⟨(R Z2581 u54 54),(R (R Z6854 u31 31) u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3759,(R Z7452 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4231,Z7729,(R u65 Z28 65)⟩,⟨Z864,(R Z5342 u106 106),Z864,Z864⟩,⟨Z1830,(R Z6196 u28 28),Z1830,Z1830⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7001 u31 31),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z296,(R Z4455 u117 117),Z7827,Z296⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5450 u91 91) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6472,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,(R (R Z7140 u31 31) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z452 12),Z4934,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1248 57),Z5625,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u110 110),(R Z6755 u31 31),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3616,Z7280,Z3616,Z3616⟩⟩,⟨⟨Z679,(R Z5210 u91 91),Z679,Z679⟩,⟨(R u1 Z1666 1),Z5817,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u59 59),(R Z6875 u104 104),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3799,(R Z7523 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4276 u106 106),(R (R Z7754 u28 28) u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),Z5365,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6260 u31 31),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2958 121),Z7041,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4543,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5485 u91 91),Z1129,Z1129⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6548 u28 28),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3443,(R Z7170 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z4959 u91 91),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5655,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2449 u107 107),(R Z6791 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3663,(R Z7333 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z733 71),Z5250,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,Z5854,Z1718,Z1718⟩,⟨Z2669,Z6895,Z2669,Z2669⟩,⟨Z3835,(R Z7593 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4320 u91 91),(R Z7779 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),Z5394,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1923 u117 117),Z6324,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7069,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4632,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5529,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2204 43),Z6644,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3505,(R Z7222 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5013 u106 106),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5693,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6823,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3712,(R (R Z7390 u104 104) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u12 Z775 12),(R Z5288 u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1757,Z6004,Z1757,Z1757⟩,⟨(R u126 Z2813 126),(R Z6923 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3880,(R (R Z7643 u28 28) u31 31),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4192,(R (R Z7695 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5324 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z6104,Z1818,Z1818⟩,⟨(R Z2874 u117 117),Z6979,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,(R Z7806 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5435 u91 91),Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z6424,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3328,Z7114,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R Z4695 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5590,Z1223,Z1223⟩,⟨Z2310,Z6723,Z2310,Z2310⟩,⟨Z3572,(R Z7261 u31 31),Z3572,Z3572⟩⟩,⟨⟨Z647,Z5195,Z647,Z647⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5764 u106 106) u117 117),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2605,(R Z6858 u104 104),Z2605,Z2605⟩,⟨Z3775,(R Z7463 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4243,(R (R (R Z7736 u28 28) u31 31) u104 104),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),Z5347,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1835,Z6212,Z1835,Z1835⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7006 u31 31),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4476 u106 106),(R Z7832 u116 116),(R u7 Z304 7)⟩,⟨Z1108,(R Z5457 u91 91),Z1108,Z1108⟩,⟨Z2041,Z6492,Z2041,Z2041⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨(R u121 Z1271 121),Z5629,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,⟨Z3620,Z7289,Z3620,Z3620⟩⟩,⟨⟨(R Z700 u110 110),(R Z5215 u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1678 1),(R Z5824 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2655,(R Z6881 u116 116),Z2655,Z2655⟩,⟨Z3806,(R Z7531 u31 31),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4287,(R (R Z7762 u28 28) u104 104),(R u65 Z65 65)⟩,⟨Z915,(R Z5369 u117 117),Z915,Z915⟩,⟨Z1879,(R Z6276 u104 104),Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z7048 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4563 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5491 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z6572 u31 31),Z2151,Z2151⟩,⟨Z3454,Z7189,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4981 u106 106),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z5660,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6799,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3674,Z7337,Z3674,Z3674⟩⟩,⟨⟨(R u71 Z742 71),Z5261,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5918 u31 31),Z1729,Z1729⟩,⟨(R (R Z2690 u20 20) u60 60),(R Z6899 u116 116),(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,⟨Z3841,(R Z7597 u31 31),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4332 u91 91) u106 106),(R Z7783 u31 31),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),Z5400,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,(R Z6344 u116 116),Z1931,Z1931⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R Z7073 u31 31),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4649,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,Z5539,Z1191,Z1191⟩,⟨(R (R u43 Z2213 43) u59 59),Z6661,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3524,(R Z7228 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z605,(R Z5018 u106 106),Z605,Z605⟩,⟨(R Z1495 u94 94),Z5699,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2515 57),(R Z6840 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3718,Z7420,Z3718,Z3718⟩⟩,⟨⟨Z788,Z5295,Z788,Z788⟩,⟨(R Z1762 u106 106),(R Z6024 u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2821 u117 117),Z6934,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3884,(R Z7651 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4204,(R Z7699 u31 31),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z5332,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z6152 u104 104),Z1822,Z1822⟩,⟨Z2878,Z6986,Z2878,Z2878⟩⟩,⟨⟨Z270,(R Z4408 u117 117),(R Z7818 u104 104),Z270⟩,⟨(R Z1074 u117 117),(R (R Z5439 u91 91) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z6444 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3337,(R (R Z7128 u28 28) u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R Z4709 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5601,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6731,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3589,Z7265,Z3589,Z3589⟩⟩,⟨⟨Z652,Z5200,Z652,Z652⟩,⟨Z1640,(R (R Z5770 u106 106) u117 117),Z1640,Z1640⟩,⟨(R Z2611 u122 122),(R Z6864 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3782,(R Z7482 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4264,(R Z7741 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R Z5353 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1843,(R Z6228 u116 116),Z1843,Z1843⟩,⟨(R u57 Z2945 57),Z7019,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4494,Z7841,(R u7 Z310 7)⟩,⟨Z1115,(R (R Z5467 u91 91) u106 106),Z1115,Z1115⟩,⟨Z2052,Z6508,Z2052,Z2052⟩,⟨Z3385,(R Z7156 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4946,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1288,Z5635,Z1288,Z1288⟩,⟨(R u43 Z2408 43),Z6771,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3641,Z7295,Z3641,Z3641⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5237 u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5832 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z6887,Z2659,Z2659⟩,⟨Z3823,Z7571,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4298 u117 117),(R (R Z7768 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z5376 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z6292,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7052,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4575 u106 106) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R Z5499 u91 91) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),(R (R Z6584 u31 31) u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3488,Z7198,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z551 12),Z4986,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u124 Z1433 124),(R Z5667 u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2472,Z6811,Z2472,Z2472⟩,⟨Z3689,(R Z7344 u31 31),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z749 71),(R Z5269 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1736,Z5972,Z1736,Z1736⟩,⟨Z2732,Z6906,Z2732,Z2732⟩,⟨Z3868,(R Z7613 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4343 u91 91),(R (R Z7788 u31 31) u104 104),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5408 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6364 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z7079,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4654,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z5560,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2244 43),(R Z6680 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3545,Z7244,Z3545,Z3545⟩⟩,⟨⟨Z620,Z5033,Z620,Z620⟩,⟨Z1581,(R Z5714 u106 106),Z1581,Z1581⟩,⟨(R u121 Z2535 121),(R Z6845 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3724,(R Z7442 u116 116),Z3724,Z3724⟩⟩,⟨⟨Z800,(R Z5303 u117 117),Z800,Z800⟩,⟨(R u43 Z1767 43),Z6036,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u63 Z2830 63),(R Z6950 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4060,(R Z7656 u31 31),Z4060,Z4060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4084 u106 106),Z7672,(R u1 Z5 1)⟩,⟨(R Z809 u76 76),(R Z5316 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1797,Z6060,Z1797,Z1797⟩,⟨(R u63 Z2842 63),Z6968,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4356 u91 91) u117 117),(R (R Z7794 u31 31) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5421 u91 91) u106 106),Z1023,Z1023⟩,⟨Z1969,(R Z6396 u116 116),Z1969,Z1969⟩,⟨Z3321,(R Z7090 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z368 71),Z4663,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,Z5572,Z1212,Z1212⟩,⟨Z2253,Z6708,Z2253,Z2253⟩,⟨Z3551,(R Z7253 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z628,Z5042,Z628,Z628⟩,⟨(R Z1603 u127 127),Z5735,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2560,(R Z6850 u31 31),Z2560,Z2560⟩,⟨Z3739,(R (R Z7448 u28 28) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4224,(R Z7707 u104 104),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z5337,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6184,Z1827,Z1827⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6996 u28 28) u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z293,(R Z4432 u106 106),(R Z7824 u104 104),Z293⟩,⟨Z1082,(R Z5447 u91 91),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6460 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,(R Z7134 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4927 u106 106),Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5612 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z6745,Z2336,Z2336⟩,⟨Z3613,(R Z7276 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5205,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5779 u106 106) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2623,(R Z6869 u104 104),Z2623,Z2623⟩,⟨Z3793,(R Z7507 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4272,(R Z7751 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R Z5359 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1859,Z6248,Z1859,Z1859⟩,⟨(R u121 Z2955 121),Z7037,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4535,(R (R Z7848 u104 104) u116 116),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z5482 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6532,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3434,(R (R Z7165 u104 104) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z493,(R Z4954 u91 91),Z493,Z493⟩,⟨Z1317,Z5644,Z1317,Z1317⟩,⟨Z2429,Z6786,Z2429,Z2429⟩,⟨Z3651,(R Z7323 u31 31),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),Z5244,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5844,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),(R Z6892 u31 31),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3829,(R Z7590 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4316 u91 91),(R Z7775 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),Z5391,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1920 u117 117),(R Z6312 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z7059 u31 31),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨Z334,Z4624,Z334,Z334⟩,⟨(R u71 Z1171 71),Z5521,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2198 43),Z6608,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3498,(R Z7210 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z561 12),(R Z5002 u106 106),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5683 u117 117),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6819 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3707,(R Z7372 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u12 Z770 12),Z5285,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1750,(R Z5992 u28 28),Z1750,Z1750⟩,⟨(R (R Z2744 u54 54) u61 61),Z6919,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3877,(R (R Z7625 u104 104) u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4107 u117 117),(R (R Z7688 u28 28) u31 31),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R Z5321 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),Z6080,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2858,Z6975,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4372,Z7800,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5431 u91 91),Z1046,Z1046⟩,⟨(R Z1975 u110 110),(R Z6409 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),(R Z4680 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R Z5581 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u124 Z2285 124),Z6720,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3568,(R Z7257 u31 31),Z3568,Z3568⟩⟩,⟨⟨Z635,(R Z5051 u117 117),Z635,Z635⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5761 u106 106),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2582 u54 54),(R Z6855 u31 31),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3760,(R Z7453 u31 31),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4236,(R (R Z7733 u28 28) u31 31),(R u65 Z29 65)⟩,⟨Z881,Z5344,Z881,Z881⟩,⟨Z1831,(R Z6200 u31 31),Z1831,Z1831⟩,⟨Z2908,(R Z7002 u31 31),Z2908,Z2908⟩⟩,⟨⟨Z297,(R Z4456 u117 117),(R Z7828 u116 116),Z297⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5451 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6476 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,(R Z7142 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z453 12),(R Z4937 u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1250 57),Z5626,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2345 u110 110),Z6756,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3617,(R (R Z7285 u104 104) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z680,(R Z5211 u91 91),Z680,Z680⟩,⟨(R u1 Z1672 1),Z5818,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u59 59),(R (R Z6876 u104 104) u116 116),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3800,(R Z7524 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4283,(R (R Z7759 u28 28) u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),Z5366,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6264,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2960 121),(R Z7043 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4544,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5488 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,(R Z7172 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4960 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5656,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6794,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3666,(R Z7334 u31 31),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z736 71),Z5253,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R Z5857 u117 117),Z1723,Z1723⟩,⟨Z2672,(R Z6896 u104 104),Z2672,Z2672⟩,⟨Z3837,(R Z7594 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4322 u91 91),(R (R Z7780 u31 31) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),Z5397,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z6328,Z1924,Z1924⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7070,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4634 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,Z5536,Z1177,Z1177⟩,⟨(R u43 Z2207 43),(R Z6648 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3506,Z7224,Z3506,Z3506⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5015 u106 106),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1484,(R Z5694 u117 117),Z1484,Z1484⟩,⟨Z2507,Z6832,Z2507,Z2507⟩,⟨Z3713,Z7396,Z3713,Z3713⟩⟩,⟨⟨(R u12 Z777 12),Z5289,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1759 u106 106),Z6008,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 Z2815 126),Z6925,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3881,(R Z7644 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4196 u91 91),(R Z7696 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z5327,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,Z6120,Z1819,Z1819⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6980 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z247,Z4399,(R Z7809 u104 104),Z247⟩,⟨Z1070,(R Z5436 u91 91),Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z6428,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3331,(R Z7118 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z421 65),(R Z4696 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R Z5594 u117 117),Z1224,Z1224⟩,⟨Z2313,Z6724,Z2313,Z2313⟩,⟨Z3574,(R Z7262 u31 31),Z3574,Z3574⟩⟩,⟨⟨Z649,Z5196,Z649,Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5765 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6860,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3776,(R Z7469 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4244,(R (R Z7738 u28 28) u31 31),(R u65 Z33 65)⟩,⟨(R Z888 u20 20),(R Z5348 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1836,(R Z6216 u104 104),Z1836,Z1836⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7007 u31 31) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4486,(R Z7834 u104 104),(R u7 Z305 7)⟩,⟨Z1109,(R Z5458 u91 91),Z1109,Z1109⟩,⟨Z2042,(R Z6496 u28 28),Z2042,Z2042⟩,⟨Z3380,(R Z7147 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z472,(R Z4942 u106 106),Z472,Z472⟩,⟨(R u121 Z1279 121),Z5632,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2402 43),(R Z6762 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3632,Z7291,Z3632,Z3632⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5225 u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z5825,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,Z6884,Z2656,Z2656⟩,⟨Z3808,(R (R Z7534 u31 31) u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4288,(R Z7763 u28 28),(R u65 Z66 65)⟩,⟨Z917,Z5370,Z917,Z917⟩,⟨Z1883,Z6281,Z1883,Z1883⟩,⟨(R (R u121 Z2964 121) u122 122),Z7049,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4567 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5494 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u46 46),(R Z6576 u31 31),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3458,(R Z7192 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z547 12),Z4983,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z5664 u106 106),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,⟨Z2454,Z6806,Z2454,Z2454⟩,⟨Z3675,(R Z7338 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z745 71),Z5262,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1730,Z5956,Z1730,Z1730⟩,⟨(R (R Z2691 u20 20) u60 60),Z6900,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,⟨Z3854,(R Z7602 u31 31),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4339 u91 91),(R Z7784 u31 31),Z141⟩,⟨(R u84 Z1008 84),Z5403,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,Z6348,Z1937,Z1937⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7075,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4650,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z5543 u106 106),Z1197,Z1197⟩,⟨(R (R u43 Z2215 43) u59 59),Z6664,(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,⟨Z3531,Z7234,Z3531,Z3531⟩⟩,⟨⟨Z606,Z5029,Z606,Z606⟩,⟨(R Z1496 u94 94),(R Z5702 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6841 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,Z7428,Z3719,Z3719⟩⟩,⟨⟨Z794,Z5298,Z794,Z794⟩,⟨(R Z1763 u106 106),Z6028,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2825,(R Z6936 u28 28),Z2825,Z2825⟩,⟨Z3885,(R Z7652 u31 31),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4207,(R (R Z7700 u31 31) u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5333,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z6168,Z1823,Z1823⟩,⟨Z2884,(R Z6987 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z271,Z4411,Z7820,Z271⟩,⟨(R Z1075 u117 117),(R Z5440 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),Z6448,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3339,(R Z7129 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R Z4711 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,Z5602,Z1228,Z1228⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3591,Z7266,Z3591,Z3591⟩⟩,⟨⟨Z653,Z5201,Z653,Z653⟩,⟨Z1649,(R Z5771 u106 106),Z1649,Z1649⟩,⟨(R (R Z2612 u116 116) u122 122),Z6865,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3783,(R Z7488 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4266,(R Z7742 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z5355,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1844,Z6232,Z1844,Z1844⟩,⟨(R u57 Z2946 57),Z7021,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4499 u117 117),(R Z7842 u116 116),(R u7 Z313 7)⟩,⟨Z1118,(R (R Z5468 u91 91) u106 106),Z1118,Z1118⟩,⟨Z2053,Z6512,Z2053,Z2053⟩,⟨Z3386,(R Z7158 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4947,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5638,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 Z2411 63),(R Z6774 u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3642,(R Z7297 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z705,Z5239,Z705,Z705⟩,⟨(R u65 Z1698 65),Z5838,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),Z6888,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3824,Z7577,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4299 u117 117),(R Z7769 u31 31),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R Z5377 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,Z6296,Z1899,Z1899⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7053,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4576 u106 106) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5500 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u46 46),(R Z6592 u31 31),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z553 12),Z4988,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u124 (R u84 Z1435 84) 124),(R (R Z5668 u106 106) u117 117),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6812,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3690,(R (R Z7357 u28 28) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z751 71),(R Z5270 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1738,Z5976,Z1738,Z1738⟩,⟨Z2735,Z6909,Z2735,Z2735⟩,⟨Z3873,Z7617,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4344 u91 91),(R (R (R Z7789 u31 31) u104 104) u116 116),(R u84 Z183 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5409,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6368 u31 31),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3317,(R Z7080 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z362 71),Z4656,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),Z5561,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6684 u104 104) u116 116),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3546,(R (R Z7248 u28 28) u31 31),Z3546,Z3546⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨Z1582,Z5725,Z1582,Z1582⟩,⟨(R u121 Z2541 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,Z7443,Z3733,Z3733⟩⟩,⟨⟨Z804,Z5304,Z804,Z804⟩,⟨(R u43 Z1773 43),Z6044,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2832,Z6953,Z2832,Z2832⟩,⟨(R Z4064 u91 91),(R Z7657 u31 31),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4091,(R Z7673 u104 104),(R u1 Z6 1)⟩,⟨(R Z810 u76 76),(R (R Z5317 u91 91) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1803,(R Z6064 u28 28),Z1803,Z1803⟩,⟨(R u63 Z2843 63),(R Z6972 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4359 u91 91),(R Z7795 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5423 u91 91),Z1032,Z1032⟩,⟨(R (R Z1971 u104 104) u110 110),Z6400,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3322,(R Z7097 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z386 u104 104),Z4664,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1213 84),Z5574,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u12 Z2255 12),Z6713,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3563,(R Z7254 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z629,(R Z5043 u117 117),Z629,Z629⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5739 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2563,(R (R Z6851 u31 31) u104 104),Z2563,Z2563⟩,⟨Z3756,(R Z7450 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4227,(R Z7713 u104 104),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z5340,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6188,Z1828,Z1828⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z6999 u28 28) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z294,Z4443,(R (R Z7825 u104 104) u116 116),Z294⟩,⟨Z1088,(R Z5448 u91 91),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6464,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,(R (R Z7135 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z443 12),Z4929,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u57 Z1244 57),(R (R Z5613 u106 106) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2339,(R Z6746 u116 116),Z2339,Z2339⟩,⟨Z3614,(R Z7278 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5208 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,(R Z5780 u106 106),Z1659,Z1659⟩,⟨Z2626,(R Z6872 u116 116),Z2626,Z2626⟩,⟨Z3794,Z7509,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4274 u106 106),(R (R Z7752 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),Z5360,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6252,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2956 121),Z7039,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4536,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R Z5483 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z6536 u28 28) u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3439,(R Z7166 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),(R (R Z4956 u91 91) u106 106),(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,⟨Z1322,(R Z5647 u117 117),Z1322,Z1322⟩,⟨Z2431,(R Z6788 u104 104),Z2431,Z2431⟩,⟨Z3660,Z7325,Z3660,Z3660⟩⟩,⟨⟨(R u7 Z720 7),Z5247,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5847 u117 117),Z1706,Z1706⟩,⟨Z2665,Z6893,Z2665,Z2665⟩,⟨Z3830,(R Z7591 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4318 u91 91),(R (R Z7777 u31 31) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),Z5392,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1921 u117 117),(R Z6313 u31 31),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u124 (R (R Z3121 u116 116) u122 122) 124),Z7061,(R u124 (R (R Z3121 u116 116) u122 122) 124),(R u124 (R (R Z3121 u116 116) u122 122) 124)⟩⟩,⟨⟨(R u7 Z335 7),Z4628,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5522 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2200 43),Z6632,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3500,(R Z7217 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z564 12),Z5005,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5684,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6820 u31 31),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3708,(R Z7375 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u12 Z771 12),Z5286,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1751,(R Z5996 u31 31),Z1751,Z1751⟩,⟨(R u126 Z2809 126),Z6920,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3878,(R Z7626 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4108 u117 117),(R Z7690 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R Z5322 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1816 u107 107),(R Z6096 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6976,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4376,(R Z7801 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5432 u91 91),Z1049,Z1049⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6412 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3326,Z7112,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z402 1),Z4683,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1220 84),Z5587,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6721 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3569,(R Z7258 u31 31),Z3569,Z3569⟩⟩,⟨⟨Z644,(R Z5193 u91 91),Z644,Z644⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5762 u106 106),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2585 u54 54),Z6856,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3762,(R (R Z7456 u31 31) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4239 u117 117),(R (R Z7734 u28 28) u31 31),(R u65 Z30 65)⟩,⟨Z882,Z5345,Z882,Z882⟩,⟨Z1832,Z6204,Z1832,Z1832⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7003 u31 31),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z298,Z4472,Z7829,Z298⟩,⟨Z1103,(R (R Z5454 u91 91) u106 106),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6484,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,(R (R Z7143 u31 31) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z454 12),Z4939,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u121 Z1268 121),Z5627,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2346 u110 110),Z6757,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3618,(R Z7286 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z683,(R (R Z5212 u91 91) u106 106),Z683,Z683⟩,⟨(R u1 Z1674 1),(R Z5819 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2651,Z6878,Z2651,Z2651⟩,⟨Z3801,(R (R Z7526 u28 28) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4284,(R (R Z7760 u28 28) u104 104),(R u65 Z63 65)⟩,⟨Z909,Z5367,Z909,Z909⟩,⟨Z1871,Z6268,Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z7044 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4559 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5489 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z6560 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,Z7175,Z3446,Z3446⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4963 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5658,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2451 u127 127),Z6795,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3670,Z7335,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z739 71),(R Z5254 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R Z5863 u117 117),Z1724,Z1724⟩,⟨Z2678,Z6897,Z2678,Z2678⟩,⟨Z3839,(R (R Z7595 u28 28) u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4330 u91 91) u106 106),(R Z7781 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),Z5398,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R Z6332 u104 104),Z1925,Z1925⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7071,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4636 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5537,Z1182,Z1182⟩,⟨(R (R u43 Z2210 43) u59 59),Z6652,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3517,Z7226,Z3517,Z3517⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5016 u106 106),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1485,Z5695,Z1485,Z1485⟩,⟨(R u57 Z2509 57),(R Z6834 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3715,Z7399,Z3715,Z3715⟩⟩,⟨⟨Z782,Z5292,Z782,Z782⟩,⟨(R Z1760 u106 106),(R Z6012 u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u126 Z2816 126),Z6926,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3882,(R Z7645 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4199,(R Z7697 u31 31),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z5328,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z6124,Z1820,Z1820⟩,⟨(R Z2876 u127 127),Z6981,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z268,Z4404,(R (R Z7810 u104 104) u116 116),Z268⟩,⟨(R Z1072 u117 117),(R Z5437 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z6432 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3333,(R Z7119 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),Z4699,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),(R Z5598 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6725,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3575,(R (R Z7263 u31 31) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z650,Z5197,Z650,Z650⟩,⟨Z1637,(R Z5768 u106 106),Z1637,Z1637⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6861 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3778,(R Z7472 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4255 u91 91),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u65 Z34 65)⟩,⟨Z889,Z5349,Z889,Z889⟩,⟨Z1837,Z6221,Z1837,Z1837⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7010,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4490,(R (R Z7835 u104 104) u116 116),(R u7 Z306 7)⟩,⟨Z1112,(R (R Z5465 u91 91) u106 106),Z1112,Z1112⟩,⟨Z2044,(R Z6497 u31 31),Z2044,Z2044⟩,⟨Z3382,(R Z7153 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z483,Z4944,Z483,Z483⟩,⟨(R u121 Z1280 121),Z5633,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2404 63),Z6767,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3633,(R Z7292 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5227,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5828 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6885,Z2657,Z2657⟩,⟨Z3809,(R (R Z7537 u31 31) u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4291,(R (R Z7766 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z932,(R Z5374 u106 106),Z932,Z932⟩,⟨Z1893,Z6284,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7050,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4570 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z5495 u91 91) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u46 46),(R Z6577 u31 31),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3469,(R Z7193 u31 31),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z548 12),Z4984,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z5665 u106 106),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,⟨Z2459,(R Z6808 u28 28),Z2459,Z2459⟩,⟨Z3677,Z7340,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z746 71),Z5263,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,Z5964,Z1734,Z1734⟩,⟨(R (R Z2692 u20 20) u60 60),Z6903,(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩,⟨Z3861,(R (R Z7603 u31 31) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4340 u91 91),(R (R Z7785 u31 31) u116 116),(R u12 Z156 12)⟩,⟨(R u84 Z1010 84),(R Z5404 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6352,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R Z7077 u104 104),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4651,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R Z5545 u106 106),Z1198,Z1198⟩,⟨Z2242,(R Z6668 u116 116),Z2242,Z2242⟩,⟨Z3533,(R Z7238 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z609,Z5030,Z609,Z609⟩,⟨(R Z1497 u94 94),(R Z5709 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2524 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3721,(R Z7434 u28 28),Z3721,Z3721⟩⟩,⟨⟨Z798,(R Z5299 u117 117),Z798,Z798⟩,⟨(R Z1764 u106 106),Z6029,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2826,(R Z6937 u31 31),Z2826,Z2826⟩,⟨Z3886,(R Z7653 u31 31),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4215 u106 106),(R Z7702 u31 31),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5334,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z6172,Z1824,Z1824⟩,⟨Z2885,(R Z6993 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z288,Z4412,(R Z7821 u116 116),Z288⟩,⟨Z1076,(R Z5443 u91 91),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6452,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3341,(R Z7130 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R Z4712 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,(R Z5609 u106 106),Z1232,Z1232⟩,⟨(R Z2321 u61 61),Z6740,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3593,(R Z7267 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z654,Z5202,Z654,Z654⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5774 u106 106),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2613,Z6866,Z2613,Z2613⟩,⟨Z3784,(R Z7491 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4267,(R (R Z7743 u28 28) u104 104),(R u1 Z39 1)⟩,⟨Z897,Z5356,Z897,Z897⟩,⟨Z1846,Z6236,Z1846,Z1846⟩,⟨(R u57 Z2947 57),(R Z7025 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4502,(R (R Z7844 u104 104) u116 116),(R u7 Z314 7)⟩,⟨Z1121,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1121,Z1121⟩,⟨Z2055,(R Z6516 u104 104),Z2055,Z2055⟩,⟨Z3388,Z7159,Z3388,Z3388⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4948 u117 117),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5639 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6777 u116 116),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3644,(R Z7298 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),Z5240,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5839 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z6889,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3825,(R Z7578 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4300 u117 117),(R (R Z7771 u31 31) u104 104),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),(R (R Z5378 u106 106) u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1902,Z6300,Z1902,Z1902⟩,⟨(R u124 Z3107 124),Z7055,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4577 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5503 u91 91) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2190 43),(R (R Z6596 u31 31) u116 116),(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨Z3491,(R Z7200 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z555 12),Z4991,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z5669 u106 106),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6815,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3691,(R Z7359 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z754,(R Z5271 u106 106),Z754,Z754⟩,⟨Z1739,Z5980,Z1739,Z1739⟩,⟨(R (R Z2740 u54 54) u61 61),Z6911,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3874,(R Z7621 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4350 u91 91),(R (R Z7790 u31 31) u104 104),(R u84 Z186 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5412 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1956,Z6376,Z1956,Z1956⟩,⟨Z3318,Z7081,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),(R Z4658 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R Z5562 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2247 43),(R Z6688 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3547,(R Z7249 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z623,Z5037,Z623,Z623⟩,⟨(R Z1600 u91 91),(R Z5728 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2542 121),(R Z6847 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R (R Z7444 u28 28) u31 31),Z3735,Z3735⟩⟩,⟨⟨(R Z805 u76 76),(R Z5307 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1788,Z6048,Z1788,Z1788⟩,⟨(R u63 Z2834 63),(R Z6961 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z4068,(R (R Z7658 u31 31) u116 116),Z4068,Z4068⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32219 ok32219)
