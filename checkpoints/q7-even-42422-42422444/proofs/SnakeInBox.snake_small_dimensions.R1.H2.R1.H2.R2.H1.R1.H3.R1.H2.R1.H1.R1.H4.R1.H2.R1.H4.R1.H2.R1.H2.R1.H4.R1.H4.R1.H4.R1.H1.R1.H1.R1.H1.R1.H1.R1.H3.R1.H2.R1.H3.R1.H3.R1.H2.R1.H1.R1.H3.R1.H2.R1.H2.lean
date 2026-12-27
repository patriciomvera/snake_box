import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s21986 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105560230330408) (lf 90117) (lf 90117)) (node (lf 11215908654132547092496) (lf 1117009263874195540) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8523571279) (lf 882806691161735176) (lf 8523571279) (lf 8523571279)) (lf 3506533)) (node (node (lf 1155085) (lf 900814489246040108) (lf 1155085) (lf 1155085)) (node (lf 12684992669) (lf 1117015860944126048) (lf 12684992669) (lf 12684992669)) (node (lf 69826438291535) (lf 828747003763834900) (lf 69826438291535) (lf 69826438291535)) (lf 837764092583575563)) (node (node (lf 1252030384766599174) (lf 100061598629942) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1630279) (lf 138001058545686) (lf 1630279) (lf 1630279)) (node (lf 2007261) (lf 972881979022753824) (lf 2007261) (lf 2007261)) (lf 125351037190155)) (node (node (lf 319523) (lf 8265096213702441074752) (lf 319523) (lf 319523)) (node (lf 5839167571) (lf 134703329247300) (lf 5839167571) (lf 5839167571)) (lf 3309863) (lf 900805694495195164))) (node (node (node (lf 1204359) (lf 1117009263874179112) (lf 1204359) (lf 1204359)) (node (lf 65425170161703) (lf 1035944469642133588) (lf 65425170161703) (lf 65425170161703)) (node (lf 15504023779) (lf 6272559594774731063308) (lf 15504023779) (lf 15504023779)) (lf 3391859)) (node (node (lf 1695889) (lf 1116987273641639980) (lf 1695889) (lf 1695889)) (node (lf 105015911309471) (lf 1130488177992351752) (lf 105015911309471) (lf 105015911309471)) (node (lf 2007219) (lf 891794094777827348) (lf 2007219) (lf 2007219)) (lf 864793387331960843)) (node (node (lf 14564139157) (lf 1026920779055136822) (lf 14564139157) (lf 14564139157)) (node (lf 48933166948361) (lf 1130522264061280282) (lf 48933166948361) (lf 48933166948361)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163)) (lf 1117018059967332363)) (node (node (lf 10773348923201055637508) (lf 105561572720704) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 1531272257522401300) (lf 138001997742150) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3473719) (lf 85770363420700))) (node (node (node (lf 565253) (lf 123152416636968) (lf 565253) (lf 565253)) (node (lf 9076653869361651925158) (lf 1035953265466703958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781959) (lf 7453178237092054122508) (lf 16577781959) (lf 16577781959)) (lf 3441021)) (node (node (lf 3288473609) (lf 1035922479409578028) (lf 3288473609) (lf 3288473609)) (node (lf 12953567416) (lf 137997836992520) (lf 12953567416) (lf 12953567416)) (node (lf 8523817079) (lf 891795194289455126) (lf 8523817079) (lf 8523817079)) (lf 105560230330379)) (node (node (lf 837756402512576650) (lf 900822188511789114) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14564270217) (lf 138003205521440) (lf 14564270217) (lf 14564270217)) (node (lf 3244303) (lf 972886377069330480) (lf 3244303) (lf 3244303)) (lf 6715389547731715719196)) (node (node (lf 1400875) (lf 954873080621727816) (lf 1400875) (lf 1400875)) (node (lf 53332287348821) (lf 666607514862911496) (lf 53332287348821) (lf 53332287348821)) (lf 3547567) (lf 954857684640038952))) (node (node (node (lf 1630343) (lf 7084387488397454164012) (lf 1630343) (lf 1630343)) (node (lf 11585104751532957843482) (lf 125351439925338) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 61030076604459) (lf 7969759128750899150860) (lf 61030076604459) (lf 61030076604459)) (lf 1116978477548142603)) (node (node (lf 14161207443) (lf 864791190053584950) (lf 14161207443) (lf 14161207443)) (node (lf 14161633475) (lf 1130494775867523092) (lf 14161633475) (lf 14161633475)) (node (lf 25233924214) (lf 972878684917268506) (lf 25233924214) (lf 25233924214)) (lf 1008922873824018516)) (node (node (lf 990878240020267148) (lf 1008908578226700346) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5302214727) (lf 1130507971483648042) (lf 5302214727) (lf 5302214727)) (node (lf 3293467) (lf 7969876249829001691198) (lf 3293467) (lf 3293467)) (lf 819740901202378780)) (node (node (lf 26941055131661) (lf 9150593976835685220424) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950553) (lf 882780298318970888) (lf 16711950553) (lf 16711950553)) (lf 3473749) (lf 100062672109608)))) (node (node (node (node (lf 155659) (lf 109956934729768) (lf 155659) (lf 155659)) (node (lf 450611) (lf 1035944469373599828) (lf 450611) (lf 450611)) (node (lf 193520556769312) (lf 101164197462024) (lf 193520556769312) (lf 193520556769312)) (lf 3457383)) (node (node (lf 95118293082253) (lf 9150485875051465343020) (lf 95118293082253) (lf 95118293082253)) (node (lf 69823350956091) (lf 1035953267077333092) (lf 69823350956091) (lf 69823350956091)) (node (lf 974931) (lf 7969687075554907602964) (lf 974931) (lf 974931)) (lf 94567060389932)) (node (node (lf 10256777044238822162438) (lf 100064014549046) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 98530627489893313900199942) (lf 1130514567211335702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800687) (lf 882796790993518630) (lf 8523800687) (lf 8523800687)) (lf 136347495645195)) (node (node (lf 12013854883) (lf 954868682575216704) (lf 12013854883) (lf 12013854883)) (node (lf 6107619411) (lf 16845832302) (lf 6107619411) (lf 6107619411)) (lf 3178801) (lf 8265096193911231774748))) (node (node (node (lf 1335443) (lf 125351037157416) (lf 1335443) (lf 1335443)) (node (lf 105015777091763) (lf 1117009264277127252) (lf 105015777091763) (lf 105015777091763)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 1302663) (lf 1035922479141044268) (lf 1302663) (lf 1302663)) (node (lf 864796144299262110) (lf 1130496974085505032) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2023603) (lf 101165002768404) (lf 2023603) (lf 2023603)) (lf 1026922976333217803)) (node (node (lf 118759605059732) (lf 7822284280641524072506) (lf 118759605059732) (lf 118759605059732)) (node (lf 13490512069) (lf 138000118136864) (lf 13490512069) (lf 13490512069)) (node (lf 3383707) (lf 972870983906361386) (lf 3383707) (lf 3383707)) (lf 8456585227)) (node (node (lf 10846928731713944436742) (lf 8486529200181396406336) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 9003002018649834406084) (lf 5460866824533992112136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3440955) (lf 1008892086894460956))) (node (node (node (lf 10000375941) (lf 125351439925288) (lf 10000375941) (lf 10000375941)) (node (lf 9076653868811560468630) (lf 126450951569494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 855760899175350284) (lf 1892581) (lf 1892581)) (lf 3359103)) (node (node (lf 1187977) (lf 94566456573996) (lf 1187977) (lf 1187977)) (node (lf 5033730115) (lf 137998104789004) (lf 5033730115) (lf 5033730115)) (node (lf 8523800679) (lf 972878684648833046) (lf 8523800679) (lf 8523800679)) (lf 109960491647048)) (node (node (lf 15944730714125) (lf 9150539925943575281722) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 134702523793446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3178773) (lf 972881985465417790) (lf 3178773) (lf 3178773)) (lf 774704903854850076)) (node (node (lf 10994736881380184383498) (lf 1035937872303800392) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 66526963769431) (lf 7969660047360073564168) (lf 66526963769431) (lf 66526963769431)) (lf 3293511) (lf 1026915279751708712))) (node (node (node (lf 79791760605864921497911300) (lf 8486340038001930223660) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015911276715) (lf 1117019159478976602) (lf 105015911276715) (lf 105015911276715)) (node (lf 109412288176133265261412394) (lf 909804095509233676) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 94560953106443)) (node (node (lf 1946329107) (lf 900819986804178998) (lf 1946329107) (lf 1946329107)) (node (lf 5704851525) (lf 138001058529300) (lf 5704851525) (lf 5704851525)) (node (lf 16711884985) (lf 101166210138144) (lf 16711884985) (lf 16711884985)) (lf 1117009263874179083)) (node (node (lf 990895282651824268) (lf 1035930175990972474) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7449731143) (lf 138000118693930) (lf 7449731143) (lf 7449731143)) (node (lf 3490077) (lf 909835983762571334) (lf 3490077) (lf 3490077)) (lf 837755298638151708)) (node (node (lf 7315267629) (lf 9150611991234194735176) (lf 7315267629) (lf 7315267629)) (node (lf 6107586587) (lf 7010510420318724866056) (lf 6107586587) (lf 6107586587)) (lf 3277145) (lf 102260353220648)))) (node (node (node (node (lf 548883) (lf 1117002666804314152) (lf 548883) (lf 548883)) (node (lf 12550856883) (lf 8412724220483030745172) (lf 12550856883) (lf 12550856883)) (node (lf 6913040483) (lf 7305793433487435923464) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 774698310208405636) (lf 8412670155297269645356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1432213955031851066) (lf 126452293779558) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1007667) (lf 891794094777696276) (lf 1007667) (lf 1007667)) (lf 1008900880973791243)) (node (node (lf 10134659209) (lf 1116992771199811638) (lf 10134659209) (lf 10134659209)) (node (lf 8486430125394151096454) (lf 1130494776270176282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3187075) (lf 855785095410728998) (lf 3187075) (lf 3187075)) (lf 1026943867054456843)) (node (node (lf 335907) (lf 105560230510656) (lf 335907) (lf 335907)) (node (lf 116562394103954) (lf 138001460871230) (lf 116562394103954) (lf 116562394103954)) (lf 3375413) (lf 1008892084881113116))) (node (node (node (lf 1089541) (lf 8456421416) (lf 1089541) (lf 1089541)) (node (lf 105015777091735) (lf 7114276950) (lf 105015777091735) (lf 105015777091735)) (node (lf 134155788370116) (lf 666609718046916620) (lf 134155788370116) (lf 134155788370116)) (lf 3473785)) (node (node (lf 1695903) (lf 8412724198492798189612) (lf 1695903) (lf 1695903)) (node (lf 35738356162593) (lf 138001058430984) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795)) (lf 102263037575179)) (node (node (lf 50031738724379) (lf 8486367067296275890234) (lf 50031738724379) (lf 50031738724379)) (node (lf 14564270279) (lf 16845832224) (lf 14564270279) (lf 14564270279)) (node (lf 3260681) (lf 107764488110128) (lf 3260681) (lf 3260681)) (lf 864776894657396764)) (node (node (lf 1035923583015338118) (lf 1035933475868033088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834291348) (lf 6272523563778688778248) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277119) (lf 1035913684658733084))) (node (node (node (lf 1105927) (lf 126452293746728) (lf 1105927) (lf 1105927)) (node (lf 16711688377) (lf 8456585302) (lf 16711688377) (lf 16711688377)) (node (lf 1892553) (lf 972854491231813644) (lf 1892553) (lf 1892553)) (lf 3473791)) (node (node (lf 5570207763) (lf 837769592020877366) (lf 5570207763) (lf 5570207763)) (node (lf 6644392003) (lf 134702523580428) (lf 6644392003) (lf 6644392003)) (node (lf 7986798647) (lf 855768595756744730) (lf 7986798647) (lf 7986798647)) (lf 109960223342664)) (node (node (lf 1279039888305586188) (lf 102261695627322) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 113263322349706) (lf 1130512369261789222) (lf 113263322349706) (lf 113263322349706)) (node (lf 3211543) (lf 972885284000301124) (lf 3211543) (lf 3211543)) (lf 774704906270769180)) (node (node (lf 102816082649251) (lf 1008916274136957000) (lf 102816082649251) (lf 102816082649251)) (node (lf 66526426865737) (lf 828744803935240200) (lf 66526426865737) (lf 66526426865737)) (lf 3490121) (lf 94566456066088))) (node (node (node (lf 106507) (lf 864785692495446060) (lf 106507) (lf 106507)) (node (lf 9224227824150620029082) (lf 136347898544218) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 893035) (lf 972878683977744396) (lf 893035) (lf 893035)) (lf 109960223064104)) (node (node (lf 10182981046450943836164) (lf 900819989488533558) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125908377182403) (lf 1130514567077117972) (lf 125908377182403) (lf 125908377182403)) (node (lf 1007723) (lf 891806189405683744) (lf 1007723) (lf 1007723)) (lf 123154362794070)) (node (node (lf 104464276209814) (lf 102263037968442) (lf 104464276209814) (lf 104464276209814)) (node (lf 13893198023) (lf 134703328297008) (lf 13893198023) (lf 13893198023)) (lf 3244321) (lf 8412580074508629049372)) (node (node (lf 11611226252) (lf 1117002666804592712) (lf 11611226252) (lf 11611226252)) (node (lf 15101304989) (lf 828755799051681800) (lf 15101304989) (lf 15101304989)) (lf 3490139) (lf 1116994970222805032)))) (node (node (node (node (lf 1138821) (lf 1008922871206674472) (lf 1138821) (lf 1138821)) (node (lf 20669939732) (lf 8486529211176512684116) (lf 20669939732) (lf 20669939732)) (node (lf 6913024067) (lf 5534689831825006821388) (lf 6913024067) (lf 6913024067)) (lf 3285391)) (node (node (lf 1216014781417340934) (lf 94564040491052) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 106115691405471) (lf 1103463281693196296) (lf 106115691405471) (lf 106115691405471)) (node (lf 13651140118577370775602) (lf 7305658332095684329492) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 837769590141796363)) (node (node (lf 14563860617) (lf 9150593966940080570422) (lf 14563860617) (lf 14563860617)) (node (lf 1646665) (lf 1130507970409906202) (lf 1646665) (lf 1646665)) (node (lf 3252619) (lf 972878685722574886) (lf 3252619) (lf 3252619)) (lf 1117015860944044043)) (node (node (lf 6778363945) (lf 1026926274868363328) (lf 6778363945) (lf 6778363945)) (node (lf 48933972254741) (lf 1103500669115629636) (lf 48933972254741) (lf 48933972254741)) (lf 3522869) (lf 1008892084881145884))) (node (node (node (lf 4630585349) (lf 136347495645224) (lf 4630585349) (lf 4630585349)) (node (lf 105015642841239) (lf 1035951066443415638) (lf 105015642841239) (lf 105015642841239)) (node (lf 13208400242012121219110) (lf 828747003226963980) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3219847)) (node (node (lf 1140957193) (lf 8486529189186280128556) (lf 1140957193) (lf 1140957193)) (node (lf 106115691421881) (lf 1130512367248523272) (lf 106115691421881) (lf 106115691421881)) (node (lf 2040053) (lf 882787994900365334) (lf 2040053) (lf 2040053)) (lf 1008911876090232843)) (node (node (lf 6862900449933387776138) (lf 900822185827434554) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13490495625) (lf 134703462531104) (lf 13490495625) (lf 13490495625)) (node (lf 3244301) (lf 972881979022753840) (lf 3244301) (lf 3244301)) (lf 1026906483658653724)) (node (node (lf 3288670247) (lf 954873078205808712) (lf 3288670247) (lf 3288670247)) (node (lf 5839151175) (lf 5534689829625983565832) (lf 5839151175) (lf 5839151175)) (lf 3408193) (lf 819749693805658152))) (node (node (node (lf 581639) (lf 7379517379178834346028) (lf 581639) (lf 581639)) (node (lf 34638576050203) (lf 123152416637018) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354878750920) (lf 828755799320117260) (lf 136354878750920) (lf 136354878750920)) (lf 900805696709787676)) (node (node (lf 10134659219) (lf 837769593363054646) (lf 10134659219) (lf 10134659219)) (node (lf 15235326147) (lf 137998105427980) (lf 15235326147) (lf 15235326147)) (node (lf 16577781943) (lf 828753601236353050) (lf 16577781943) (lf 16577781943)) (lf 109959619084299)) (node (node (lf 121506572230797) (lf 102261695660090) (lf 121506572230797) (lf 121506572230797)) (node (lf 182526178574348) (lf 134701315375142) (lf 182526178574348) (lf 182526178574348)) (node (lf 3326231) (lf 108864000081990) (lf 3326231) (lf 3326231)) (lf 819740899860201500)) (node (node (lf 837764100167843978) (lf 109959619231816) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101272277) (lf 828747002958528520) (lf 15101272277) (lf 15101272277)) (lf 3490125) (lf 100061598367784))) (node (node (node (lf 1155211) (lf 864785693569187884) (lf 1155211) (lf 1155211)) (node (lf 12685107373) (lf 1026943868799320160) (lf 12685107373) (lf 12685107373)) (node (lf 892973) (lf 7969876222341210996748) (lf 892973) (lf 892973)) (lf 125351036780555)) (node (node (lf 14295408773) (lf 8412670160794827784246) (lf 14295408773) (lf 14295408773)) (node (lf 954873085387358340) (lf 137998775877654) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1007725) (lf 104465953177632) (lf 1007725) (lf 1007725)) (lf 8456421383)) (node (node (lf 1297089473536073756) (lf 8412616123096857378880) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1646737) (lf 138003205521456) (lf 1646737) (lf 1646737)) (lf 3309861) (lf 900805693153017884)) (node (node (lf 11745452199) (lf 1008922871206690900) (lf 11745452199) (lf 11745452199)) (node (lf 8523620443) (lf 891787497708060680) (lf 8523620443) (lf 8523620443)) (lf 3514795) (lf 105559156588584))))) (node (node (node (node (node (lf 155653) (lf 1116998268757737512) (lf 155653) (lf 155653)) (node (lf 1369121227708629008) (lf 116556688965716) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1576329145255379022) (lf 891813890416492552) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3539301)) (node (node (lf 3020038157) (lf 8265042159511796252716) (lf 3020038157) (lf 3020038157)) (node (lf 864795044787617948) (lf 123153758896224) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1648386740300070990) (lf 7010456383720266088468) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 900814492534374444)) (node (node (lf 1252047976952643590) (lf 1008906378532274230) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 47833655337027) (lf 1130507970141470742) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007229) (lf 891820483057057824) (lf 2007229) (lf 2007229)) (lf 126450683035659)) (node (node (lf 352291) (lf 8412670166292385923136) (lf 352291) (lf 352291)) (node (lf 6107603027) (lf 134703463465030) (lf 6107603027) (lf 6107603027)) (lf 3162411) (lf 9150485866255372320796))) (node (node (node (lf 1335431) (lf 116556688949288) (lf 1335431) (lf 1335431)) (node (lf 11437512784544503578662) (lf 1035944470984310868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789635) (lf 666609713886167052) (lf 15369789635) (lf 15369789635)) (lf 3424627)) (node (node (lf 1302667) (lf 94566456410156) (lf 1302667) (lf 1302667)) (node (lf 7084410014100092207262) (lf 134699301470216) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2056439) (lf 972858889278455828) (lf 2056439) (lf 2056439)) (lf 900822189115768890)) (node (node (lf 14564139145) (lf 1035927978309894198) (lf 14564139145) (lf 14564139145)) (node (lf 1477229061188665412) (lf 137999044952090) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 3449251) (lf 7969885243834116915238) (lf 3449251) (lf 3449251)) (lf 125352782102539)) (node (node (lf 1368103) (lf 8412724209487914467392) (lf 1368103) (lf 1368103)) (node (lf 119311307530437) (lf 1130522267282505802) (lf 119311307530437) (lf 119311307530437)) (lf 3522871) (lf 8486511165991677591580))) (node (node (node (lf 9463472261) (lf 1117015860944044072) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651925142) (lf 125351439925334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577781927) (lf 7969687071156861091852) (lf 16577781927) (lf 16577781927)) (lf 3473789)) (node (node (lf 3288604689) (lf 9150620983040286703660) (lf 3288604689) (lf 3288604689)) (node (lf 12953551032) (lf 1103463281961631756) (lf 12953551032) (lf 12953551032)) (node (lf 8121147495) (lf 972859988790083606) (lf 8121147495) (lf 8121147495)) (lf 105561572507659)) (node (node (lf 1286173) (lf 954865381355978810) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 16845226016) (lf 1663051) (lf 1663051)) (node (lf 3260687) (lf 108859033698352) (lf 3260687) (lf 3260687)) (lf 7379472334386467536924)) (node (node (lf 58827831877675) (lf 109957203279944) (lf 58827831877675) (lf 58827831877675)) (node (lf 48934106603593) (lf 7010429355525432049672) (lf 48934106603593) (lf 48934106603593)) (lf 3162439) (lf 94563771711528))) (node (node (node (lf 1122313) (lf 837764094731173932) (lf 1122313) (lf 1122313)) (node (lf 11585104749883086422042) (lf 1117018059967332442) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 58830516477995) (lf 765688909849247756) (lf 58830516477995) (lf 58830516477995)) (lf 85770362912779)) (node (node (lf 12013756563) (lf 8412580088802280210486) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 1130496974890811412) (lf 15235375299) (lf 15235375299)) (node (lf 206716307161176) (lf 101165405421594) (lf 206716307161176) (lf 206716307161176)) (lf 1026937272333533268)) (node (node (lf 990895282651873428) (lf 9150593969139103825978) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 647243) (lf 1130511270018580522) (lf 647243) (lf 647243)) (node (lf 3375389) (lf 7969885257028256448574) (lf 3375389) (lf 3375389)) (lf 819740902544556060)) (node (node (lf 3020251149) (lf 1008916276150272072) (lf 3020251149) (lf 3020251149)) (node (lf 16711885001) (lf 891787497707929608) (lf 16711885001) (lf 16711885001)) (lf 3490133) (lf 100064014286888)))) (node (node (node (node (lf 286731) (lf 109957203165224) (lf 286731) (lf 286731)) (node (lf 483379) (lf 116555346821204) (lf 483379) (lf 483379)) (node (lf 15101305049) (lf 7231979435594699227144) (lf 15101305049) (lf 15101305049)) (lf 3539303)) (node (node (lf 95118293049477) (lf 900814491930394668) (lf 95118293049477) (lf 95118293049477)) (node (lf 69823350956087) (lf 1117018059967381604) (lf 69823350956087) (lf 69823350956087)) (node (lf 974899) (lf 101165002129428) (lf 974899) (lf 974899)) (lf 94564040146951)) (node (node (lf 12282159251) (lf 1008906378532306998) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 1130522263792844822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800639) (lf 891803990382477350) (lf 8523800639) (lf 8523800639)) (lf 9060728922)) (node (node (lf 15235080355) (lf 105559156768832) (lf 15235080355) (lf 15235080355)) (node (lf 5839151171) (lf 1130512370872401982) (lf 5839151171) (lf 5839151171)) (lf 3244337) (lf 954848890023739420))) (node (node (node (lf 1597587) (lf 126450683002920) (lf 1597587) (lf 1597587)) (node (lf 101717107957927) (lf 123151745499222) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778806341) (lf 7305577262904345001996) (lf 6778806341) (lf 6778806341)) (lf 3408249)) (node (node (lf 1433735) (lf 94565114265644) (lf 1433735) (lf 1433735)) (node (lf 864796144030826654) (lf 134699301601288) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056419) (lf 7305766418486741418004) (lf 2056419) (lf 2056419)) (lf 102261695397899)) (node (node (lf 118759605059720) (lf 864793388808405050) (lf 118759605059720) (lf 118759605059720)) (node (lf 14564270279) (lf 16442064928) (lf 14564270279) (lf 14564270279)) (node (lf 3178761) (lf 972878685991010346) (lf 3178761) (lf 3178761)) (lf 136347898544139)) (node (node (lf 10847144904496058220550) (lf 1026926275271098432) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9003002018649834406036) (lf 5534653800828964536328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3473723) (lf 8486529180390187106332))) (node (node (node (lf 13221601413) (lf 1117018059967332392) (lf 13221601413) (lf 13221601413)) (node (lf 12953526455) (lf 1117019159478976598) (lf 12953526455) (lf 12953526455)) (node (lf 16711999717) (lf 882782497342226444) (lf 16711999717) (lf 16711999717)) (lf 3383707)) (node (node (lf 1204243) (lf 1116987274044571692) (lf 1204243) (lf 1204243)) (node (lf 5570601027) (lf 1130494775330652172) (lf 5570601027) (lf 5570601027)) (node (lf 8523800663) (lf 7305766419586253045782) (lf 8523800663) (lf 8523800663)) (lf 1008916276754251848)) (node (node (lf 18143888187405) (lf 954865384040333370) (lf 18143888187405) (lf 18143888187405)) (node (lf 113263322349706) (lf 138001058676774) (lf 113263322349706) (lf 113263322349706)) (node (lf 3195157) (lf 104465953570878) (lf 3195157) (lf 3195157)) (lf 8412490002516081475612)) (node (node (lf 96218878664867) (lf 109958277021768) (lf 96218878664867) (lf 96218878664867)) (node (lf 66526426882121) (lf 675614713043927048) (lf 66526426882121) (lf 66526426882121)) (lf 3342663) (lf 1035922479140667432))) (node (node (node (lf 9740205152083120300038) (lf 837764095804915756) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105015911276699) (lf 126452293746778) (lf 105015911276699) (lf 105015911276699)) (node (lf 109412288167125515646877738) (lf 972854491231944716) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 100059182333963)) (node (node (lf 5704425491) (lf 8265042165009354391606) (lf 5704425491) (lf 5704425491)) (node (lf 6778593349) (lf 1130507970007253012) (lf 6778593349) (lf 6778593349)) (node (lf 1121531563521802424) (lf 882796790993436704) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116556688949259)) (node (node (lf 10671579287) (lf 9150620990736868098106) (lf 10671579287) (lf 10671579287)) (node (lf 909391) (lf 16443179056) (lf 909391) (lf 909391)) (node (lf 3522845) (lf 972886378545872966) (lf 3522845) (lf 3522845)) (lf 837755299711893532)) (node (node (lf 59926672416781) (lf 1026930674659786824) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107521051) (lf 7305658325498614562824) (lf 6107521051) (lf 6107521051)) (lf 3359067) (lf 102260621656104)))) (node (node (node (node (lf 548899) (lf 109959619084328) (lf 548899) (lf 548899)) (node (lf 12282388627) (lf 1008922871877861460) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 7453367386077380771848) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 774704907479523466) (lf 8486457131592242069548) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1432213954964701238) (lf 1117019159881777254) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 811091) (lf 972858889278324756) (lf 811091) (lf 811091)) (lf 94567328989228)) (node (node (lf 12416376981) (lf 100064014581814) (lf 12416376981) (lf 12416376981)) (node (lf 1035937878814244998) (lf 1130496975293464602) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3195139) (lf 882806693175001126) (lf 3195139) (lf 3195139)) (lf 123152416636939)) (node (node (lf 368675) (lf 1116998268757917760) (lf 368675) (lf 368675)) (node (lf 1744981) (lf 1103490773510832196) (lf 1744981) (lf 1744981)) (lf 3391797) (lf 85769021210652))) (node (node (node (lf 872488965) (lf 125351037190184) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 136347495645270) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892455) (lf 675616912067182604) (lf 1892455) (lf 1892455)) (lf 3506553)) (node (node (lf 1695919) (lf 1008900881645305900) (lf 1695919) (lf 1695919)) (node (lf 175926223028272) (lf 1130507969201946632) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859763) (lf 747680004065984534) (lf 1859763) (lf 1859763)) (lf 900825487650652224)) (node (node (lf 10404224881745549475850) (lf 864793390150582330) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13490512009) (lf 138001460477984) (lf 13490512009) (lf 13490512009)) (node (lf 3293449) (lf 108863999754288) (lf 3293449) (lf 3293449)) (lf 85767678656540)) (node (node (lf 1035927981061849222) (lf 1116998268758081600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973401671) (lf 828739306377019400) (lf 5973401671) (lf 5973401671)) (lf 3309887) (lf 1116978477548781596))) (node (node (node (lf 73735) (lf 136347495776296) (lf 73735) (lf 73735)) (node (lf 136352328261814) (lf 136347898544214) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040037) (lf 6272640659568023879692) (lf 2040037) (lf 2040037)) (lf 3539327)) (node (node (lf 1812127763) (lf 837769592289312822) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 1130507969470382092) (lf 13356277955) (lf 13356277955)) (node (lf 7986667575) (lf 882790193923620890) (lf 7986667575) (lf 7986667575)) (lf 109960491778120)) (node (node (lf 86322065875085) (lf 1116994970223034426) (lf 86322065875085) (lf 86322065875085)) (node (lf 7315480645) (lf 1130514568285077542) (lf 7315480645) (lf 7315480645)) (node (lf 3227927) (lf 107764488454212) (lf 3227927) (lf 3227927)) (lf 6863008536317934354460)) (node (node (lf 6862972516324592599178) (lf 1026930672914874440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769417) (lf 7010438362724686807048) (lf 66526963769417) (lf 66526963769417)) (lf 3195211) (lf 837769590141796392))) (node (node (node (lf 221195) (lf 8265006130714777223212) (lf 221195) (lf 221195)) (node (lf 9224218816401005428890) (lf 8486529217773582450784) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7315742765) (lf 101164465897484) (lf 7315742765) (lf 7315742765)) (lf 9060401192)) (node (node (lf 14295408787) (lf 954863182332723254) (lf 14295408787) (lf 14295408787)) (node (lf 125908377215173) (lf 1103500665894404116) (lf 125908377215173) (lf 125908377215173)) (node (lf 1007707) (lf 107756703318048) (lf 1007707) (lf 1007707)) (lf 123151745466379)) (node (node (lf 53330676293661) (lf 1116994970625966138) (lf 53330676293661) (lf 53330676293661)) (node (lf 1695945) (lf 138001997414448) (lf 1695945) (lf 1695945)) (lf 3277089) (lf 864776897476165660)) (node (node (lf 103365704237196) (lf 109959619362888) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832803997) (lf 7305676339897124077576) (lf 14832803997) (lf 14832803997)) (lf 3277151) (lf 102263037575208)))) (node (node (node (node (lf 1204357) (lf 1026937269984591912) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 1026937270387376212) (lf 1499191) (lf 1499191)) (node (lf 6913024035) (lf 5682263784414951669772) (lf 6913024035) (lf 6913024035)) (lf 3309935)) (node (node (lf 1187975) (lf 1008900880974135340) (lf 1187975) (lf 1187975)) (node (lf 106115691372719) (lf 1130484879457419272) (lf 106115691372719) (lf 106115691372719)) (node (lf 2023669) (lf 7969741118750436147220) (lf 2023669) (lf 2023669)) (lf 864791188308672523)) (node (node (lf 14564139159) (lf 1008906380545622070) (lf 14564139159) (lf 14564139159)) (node (lf 48933166964805) (lf 1130511268944838682) (lf 48933166964805) (lf 48933166964805)) (node (lf 3260675) (lf 101166210727974) (lf 3260675) (lf 3260675)) (lf 123154363039840)) (node (node (lf 827433) (lf 1035933474257322048) (lf 827433) (lf 827433)) (node (lf 1531272257522516036) (lf 1130514570432561222) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3359031) (lf 1026906483659063324))) (node (node (node (lf 1409392645) (lf 8456454184) (lf 1409392645) (lf 1409392645)) (node (lf 105015642742935) (lf 123152416637014) (lf 105015642742935) (lf 105015642742935)) (node (lf 13208400238163494748198) (lf 7010456379322219577356) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375485)) (node (node (lf 2214731789) (lf 1026915280154820652) (lf 2214731789) (lf 2214731789)) (node (lf 106115624304824) (lf 1130514566271811592) (lf 106115624304824) (lf 106115624304824)) (node (lf 2007269) (lf 891795194289324054) (lf 2007269) (lf 2007269)) (lf 1026926277217255488)) (node (node (lf 711654513434574986) (lf 900822186095870010) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1777865) (lf 138001997414432) (lf 1777865) (lf 1777865)) (node (lf 3260685) (lf 891820483057057840) (lf 3260685) (lf 3260685)) (lf 85769020833820)) (node (node (lf 2751782921) (lf 8265096218100487585864) (lf 2751782921) (lf 2751782921)) (node (lf 5839151127) (lf 5682263782215928414216) (lf 5839151127) (lf 5839151127)) (lf 3440961) (lf 837764092583575592))) (node (node (node (lf 1122439) (lf 8264961094718503436332) (lf 1122439) (lf 1122439)) (node (lf 32439015923739) (lf 1117015860944044122) (lf 32439015923739) (lf 32439015923739)) (node (lf 61030211084331) (lf 7010528436916257636364) (lf 61030211084331) (lf 61030211084331)) (lf 954848891969896476)) (node (node (lf 10403094675) (lf 7379562420672666271798) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 1130485979774369812) (lf 13624729795) (lf 13624729795)) (node (lf 136356019617974) (lf 882806692369694746) (lf 136356019617974) (lf 136356019617974)) (lf 116557292945492)) (node (node (lf 103914386137229) (lf 1116994970223067194) (lf 103914386137229) (lf 103914386137229)) (node (lf 1495254454881517580) (lf 137999850258470) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 3195163) (lf 972888582535184458) (lf 3195163) (lf 3195163)) (lf 8264961085922410414108)) (node (node (lf 837765199679471754) (lf 8412724213885960978504) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14564368585) (lf 747672307484590088) (lf 14564368585) (lf 14564368585)) (lf 3375445) (lf 1008906378532012072))) (node (node (node (lf 1269899) (lf 9150449846254446313516) (lf 1269899) (lf 1269899)) (node (lf 12685107357) (lf 1035951066711900256) (lf 12685107357) (lf 12685107357)) (node (lf 69826438324327) (lf 909804097925365772) (lf 69826438324327) (lf 69826438324327)) (lf 126450682626055)) (node (node (lf 954848892909928580) (lf 8486457137089800208438) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1026930679425286276) (lf 1130494776001740822) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 25502367852) (lf 108863999754272) (lf 25502367852) (lf 25502367852)) (lf 9060728918)) (node (node (lf 10625756967207516209168) (lf 9150485886046581620800) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1843345) (lf 16442572848) (lf 1843345) (lf 1843345)) (lf 3162407) (lf 8265042150715703230492)) (node (node (lf 12819226795) (lf 1026937269984608340) (lf 12819226795) (lf 12819226795)) (node (lf 8523620439) (lf 909801896485978120) (lf 8523620439) (lf 8523620439)) (lf 3391845) (lf 1008911876090232872))))) (node (node (node (node (node (lf 286725) (lf 105561572507688) (lf 286725) (lf 286725)) (node (lf 1369129474381414416) (lf 1008922871206723668) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1843297) (lf 909828288926007304) (lf 1843297) (lf 1843297)) (lf 3408231)) (node (node (lf 3020136461) (lf 8412616112101741101100) (lf 3020136461) (lf 3020136461)) (node (lf 1564735) (lf 1117015861346893920) (lf 1564735) (lf 1564735)) (node (lf 1007735) (lf 7231817312605183361044) (lf 1007735) (lf 1007735)) (lf 900814492802809900)) (node (node (lf 10256777044238822162438) (lf 1026920777310191670) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 47834058006599) (lf 1103489670912180246) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810621) (lf 972885277557686304) (lf 1810621) (lf 1810621)) (lf 7114276875)) (node (node (lf 2886000675) (lf 954868681233039424) (lf 2886000675) (lf 2886000675)) (node (lf 5704933443) (lf 138002266783818) (lf 5704933443) (lf 5704933443)) (lf 3195179) (lf 954848888681562140))) (node (node (node (lf 1597575) (lf 6040502312) (lf 1597575) (lf 1597575)) (node (lf 11437512784544503578646) (lf 1117009263874359380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789603) (lf 828743704692031500) (lf 15369789603) (lf 15369789603)) (lf 3506547)) (node (node (lf 1433739) (lf 1008900880974168108) (lf 1433739) (lf 1433739)) (node (lf 864796144299327662) (lf 137997836353544) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 2023651) (lf 855785094202769428) (lf 2023651) (lf 2023651)) (lf 900822189384204346)) (node (node (lf 101165137297544) (lf 100064014712886) (lf 101165137297544) (lf 101165137297544)) (node (lf 1477229061188665352) (lf 134701314785312) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 3514795) (lf 101166478655530) (lf 3514795) (lf 3514795)) (lf 126450951569419)) (node (node (lf 56628540153895) (lf 1008911876761583680) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307415701) (lf 134703731294282) (lf 119311307415701) (lf 119311307415701)) (lf 3359035) (lf 1008892085552283676))) (node (node (node (lf 10000343173) (lf 123153758814248) (lf 10000343173) (lf 10000343173)) (node (lf 9076626847213796245654) (lf 1117018059967332438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15503777959) (lf 693631315811188748) (lf 15503777959) (lf 15503777959)) (lf 3506557)) (node (node (lf 9731940489) (lf 1035922480751755308) (lf 9731940489) (lf 9731940489)) (node (lf 1597507) (lf 1130484879725854732) (lf 1597507) (lf 1597507)) (node (lf 8121147479) (lf 882806692101259286) (lf 8121147479) (lf 8121147479)) (lf 954873081225707592)) (node (node (lf 18143888236565) (lf 954865381624414266) (lf 18143888236565) (lf 18143888236565)) (node (lf 7181393995) (lf 1130496976098770982) (lf 7181393995) (lf 7181393995)) (node (lf 3293455) (lf 882809992917844030) (lf 3293455) (lf 3293455)) (lf 7822194192156302082076)) (node (node (lf 10994520700901422022666) (lf 1008916274136924232) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 66526426882133) (lf 7231790284410349322248) (lf 66526426882133) (lf 66526426882133)) (lf 3227975) (lf 94564040146984))) (node (node (node (lf 9740061023700435124228) (lf 8264979109117012951084) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105016045559963) (lf 125352782102618) (lf 105016045559963) (lf 105016045559963)) (node (lf 109412288176133265261609034) (lf 101164465389580) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85771236130844)) (node (node (lf 14161240211) (lf 8486367065097252634678) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 137998641790996) (lf 1613893) (lf 1613893)) (node (lf 25233924184) (lf 7453340374375221149722) (lf 25233924184) (lf 25233924184)) (lf 116555346771979)) (node (node (lf 990895282651873420) (lf 1026922976736215098) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7449731147) (lf 1130512369530224682) (lf 7449731147) (lf 7449731147)) (node (lf 3391773) (lf 7969903271426765963326) (lf 3391773) (lf 3391773)) (lf 7084387479601361141788)) (node (node (lf 7315234859) (lf 8486529204579442917448) (lf 7315234859) (lf 7315234859)) (node (lf 1117015867454554312) (lf 909801896485847048) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3539285) (lf 864793387331960872)))) (node (node (node (node (lf 548875) (lf 1026930672914726952) (lf 548875) (lf 548875)) (node (lf 417811) (lf 1117009263874228308) (lf 417811) (lf 417811)) (node (lf 15101296856) (lf 7305766411889671651336) (lf 15101296856) (lf 15101296856)) (lf 3359083)) (node (node (lf 6346382602072256233604) (lf 954857684774584364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 69823216705591) (lf 125352782151780) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007715) (lf 855765297221861396) (lf 1007715) (lf 1007715)) (lf 94564040146955)) (node (node (lf 12282224791) (lf 1026920777310224438) (lf 12282224791) (lf 12282224791)) (node (lf 98531217821735768159698950) (lf 137998776516630) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523735103) (lf 909818389160394790) (lf 8523735103) (lf 8523735103)) (lf 8456454155)) (node (node (lf 12013887651) (lf 1008911876090413120) (lf 12013887651) (lf 12013887651)) (node (lf 14295916739) (lf 1130514569895690302) (lf 14295916739) (lf 14295916739)) (lf 3260721) (lf 9150539909450900865052))) (node (node (node (lf 1597603) (lf 7114244136) (lf 1597603) (lf 1597603)) (node (lf 101717107957911) (lf 125351037190230) (lf 101717107957911) (lf 101717107957911)) (node (lf 1603340847750594628) (lf 7453151215494289850380) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3424633)) (node (node (lf 1695879) (lf 1116987273641672748) (lf 1695879) (lf 1695879)) (node (lf 860289795624386718) (lf 137997836484616) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 2056403) (lf 7305793440084505690132) (lf 2056403) (lf 2056403)) (lf 102263910383674)) (node (node (lf 118759605043336) (lf 864793389076840506) (lf 118759605043336) (lf 118759605043336)) (node (lf 1646791) (lf 16844718112) (lf 1646791) (lf 1646791)) (node (lf 3211529) (lf 7969849217236121141290) (lf 3211529) (lf 3211529)) (lf 774704900767809564)) (node (node (lf 10847144912192706764806) (lf 1026926276613275712) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 9002984002601856041108) (lf 5682227753418909384712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3506491) (lf 1026906484061798428))) (node (node (node (lf 13221666949) (lf 125352782102568) (lf 13221666949) (lf 13221666949)) (node (lf 136902151184567) (lf 126452293746774) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023753) (lf 891789696731185164) (lf 15504023753) (lf 15504023753)) (lf 3408255)) (node (node (lf 1543675923) (lf 7379535399074901999670) (lf 1543675923) (lf 1543675923)) (node (lf 5033746499) (lf 1130496974353940492) (lf 5033746499) (lf 5033746499)) (node (lf 8523800631) (lf 7969849206241004863510) (lf 8523800631) (lf 8523800631)) (lf 1026930675263766600)) (node (node (lf 1279039888305635340) (lf 1008908577555529786) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13826089098) (lf 1130507971215212582) (lf 13826089098) (lf 13826089098)) (node (lf 3227925) (lf 891820490707484740) (lf 3227925) (lf 3227925)) (lf 774704904928591900)) (node (node (lf 102816082665643) (lf 1117002666804428872) (lf 102816082665643) (lf 102816082665643)) (node (lf 53332287332425) (lf 6124994647185017716744) (lf 53332287332425) (lf 53332287332425)) (lf 3408201) (lf 94565113888808))) (node (node (node (lf 900799099506311300) (lf 9150422824656682041388) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015911211163) (lf 136347495776346) (lf 105015911211163) (lf 105015911211163)) (node (lf 109412288176132714901618730) (lf 882806691430170636) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 105562176487464)) (node (node (lf 5704491029) (lf 8412616117599299239990) (lf 5704491029) (lf 5704491029)) (node (lf 55531042054213) (lf 1103489670777962516) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056315) (lf 891803990382395424) (lf 2056315) (lf 2056315)) (lf 9060434006)) (node (node (lf 12819095707) (lf 1035930177333149754) (lf 12819095707) (lf 12819095707)) (node (lf 1695947) (lf 16845832240) (lf 1695947) (lf 1695947)) (node (lf 3178785) (lf 972888577569128522) (lf 3178785) (lf 3178785)) (lf 9150422815860589019164)) (node (node (lf 7315234829) (lf 9150620998433449492552) (lf 7315234829) (lf 7315234829)) (node (lf 12765696388194831515674) (lf 7453232278088559411208) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391835) (lf 1008908577555300392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116554004594728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837769598262853778) (lf 9150593983432754987092) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6778806339) (lf 7453376393276635529224) (lf 6778806339) (lf 6778806339)) (lf 3506539)) (node (node (lf 774704907278172292) (lf 954857686116761644) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115691405495) (lf 136347898544234) (lf 106115691405495) (lf 106115691405495)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059)) (lf 1116987273641295879)) (node (node (lf 14563860629) (lf 8412724203990356328502) (lf 14563860629) (lf 14563860629)) (node (lf 1035941177416278150) (lf 137999044444186) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3219847) (lf 891813892429758502) (lf 3219847) (lf 3219847)) (lf 1117015860944044039)) (node (node (lf 827427) (lf 105561572687936) (lf 827427) (lf 827427)) (node (lf 48933972369429) (lf 1103492972534120516) (lf 48933972369429) (lf 48933972369429)) (lf 3424565) (lf 1116978477548617756))) (node (node (node (lf 1409359877) (lf 126450683035688) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669479) (lf 8456454230) (lf 135802102669479) (lf 135802102669479)) (node (lf 61029808136231) (lf 7231799293808627335180) (lf 61029808136231) (lf 61029808136231)) (lf 3539321)) (node (node (lf 7600842271574581133446) (lf 9150593961442522431532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 175926223028256) (lf 1103489669972656136) (lf 175926223028256) (lf 175926223028256)) (node (lf 1728691) (lf 82466593570838) (lf 1728691) (lf 1728691)) (lf 105558888153099)) (node (node (lf 10404368996933625331722) (lf 864793391492759610) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14564270277) (lf 134703328296992) (lf 14564270277) (lf 14564270277)) (node (lf 3178765) (lf 118759604551728) (lf 3178765) (lf 3178765)) (lf 85767947091996)) (node (node (lf 1035927981531652230) (lf 105561572851776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973401623) (lf 7305541231908302716936) (lf 5973401623) (lf 5973401623)) (lf 3350935) (lf 85770363551772))) (node (node (node (lf 188423) (lf 8456585256) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 1026943867054456922) (lf 1531963) (lf 1531963)) (node (lf 1876169) (lf 828753600296828940) (lf 1876169) (lf 1876169)) (lf 116557292929035)) (node (node (lf 3422740499) (lf 8412553067204515938358) (lf 3422740499) (lf 3422740499)) (node (lf 13624713411) (lf 1130514566540247052) (lf 13624713411) (lf 13624713411)) (node (lf 16712130791) (lf 891797393312579610) (lf 16712130791) (lf 16712130791)) (lf 1117002667811340360)) (node (node (lf 103914386186389) (lf 102263037804602) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730061) (lf 1103500667102363686) (lf 5033730061) (lf 5033730061)) (node (lf 3277079) (lf 909835988728627270) (lf 3277079) (lf 3277079)) (lf 7084369465202851627036)) (node (node (lf 783720904639398026) (lf 109958277054536) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12691792317210438565960) (lf 693629111553441800) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3391821) (lf 864791188308672552))) (node (node (node (lf 352267) (lf 8412580083304722071596) (lf 352267) (lf 352267)) (node (lf 9224227823600260169882) (lf 1026943867457142880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 893029) (lf 7453340366678639755276) (lf 893029) (lf 893029)) (lf 123154362794024)) (node (node (lf 117108525670547) (lf 954863182601158710) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377182341) (lf 137998642298900) (lf 125908377182341) (lf 125908377182341)) (node (lf 1007675) (lf 108856349163552) (lf 1007675) (lf 1007675)) (lf 126450683002891)) (node (node (lf 1297071879269613584) (lf 7822320312737077985344) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1843407) (lf 138002265882672) (lf 1843407) (lf 1843407)) (lf 3293473) (lf 864776898818342940)) (node (node (lf 103365704237196) (lf 1117002667207360584) (lf 103365704237196) (lf 103365704237196)) (node (lf 123160135106716) (lf 101164196954120) (lf 123160135106716) (lf 123160135106716)) (lf 3318163) (lf 954868679756480552)))) (node (node (node (node (lf 1335429) (lf 1035944469373550632) (lf 1335429) (lf 1335429)) (node (lf 34638307680295) (lf 9150611997831264501844) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181459523) (lf 666609712812425228) (lf 7181459523) (lf 7181459523)) (lf 3482023)) (node (node (lf 1302673) (lf 1026915279752052780) (lf 1302673) (lf 1302673)) (node (lf 106115691372703) (lf 1103464381204840456) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056437) (lf 828755799856988180) (lf 2056437) (lf 2056437)) (lf 900819990092513334)) (node (node (lf 12416360585) (lf 8486529194683838267446) (lf 12416360585) (lf 12416360585)) (node (lf 40136939708425) (lf 1130512368456482842) (lf 40136939708425) (lf 40136939708425)) (node (lf 3285391) (lf 7969849215037097885734) (lf 3285391) (lf 3285391)) (lf 123153758814219)) (node (node (lf 827437) (lf 105560230543424) (lf 827437) (lf 827437)) (node (lf 1531272257522515988) (lf 1103500669249847366) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3408183) (lf 85769021243420))) (node (node (node (lf 172037) (lf 1026943867054456872) (lf 172037) (lf 172037)) (node (lf 135802505322647) (lf 1117015860944044118) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007367) (lf 7231817308207136849932) (lf 15504007367) (lf 15504007367)) (lf 3391869)) (node (node (lf 3288473613) (lf 9150611975841031946284) (lf 3288473613) (lf 3288473613)) (node (lf 106115624304824) (lf 1103500665089097736) (lf 106115624304824) (lf 106115624304824)) (node (lf 2007253) (lf 828753600967917590) (lf 2007253) (lf 2007253)) (lf 1026926274868150283)) (node (node (lf 837756402579759242) (lf 8412616119798322495546) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 14564270217) (lf 138002265882656) (lf 14564270217) (lf 14564270217)) (node (lf 3162383) (lf 972885277557686320) (lf 3162383) (lf 3162383)) (lf 1116978477548240924)) (node (node (lf 26940786663433) (lf 954873079279550536) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839052823) (lf 666607513789169672) (lf 5839052823) (lf 5839052823)) (lf 3506497) (lf 864785690750451752))) (node (node (node (lf 1237127) (lf 8412535047308448284716) (lf 1237127) (lf 1237127)) (node (lf 11585104751532957909034) (lf 123153758814298) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 59930564976683) (lf 7305676342096147333132) (lf 59930564976683) (lf 59930564976683)) (lf 85767946993675)) (node (node (lf 10403111059) (lf 7822284278442500816950) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 1130488178797658132) (lf 14161600707) (lf 14161600707)) (node (lf 2039929) (lf 891813891624452122) (lf 2039929) (lf 2039929)) (lf 116554004594699)) (node (node (lf 121506572181645) (lf 102263037837370) (lf 121506572181645) (lf 121506572181645)) (node (lf 182526178525196) (lf 138000118186026) (lf 182526178525196) (lf 182526178525196)) (node (lf 3244315) (lf 118759604731992) (lf 3244315) (lf 3244315)) (lf 8412535038512355262492)) (node (node (lf 1417261) (lf 8486511190180933402696) (lf 1417261) (lf 1417261)) (node (lf 16711885013) (lf 74770012176392) (lf 16711885013) (lf 16711885013)) (lf 3391829) (lf 1026920777309929512))) (node (node (node (lf 1400971) (lf 864785694911365164) (lf 1400971) (lf 1400971)) (node (lf 12953559213) (lf 9150621011627589025888) (lf 12953559213) (lf 12953559213)) (node (lf 61030076833871) (lf 7231799298206673846292) (lf 61030076833871) (lf 61030076833871)) (lf 126450682626059)) (node (node (lf 1237015) (lf 954863183674900534) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 1130496975025029142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056413) (lf 12348932128) (lf 2056413) (lf 2056413)) (lf 8456421387)) (node (node (lf 1297089473536073744) (lf 900825487046672448) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 123159128375440) (lf 16845226032) (lf 123159128375440) (lf 123159128375440)) (lf 3227943) (lf 8412616103305648078876)) (node (node (lf 12819226791) (lf 1035944469373567060) (lf 12819226791) (lf 12819226791)) (node (lf 8523620431) (lf 972852292208689160) (lf 8523620431) (lf 8523620431)) (lf 3424613) (lf 1026926274868150312))))) (node (node (node (node (node (lf 548869) (lf 954873077803057192) (lf 548869) (lf 548869)) (node (lf 1369129474381381648) (lf 1026937269984641108) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6510288929) (lf 972878683709308936) (lf 6510288929) (lf 6510288929)) (lf 3424615)) (node (node (lf 80999653353768227677749252) (lf 900814490588217388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356244535) (lf 1035953265735155812) (lf 35738356244535) (lf 35738356244535)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947)) (lf 954857684640038923)) (node (node (lf 1252047979033059334) (lf 100062672371766) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 56630687899719) (lf 1130512368188047382) (lf 56630687899719) (lf 56630687899719)) (node (lf 137455329837244) (lf 101166210220070) (lf 137455329837244) (lf 137455329837244)) (lf 136347495645191)) (node (node (lf 11476983971) (lf 9150539929242110165056) (lf 11476983971) (lf 11476983971)) (node (lf 5704933395) (lf 134704671424600) (lf 5704933395) (lf 5704933395)) (lf 3244331) (lf 954848888949997596))) (node (node (node (lf 1204363) (lf 123151745466408) (lf 1204363) (lf 1204363)) (node (lf 11437512780695877238806) (lf 116556689129556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363)) (lf 3252619)) (node (node (lf 1695883) (lf 1026915279752085548) (lf 1695883) (lf 1695883)) (node (lf 864796144299327646) (lf 1130494775062216712) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2023635) (lf 891813891221798932) (lf 2023635) (lf 2023635)) (lf 102260353220619)) (node (node (lf 118757323341960) (lf 7379562422871689527354) (lf 118757323341960) (lf 118757323341960)) (node (lf 1477229061188648968) (lf 137999849668640) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 3547567) (lf 891806189405732906) (lf 3547567) (lf 3547567)) (lf 136347495776267)) (node (node (lf 56628540137507) (lf 9150593972437638709312) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510330671253) (lf 138002266177610) (lf 121510330671253) (lf 121510330671253)) (lf 3391803) (lf 9150593952646429409308))) (node (node (node (lf 13221568645) (lf 1035953265466703912) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651826838) (lf 125352782102614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108012517094375590) (lf 101164465258508) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539325)) (node (node (lf 1187981) (lf 1116987273641803820) (lf 1187981) (lf 1187981)) (node (lf 4765294659) (lf 1130488178260787212) (lf 4765294659) (lf 4765294659)) (node (lf 8121147447) (lf 891813891356016662) (lf 8121147447) (lf 8121147447)) (lf 109960223178824)) (node (node (lf 18143888236557) (lf 954865382698156090) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979639883) (lf 137999849750566) (lf 58829979639883) (lf 58829979639883)) (node (lf 3326223) (lf 891817192172601406) (lf 3326223) (lf 3326223)) (lf 774704903586414620)) (node (node (lf 10994736873683535806474) (lf 1026930672914841672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53332287348809) (lf 7305577260705321746440) (lf 53332287348809) (lf 53332287348809)) (lf 3260743) (lf 1008900880973791272))) (node (node (node (lf 9740205138888510980100) (lf 8412553061706957799468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103916399583387) (lf 126450951569498) (lf 103916399583387) (lf 103916399583387)) (node (lf 109412288176133265261609002) (lf 882782497342357516) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 94560953106439)) (node (node (lf 1220629) (lf 864791191127326774) (lf 1220629) (lf 1220629)) (node (lf 6778560579) (lf 134702523645972) (lf 6778560579) (lf 6778560579)) (node (lf 16712130745) (lf 91262686642208) (lf 16712130745) (lf 16712130745)) (lf 1117009264881107028)) (node (node (lf 8117414155484147122316) (lf 1026922978078392378) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 647239) (lf 1130514568553513002) (lf 647239) (lf 647239)) (node (lf 3440925) (lf 7969885260326791331908) (lf 3440925) (lf 3440925)) (lf 837755298369716252)) (node (node (lf 3288702989) (lf 1026930673317609544) (lf 3288702989) (lf 3288702989)) (node (lf 6107586635) (lf 828753600028393480) (lf 6107586635) (lf 6107586635)) (lf 3178841) (lf 954865381221548072)))) (node (node (node (node (lf 286739) (lf 109958276907048) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 116556688998484) (lf 3959873587) (lf 3959873587)) (node (lf 1859683) (lf 7969849198544423469064) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 702640716170477700) (lf 954857685043019820) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1432179870104240182) (lf 1117018060370149476) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1007699) (lf 882786895388737556) (lf 1007699) (lf 1007699)) (lf 94567328858156)) (node (node (lf 819742003734659206) (lf 100062672404534) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 927851487757353094) (lf 137999044313114) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 14093884496544902529086) (lf 972868784883105830) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1026943869403299936)) (node (node (lf 15235113123) (lf 1026926274868330560) (lf 15235113123) (lf 15235113123)) (node (lf 14295916691) (lf 1130522266477199422) (lf 14295916691) (lf 14295916691)) (lf 3309873) (lf 85767947468828))) (node (node (node (lf 7158066364012550996100) (lf 136347495612456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015777091751) (lf 126450683035734) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789637) (lf 7969660049559096819724) (lf 15369789637) (lf 15369789637)) (lf 3449251)) (node (node (lf 1433759) (lf 94566456442924) (lf 1433759) (lf 1433759)) (node (lf 1581121) (lf 134702523547656) (lf 1581121) (lf 1581121)) (node (lf 2056371) (lf 7969876226739257507860) (lf 2056371) (lf 2056371)) (lf 1116994970222805003)) (node (node (lf 1269787) (lf 8412580091001303466042) (lf 1269787) (lf 1269787)) (node (lf 13490512009) (lf 16443179040) (lf 13490512009) (lf 13490512009)) (node (lf 3227913) (lf 7453376411968333201450) (lf 3227913) (lf 3227913)) (lf 819740897712603164)) (node (node (lf 819750800901554310) (lf 1035933474525855808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9003002017000365523092) (lf 630578716770140168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522875) (lf 1026906485403975708))) (node (node (node (lf 882786900221427845) (lf 126450951569448) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 16711622839) (lf 136347495776342) (lf 16711622839) (lf 16711622839)) (node (lf 2040039) (lf 909804095509102604) (lf 2040039) (lf 2040039)) (lf 3441023)) (node (node (lf 1812111379) (lf 7822257256844736544822) (lf 1812111379) (lf 1812111379)) (node (lf 5570650179) (lf 137998104920076) (lf 5570650179) (lf 5570650179)) (node (lf 7986798679) (lf 101165404782618) (lf 7986798679) (lf 7986798679)) (lf 1035937874518523976)) (node (node (lf 1279038238836817932) (lf 1035930175722405946) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624688778) (lf 1130511269750145062) (lf 13624688778) (lf 13624688778)) (node (lf 3162391) (lf 909834889216999492) (lf 3162391) (lf 3162391)) (lf 9150359765465805717532)) (node (node (lf 102815948431523) (lf 109959619199048) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526963769429) (lf 675614714117668872) (lf 66526963769429) (lf 66526963769429)) (lf 3457353) (lf 1116987273641295912))) (node (node (node (lf 1138699) (lf 837764097147093036) (lf 1138699) (lf 1138699)) (node (lf 9224227824150620029098) (lf 8456585306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315742821) (lf 909828289194442764) (lf 7315742821) (lf 7315742821)) (lf 105557411561483)) (node (node (lf 5704425477) (lf 900819988146356278) (lf 5704425477) (lf 5704425477)) (node (lf 6778691653) (lf 1103490770289606676) (lf 6778691653) (lf 6778691653)) (node (lf 1040507) (lf 101166478606368) (lf 1040507) (lf 1040507)) (lf 6040502283)) (node (node (lf 12819095703) (lf 1116994970223198266) (lf 12819095703) (lf 12819095703)) (node (lf 1695943) (lf 138001460478000) (lf 1695943) (lf 1695943)) (lf 3211553) (lf 837755301054070812)) (node (node (lf 12617883818) (lf 1035937873914544200) (lf 12617883818) (lf 12617883818)) (node (lf 15101305045) (lf 7969741112153366380552) (lf 15101305045) (lf 15101305045)) (lf 3473755) (lf 102261695397928)))) (node (node (node (node (lf 1106053) (lf 116554273030184) (lf 1106053) (lf 1106053)) (node (lf 417813) (lf 1008922873220038740) (lf 417813) (lf 417813)) (node (lf 7181492323) (lf 891787500392595464) (lf 7181492323) (lf 7181492323)) (lf 3539307)) (node (node (lf 139271) (lf 9150539918246993887276) (lf 139271) (lf 139271)) (node (lf 106115691405487) (lf 1130480481410842632) (lf 106115691405487) (lf 106115691405487)) (node (lf 679987) (lf 7231871355800711905300) (lf 679987) (lf 679987)) (lf 1116987273641295883)) (node (node (lf 12416376969) (lf 1008906379203444790) (lf 12416376969) (lf 12416376969)) (node (lf 1035941177349128326) (lf 138001058578458) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3227907) (lf 909828290939273254) (lf 3227907) (lf 3227907)) (lf 1117015861950873696)) (node (node (lf 368681) (lf 1008911876090445888) (lf 368681) (lf 368681)) (node (lf 46734814781461) (lf 1130514570298343492) (lf 46734814781461) (lf 46734814781461)) (lf 3506485) (lf 85770363387932))) (node (node (node (lf 73733) (lf 7114276904) (lf 73733) (lf 73733)) (node (lf 135802102669463) (lf 1026943867054456918) (lf 135802102669463) (lf 135802102669463)) (node (lf 13208400242012121219142) (lf 6272586616372495335436) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3187075)) (node (node (lf 1187857) (lf 1008900882987483180) (lf 1187857) (lf 1187857)) (node (lf 175926222913568) (lf 1103490769484300296) (lf 175926222913568) (lf 175926222913568)) (node (lf 9224480056518695862450) (lf 101165136347158) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105559156588555)) (node (node (lf 10404369013426299748362) (lf 7822320309438543102010) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1646789) (lf 138001863180320) (lf 1646789) (lf 1646789)) (node (lf 3195149) (lf 12348932144) (lf 3195149) (lf 3195149)) (lf 1008892084880736284)) (node (node (lf 8486322024707295297670) (lf 954873077937373256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106488855) (lf 7453115184498247565320) (lf 48934106488855) (lf 48934106488855)) (lf 3375425) (lf 1116978477951549468))) (node (node (node (lf 319495) (lf 136347898544168) (lf 319495) (lf 319495)) (node (lf 34638576115755) (lf 1035951066443415642) (lf 34638576115755) (lf 34638576115755)) (node (lf 2040009) (lf 7231871351402665394188) (lf 2040009) (lf 2040009)) (lf 900805696441352220)) (node (node (lf 5570224147) (lf 8486340043499488362550) (lf 5570224147) (lf 5570224147)) (node (lf 14161584323) (lf 1103500665357533196) (lf 14161584323) (lf 14161584323)) (node (lf 16712130743) (lf 972862187813208090) (lf 16712130743) (lf 16712130743)) (lf 109960223506504)) (node (node (lf 103914386186381) (lf 1026922976333479994) (lf 103914386186381) (lf 103914386186381)) (node (lf 182526178574404) (lf 1130522264866586662) (lf 182526178574404) (lf 182526178574404)) (node (lf 3293463) (lf 972886383511928902) (lf 3293463) (lf 3293463)) (lf 7379517370382741323804)) (node (node (lf 837765199746654346) (lf 1117002666804461640) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12691900407449987498056) (lf 6125012661583527231496) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3457357) (lf 100061329932328))) (node (node (node (lf 614411) (lf 8486367059599694495788) (lf 614411) (lf 614411)) (node (lf 12953559227) (lf 9150612004428334268512) (lf 12953559227) (lf 12953559227)) (node (lf 7315693613) (lf 7305793435686459179020) (lf 7315693613) (lf 7315693613)) (lf 125351036780551)) (node (node (lf 14295474325) (lf 8265096208204882935862) (lf 14295474325) (lf 14295474325)) (node (lf 1026937276696404162) (lf 1130488178931875862) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2056379) (lf 118753161773088) (lf 2056379) (lf 2056379)) (lf 7114244107)) (node (node (lf 1297089471455658000) (lf 8265042170506912530496) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1843401) (lf 134704670638128) (lf 1843401) (lf 1843401)) (lf 3178789) (lf 7822320292945868685340)) (node (node (lf 12617883788) (lf 116554273046612) (lf 12617883788) (lf 12617883788)) (node (lf 6510305367) (lf 882780298319101960) (lf 6510305367) (lf 6510305367)) (lf 3490145) (lf 105558888153128)))) (node (node (node (node (lf 1597573) (lf 116555346772008) (lf 1597573) (lf 1597573)) (node (lf 34638307581975) (lf 1026937271729553492) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181459491) (lf 6124985642184786214924) (lf 7181459491) (lf 7181459491)) (lf 3359091)) (node (node (lf 1433745) (lf 94565114232876) (lf 1433745) (lf 1433745)) (node (lf 105015911309487) (lf 1130485978969063432) (lf 105015911309487) (lf 105015911309487)) (node (lf 2007267) (lf 882786895388868628) (lf 2007267) (lf 2007267)) (lf 100064014286859)) (node (node (lf 14563844233) (lf 1026920777712959542) (lf 14563844233) (lf 14563844233)) (node (lf 48933166964745) (lf 1130514567479771162) (lf 48933166964745) (lf 48933166964745)) (node (lf 3293443) (lf 7969876236634862157862) (lf 3293443) (lf 3293443)) (lf 125351439925259)) (node (node (lf 827397) (lf 1116998268757950528) (lf 827397) (lf 827397)) (node (lf 1531270608053633044) (lf 134703462858822) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3424567) (lf 1116978477548650524))) (node (node (node (lf 4630683653) (lf 1035951066443415592) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 123153758814294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007335) (lf 7305604284502109274124) (lf 15504007335) (lf 15504007335)) (lf 3416479)) (node (node (lf 2214731785) (lf 1026915281496997932) (lf 2214731785) (lf 2214731785)) (node (lf 12953567420) (lf 1130522262853320712) (lf 12953567420) (lf 12953567420)) (node (lf 2023543) (lf 882787994900496406) (lf 2023543) (lf 2023543)) (lf 105560230330375)) (node (node (lf 837755303000948874) (lf 9150485882748046737466) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1646729) (lf 134704670638112) (lf 1646729) (lf 1646729)) (node (lf 3211535) (lf 909835981346619440) (lf 3211535) (lf 3211535)) (lf 85770363011100)) (node (node (lf 3288670217) (lf 9150539933640156676168) (lf 3288670217) (lf 3288670217)) (node (lf 1777753) (lf 6124985639985762959368) (lf 1777753) (lf 1777753)) (lf 3522881) (lf 900814488306286632))) (node (node (node (lf 1368199) (lf 819749697295401004) (lf 1368199) (lf 1368199)) (node (lf 11585104751532957909018) (lf 1035953265466703962) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61030076801067) (lf 7453250294686092181516) (lf 61030076801067) (lf 61030076801067)) (lf 85769020735499)) (node (node (lf 12013723795) (lf 864791189785149494) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 137998641659924) (lf 15235342531) (lf 15235342531)) (node (lf 206716307161176) (lf 909828290133966874) (lf 206716307161176) (lf 206716307161176)) (lf 116554273030155)) (node (node (lf 846763051944411276) (lf 8412724206189379584058) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1695823) (lf 138001058709546) (lf 1695823) (lf 1695823)) (node (lf 3277083) (lf 7305793463174249873470) (lf 3277083) (lf 3277083)) (lf 8486322014807327686684)) (node (node (lf 3288703019) (lf 1008916274808094792) (lf 3288703019) (lf 3288703019)) (node (lf 15101272265) (lf 101164196823048) (lf 15101272265) (lf 15101272265)) (lf 3424597) (lf 1035927976698888232))) (node (node (node (lf 1663115) (lf 7822320301741961707564) (lf 1663115) (lf 1663115)) (node (lf 12953559197) (lf 1035951068054077536) (lf 12953559197) (lf 12953559197)) (node (lf 69826438324303) (lf 7305586274501646270484) (lf 69826438324303) (lf 69826438324303)) (lf 136347495235595)) (node (node (lf 47832446984211) (lf 954863185017077814) (lf 47832446984211) (lf 47832446984211)) (node (lf 1026937276696404100) (lf 137998776008726) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2056381) (lf 891817184522125344) (lf 2056381) (lf 2056381)) (lf 123151745499147)) (node (node (lf 1335331) (lf 954868680159297600) (lf 1335331) (lf 1335331)) (node (lf 1728595) (lf 138001461477438) (lf 1728595) (lf 1728595)) (lf 3260711) (lf 8486403079600620503068)) (node (node (lf 35737416605737) (lf 116555346788436) (lf 35737416605737) (lf 35737416605737)) (node (lf 8523571287) (lf 855785093397463048) (lf 8523571287) (lf 8523571287)) (lf 3457381) (lf 1035933474257109032))))))
set_option maxRecDepth 524288 in
private def p21986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c42720c0b1055938fe03f834c9c7b030c0608aa49c7737142704df39be602dc06080bd15522b34021809180f2024271cc03500c938de5a98435173514de31c85369bbf377c1014e3596222c7c21a8da11639360e24c84fb1b06187a716c53d0131386670c857c9b3f2d4c55d8e2d0182367a29ac53d0c6e14d2715c079008602320b3c4ff09fa010c02281668af70db4715452186ca0da45cd40078af6160428885210a5617240034e338a820262003c00700d138c631385c49c5f05fc0ed4e2d830a06aa715c079069938a627f84f7095e128c12282c30549389e5b98e25859a0ef41864e179b9a07ec6f1c02903b52d7e0fd81da96030d941b48acf96ea36845b9451580f6378a04bc0971c0a37cc347851516be1a3c04b851503fa13fc27b8075159e0b0c15282a9043608ec0b68b009bf32c746d08b1e95ab01940018100959f1a3c04b851516d91d2603f836d016914567028df303fa017c27f84fd09ee08bc15681af014602c40b6802d02fe05941a88e170a2a2cb458a8acf16ba2dd40a383eb03c61d2228ac0551c2a389456a81df0a292b5659e8ad5163e030c0a3836b1bf1389627f84fd02ca2b345898b2916ce079c0a383eb0e91385e0b780a31be6385c57e4e1f9c36026228ec51d01312cc6313855296032c045988b1700aa034c06181011c3e386e2a98e198c4e150228ec51d0a85081604c8545040a163e290858e800f001c1854e1580e601d4589409783fa13fc27b809705520ab411782c29bdf18dc2a740979c2a07f402f809d012e06bc0d8822f1c32010c228806c812f1a3c0fe80791bde385470d807502de027427f81ef012e2cb457f836b1c462ab402180909bf301546fc4e2380aa00dc710c0bf1c3b01946eec0991bba14aa04bc68f03fa01e46f78e151c36060c0b6816f016213fc0f7805f03be38747108079012e030c28a834d1679388603a82030b12144429e8e1f960201541b580989c3b08bc0d74e1b83fa017c0d7822f16bd157e30c855e8a2b01d41b284611156071c2c285150a7e026406183eb161d38665b681bf1561385e0148df7005a02c40b7835115fe2bdc58481df08c20fac4554e1589fe07f403c8def03de0074709c079018e0242703c7cd0fa211ec3e54def89ee384a347c4ff09ee1a3c70380791bde07f40f78e13830e076a708c32905f5380e0cd8a369bdf381c7018b5b1bde06ec560805b008636426f7cdef16f9147628e8555020137be5ad81811c0e01e434781dd09fe13dc0f781fb03b600a46fb8b2300e6376c6f78e0f80ae13dc04c8de10a820abc28c82a50afa086c0d44e0d80f2023a5c4cb890af5382e31b857a9c13092c1614e079c0a1a3a2adc6390ab5381627f81f69c071a3c27f8e01818e07da2e1c6370b8537fe31c853e9bfb15b40bb4dd389fe13dc6e94dfb82ea02646ee856c827b13dc03d813c9bb312bc251805d00be09146ec4df981a6026429e853f0a82144428a85190ada156c2a98177026a0fdc0814df782da3732347c68f1be62da40ef8b7c9beb155430c857e9bdb04040328dd78a9e2e2631b852a95b315bc2a5c6390a951a3e5c48b7d0d1e375c27b81b916b62b6411782ac8d1f37b43474ad99bae07f45ad81b916f91a3e347809d02de05b45868ad9174e36845d083bd113137ce27b8de980fa37a26f8c5210b0137b605180b102da2c8c1f58dec9bdf030c5a1460f8c7e183a6f6c34d174d37ae2c080990a4215126f1c4f71bc537a60fd81d69bcf01ec6f14de5830a06a26f1c0dd028137861008ddf813216246eec6370a792b665918b4315b213fc27e83eb0e9205940b1804901212b660a18145028e2bd456c80490119376e1b38363174236845d34dd989ee02a405582ac9baf1f443e283ff0f85375604e809f0559374e04f82c3055136fe2608dbf0a1d374603082d30625373e0238d888c931324294c50f0c9214a431dc63b09f5373627b8d7d80f605022d1c3cb11450a9e2608d7c854b0a9c05782a48a4f149c2d14dcb84be1694294862909c1062e0c4818b096d149629286329b7f36fc3244dc98986137a6e3c0e7024d36b66d685a49b8b18ac6e1c63f0b25138e31584e28a47148c31684de9b8318b429185bb056536fe294862909c536f6174839a9b7712e412784ea9b73135c25c824d09d516de29485b69b6f177c1ce4db58b6e166e325859a9b6705cc15a4db181ee058a2cac595056a148c2dd4d97843213ec6cb85948c4708240d282228bd7188c24c45df8c5e177a2b1c5eb0c96158a2edc5db1b5f192c2f54dad8c9618a26d5c62f0b2936a6266828b0445369e1e18da587020e6a6d1c01b00560be263ccc7903ce34f26d0c07f06e20b6c1a84d9f840615ec31b858884e713dc1394d9d84fa141a6cdc061061d36662e384418c32155221ec43d088212da6cbc62f0c8136560308371061d364e02d8d91867e01b26c7c4f712e136361f58aba869701fc16a834a9b170dbc030832905a60c426c4c05b01920ce40364d8780b60dbc197831086970db41a54d8589f60acc31e863f0b71360e325863a9b0318ac2fdc63f0bf535fe279834507d935f6270850f0c5235ee325864881cb039409d4d7987a613926bbc4c709c50e361c6838f005d35d627a820f050e09720dbc18703f206da6b9c3c71add35c66b888e907a6240a6b8c3c9079623aa6b7c3070645) (q (ReplayFast.packedGroup 6 0x5b428a805309fe13dc57c8b03017e0afc6ff81bd05623a1c350828d0d853a1e28a8af902da2c0c1588e7d1d0b026429e86370b12081a741c1bb00c939f61b18367161236845834dd382da014c10f8dd3166602fc032852b0c6e14f42a78e7c9d03050c09f4e7d82da2ccc05f80531cfa2bac0668103077a2e2c6d08b8d00ee39fe1b180989cfb05b459980bf0162028c029866915a601c404c8363069a2e326ffcb6f043e2bfa2e5c015013237fc289456180e615822dac5b50b95158614781330b6617d42b045358a6a026273dc53f013139ae05f8b269cc7033c0668b110a2a2bea360c07d1cad18b671c81748b6f014c05c808700ce385c29c45a781a604020e2c0750389164e0ff82b6880310042c945a585120aca2c9c5a50896023c0318e7b049e092c73184ed09ee26cc4b782890b6d10067318197032206fc225808f00c639ec12585a500a6145403d84ff095e128c27b8a67080218b410582170c5e24cc43585bb056e0acc05f82850492395c73e81f50cd22b8a200ce630896023c0318e7b0b4a299c316862f0b7618ac31f85a70b26065c0c881bf0496014c28a807b043612bc25184f7043239ac05f86c105660a14144824912b21aac73e84010132150431385531cae2bf40668e4a9caf13dc72b4e7d89ee1aac73e89588d8313b427b86c1133a24cc1318e7d838e161431c853f08020262735c08f0a2a112c10d84ed09ee2be415b80cd0d8224cc73582628b4b13b4731844b011e018c73d84f712e2092c4da824f152a16dc28a820b09fe065c72f8e7d0c96169413181c103dd39f62c886290432139407383bf024d16de105825f037e16da73dc515095e128c0928df3048539e63268b218c7e169a58bc053017e05d40808b310ae12b760b681fd0551023e0478add162e39e45504b179cc6112c0478add161e2c540de8b171622092c0908113045e2bdc58c8b210562264273cc11d162d199e27e86669cef01841b782d3061d2c861da8b209ceb0cb418a408f962a13fc27e80e702c62c3c2258b170496398c047877305622c640dc822f1621023e58784ff09fa039c0b1844b162e092c24e84ad158e01e473b83ab1cea0ac458c8231024e010c062808e9cef2c5c7318123037e2a8273ac0ed130939c673485ba9caf061c0fc81da8897395c2254e6f89c2397627d862b0c7e18f272bc4ff1cae397414282be9cb3006c0218169027d363e52883f715052546105895104312db671d821892a316642e0863514cd149629285e28897112c27b89591b1e0ffc4a8444b889639ba533c4c109c1199e20383b5081a28ea2f6c63f0bd9112e5b684cd041e398c276866704be16a4317859f0446066c0d28e731b96112c53383ff1491372e53083ff1485199e26684ed09c218ac31f85a70ccd2db610784ed16da2a542638dca96db39644da8e6309ee09445bf8b1702da0ab40fe8b4b03722db272cce6309da39bc107825f0b4a192c3148e711ce639640cd845315193966276820f04be16a4317859f1cc639640dc8da89ce72a5453683ff149d39c626384e09cdf2494736c90f07fe241a735c1c702022cc42c34e698c5e18b2733c5450131399658c85151605398e41b885507fe20b22eec63f0bb9398610582189cb7076c5b04e57855e13dc72d8e571b1d397627b8e5c9cbf13dc43588c9051221e272ec9331cb7396c143828d1369396e492828911cd396633385b7856616dc2d24e578516236272acb8d06ca2e42703c07b09ee381a721c16d0559381e0ec81d7005202bc6e6451582d61452334c07b09ee19a26e9c07b09ee00cc01a8ad315d619a606d8153027d199e107828d04bd01be037868f1caa1f443e686690cce381c721847f0f9e130422884490f9211bc2098dd31c7a377a6eccb1308c22c7a6e9c7c509ee1eec6ec84fd093a13b42568dd300da011402383af04161f041c18d829cab025c03781b91695374e04e8dd29b1b36345504e4786ce0d8c7234df381b637da037cdf300dd2b1e72a8e57158a05145634e578296051c56e4e5595be2c3c0a48ac89ca313dc156824b055137ce0dc8e510d1e068c02b84ab0946381c3e68669088e11fc6d08ddf1be6030c2308b3c9ca702646ff85848b0718dc2c14e5183721f42726c1e703be2b3228ccb671b422d92288c0570132150428c857d0a7a14442c48e4c9c1f01f40fd84f703ae076c0ee817f1c1d393627b8e4d1bc9393e313857c9c97040457e4e43889e381a71cc5711c2f189c2974b5780ae06f471c406f8d1e025c27b8e4916ae01bc70b816f0a2a08c458882a5164e0abc08b8113154e2b8402981451bf5385e04b834180de2d5c1a0406f89ee01bc039807516222d140b68e1696af030c59343419c96025c57d80550d1e392404c853d0a82144428c856d0aa60d045a28b271c86015427b81010206086c15282af02fa0ef41fb83fb16a229bc6d0846116a50d06721805509ee01f40fd81d703b6381400e8023037e2a9c062806d06820ccc5ab8b51076e040a725c09715f601543478e4909ee392c5a2807d03f6075c0ed81dd00522c9c6fb80c3162201cc6ef4e4b812e2bec72180550d1e392427b8075164e030c04c853d0a2216247258e4d84360a9415782069c97015403a851d1c930d941b48e4796a636845a8410980aa026470d81089c87032c0698e429c8b192c2d24e439bee) (ReplayFast.packedGroup 6 0xfac10d8b7506a200b40d741c987d205c404b8b33039205c4360809707d2035470a805309fe13dc5a18d79013215045878b29057e189c12c89351266171423085088a4300dc22fc1bf00c907261f48b4300a603540b883e9012e1b045998e1503922ca42308d790132150431385c50a12117c58745099af202c4051805308f62cf46d0835116760b1416a830b063a2cda22fc25902e21b0427f84f703de077c43741c99c2a023c59482590392161431c853f1af202620e4c4f7039207fc3f7445b8a422e841b08ba687d33a2c06a81710d8238540298097037e1b0404c8ddf0a7a18dc2c48e2f03be2d82168ce151626061429d42cf86c60d9c6fc422186c60d9c5c68da1171505c629a80d500a605c45ad8b231bb601cc10ec0990a7a18dc58141718a6a05c40b7805309fe0dac15f821d059e01cc04c85410c4e171411082d1164e2d345a98b47069314341a442d1830206ec168434985620fac4d042d186d6014c03980990a82189c2be84ff02de0afc29d81a9086a086c1f4850d05a20d2459e83eb0b150fa621980b1015e02a405184f717162d840ed802d062d0b46286834905620b442c5434980e60dac4d08b2d05a30fac5ba42cf89fe05c40b782bf06d603545888b19161e2c5428681bd05621b0c596421d82e205bc1b580d500ea08745888b19161e2c540de82b11659096e29587d2844302c405780a300a613dc1a18351005a0b1416a81db16c62d141108518843b0dac29a805300e602642a186190b6214fc31c85d30b0a05c40b780b101460d3410e4221886a1a8210ec07306d613b427b821d169a2b545c683eb08c225640e38a6f0692096c28482ce843b13b427b850d04b22574149897107d60fa422f845b16a6088410e8d8282e305c406a80af0146014c27b8af715f601cc2ab8e7d05a22bf40ed802d03762c3434d853b01822bfa34dc0b1015210cc21a8317160d14ee6f581aa85a305c4586817115f639f42ab80d515ee01cc02984ed09ee14ec58483eb08c229bc4ac850904b62be405f80990a7e18e42c285d3038e0d24167c479059e0b446c14557815e028c27b817f030a076c57e417182e21a6c2ab88d29af30d941b48e8891a705c44698b32965b014c0608e8491a705c434d88d301aa2c3c0398b2d01822d0c596836b1c1e144459448d3837a2cb23e9c311063201a2310c63f0c4212622abc0d50aae2c3a2bfc2890fa5155e10f80530b4e155430c857f0376155a34dc171164d162e27b88d3050e0a2c4ae452f89ee23844d0828d12590d061ff892a82e305c434d852f01fa0d045a3454f85a60e9417c452f89ee02fc06a80af0146014c0dd85810a5614bc31b86270a9e15c42c5817d1af22c5410081dd03be075c5894d7981a6040c5a7c3f707f620ea581c52b0b012b8670b858a8d3713dc157869b04360a940b84ad5815e028c27b817f030a396a0b8c0fd01aa05c234dc0bf01aa014c34d8b1100e6169c2aa86190a86391c04c4acb817e06f4007469b817e06ec0074581806e014c741453b8162028c1a640d5816202bc05184f702da160434d8b0301aa2d345938b4f168a381c0ed81dd005200b409f835102862d4c03b853b05622d1a29dcded1cd605d458b85731cc61864570853b0cd2021c56540d58d8215ec74580d48af701d403880770a3b2b342bd8b6681ab1b0402980d5165202fc04c869b0d822ca405f816d16c22c0c29e85410c6e189c2b685531ba60ac45ae40d58a6a2c0c34d805301aa000c28e40d58a6a2c0c34d80a300a613dc06a813f01961472564c543013114d60318ad481ab018c56a816d02862c0c34d812f0802014c04c853d0a82150c06a86370c4e186429a856d0aa616c40f081c3020e2cb45b7817707f60a4a06acb030d3605b428a8053095e128c29e85410a8618dc31386190a5615b42a980670202041c06680d515923a040bb83fb1226090c1278a71043237146bc4ac9959219a456f45358172014c29a8086960716040b680b1015e028c02984f7160639ac5a68b271c8e2d3c5a28e0703b60774016835116a601dc5a382b1037e37825a7c5811c8e39ac097840100a601d404c85410c4e17145a78b5308c22d6a6f6c033006a2b2c3348ae0969f1604723869b0162028c0298da106a22d4416282d5077a0c2418e8b4e96073a2c58185c50c4e150436080531d0e2ca405f8ded00ee0262743cb030b8a189c2a0805300c601d456a80989c5f0ac41034b03960637b6360821b0d3605b405880af0152028c02984f7035e06d4014802d027e0d440a18b3d171a2d9c05f8075013214f431b856d088a05d45cd828b050e0ef44aa4b038d82086c34d812f080202bc0548053160611840da8433088a38945b24b0384361a6c05780a900a606d42198e25088a2e82350c31d06151a6e28a858115f61b0457e812f080202c40518b0d08c20d3458445818a2a05b42c08b0315f202fc35084af0946068c124805309fe0afc57f81bd05621a6c743458180c6160456ac0bf1c7a2cb22c0c1bb0d42003a2abc0af014613dc6f281a91c5e2ca2007c0530aae17d42c081a9001e00146f6455780a614cc2ab8ad49d170dac6ed4e199c3206b2469c4f712260a244694e89967a368459d4e818ae61554051805309ee040408380cb07ee04fc0a181769ba7028c02984f7020205d40658e808d431a840dd8dd28d43))) (q (ReplayFast.packedGroup 6 0x50c28a800700a60aa415681db055e086c3e98075013214f42a086370c4e15b42a9817502022be206ac007050a029458a8b1f162203541b2817e81ab06f40528b1f00ee001c7078292800f029405184f7000e2c6403d8141005603541a78b8c81ab0294003840101aa2d343608b6108c205fa06ac00716de029458c84f700f6028c0a080db15d614d45ab852b0c6e14f403b80531cfd001e06a80070d82368403f80a5014613dc162830f16390b1603f80a309ee0d0c18780a500a62c5457b8e15164603041b480990a82189c2e2836d0b4e0b1416a8b1b063a0ef41844343814a014c28a8b151c2a2c8c0608369013214f431b852b06da169c16a8b1b00720c74033400781aa36841a180a5000e2b3c58e8b510182145456d400781aa01fc05184f7000e0c3e4ac8140800f0d0c052805316462c545888e3506d203040de836d0b4e0b5458d831d12e2001c00581aa81ab0354360829309ee01ec051814101b6032c01580290a6a1454284805308be2e6c5848af116ce00d403a830f1d160262187c05f00a614f42a086370c4e14ac2a9806702020c6410d830e88bf0354360829309ee01ec051814101b6032c01580290a6a1454284805300ee39fc05284010d82017c029853d0a8218dc313852b0aa6117c2308b6515c6392c01a821b00ce0c64187c1af01660c3a22fc53d0c6e14ac02f805315ea2e8401a80670632111418940d58a121bd429a851501aa2c0c56740d58dea02942008afd0382117c06a8365068e155a22fce0700ee13dc03d80a30282032c29a851500a6026429e85410c6e189c295855315aa234c6f6845e91a701dc4694ad580a62bfc56a8b4695fb2bf458b46f5814a2c8c58a8b1f162201dc1b280c100a6026429e86370a5603042c0457d83ba080a284c57d0d8214d414984f700f6028c0a080cb0a2a0c0422d80a50802014c37a80770132150431385530a122b965b18b0c8deb014c5b38b0900ea0ef42d8469b96ea2d742308b7c8afb2c1c03d85150a6a13dc051814101960c0422d80530dea02642a086270aa62b9458385150dea13dc03d80a30282032c25784a3049214d4180845b0afa1a6c70388d383ba234a37ac4a3060212ac2238077174e2c2471b83bd0de9234e0de80531bbd1a6e5ba8dff15fe2cb403b81088afb2c1c28a85350602116c029857d0d362c5c5ba8075030a38dc4694b078602128c2558447014a2c8c5888435014a2c540de850d10a12b6e56d8b0687cf0f9c6c14b0396a62c2456dc1bd069915f6166836100ee13dc03d80a30282032c28a8053013214f429f85410c6e18e4313852b0a26154c2be8b4315b62b965818afa95b713dc03d80a30282036c065851500a6061400a803515ca2b6c0de821f1bc92d0e27b807b0146050406d8b5d15c62d5c5a24afd89ee01ec051814101961454052840100a601dc1b28461168a2bf410f81010aaa18642a18099017e2ca258bc4f700f6028c0a080cb0a2a014c5b48b5b00ea3a2c2aa86190a86026405f8b428527029414947d395fa2c5c594469b894612ac18084470fa61a6a5adc053161a2b545ad4b6388c22bf256ac21f02011f4e5b4843516891a6e5b48b4515fa143410f89228ba7170c295458b80f6378c0a040a58a6a0292297c58b0a5d029674580a48aaf13fc0bf8b6900fa395c5ad82bf168606f415887f8814b01cc02980990aae02922a2c05f065a1a6a052c0a5014615145be8097168e174c5b98acf06de1f4c5ae8461037620da3e9c1fb0fa5174e04b8b4716fa12ac2518301086a111c0dd88348a8b01cc02980990a8a17d430d85d316e60dbc0308b6f16fa1434241832d08660c522e9c0a515aa1b042e98b5c95ab0c0425184ab088e2dbc5a38ad516f92cb61de8afe8ba72dbc2e98b7c964f29bc52c83fb14612c0e1de81029603386404c4ad5886a1434535497180a6026429e86370a5601a4002853a92b300ac1a745b18132386c081423b84760ab22d3c07f06a1155e29e86370a4314ac288c0530a410d3610f800e814b0294148c36d1c7d05fe3478b90814f01fc059834c814b0fac7458073014e02945b3817f171a07f42d3851082ff0fac0528b67174e3a2c039805304b214345ba80c10132150c30c85b102fe0a42052ce8b00e6029c02983eb16ea03040528e57174e07ec5c6850d016602ac10e84331cea38da10ec0990a8a17d430d8482814f0fac745807300a6029c2d38098814f0fac0538b670146014c27b85410c4e154c2be8959171a0ab410d821d0aae2d4a4acc5430c3216c45d382590a1a0a445ba817f85622cf2053c3eb174e3a2c03985a7014e05fa2d3c0c116e914465a98b7504b706f4288417f80a613dc03e8e5703b62d4c011802d02fe02640dd80370a7a14ec31b843304b638da10ec0531bca06f45ba40a7814e0fac745807300a6395c10e8b528aaf08ec2d385568d431a8404c48d3837a14ea3e9c4f700fa076c01184ff09ee01f40eb8e01016901be0ef806e8d43150470b80688d37111418a40a38a6a028a2e9c4f704b214344ae455787d62c222a3cb0d06ca2c22284c3bd07d3014c0814293880207266ec8b2282e3151c04c40a382e20724051809716dd028e0e480a301ab2c045be40a381aa05c43608e1500a602642a186190b6203540e48b1502e202c405780a901462df43608b5d04b213dc286895d0526) (q (ReplayFast.packedGroup 6 0x21a184c05906110c3602c830c8357015c0d541ad80ae06b2081c0550205041602a8104820f0154083425d89ea09721f6c4f307d9098e27a826284c313d4130425f89ea097a287c4ef0a1d161631785ea8af318bc30345738c5e167a2b5c62f0bf9126631f84988ad318fc2ea45658c7e1592218c62708611536313854c8aaf18dc71645558b8216fa2a9c5c10b5d151e2e085988a8b17042b545438bf217da2a0c5f90be114fe2fc85e28a7b17e42ec45358bf21742297c5f90ad1147e30e86128a37187430445198c3a175a28bc61d0b9d145630e85fe88bb192c22e45138c961832285c5f50c3514262fa857889f718642f944ed8c3217a2275c6190ae5100631c8400895f191c27d449d8c8a13ea24cc63d09f511f632184fa88c7190427d445f8c4a126222ec61f0931005628f801488b7146c00a44318a2e0052200c5130029059e05f805302cd0f9e069810180aa04021d8c36f0a89025603c8094835f017c0d7434f80fe0d3a0d9c05f036506c602f81b0836b017c0da41db80fa076a0e9c07d03a5075603e81d483af01f40eb41d980fa0762138c4f704e10eae25e83aa86230184188410f80ba043a046c0790119024e03c8092875f12ec21843ad897a0ec21d4c4bd07590d4625e83a8869312f41d7406d80b601b21a1c4b909d509d627b827484df13dc13740e580f6039209dc07b027504e603d8138827f01ec09f431380c20c4a18ac06106290d0616d8d94836f017c0db4317800e2afa187c00715750b460038ab8859f001c55642c5800e2aa2149c007154d08860038aa48403001c54f41c9800e2a820b3c62d00c905860608b5682bf09f40f7414182c214140af413d81860ac410040a380c20c5a04cc5f50b65025e1fd8898811f02645c2808f013204bc25784a30a2a090c22584ff0576025c5bf4099811e04bc00380991cca2acc5c68b3316de0154110409989fe0afc0478515000e13f404c8abb16ea2cf458482b102462e8c20683b5080e263204cc1670d82017c27f82bf011e028c0e4811d02460a4c02a813d015e0274036831906c6026456f8b41019a0ed4187409989fa103436080a30282030c158805500ee01ec27b8099027e050c6fd414189ee2de41da8407131a25341448a3e8133015403b805f0052032c0d781b1043610cc08085550c32150c2e3809901860cbc713413d811e13fc15f86c101460a4c02a81c900be01ec27e84f7027a05040b480cb018a01b418c82cf058a0b44187c1030aaa18642e38d89065e2cdc59d82c906110b461da8b40859f0cbc22d42c5811e04f40a1829300aa01dc16280c3056237ea162c6c116f21a6c333429380ee13fc15f808f0a2a2be457f82b1058a151c14942c58d822b9435f40a380ee14540038aad1c7a2a7c55280550562028c54d80cd06c6026429e85410c6e189c2b6855302fa0404081821b07ee14ba051c00715522ab427f84ed09ee19a454b81f303c2397c438887d10c2117423180a282cf023c28a812f000e059c1628e6515662e345998b6f0443047403b80c315d603340918b8f04420ed42d842c5811e145425784a3049213fc15f800709fa127425682c515762d4c5ba8b3d1612072408e821f05622bc409183ab174623741cc8d89172d0b160478515095e128c12484ff057e14bc097834508950a4e28a8af915fe030c15880990a7a18dc2b6817d080e2c2a12dc0cd0201095e0038ab08393011403d84ff09fa13dc72c417f88ae094a0b3c05500ae2bea047c1c90d82023c0e486c100be001c27f825715662e345b78b6102fe1184064825b00da0114021816703de3934563874c84b7001c19f8ab284af13fc15f81c90d82095c5ba8b3d16ce0ac412d4257839213fc15f82c504ae096414980c900be3642162c4ff057e1b045b486c116ba0d24594429389ee01140218167158e1da41a2876a84af1b0400384f715522ab41498aa48393072458c8b11162a2c3c0618b1f00ee015c16780990a7a18dc2c481b91c5d072612b8b8d00e639545bf8b6f1666030c5a68057013214fc31c858502fe001c559805b01920cfc0e4806d16c2006416241c9800e2acc27f84fd030a11840e381dd03c22b4c0e48e2a858b032402d84ff09ee0cfc036801d008607dc0ec425789fe0afc12b8b5316ea2cf402b82b101862cf45d3807309ee3a2c2868099134224d429e81310c6e15b40ba425b84b20b1212bc25b09fe0afc12b800715822a946c682b10a1a268212dc4ff057e001c12d8aac858b13dc496834112690a4e12c82b112660d14496425787d613fc15f84af0946095a12dc4af09460fac12bc2570a5e045c124425789fe12bc2518241057614ba0e4c11d02c50356011801d066601b2052c75305161d92051c50b04ae0f9a047c1c9011d025e1a2852e800f001c29a809701aa01fc05184f7014a0504015835101660d7c14940a581aa368400380a500a612ac2518b11163a2c540de868f088e0da421a82d10cfa383a06ac00701aa028c27b81fd055a08bc15484ff0585035629a8007014613dc06a807b028200a45af825b000e0294200805300c613dc347869b06d20d94724847d08fe14640de87f30386367a12dc0d5000e0a4c0fd825b00ea01dc5b3425b814a100400380d5052607ec34d868f00a6026429e86370a562d0c230825b16a50a4e27b807b014605040658029027a) (ReplayFast.packedGroup 6 0x184648812119f5325e10f8aca8bff17fc0324c7d8ce6378c5e280611a9a0484656467386322f146f1831d18fa04843394c7d80ba31f41de8c968ce70c746f1805f00ba331468986731a61325e1b3800700be01740288cd518fa325c5cb840b1b2a327c61480710005378e5e28dd9863236446e94cb1815200846be827b02752f166ec8319004a008400b8dd307e20fbc17c8bc501f632c26f0c4c509bd1496292839a978b008400b80fb00c2016c5e28bc7064232b25e2c31f06362f12658c06100b62f24658831d195d376e0b98408800703040de85570b6214ac00180648ce70ef40de86729bb310346e9c319172d37160c2853a8c5b06ec3164d958136005c6ca4dbf837214ea6dec0ab00b6008c0ee81d303ce077c5d84ae39c762d02193c517064d0bf60128017097a12ec17e42c5863236da037c06f05891b8e57182eb0dc52d0e5a18e609b6f009400b82f89b3f17fc2c04d99891608626cacafb0a0d364601280171b1b0f6417c4d8989be11743144d798b8e38c42208e330012040a6acc5350c6533560128017097a12ec17e8aec8c37026c30d4c3f987e33540a48c4c987f052c0a28c3e99a312ec2834c8d843e2b025eacbaf177a2ea40a38bba975f32345d7814917a932360a581451759322e13e82c29907017402d81249903018402f805b17d631460df8d0a97fb06e40dd8bfc98930acc5d3c5550ca52e8e28383f305f10d661a2835897432cb47304b9b80c2016c60181bd1a652e5e056809b06f92e4605680250b4d2e3e0ed81d504222e3613c827097170b1c18d8308847707f411d4b89817a38ca09bc3eb026d2dfe17184b696fb03840874b79818a01b25bac05d00b6049a0a6c56302992dce27b82770a0d2d9e23a8b6696df0bb45b4c41308592cde244848b166d2d9e175842c96cb0bb449a435d88fa14641ae4b6385160ad204ac04b01292d866a98c09063a35625afcbe71a260c7468a4b5d87ba0d0a5adc3d30ccd2d5e0f38c5896a711e41748b0a96a30f841a1445f88be2d3629f839a968f322c640814718492d1631584e09687151c31a84de8d2711c434941f384fa01e403e81f29683082410c4b3d868a119259dc38307392cde1ce8b3384322cb62a385e49653147c2d5451588fa1454216469b8d36119a58dc4f509312c1e27a818e96072c0c5834b17898e2c5a581cb03191a05246244b1996421672583cb0719a12c5658a8224962f089426f8b158a4e18d2587c20b1b2d2c366db8462961725c41cd4b098a0a0b0a583cc83029630ea581c145028e309a580c14918a12bfe0fc8187036104066eb8100900f206c175880683db07b424c464989de11cc23d8648831f11cc0e1863b1c8a09720c6c18d031e12da57ec0751ccd2bee70982811c192be606985b095ef01dc1b1855695eb05b4136813895e313242874aeb9b021382572cadb016a01ec1394ae385de0ba43664adf9cba35da2e7c03f0b9d2b6e03e81fb01692b5606680d31835038e0718d7c8b6301542d841e183c206140e24427884e2b4e26c84b6838f060c0ef81c6959f02cc05081b1003a01b2563c16b01ba043a54dc37115352b0670f8106957f05b413681fb05452aee2338285038209ba55cc3ef08192ace0d28d1095630e041e0839c955b0f84554c3f108192a9e1f78506954b0fbc1a84aa181b604e254fc1fb05552a6e16d8310952f12e44d0c2810a0d0bfe277847c85ef0bdc00f82fe931b012c16a82f892e314fc24e495981da0e82334c46f0cd124d62ee85fb085a124c1cd493385de0d6a469c28904c12266104828b044921f623e851f08d521861e287d38fa60e72131c07300ea098a3e9c53f0c66137a3b4c4c109bd1d960fd82a88ea709e428347259ce20ad2381c0f707551bd6297814f81da053a35fc3c50ccd1a6e28f847c8d1f1a3c23887248d1f1c94278807300ee01d424e863b0a82144c235849307da1c0a33ec12102c5098e10582628cd301dc03a86448ccf397426f464b80e601c4323c17302991916209846a8c870e0c1f6464183f609b472145c980ae17247188df1001738cc00581aa8b6701dc1b28556851f012c706410580aa0ef42d98d99020902661588e6701320a3a31fc3f102d118f60b580dd027118e615881668c6f087c080462f87e6141a27dc2df05ba12da201c4fb080518b60c08581171206a2313c05d02de02d2312cdef1bf9187e1b585568c3b02cc1be461b802e383230cc0491c1907d614081f48c270a6405a460d858e0c22304c0d9021d181e11e8239096d17fe71c81768bfb082c12e45f98a320d6a2fbc0c91b25153e026854e8beb0cb46cd45f386de366a2f8c1030882116a2f5c36f06f917a60ad85068bc7031c0ae8e0c8bb30b4c17c45d78972141a2a4c0f1020637bc2a445d5808603146c945d18aae37f22e7c39901e1171622e85908b83010c70645bf8aaa12ba29cc0870a72385c03242d9895e155415a42d785b20b5c25b44a982863832123c3831b7908fe11f84a9048d14ee02b853a8b6f015c58045b386c638922d7c0710b6d0a9e27782a68b3f001c6c6459989de36fa034c05300d10196029806480cf014c033406b80a601aa236c4f108d911a6278846888d713c4235446789e2119a232c4f108c904ce03981328353015c0d441c780ea071a09ac073026904de039813686170164185408780e2)))) (q (q (ReplayFast.packedGroup 6 0x11b620b847b08d92e5e0768ab097230bb46d3486181da13144304b898bca151c5a047258e4a35da5bccca50a1a32a25bac5850c212dbe24c862b14cd2b0602a8ac090fb13c443e4b23879a0f3c4f84657800e195a58fc0070d892c7603681249627061c0fc81da96230f341e783c113992c0673c850e95df13c42378aee95f70e7457ac49704312bbe209887c959713bc2608666957f397427249a18792199a396c07117111bc605f81768dc711bc5b746e1818638ba2d7c0330b5d17060c485c0847705bc11d4637818e2bea12dc05504b50b460398077163e368458e807516261b045888b230956128c31b42b980b6018415c82d08d2711e4349468980862de22f1c0490bc519ce05985a68927124c1f645ff8bfe1c4a32dc02d0b4d19560dc81bb17f518e60df855c8c6f10d4223868e8c4b03dc1a4461b89de13cc38645ff8dee0fdc38245c1845606ca2c0c4b5048915f66eb80668abb00d431c45518c1204b2049c0c7012504f60ef813c8a7311e444745378afa2c0466b44a9899e13142658a92881700cc20541a9830206a2062c0c50b810ab615682ab04ee09ca205c0b90a710fa60dd8c5085fb0bf40cb819b0e950bf6396819d0e71099e1f889a0811b05bc155408788ea10b2028c0510dc20f2436d4051879e0f1437840258412360a005c4350355001e2ae8dd3001602340038319004a0c7402880870816017402d82010a0d021e02e82fd1609014618e803500ba016c100831900be01440438cb9196612a41b38c33196a01c405c81bd1c39026e2958064810f0c7418c80870136017400b8afb1b2230d2043c0bf006a10140a581770ae2385c03281bf063a0c6402e8d91197d009602e805b0016080454e802507d2099c5d5805d00b6002c04683671796001c01d80bb0296016c02e8051179e39ec29b808688030e0c1cd42a3830236fa0b0cdc109c9002e2ae8dd9001502b66f881aa80172e4400540258816141a005c08d0aba002c0128007019a017c02d8051015a2f945f68c1317f60b1c01f80c302c102b6046855d0016001c04d801706c20a8c57d8025019a0c64056809b00b60df41ec840117ee0ef45f0854b818616c2200ccb101ce016c5d7814105d2196a151c5810aba002c18c80ad01360df4200840b07b2141c02d84bb05462ad2296c4bd09720f92200c0ab015239440474025815a016c01280770802169c187440188020c64056809b00b60df41ec85ff0caa0ba455a440180ee01c402d8b91176d099e039807100ea02ac054805b0042008c1f48bad1762099c0e9828102710fa604d801715f505860b08181080105862a881611cf50b1610d8abe82c30c14081400b8016023418e855d0632017c0b082c519d505862ae8dd902c10b16056809b004a005c29641618016023418e8007019a33cc30d81608017023418e80070aba0c64056809b00a20b14005837d017e03340128017080a0f641f482f9019a0784598857102ee052c63344a985fa152a162c0bf011a0c74003855d019a0c645cb83d9058a0fa60f08405017e026c00b8b310ae212a40bb42c5880a001c066808d00be0b1462b814b0c4a0782005c0bf019a05840de852b1c2e37bc70583e9060e0c14005461b8a5637bc0f04583872212da2bec14b028a310a2aec00701ce2dd22a5c0ad0136005c1be8afb04ca141a284c509034114b66c6837c83c30ef4081408783ce021a0b8c2ed0786359a046c0610aba33d4003806100ba157465d80cd00be33b40b880a90042058429585831bde18dc67f852d028602346268c3f15ea04e4678825503c1023600381710aba0184296814300be33b40b085330b1e06f4060809b002e15f4046452d80c2017465d80cd00be33b40b0852d0a9600d418c80f1072636dc1748d028b03001c0738c828abb0c64056809b06fa16042ae45ff881636522c0c171000e02fc01a85711c2e01942c08c808abb10140b880bf02ee02a40a1802100c2001c2ae813b187d15760a1861a8a9b03c4141c54d0ab90996012801707de0be20b8cdd300b6018455b82d1000e039c18c80ad004a005c5ba840b07b20be46ca8c11176a169c1aa8c14800f0c64056809b06fa001c5e2817104ca016c0908bbc84cb05c4003805b17bd05c613280071bc62f14030805b0506095c5578c0318020d9c163840b0bfe05c46ca8bb282e3014403880bb02e117fe02d8061180601745e883bd06ce16d4186843518110a0e0038bc500c2016c1418121178d0a0e5e2840b05050a8e18c86e28507001c5e282a305720a0c28342b9815a02a402e805b004a008410085a71b9a0ef42cf86ec8547016c0908a988507017402d828302422ee2141c3bd06ce026c00b8afb0506016c0908bc08507030c15180a900b60084344828104f20a0c09c8ba9177601c457c42a380b636f413d828303ce2ea2132c007178a017c02d8be702422efa003cbc500c2017c33980071a2a048464c400798fa00e43398bc500c2374c2028c9f000e329c13282838042005c1ec80fa84cb02fc0a18b9b0bfd001e05f840b080a001c030805d02422bbc63f850705460a0c65081bd0bfe050c13242838572328464b8caa84cb018404d8017011a30ac02e8c7f017e0a0c65081bd0bfe0d340a38cab04ca321a151c06100ba31fc57780bf000e02ac0548d9d04f232840de8acb069a086c1518caa993f) (q (ReplayFast.packedGroup 6 0x12243334083898e39ba01dce4d137200ec71b81331ca2127429e853f083e275c3838709115a0f341748b0b07420d741ab8385070e03bc04183630326172a20fc41f079a149220fc3f913e904ce71b83cf0266232472484c1083e11e4238885e883f0e0c10484df0c5617743108401083b103c5da4133879e38dc56f81331596244a099c3cf15be366417483f911e100ee72689b90286376471b8255093a14f429f85410a7224644f08a850e321c545888a5b1502108410482e9099a360c1a2835b1402107c20e803b01d604cc2af845a8a7338dc29c89c107a22eec4e883451c8611244ee49c1893a14fc56f88eb048e242a4dcce371afe378c4e08a0f137228342608b5a9383378c7418ded07a62b4c4e04ded9c6e2b7c1fc88fe9bc711e423888949aff285450b8e79176514961748d9883a314940e844219622296c6bf8a8083a339346f18e51042209ec70084211cbe386c00e802d03a20be46f64e5f9cb612742a0853f025e3a144eb82e91b4e28ca210ce511cb612742a0821109ee09cc137812f050a3a144eb8e5f05d20f34210837f16153a161fc8643068a2a52700ce511cb618ec2898a5b15020d142248e009d070fe45144e81803a00b417c4e6b8bba1264279848f09e239ac1cd4e7f89e613c452c4e7589122c2a210c4bb08412b4e56583d307f226e2210c42115a538de2788e368a73278c52e8e7507a23662292c539089239f4464852509e2126431584e5079e226a73ecbb31bb239ee1fc8e4988e239226ecc47108f222ca29cce4d089237645d9853907f239e62388a129bb33764513487187f221c273ac2e913c539ae17489d49ccb13cc2788a0a91f7131c26188fa9cc7285c1e989c09cbf29c453688ad0c9229a26b5c209098e088a4bac975130132fe0ff82b29623296c1c18a1494030e7c50a497587a625d24ddc9e1150a2a0451e8a7d060e11ec6b549b787022c2a1e3c9bb162226dc1e349bb937632fc50049bb93f228541e589ba940327841e18a3c878f28041e389be9cbb130426384c3124534766808d1d1b3e303a72dc4f309e229b272cc4f309e2243a56cc0f115b205da72bc63b1b5e35fa464c47108f2232271cc3f31c7139561e483d3139d2aee20b847b15762bc2728c47108f2231a726c3f304f612ec27b85069c9703dc0b44e4988f222aa723c3fb13153126624850e9c8713bc65c4e3b978e0a2c6244e3987ba38ba71bc4ef09e629ba6ccc4f31b31159e2dc82b682a305cc2b381509c6b130426389249c5f03dc1d645678ace15146d584af09220862716c3c907a6272a6e4cdc90b5228dc1ff8a548b530fe42d44e2b833a066c3e34e27833a066c3e74e2587fe0fe451e4e1f88e239ba312c3f30c49386e139827103f6075270cc19b0f9536066c084de95d70bac5754e15809a0bea45bc0e71681226e45b81971089220e44183cb1135383e0cb883c9c032a142328a7c9bff0f6c1d54dfd81860a8a5b1c17316c536161458d849bf707fc6c24df9897213dc10884d7096d37b66de81d49bd7131c6f2c471197537066e084e09bc7283451483f9142937662788a171446270423884c316b52bae2378aeb16d12d361c48a008dc70bb43718b4d0c01374e1c08a328f7b06740cd87bc9b9b043c0954db79b6e29826e4cd0314f136fe0d784469b7b10941d74db787f229d2292ca6f152a2a444f98383177614926d6c4c30ccd36661c18b0a8a4b0ba42928dc89b1308246c44d9585de24d26c8c3ff146d22be0ce88ae9b1b0f1451f4d0394ca33fe1fb8a4685c70b8c1a7459582e61652679c475093133c645683f911692dbe2388b6e99db065c40d4b3396660e82675c19b0fa12ede1e18381176d335e0d283071a1510de20b847b086d2f3e5e78a108ef70f441e7877a97132e245584cd5870233165db8b40997f0f141e889c4997713c47374b7f88e213c45b742e185c22dfa65cc47d0a3e119265ac3c5079e28da232c41708f61192659c41309e21452656c27704220a541384cab88ea11e445d4ca988f22b2a171c2e305aa0eba653c3af08aa0be2652c3cf194303b457d469d800e1a7264fc3c90f0932660b982d8966f104c177808695f72cdc57d4c97803e3832640c1b905651656145859498ff11c455f477f882e1dfa63ec4ef0982319e23a8e6e98af03b45714c51852a092c15d4c4d8b2e151c29f84af091e0e7a4b8c97107412f2e5e58a7698870bbc6d24c3585c2169a619c4f1182711c424c4c11878a1e425fdc3c914611d4e27b875297ef02c415545a987f628b2291c5a90982148a5f2c3d3079628ea5f0c0070dad2f7e00386d48d67001c359472585161c924d0c4c5134119ce014802b0ce6076a5dfc0af01622efa5e7c3c913f51916237864497970f045224bc7899a0a2c2874b0f89ea2c3a236c4f1082e13242364bc58512299c6d685fc978314fc30044938c7621f46d78492977f196c0ed4bbd878a0f444e54bbb879e0f444ef45c5841217145a04bb982d6037409d4afb89be18ac6e185dd15f52ede596839c976b0b941d745958b2a2d025d9c4ef16dd2ec624c84630c5636ac6cc84e0975f05cc0a84bad92e20e7a5d5c3f907f627da4dbc3c907a626da2edc3830c86176c1cd4b9b81da1e7251cc3ff14712dd653883f714a521861c088608aa315440954023804602ac0ed446d96ea11b221bc307086d) (ReplayFast.packedGroup 6 0xafc0ec84b3018e0df405980b104960ab2100c8b5032e210a0e5c3f910c507266ec8aca82f709fc1578689028612ec28384ab04ae0ebc4c682cf044238f411781630392044c10080d3039610140bd856f0ab6167c09a406f9bd201ba117c98d011e368c6fb41cb82420f1c18b4023805a00a46be8df70162169c0474017802e0fcc01180f7031f0d2425883ae821b389451983fb14b5025e105818e802f005c27b84bb04f6222c28383e502b2057413d86891646094c0938211046209c200bc097002e0efc5544017812e072c011844909760ebc2558423084a222c0ab815b002e04320f2c8ab08f622a2086c10d03471924465410d919238dc55f401786261294259840f07e210140a1840d06ea0dec70980171c6e02040868e5108fa14640d1899f06b226ca0d1ce371ca2126432684af0aa615540d182b3056a030c0bb856d03ca0dac4b582630bfa155c5d1869483cb143c57884a91495068e4c3828913da24ec585410d83b21a242608a670c5618c4307851b021a0794142850d0346094c0d98b790e3615720d1c50d050a086c0d1811b0c722de42b08ce283cb299c3158b2109820a9c46285f90bfa07940cb8bbc83470a142868249034610e44d7899b10ee11cc59e410d8d12043415282530366096c4bd410d94ce18d42aa862b0d1201e41178125021a02d412d82a705660ad446280c302ee21a42ba858f04061c6c0df81fd17fd096e286828916c224e2117c21b14ce18d42aa862b1c6e046c35f82a705660ad41b588c5018605dc2b885751662163c4348203037e096c0dc822f17ae2fac5e6807310e5096e5e1825b17a521a653386350aaa0acc0ef8bc48d7f299c318851b09820a1428682890492250c0d1843912d2253c43484730d7d23164a188c508f239aa4bdcbff1a2233e405f8d9e8483090408d82488ac309642b04899899a2262439c3bd15f1025e0e58b8f012e1fee3fd819710e321c44394097804611240e583af084a2e3c0a180968e0f26ec1fc8944812f076434480c706fa02cc05882a903620f1c383850d07ca34e46958d010186025c68e47079c6e1c1c728863b1af625ec14487e48e0f16641f2870b0e0e34141588d3c971f072c224886f93f238dc43788c9157e1922500c2890569072e01184bb0502072c44584ab075d072e500842501120a040e54a0180460eba4f6ca011ba51c1e1748706804712ec01184f704f618bc01184f7097609ec445803b00960be46d18023011213dc25d827b11161a24283837d02ba05640f780b301622e3c27b89ed05ae2e341ae8bf1847a04924f6c3e513d92c562608b150ed1157669b8d4b1812157467e4b8f805a13dc129821107ca2e3c16b823d024d2c8e0ae812c93db08441298dcc8ff71fec1fc87f8919b11c45134805851223323f2c96307f6254a383c707051224e231ccd2517e233bc31c8c9c8fab1f8c3f98287100915fe3f2857f0fa919260cb8856879b0f34591864913d924fe4ba8289130e24fc4b1493787a624da695cd3903be34b24c3c98705122522655c09f013a0aa25facd3503be34aa5d1c19710a6070c3f84b7587ca04b24d3c05f015632aa011c02312ef012c7094929911222d41e68896918b21a423d886a8b47168c46545f98bf221e2437c86f1196231446484f51b591c6e38d89288fcb0a2c14687e48e0f1c1c4bb400380ae000a4b7c4890735008e1a58022928b0fec519470b975625120e5c1ef0c3a076a011c28103de012c14084bb004602cc058870b03b5008e011808900961a2403c896f07e603dc0e583ab07b202241be41cb81ee0e341d181cb134e02d24b7c04b01120a0425d82f9005a076c0fd808f11160df24b5c96f08f625aa0c9c47103251c6e0df81b917cd1c2e0168765011e2e8a37dc71b0e160fdc37d40f587e60e3401780f5075524fe1e6893e93f32fd44fc8e6296032dd454249a7825a094c0868126927724ec4a4497b95e229a41fc8a7c92770ba449f426185122c04130493992760ffc49c48d185120a2c468497592ea25ec4c383cd134d25d64ba83d1079e25da5fac9f514520f3454249f987a20f3c4f1425d851209724a2c9f907fe2812494cd0703762fd210ac21505ad2376494828d11b9250e4a183ff128936262b9864e9b070fc42eb4cff902220841e1882e99d706946d44cab80ba02a4154823e9783130c5264bbd8fca1fd43fb84f50d7d222e1f885068c270a5c30945a38b46222a43fc87f07a20f14440487f911a0f2c43f4bb5977a26f41e589fe974f0bb46594b5b842e0e7a572c37506f62b925a6c28b05652b4e3278bc6953f2e9c2874a0187062d324f0cd9114f11586067856093bb13c472b4585841213342c249d588ee11bc46349b9898e36222d4c4cd09a628fa01dc03b0b5226e44e0ce0f116126e62d48e2a915f0ffc48148a3833a33aa38ac3f914c114d629a86008b5300ec38a87190b5233fa38cc5a914c91c5638a83f9033a0fdc4514715915e067404bc3f9012d1c1e1fc8e468bf311ec43b45ef89e613c4455458789e613c45304539834a10e2292c39f17822da2210c4f313a90d5e1a28356883f065c406439188e232aa1c3c5f90bdd0e16058837c86bb09cc54f827083a300a401683908077114c01d41c585d2369a0c1c1830862161c0e2403b88aa074401d419387060d141e682e907360d5c28c85e08267))) (q (ReplayFast.packedGroup 6 0x70e127823e810b011c036407f88e2277203ec381078a0e7203cc1c300fe01e403e807b010a317c61b834502621ab229bc5370ff507d603c807d03e91c5e61f87169273051c0bb4937898a36041cf493585122a7c500420d841a03a410c420795c2081a498c4b9097a0f1a494ca1d03362082489c1bd1649240671589c091cb066c39e48c7918e12ec25c88e5079e20bc0cd8a4491cb231c25d84b9120223944638399033611d4659882c9203380c41348e5948a0f441bb89c68c17149c305414b82960bf2463c4bb097a20540cd89fa8bcf170c2f348c5897612f450888c3833620622e9c5d3059922a62088514913711bc65948778f4e03b450a473781da1cda29cc4d10a7118be25e82810c5d21c649a84e28abb06942ae486f89fe07bc037486787b20eb23ddc0cd15b11c3e433819b0f751c1e43787070e1d21be0a5870e90db26c4498828d11c910e626881a5087121a61b78314892713c4249414990d205240a28c4a90d330f40a58cd28e2f1c5c61548658be6218e00f806c8ff730bc644814719251d6e6428147191d1c5e6488147190d1c3e623814518711c1e0a48cce8e07066c0cb885c8b1b13ac2c641d381a6040a0c6c18d03a51bee21f84b68de30ca473b46ed8066019a373c4c7098a23a229dc3ef03910bee00d82fa84bf083c12f443180ea01cc61b42fb80560bea10ac02d005608521b8c75b0e6e06943d14187830e07e40d742db86e20b6c051430b8b920c2c009c00d002614ea113c05500ae089a1c5cb3108620e2c02546cb853a0b0235fc24b05811a8613e82be88b711d454540418592010422d469580a61a8233ac36717150b361b082cd0611192606781348c73101c37845cd8bba173230ecd19043e35222fcce61165a2ac22dfc4c51685168e02e805b0255167e0738ae28b33001c363457587e61c0a2b7c0ed1681159e1f980f71bfd1586105825e8abb083c111455b879a1bec1fd83f90dd9136e5e38d891b5112a602f805d09661294122446d89ea082c22e43cd879a19d221cc20f050e088a1e6c0070d9611540cd870e80a3014437383c10e2d0e7e2378b68855b13bc156402389ee008a1c7c4d7049e2d4217cc05719190bd602a8d7883db0bd40f5c4f903d607b42b342f5893216e40f382b685e303b47304271809a0be2109cbbb137a0f4c5094089811207da0f2c383073d022e1c78d7c802f022c140801703ed068e1098d7c82f738fc0474167884a059a07ac4a91781025e4c083f912fd022e224808b0346025c1df840c8117068c04585a30c92395444d408b8076022c0d183bf012e03d4717817a81eb00ec04581a303ca05ec17a82f10346005c07a80f7028103d61df807b196209c401480f484e30efc0aa8d7d013a05ac036812683cb00ec04581a3012e005c725817b82f625d20d1c449034507261ec840c834712ec0e4838503ca23241568abf0345079604581c909760e140f2808b039212ec1c2801719521da43158b21079a09c45bf886a879b2dfc43c422184160882138c951041609c4110438589ee09ec4454359860e294a18bc4791bf50b560ef82b2839307240d1803b11922afc156c4f309ea25720e4c4490076022c0e481e5862e0ab472884ef03ca065c3f841c98076022c65481c910e107962df8289197e082c16a41cb83be17f20e4c1cb051216640f283f903910ab6156887a869307042fe431790da21ec3e788c3118e0a24264841708f6143c32786530af21554640843885ab1fc44298289160d0ab60cb880284e304bc073814084d32d5c692425b84b634a40f18c6a84b7077c0f38c6084430a2412f41cb83962192037c2cf00de023a0c9cd6d0a1a35920b2c09d0709025e1f9816501160fc4224886f0ff6025c0bdc193127e0a245d9817b1bb1025e04b82891cfa39444a4893b1b32256a0b2c3f10075022e00b808b07e20592045c01701160fcc0b2c4bb04fe141c2558b7302ca0eba10bc09f0c3908065198345149d059615c816502d201ec01180db1be6013404782d5005d05ee1e789368117005c13f81f70892022c15e8285007605ec4fc81938442080449483f9079a28320bdc193012f025c6ec8acb1502258c0bd88b4812f38dc10b809719e1022e1e3808a844337645d989291502258c0bdcb1114fa296c0e1820b02f508061e78de31765022e00b808b04fe07dc0c9ce3711922afc51481931509022e125808a82cf00740168ca68117005c13f81f70116059c0e4820082cf059c10bce7b1595059e2778cf102ce025e1fc895b012e29b20b3c3f912b60a34488408b802e09fc0fb803a8097033408140178096005c25d8b7302b232b413f82bf08920fcc27b888b0076022c0f7826902ce0be426d82d683272a544fa819314e105ee1a2846c82cf005c13f804b09762dcc0ac82bf09ee222c224815d07e61a241d7840f08460f9471b8cad052e06d414282af0286049c07e83c70626085c5808e5d09be18a42cd817b02cd085e1e387071c6e050c72e87690e1618a40b38217162a11741c183811201059e6578c9b1926328c5e480410372059a0bdc21708ba089448483891225012e00b827f0d1212ec02583f30a0e0b8c04783f304fe0b3c0378231004636c2025c01704fe05ec1f8815d02b2088402582f9005a08c44bb42218d120ebc212823104422dd2118c1ef057e08be0fd81da8443) (q (ReplayFast.packedGroup 6 0x1619980090016000e611833300d2306400980b7014200345d480530aae38cc70e80030a56393c002806b03560c641838433062a30aa005c0691832004c05b800d175201d40398c2118360b140074009984600345d481bf001a2ea401b800d1752014c00980b71c3a00240348c19184e00345d481bf0016307c10f866a801725d4004cc270136307c0048077185a01d4610801301422b145618aff184a10fc26c822b186a12da004c21b002602dc0068ba900a6155c719856d166201a460c8013016e00345d480530016002460e8c2307ce0ac404c8c1b12ba05d204dc21b013501a60058009021e086c0348c1f0137004c05b800d0c5a2ea2034c00b001216dc087401381960384005800900d2004c116810e80d301a460f80dd184600345d481bd0202002c0048013021e086c04d40dd886a30c2009cc31184601a460f8c1902020da4009406981ba07e46108c23020200345d480df063201a2070cda1185501a601b81bf00d214cc2c7896a81bf037c1d88c2a81bf037c070834b1859038606e81f9184230c41b48c23020200345d48053038d037e0068ba918520c7406e81f918421efc61140dd80be00243a480cb985a308c6188101001a2ea402985b30a41028e0c581b0804f0324285400d9846003419f802181922192006c1011862250c60c836b185617dc1de801d008e0bd4614893f058e307c186843301460032005c02b01ba30ac005835f0311002e01480df183e03840fe896d01be307c07081fd0016306406e8c2b077a009c60d80cb0042042403a896918410086014802081c304f40704021804210cc0d840e1984e037461580cb0016306407083bd021230c428686fc81c3037c60f8c230202086c0058c19005206cc24181ae81bf308c61881010016306406e8c2b00270ef421a81b90b92004c186402781ba30ac0058c1900e6308c080836710e5008606e8c2b001630640658021004e002405b80b506da041461640dd86de00ac2fa40a3843606ca005cc311846002c60f802901be03845628ac3184a08cc0d984430df5002e0dc802b00160da40b7400b80ae040408380dd183601cc07080df0056399c2c78df10016309c3708c1c801702cc0fd8c21030a002c6158ac51586028a083c0e101be00ac5628ac3026e041c61580a3887a028a083cc310352009c0108009026e02d405b8107183e10d41b4894f061506a60838333183d04de0838c1f066604f409b8c2106be041c60f836f185630c421a81ac827b260460e41378522037460d807306be041c60f80571592157c0658029185a04f409b418986c2169c616416f92ce30aa083c5b7020d04f612a81da820f00a40d7409d817e019a004cc1d1846030c04e8c1f046a041c0398009183605ac0b68c19184e05bc10f8df5013a307c19981a8820f041c5d4809d183e015c5648441128630640838ba9013a307c0b78ad502da309c09e82f882df041c5d48103027b0ed44aa4107813a307c02b8107184e05bc0b68c1d1832306c56a80bf00e604f40c48c2b046a39dc6118c29037a00e470e423586d630c20c4c107184e05b460d807302de306404e8c1f06ce0ef40018c22827b0c6419b832d185230ac01c857d03c1041e61181071832307405f816b183601cc04e8c1f037a027460f80570dc230c430f8588820f027460f8107037a308a083c09d183e0d340608c228203030c60e40d58182144204ec0d502022ea42db809c820300dc06a8c1d017e05bc613897700ca14cc2c78101030e308409e8c22820316dc06ac10112a20352080cc1d1832049c6188ba906ca00dc4bb8863017e041c03280090201041e02989771c41035604e8ac5158604a4115823501aa13ec18840d5985e306404e821b18560edc08385590b6a0d9c4ad409d92ee061c05781af0312027400e80d51856096460c806d184a048c61783b7183a101c1bb882684b330840b7816b0232309c60d8275185e09641d987e892ef25dc60c894312f525de4bf897712f525fe05781af003a02746c9897a92ef25fc2228c311856086c60e89771303030c611497f813a02bc0d8801d1b250d961b48365185630b4195834090c7086c0c38c2100ea02bc0d7801d036a02746c98ba91c460da4431497b975206fc611497786d20ef4006c2f5158201d40068c21061a10cc57f4975830e01d4610496d843606ba431c4451855142e19788631b0d120e21981f9184230c402a8afd0a16143424147bf83e2077c0df87be92d7077c101496984da2c4a199c1b918450c461998445159e0c424aec255028604e211bc0751c6508b6116811b184908b65628ac3128604b411b822d12ba30ac27d8967865a17ca4aec3691861035606a80a1066600b46cd495b9716373c61445b7846630920e3c46100ea394c0e341ad80ea371204dc1ad0b6e382c000809a92ab30bc4a8c1231849253e612811702362ea418f8c2e9287045c612493f886a0b1c1b4830c92770eac2ba8aa08e0f1c1c5a3486d90da25b41438922925f24844d6828712cd235646a88e3051a24ba46ac28b0512235246bc86d05160a2446b4175817e05d2083c3b7020d24a602480fa9213013407d48c5897612e448488c5078a29dc0cd8842921312ec25c84bd07820f2449448ff82422aba008c0110611201614588048ff723fc4a5828713111ab64aa8909050e265211fc7bd0ff9) (ReplayFast.packedGroup 6 0x1c19942b9800e1d220fec0070c2506ae0038ae4816b001c05a402f800e00ba0bfc007071904ce23889e6815704cc585406b894e138a02fc9bf05de27a202ec4f10841001e02f800704a2001c0fe855a80b7121424787d280a3355c68c84351ab9001e0bf8bdf00a2117c0bf80ab000e2c7c3638de10c561774003805f0572328432b827f07e2334403586cc80a3117c0bf805d00b60f342cc805107ca06ac58f862b070217746e3839c8b3305fc2cc445f8a76156a16ac0ed1711099668681bf17d908a61c0845e83fb0f842d1409184ce02420d1c28705aa35d202fc05f02ff0ddc2ad4061850207ba02fc0070ce2066c366844902fe01841278bdf000e19c4324805f00b61b3c26181a3045207f46e081bf03722fa20fec00702fe068c10886a30c920a2436b41a382fe001c338819b0d9a12ec0cb86830c92017c02e81a3050a0924252855b075e1b5c13282890ea61a8a0d1c06102fe093c00386cf0dae068c23d86d082ff05fc00381fd0daa001c338845303361b3234ec4f308c519d66eb81d2861311d4184417f82fe01820fec1fd00c1187623a88a880c301842d183df0ab502a630e8cc880c3320c07380a917be017402d8061163e04ac1df8afa80c3192433a83cd1906001c030805d01ee195c3638173196e0ef467d467580ba016c1ec812a89530f6455240ab81560f441e586da81571b1c1e286c48153017c02e80a9066212a46fc89a68153192405580a908ae0aac33a844f0d3a0a2c5f0469d800e017c3678ab30ce119d622b869c89ab13541a1466d89e231fa335c1bf17dd17262e48ccc8c931acc22a866d03361aea323c4c3098e1f7a316cc4d0432124424b8bac8c4b0fcc1d6460b8f321e441ff87a88c13050401d8d7c8beb01c403b8c408bcf09e413745cd80ea01c403b8c5e8b930ef41da8d6281e703cc1d440df87e2037a2dfc3c5079e209a2dbc05500b233022dac24f09ae2d72291c4ef09ea25ca052c0a50a461dba2d9c3f907ee273a2c7c07500e231722c4c3b3076a332a2c2c9d5117a11cc54543238786369c2e683228b030a04292c79f0f2a0ffc3db41f983f20ad221cc525163210e22bec805128115e614485568aeb11c43c5456d9a6a06e468c455f8102191a2aec1bd030915661e888128aaf0ad47388a668a9b2bfc0f845498056007c07d41fd89ba094a034c06903fa0cc2299c76f01da252a052c0a50a47148c29987748a6b368c4844533851a1d52292c28704bd148e14482870ec5148625982068a230bb4009450b8a46088227dc76b01da251a26cc145140112fe46a892e81f3298c0cd883881e703cc07c802e894f11d46ca449b89ee21ba246c27f0111120e2778584817302e4376447f876619d2226c1450c91110e12586ca81eb137407a443180e210c221fc16b1bcd10f6063828e83930fc40e4406f89ee01ba07ac4c101e910ae13e81f687cf270c4ec83fb13a10d9619485ea869b02ec49c433382da2b6a198c4a70b010876286821c862307f40da430b85a63842184c2ef079e21c217cc2e51ae50bd629a8d72858b15cc11142bd89a21572153c2850d410a8e1288c8a84eb10445b3425996fa18241d5424787b215d2121c3d1048d08d625e8aa6846718142fd8b66845b09f415d422b88f21262107c54715e9081e121824503fa028a0fccdb50445071e27a820f0c4106ee2bc8538835f342c18d8d08835b17745ad862083570f246f041a9870213143e941a3800e2f7c15386d6831711bc5d3418989f6366a0c2c807030a0ba4406418585de201a0bac367080e0ecc18485e707a905be143828d12f9058e19685ea827b118c246842c826f0bbc29241358aba182c29c410988ea11c45464107820e04241ee8a528213041c1f7810907ba0fdc538410987ba2a12083c10714de0fbc6c741079c6e11c41df8abe820b234446f410188f211d445340e181c22f740dd8ce681c306fc0dc8bda81bf0a040b140dd8662111454d40cb945e0fec52b409b84ee0af204cc211034501a625384b50485004e0768ba10741003e04c800f07fe003c25380690196026c3b486350aaa18a42cd8d7b002608241f9849b08661bfc52c8b73132e2f1c6d48725169a030c23f82a2819701a4009800f097e129c065894d0726050c2ba828d041e0efc58b8b43007a03342a440cb80d2032c2538575077e13542b3862505ca258400b893712bd032e03483930026003c0a184a7041e0a342ba83bf0ed22c5c31580ff07fe2c842df8561026a00f42a6409b877e15d2034c00f14ce18ac2ee809900d20ffc52a844d140a07144e8409980d2112451b4069897e2d1400784ef19e5004e26c8013122a003c533862b0bba240c03488f700d70f146214069894e159c26c8013122a12fc4758aeb122d004e26a844d002d003e2538a3f001e136448d84bf14ba13cc1c480130c5618a42ee820908ba112453c842b0802285c253862514ba28fc00984a7001e18ac2ee82e50802285c26a806514f20bcc00b406583362112009ca3f09b2246c2538d77001f0efc1e28575142d00360618e32801709fc15f400982da0502002ce13003e0d3a001c25309d2049a000c235000200344bd40018012000460f8003002602dc0068ba900a600dc70e400380ea01cc6108969183500061998013016e308c00282af040e0ccc00980b7001a2ea403280010005))))) (q (q (q (ReplayFast.packedGroup 6 0x117e0598bf6820b041435642c5899a143c162864e820b041414688d11255032e065845e8b670bac1748a1c8ad71fec46e82890516233a26cc383026d032e0658a6b07ee293222fc0cb14fd04360868b0088a30f6442941478e2e2f5418e8149000211440a38c8488a3323c18e8c90889706e4149443787de367220ecbfd0cd6343a03cc6d30d4a1a1432c80790d9110265da8a4f144a0f0c4f843e788be0f9c2d989e282fb02fc0be43db948a298c1ff8a8e87b30d1441c42f3899610da129c0b31c81090e47e881f034a28820d1c2e9064504b60df870a8157068c12980ab025a239c1218761124a299c3158dc3164218d42aa822111b213dc179847910be09e411a88fd19420f4422a88ee8443088426c8e6085e702ac09682f3123d062e0c5890685e711d4129c12d015638d472c8e6e848704b405581a3124a241c0e488fd078a1da431585dd038a0ddc47741a3825a02ac483891703170fdc487412d825a13c42388e6f08923972096c0ab025a068c1bb847109e239bc55f86cb098a1b9c0c588f2834704b41ec847107de13c45d880e7075a0b942b5412d815611c427884631cd2138455f8e5d08a235c2055cdeb0156065c263820916da068c096873b01da207a096c209098e2db407387a904a502ae6f58209098e02ac5b680e70346094c26e874d01da04b444a41a39bd602ac26382f309c218ac31486351642166c2aa81a30486094c25d838485e737ac055887908f22ecc4da425384a637ac05584c709c218ac31a85550c52166c59081a310f2065c40042539bd602ac12184c709c239a41048b6d01ce00ec12986330a860f6c23c88b30e9a32940b9889505e61b3c1e9873687b737ac05580830bde065c279883684a721e423c869d1339090e0558deb098e13847348777033a22ac1c8869c827b13843158e690bf604f2055c4c704861384314859b0c56370c0558deb0412094c1ed84090ade112440f8a2119d6289a204cdeb0156094c1ed84c709c218ac2ee878b08aa1e040e2879287b7131c270862b1b862d042fd8e6907b615bc3b743db8dda1eb43c5839908ea04f2129c253098e13843158dc31682039c3d44253848637ac26384e10c56370c5a086350aaa02ac26e844b07b610242b78a131b66059c224828704a6207c0d984fb0e3609e422a868903ed10262048deb0156131c270862b07b613e422585dd0f4a1e2c1e7841d0f250f6e22584c7048613843158dc31bd62d0407380ab05e6082426384e10c52166c34183db0892210453d8ceb15050f6e26384e10c66150c1ed46838f261e941fb879c8813112c0558deb0486102426384e10c56370c31985430d0615bc509845507b51a0e34188190f1510261218deb098e13843158dc31682039c22582f3015618cc2a18e690d3a1e7452c83db82e61022179c3db05e60ebc25883a8881338b4204444b9bd602ac12187ef098e1384734869d0f3a131c27080831cd21a743198543146239fc1e48dda8487090c0558deb0ee6131c26e820916da039c076812d1309090e6f589a50fa62642055c4c709c218ac4028deb1b8622dc06f812f0896177414084dd015607d423a823506ee1dd4099824314c102ae40281c9098e13843158deb0bba39a41bb8bb50d3a282c055808305d2017220ec381083a369240cc4c709c218ac2ee8adf01560ba422a805c900b2014403c4dd0e9120166f584c709c239a43f7869d176629ba3f7c4751b6e04223e9c3fb1369107620e89b88f7f1a245f34539882e11ec29c41f586ee005a0c1c345030502260fa80890169191650f83c5148d060e33481830c89063e282818e8f531374096479188aa0f1a096c25302591e2628d843a8ef30d141ad412d87de0f6409683ac8beb13c42fa476b898e32ea37dcc330c55068e0d1876b032e1bea0d1c7cd03461fba3bbc849032e22ea3bac47514351dbe50d819b103d1dae2638dc1037235aa3aac21703691d2622a80168e6f102445946ed8dda1eb2392c47905d202aa2fac4730931119e23d8466875713dc1d544fd80e617d21c5c4ff09fa010c022816881af035c1c5469b89e21a6a09ac4d102691c2e0298e1c826f11d409b423184fa08c2045c08b1275010603b80408df70a1c43546838d060f3c64f46ed80d61e2a02dcabf00b639922b5c4631cde15ac24384c5098e10b448245bf89de16fa03ecb3b00fa28d2351c6a3079e3632370c47114e91b6e46b886c8daf32d45e740cb81960fe451c46d588e21cea10ec36b043901fe097807e8da303b459946cf88f211c444340ab891e02aa366c5910b3636a2247c48f07351b2e47683d111f11b1e27a84f110d51b1657f81ee825b373c09645bf89e22152147c09f051d16662df85988c4f0dec1ba86268d7711c450546b38e16208a351ca170792280a341cc110f1119c665087b48caf0fdc53f464988e20d1465c46138e6e20622d1ce2d13bd0de6098807e86e70dcc1bc80b48b3320541e4881883130dbc0c4409b852a026a2bec4ef0a51107e20f88848ab711d425744e383362022253c9db07f6271a22fc3e707f20ffc4e2438d871a1dda0b7c45f11b6117c0b7892688bf15f4143880511e109265dc8248875718bc01d413388ea04ca0a6c14d07d905fe0bf83aa87e70fcc0b4442185ca18921e6c883079222021c6c783078a1de2079c4c51cdd001e00380f28667) (q (ReplayFast.packedGroup 6 0x254238840880b711c44c84041817a03d4017804104f2016c07e86bb01c201f4098857481fb016c26f862b0bba040c07e82e5075e103c26f86291942196423640e18116038403e850b119903f607e81a908e213ea03ec471128d010607a84df0c5202f43628e3700b6051c1d7840f02f2010435d810b1296280c1c4846c8083059c1d7840f00b6137c31585dd0c52040c020807d0a660e5c2364041875e129425982e3008207bc117824106a6064a0bcc0bd028e0ebc25284b300821b1412482a1053e06aa0a3c0f509be18ac02d8e370bba0b9408186bb119a042e1ff89fd13ee19244ff410388023694650878e81fb32843b340e188e21dcc6508984817b115426e80bd0d9610242788e6f098a130c4e483d113f902f605e805b80b62afc27984f11736399205ecde30d9e1394650862b0342177439240959c6e39bc26084c30f62032c511408b8cce2b2c27886711cc901e625884ab0a4100be22a804100de00bc03c853b0126022c5d940939caa03844f1408b9bb20f4c367408384fe382203cc4dd005e0f1c020802f077e3824282840c802f137400b402f889213743a48041005e01be1258c8a805f00bc0208083058601bc27f80790582024c6e7808a812713fc25d83af031e12c42598115040d022e25d83a507460494217860680f300bc020808300de12941d783a51b9e2fc4160406f808200bc04182e305861414221809b0a7601bc04982af011617345fa8d3518e2356c67080bd06c60fac345820480df085c0eb402f89ba005c020802f04fa07bc1258167045a0a54117402f89ba0104041809b02ce076401783e501ea024c26f825b0c5617740e2806f04b612ec1d784b1095612cc25282070c7a0d64160823b083a044429b406f89ba0104041809b02ce076401783e5012a096c36382e501ea03f426f404f852a1a82017c4dd03ea01bc02083af084a040c11884bb008201bc1d784b3094a12ac2588083040e042c03783af0956129425d84b1008212cc04182071772109408184230d7e0b0c189829b0a0a024c1bd804f005e0454206404f80da0064313402f809e00bc03c86931596051c332410384ee3142037c4dd03ea3a04020806f04fa07bc628828e80df14d4020837b010a0b8c037824b1b4612ec1608125047208f4217827281fb18ac2ee86d281c30f2c51f40838496010640380830892010447d80e11bca23f2070c0fd0082020c08180fd0156038421580c500821124041816703662ecc2248a23144e069450782e3068a099207ec4490106010447d84e10c52166c05580e108e203f2070c0410106378c07081038ed6207a070c45501c2020c0cb887e81c302ac07084490106010447d84df0c52166c33680fd84860a9c6b540e18892020c02088fb09be18ac07081970bea207a070cc331129010607083c507a2010422a88e881c3010422480ab01c2057c0e08ca10ec21d7c20b84710986137c315860f08ce1d8a070c0410892038422a8afb01da0ba43ab40e181c218ac26f848b09861b443af40e18bba256439781970e810106224808302ce06cc05580fd0082131c1048b6d01da137436a8197034210ac06284550ef6040a020c405098e082407e84e10c52166c113862b0bba2db407580ed09f211240418167036602ac15786d5032e06440c58455034209f4215868905c60afc0708659050a05e41cd8d6b09d6010432a41a188e21d320c5c0ed098e11241e88395073211540d6877f0f01040e1f2841c81fb112404180ab01fa2b2c26384df0c56370c2b786290b361cfc3d881a5032e35ac153875081fb13741e880fd08aa0e3207ec4c718ad032e0768bb08107115404180ab04fa14ec215868901960afc1428d71077e131c10484e10c52166c11280fd0b3e049a065c0ab0106040c13e853b09ca18ac15f80cb034230cc0c541a19866245a065c4e50c52166c1428d6b034a112406541038456112432384e10c5606841e981030fb20fdc3eb41a19866203a081c1a10892191c2708e6902061a7439a41038892191c270862b0156020c1158c33020506860558083045611c436a81038892191c270862b1b8608345a0803d041218a42cd81dd08521a841428d6b162e06040d085771bde20dc1fb8102845714ec3ed84c709c218ac6198840810714ec11582f9079a065c04143cd85f20f342f78abe879b065c11542f98a760be423c83cd0a760f4c6ec42f98d9e11e4238885f09ca08ac3188517015611e437684710c52166c22484c715c6039c46081a51ad60a1415f889f05f2063a376c53b1bb1020e37683d300ba020c42c46ed90b6020c27988a484571124323822b0b7e39ba115c4490c8e1384315822b08e21f32115c4f904551b6e60381bf1a6905be082816f060e1b6a373c50503ed123e2478498849309245c6428f88560a3c0ed46d38cce11e46f1840108e222aa365c6cf07a2378a364caff0e351ab626084ef072239ba352c4c109de39bc23a84790f911a161f48beb03722fe20e2c7450e8e07143a143098fce0c243f6445b88e2116a32cc6590f0a0e243c34683912e22841e088b48cd72f2c50e465987060e043c7461d85de18722c1c599108620bc1e0882086b31f1c3e283f70f850b5e098843882930d644fa405f8b66017a000c1490eb60002139c2d70b05075605781d504e5143e4f8834513ad09ce137816d04e5) (ReplayFast.packedGroup 6 0x54e11c81530a920d3a0a9c15b18aa08e40a981d702b63154118c5e316922d2c2f441d781b224a20adc1d7045a344a0a9cd1702560c640198cbd06760cb419f8d191a2a2f9c1db81530462056a0a9c1d71a2600e4095831906aa31540a98ce919b219d404e41d7866e04aa0adc61918a904ae0ad81d7023e04ac11c8549022a32f42f98d1516be0ef40d4415b847e2d2c120815b02ba175a120c12b0482344a121c5eb16bd090662a803306aa059410b82b91a2d08fe0eb823907c908ee10486cd1681075e68c8239078e137468c812b1a2600cc674840703ae113c68a8313062a0d0c00f80b109ae01b42a8412b806601340958d15047e34641d9823a847f08e41f2823d88a60bda11dc1a9063e08ea095c239009a1762042c085025508e611c8d130522345c01980f70c320d5462a4239866e00cc1b28d15074a34641d3804d16922d2c0b282170572345c1d985070c6e315411c823b80da2f9a11cc31f0463174c05c422b823232f2019c0331a3502de1aa8d128023004408a8cbc8067031c62a80c917ce0dac68380331a3208ac68980530e5a385c19d80b716be0d04116c3551a2d02de05c8be6806708ac68980c917ce014c0638c55006601c467480b70642027430f852a84571bc468a83690192031c62a80b700e22f9c01982258e361c2a110c19b0fd9084e1c180ed0b89083e1f78866841b13d425785530bfa0704030420794d22a4c1ff8a4a83fb13bc6c241fb817e17420faca0d05d2275a0f9c5890b91075e1d9831b08fe171c27683d683ab0d8c03b80bb1591074669b81e718e505ee713884b032e22f2016c01f005a13dc0508291011e08bc24d40a189ee01b40508dd502f5072e0e58dc0839f0ffc0d4409b849a026a0e2c28d057906a64e584e3138e06a44e4805d08a627342618e1e83532024224819b138d06862388464832715542a385530441064640187f10512215a0c7cdcf075d062e02c807706c238ca0c1c7bd047e065c43a40bd99da2242007c0bd001e2afa0bcc03b03ad059e60283eb17b1058e152808e81c709ac07140119bde170c1de8367002207820a4c1b91a45051e2bf87d48277075409d8e1a827b0d9c68a412f825e225a09bccff026d04be450812f111104de4088821105e1f3c1c08b528003000429b831b0e2d04c61fc80d6825f0ba44db40a383620744051410b81da2082084c89701da1d3a081c2e1069d03f617582f504e903d60a48a9281d3066c2cc402f805e2e7206bc3fb0f1d02ae15780aa818b035c06280f301d1035e06b80170b0d03a60628bb301ae005c52340c5818a11e4238801701ea042400b800b01ae26ac07e87ad01d21b8207ec0d7002e22c41fd889c81eb11c407a84f701ae005c52183910f5a218413c8235143503d600b8109098211c407e80d7002e13843d680f512c903f606b800b002e26aa07ac62b0c6a370c5908555044103a60b9857912ca08440b9827914ce155c31582850aca2e340fb812f0abd035e06b8475176609540ce8095017a067c1738e371cde18ec26285130f2e1be45288a3501d2060a06bc47503360ab47378489098a20b43f4873306f22092065c43308b1031600580aa817b04f424384850a2902565d8848509222db2044c4f10c9101ae02a80d6805f0c745cc400f877e1082005c02f0016005c00785bf108a042405e400f802e066c2c38a790212003a017c095039200bc00580891046215459b86010a7e0ddc2ac806a8113066c017407d904621540768b37026e083c301402f801601f400b884d0112072400580170212287c017837713d5022600b81090f5e031425e83ef16e60222062c5870196287a05ec9a11061003e4d08a468017031403e801709ba057c005848d001e18bc25684a309561b040b184470ace1162007c00f017a031403e800b02be0704533862b1642130435082850bfa066c184400f817a01f40af80c5091a002c00b81cf039a0eac0f98a670c5617ec26e80830d4211d414c83730bd6116407a840f082636fc109800f17562d941f340f58336061421640e1957a06fc5bb40bd818a01f400580bc818b13042778c67012a02f626084ef1cde005c37084710e29025603e842b03e61a841bd83751c1a07f400e8230811309f40af842b046a2c4c062844b059d002e0af827d012a002c0fd829d06ea022204ac3f104fa057c3508c8b0c8219f4554406b85de25bc035408b8126213203ec08b002e1a9403e408b8336022c00b8093832e22fa045c0170d5901f63e8819d1099016e6e7811d075900be1e882e900f9005e2248455002e00ba020c4f309e22fec73f402f811600bc22a80f5012613bc70f8be50b4500be01780f509be18cc2a1805b008238dc7378471136a1ed46ed8a828083016c0208455012a02f41568abf05ca03d426f86310a2e11c45288a911ade27ca05ec3af096212a204ac05b00820fbc25d8753119203d471b8e6e80b7022c01780f509be2b2c319854308e2016c59383ff0f26376c51d408b8a76010202dc05b07fe267203ec07d0c56137c2428e7480fb1774247404181ea0104270862b00fa1a8c5d9808b012a0f2473c408b879e0f142388a3a80fb03d402084e10c5601f40458095119a11c41fd8a12812b30cc4ff407d81ea0104045807d012a328423887b4812b11c465083fb0f4901f62388ca10f25010602084dd08aa))) (q (ReplayFast.packedGroup 6 0x3c28c8a430ef228b209ec13d079211d4370413d88e211d4521413b9cc2035209bc3f70f4104be19385e0825b15840a28e60825712bc2a9834903dd04a6094881b006a113c22b881d01fa02aa094c4d71b7604a441e83e3077e02ac5c882ed089e178441f85171add04a622783e301560fec094882310a20bb418383228253114c1fd884c822313cc1094079894a01e2084c4bd086d038e0b680e2806f00dc096405b8246016a03cc49f00f103ee177862c81eb079c0f481508157204c0e7880a80c3107c030897901f60a8c4f4406180c203d405589e881eb279c4f589d3011203d2030c061127a084413c89eb02122794264813313ce11ec20b8111050a09bc0e0869a822327ac02e85288213113c4f480fb93ce2dfc4f540f5889e2792030c0f500c227ac55684a681eb018407d80f511d903ee4f5838f094d03d607a89790efa0184406844f13ca0b5c4e940f580c2107c07a842b02be2034344818704a21c6a07ac24d101a113c0cb888501e310ac0af86890d9101864f480c513d20184005897880c327ac4f484c109c218ac5908289178a072c0e080611109036e00b845308922464421820709a208240d286a1050a088c2d0851b150a14e454040d981da00d206ac0d501b2005c4b140d988a60356110895e81a7085470a40cf830e07ba066c03f08b102e60c984ae816b225c084862c807f005c01f407b88a61d2201fc53b0892114c1bb8207016a1d2401f87b30f061e343cf807b05d2068430a809d8a7a027201fc37708a6112429d803f016a081c05c89f1060e293a05cc471040e02240fa8a0d016f03b431640b588a600fc224837701e902762388356807f00fc1bb844910d100fe01f835f1c7e027201fc4530892005c29d8377052202e401f8d3f0a1e114405a8aff07d102d66a18d2708c202da01fc0b900a600fc05a82910a76114c00b8449040e0ddc20280cd1ad2033c69081bd104219fc408885305d20c8c564847b0805033e0298aff1a5e08dc70b80d4819b06fc22840b9807e0a4400b853b0892114c1bb8c17182a143c05b83d908c22fcc57f8684816f28941748323040102d605a8be301862fe205ac0c1017e33d204ec36306d635a204cc2e9035102464eb81cf13e901ee3d983450f3d00fe229818f0e9211241bb807b1b9e17dc022820f0966006c00e8017040e1a2404c8123081a14140fb813b027e0244000803e8133005c1bb809903ee09e42c0813f0e0d026672d8e51026e026409d8505081a0efc0cb812e813304fc3838524812322240cb881080f70c4c6c5807a81171324624407b85be0eba01fc78d0f2a00fc0d140678e061ee40ce87dc809b228c0454049834a004201fc795060e1e0a01ac8c31422114c6bf403384da08ba008cce90522345c0088c95006a344c01f807b00660c6419e832b17ce345405f80671c2e062a019c04d0522345c01a8d130022325401f835518aa00cc68a809d031638c470b82e900ce0b340248be6806700cc5a48b4b0be6007c2f58e0d0c6e222a026c011192a00d4689803f0522345c0268cd9019e05141f580d301e1013602680c31a0d0136026807b012232f408c84050522345c1b1807717ce014c0fd81431771024602684050022325401a8d13007e0a4468b836300ee00cc06687bb06aa16c40a18c55077a345464b85f2809b013401a803317ce090c05c404d80f60a4468b868918aa0464026407b8522345c01a8d13002232540198d1901b2336403d80db016e05ac04c81a9063634541b780b5042e346401a8d130522345c0088c9501b2336403b836301222f9c05b8bb9087e09ec2ea863e81b70a4468b8077006a344c1b1809117ce004464a839905920c6419781751a2902660b58b4916960ecc5638d1506de17cc18a82dd0132109a06cc0cf028a0fac2e780d38506113201ac2911a2e0d8c03b8011192a373c5f38035017e089205cc2911a2e004464a8053006a02fc0338af70a5502de00881288123014c19080bf1bba024204ec0bb017e1efc62a408586fa0fbc17b404d997a013405b8cbd0de20ef468a404d8022325402a804b08820752024c3b3077a08ac68c4011810a34541b7809d1b36021468a804d0022012409582dd154a152204ec3770255024601c809c810b00cc024861918aa0c040488cbd027a0212048c0111a320134689831b02222f9c05c852b0b8611fa042c049002234640268d13063604ac20283b70c1a171c27680c507ad01363788d15002234646e78be7063e00446e78be7009210f462a86f11a2a013468c80b90a5614c46f784ed010a0e4c07d80d901b632f466c83b703a502160088d19025610141d983d48023004404280910a9e344a048c09118aa08b400880850681024601980490c31004604280490022344c1d28534802333a408f8be7017e345418e803900ce0044295408587be04aa024cb4b169204ac0428c5500660124048408581a633640aa8ce9010a2f9c0a98d1302560fc45a581d71a320e9419a815a83af050c3788d15063e02e429884eb0c71034e674808517ce054c689804d025610141a685711c2e2cc405c831901a6346418f8d151b16112418540d3874a09c408a82d3197a345406981e0810b054c6898033023e0ce4088808482b7334417b415386aa0a4468b412b82a6050c095831902b6315419f8be71a0e079c2d7415b8462) (q (ReplayFast.packedGroup 6 0x178c1fa80c5042e0ea410381db020e0fe44888839001629b20c5c07b087a10aa0c3c6890855054e0a98207001e18ac6198a4882a7054c2298a4082ff2f1c1b5828b0412155429382b3056a055c6d44153833620aa079c0f302a5025e4c480970fea00fc0cd898282f3365c24b8b0c82eb1ccc0cb874682c7003c3158499176613cc0194005800a17c20acc00503f500de002803682af00146fe414f800a0872006c005001901ae002806a829b00142e54109800a1a52081c0050a95038e0028ac8802b001400a40a7800a377a04cc0050409023e01f810c801711c4005407787ba010203ac3f9115d01ce2b780ed176d01c60dc8d32806720ec0198071002e29c2038c83b08a600ce0cd8a648047078c134400b8a72181428d860f0ca22aea002c00b000a00cc31585690046023c3724023801611d403b80710ad2008c172835a804717b403984a9004501ce002807300ee0dfc1f68704804717fc002c00b000a01d4334400b800a002c011872914ce18ac2b2871f007e1c4c325807b0cbd008e002802300eb1844734800e80470014011868f09e211245b78722804701dc03a841708e211aa005c00b0045023e03b807108ea24ca005c00b0009008e04780230d79023e00b800480670014007c00f09c9008e0cd866e800b0014039807700e200cc38686630046053c3754023804600cc29d871c8067008c01981630dfd00ce039807700ea00cc01f80a700ee01d4577870080671c141ff86f680470014011866307f21972011c09900e601dc03880230e1a1b0c0b9814d07121bf2011c61b0046192c2a283f9021212ba011c09900650016002807300ee01d4393847109261c22002c099011e008c01d8103000a093c039807700e22e1463780e319bd040e002802300e601dc038813f054a040c0ba86b10d320a2c6728c7502ae056403b807519a21aa41c886ab082621f20bac00502060a9409f807300ee01c40ba869f050e097c6728c750b56055c0ac851f19a21c8c334872882eb001408182a5027e01cc03b8071051233940718c74820705fc361403387f61ad2002c005089e1a3a002c43300660014011807100ea0b6c0ba8103030e1bf40bc858f07660c1c63083e30db1061e039807507f6132435382610d6905d6019800508660b6c0ba81798af6038a0bac07100ea163c21a8c5302ea2b7462d4175830e05d2019c033000905d628686c30d620a1c34f4005804600140bc81d90166196a0adc36d018e115c1be40058862008c002410380e601dc03a86b90e3a0354348871311a611cc594846881c712e40ab81590a0d008e081802301c613f4038807700ea317c0ad817518ea32ac199417580ee038c038802318f6056c0ba410382b6008c07184fd00ee01c403a8c5f016602c42c540e38316008c218807100ea2b340ad84b9031e0a9407184d70205063e038802300ea318c0ad817518b5062e0ad818b0eca00cc0ad802300e601c462281751875062e0ad8bbe82eb14340ba871d07ee1c320adc29102b5061e0388075049e31620adc02300e201dc27e807518be09b463a84f70c5e056c6348c4f056205fe35b83f90d7105d635a86fd05121a9a011c02305a218bc0ad845302ea11c423a871e82eb05d4039807700e205fc37f80350c860bbc1c3417f80ee01c41fc86df05de0d6c28c82fe82eb1c441fc870082b7186c03980770e1a1bac3218daf02b618ea084c4710e09029e238849280470564011408f87e20424011c023152d00ce5df86731af9008e168802309ee15ec01981db014e023a084c07700e201d408482d11c0e1472084cd8304f60724084807300ee1a1c34082630b5a1504321868c821306740cb803f0cf1026604c810902d70f840204109813205d439380990cd2185c30a855302fe1a5c131816b0d5e1ba427b810882ff066433f414f8c86158c0a7416b82d6198403980710de905ae393817f02d602641f8827f030e1c8433486170aa6098c35784f705320a5c6ce84a10355061e01f809882ff1a5c04c819d02eb00fc390416b8d421a5c0cb867e813305ac04c872b02d602641fc87088133026437783fb0e19026602083dd07c60efc039807707ee1b7404c85da82d71bfc38e816387fe1bca0adc4710e5104fe27b8162827b2b9c5748506808f0eb4023817e826f182c1fd813681fb065c0cd89010e1e17e444840a1836e170418885e6812b066c09e404184a20102040c29307160282024c09500910106229813f01fa0104426882907f620f2020c45301fa04fc0ad8db90102010207ec13f08ae056c055819b02d620c407e884482d7066c0ad8457027e02ac208816b104e210411982f282d7067464583fb0f8502ae0cd80aa80832414020892082b7114c26a815b033a065c423415b89aa056c64587ca82b7066c09f84d514e629040aac3fb1511054e5268923144627bc1c083c3198904fe584840c81e71ec40768a2281b303643d1409586220aea040c4d51b7206940088311058101061fd8914801f003c29d8081078a3994020847501e5010604083c51cca010450d847101e5020626e8041001e02041bb840881032dfc3228a0308de226c1cc8094808300fc007c00f0082005c36b404181d2003e00780f70189003e0628041002e02041c880f3001e20a409ec1971139020600b83bf0c4a0b94020828107e6020409e847d01e6) (ReplayFast.packedGroup 6 0x228208dc00f105d044e00788028213003c3ca4101801e208207dc00f0f1903e60078e7281eb003c22d40e9801e00fc17783da807313dc1088038806f02f407682fc801f005c007803716fe372a007c037001e18ac2c38c131519038e2298a7281c30f0c02e40dd81ba07b40a840dd83d62ebc29785bd01ea0ada06dcd4f07d6336a06bc389099e036a069c2eb00b9032e0f38c76818303044c7819b0fed03062298993001e18ac6198990801b003406940bf801a0622051c00d014502b60068266814f00340c64073801a2dca036c00d070900e600684b6806716940ef825c802b02b400a402f922a0fe4012c06d0072262c0178033004a0fec556899680db00bc012827f04a20b0a024c4ef0c3900e601c80330092014c23a803880a713bc05f4049805e00e4024838f014d01260398039805e114c01c871914a900e60178aad004900be019803916fe00ba01cc039004a1d24530403998fa00be00b80f8804b00cc024803f01820094531838f07c2113c419802f15720382012c049005e00e4060819b10720e3c3ec844f006616fc0128834805f0124017803f00a500e601c81010072114c0608049115a11dc06540398182012406e800d009200e4036875307de0e3c229803301ae113c23a80e18f3624345038a5f01da02460d2823a80db0304017899f08ea01b201cc0c1005e00e44cf892d00da00bc02480c1133e0e3c4708033089e1fe44cd8091131500e606080390092037623a80ca8073114c01c844f08ea297a01cc0330072035e23a88328073035c01c819b0f35035e0cd8956807301241c780d708ea00e206bc4c90512082c21c81a5047605140fc40cd85da0172060c033018200dc5bf8a60819700fc53140c5801a1d4a060c03f009101b62298998809301242298dc9009201b4053c5b50336114c094882480db11d4036819b0e6901b6036803309de12bc2aa80a7121602fe0128060814f00cc5b1807383361f62036c02f0092114c029c99903361fe2024c04914b6296437d800e809303144a28032805f00bc0628052806f11d40b1402f80e601dc22b805d009201041df809b014e00cc5d58049013601041df807708ae0174017803300e6029c17680d70026066c3f5402f8092026c02083bf00e601dc22b805d014e01b401780bf0bf203b401b40bf88a6255a053c799006a0354229851114a901ce1c7804880a7014c0378049818a01cc02480f880e70314024800b00a722b40cb8838809301041f0845300a601240368a2d121a0b543cd406d80ee114c503404980ee094403688f5089e28240ce888f04fa012440b406d80a600cc22b805d00820efc17680d70da2066c10487d880a701dc22b805d0f32242c01a8073145500e6229890c806f114c3cd402f88a628b2010c0c3014d0036006833f0a060084006811d0d1214040b481f7097612e409b402180ba00bc006802117060c6c6e78b8080430084006402f801a032419f800d0a0212ec281868900da07dc0228039024600bc56b8037167d00e628181f70a0212ec09e8ad1165e00de0b4814a805f0034091811d15e5003625d84bd019600e402e800d006e0bdc0178321063e2e4a01bc00d0a02103401b800d0072017406584bb097a1bc44988b99076237245aa82ed037a1aca01bc00d0072017425d84bd16ee0bdc0af400d807212ec25e82f701d200e4065800d018200dc02e8b2b063a2ce425d84b9097a11640c28445122500de02e831d097612e425e85b3019a02fc0298b9f06d600da029c4bb0972017425e85b300a60dac1b18ba501ba15745ac4053880a014c0ac81430189033605f8405077e014c25c8b7b06d6038c275817d019a0584219814e818300e4296400d801a03041b18da1172903065b8804b818200da006cb3516e2014c5c98367001a2cc408d8b05077a04840258aec80730cec1bb811f065a2e741b38b770196030418c80fb0072038408440fb866e2e62074cb2f01d20ddc19d8b87080e0cb425e8035170e12ec25c8b83076604cc463847501f503a65b580cb097612f402e82f717020c745c183b10aba0042065c501097212f40898a9d01962af41da80e9081a0f1a074c4bb097212f41bb81331546101c0748a3c8197044c54e80cb06320cac19a8ab7156a0ef41b3860d0b8e110402588ff1531032e54e84b9097a0f940bf8ab7077a032a0bfc4bd097212ec17b8ab500be01741df8301001e356419240cb956e0d9c02c8aab097612e425e837705ee2a8c55a82c7001a38c4065830c82272abc28084b9097a046c0898abd1546103454c8407118e00d41d98399078e2adc1948ab482bf2aac1908b70826f03140bd41338dae19aa08fc4bb097212f42c188c503361b5c5224103823e1a2438340ab8326156a030c499095e19340bf40498866012202ec05d01560182012c4af0a8e1264326859d099210440128bc716820a2c44c82d903fa034424083bb02050176229805c8123104426481a5038a16742d081c70a360ee421d405d80ba005c030405d8122003c315842900ba04cc24c413188a627ea083c41b0832142400a40db88220092011c2690046077c632408f88e2247a03dc137009f182c0988796802f005c229808e8017002c22a804f04fa00fc0c58dbd042e076c0f7400b831636f403d84530892057c01f845501b609f425d842b075e12c425584b30a0e)))) (q (q (ReplayFast.packedGroup 6 0x1c00581970176056201dc033007e010a019c0070016018c08d816107f6058a016c4ef0702132c22e400780be019c003802d009e03d427a863b1c8a2c6c2dc820b007604dc019815e807703d427a849d0a7e18ec7228b1b0b72082c01d8da5078206ac019813c80770514019811e800f019c03d803b000d01ee016805f00ce013c07a80b500f604dc01a80cb01f501ee05b812100fe05f2016c067005a003c003402d81ea003c0d1802d050204ac0c88017008500b601680df00bd00b600781a300ce017c07a81370266063404e802c80cf017c07a807b026e13bc033815f001e04cc04e80b880cf00fc033407b807e06dc0cd816100be00fc0db807b033613d412a8405009e03d406484990c76127425785b91c8a14fc06e80ed01ca029a06ec1e50049032601f81b7033613d42028143033a12bc053c5551402169406182030b1a05da03dc03f036e01ec01f803b019101ee02780f5016e04a40ce800f0169017e00b805f036d019e0ce81b6809f013c0338096809f013c01d8067026601ec04ec137051203d4106406785de005c0db404f80ce029c07180e10176013c04e80dd032e05fa04ec4ef032e0582027c04f09de0272072c1210252082c019409d813a04241fd812081c703a405340e1827a13bc0ac80f5037a06740bc8791036d029e033815f01f6038401a8101007e029c0db40e181ea04dc065c4ef093216e40b985930201019e07a800f0346019c09b8133017302e407d4067801e068c07a80cb08c6177c06f80671562062206fc0f5161e003c0d180f501bd032e00781a301ea032c58780df809e03b4144818f0255032e06a803f019306dc0cd81228177053c1fd811e814f06640af40a5873a2cb409d409d81da037204cccdd07d63552041c15307fe195a03fc3fb021101ee0af81970201013e027813680f3082426681f880e324041fc804c80db0fdc012406981c208a2033c12901da04ca01dc03b001e018e01f817a8077003c01d405d81ee091c07c80df06fe01fc012405597a233240118cc6809f03b40904047807e05ac022c00b02f5010e0cd81b68063062c09e83f70289009e18e805c80470c7c02e401f8642017200dc31b00b900662688622800b015400240078352052a000c0c91b9e002400d844f004e0cfc2fb805d0d12007400c801f008a010c0208023041e38e41d680070a0a0df40b284b516fa039422f835d000202940f981748047373c004801b089e009c19f85f7003a010c0d980310d1201742298023009e018c023856d022e01a42db8cf71a82343c6358cc30302019c05d8305060603fc0a64069808201a403681ff18f20bb44d4406d9c3222e2034c09703fe224a023c05d08a60f0c023406380820c1c03481490786025c0ff806280d3335c381406383362242027c05d009e0c1c03183c30f8206140364063830a359a027c8470f96207417683c318f1008e00d844f08a6008c04c8453009e20a40248830809f114c3e0819d1035008e229801b0046013a023c89303322862011c4530012006c2278dcf004e0cfc2fb801d008601040d9868900ba01a40388703034a018c023802280e30ba468f406988a6002400d844f1b9e009c19f85f7003a010c02081b30336018c44e805d1b9e24140d281af03fe060a031c91d11722a244d484ef05160c5a027c9fb03322232023c2ed18f1010e0d9868900ba114c03183bf09d20f741f080430022011c0a981a5037223cc48282ed1a61011e0088047060e01c2023c453008e05540714047808e288c1fd8034808f2e44176812e808706cc02e84530022010c023885107f620fa023c05d060e06146a6404382a61f0c40a882903a20bb421a8d4c80731f0c0ce88288047066c45c401b8012114c227833f0bee1a240c3801d0032006c02286e71c0a031454b8023008e373c0138039054a1a2420681650272043c58181f3009d00e602e810502de15ac0b884be804717dc00d833f07c213a40b28139020601ea004c4d7089e0cfc2fb80090d12007412786e703e215341a180c5023208bc0e1400988a6135c227833f071e093c1a18009023201e40348039015e0114021801b0c1204e404e4009849e135c1a18119077e16d402e8043003600740d881c3048a0cc47148211014e008c00482a9010604e408186590e8a1d34371874a80130114021816d0012027608182fc81331f2c0ce884680e71d7439c81a50f5501b60658d3a805b00b401a405f8336044a016c097193203ea007c10d04f20094036803f036e13dc11a80f9001e066c080810b09b1002e0df802d0016017c037c025036e03e41cf809d0c0100b6037827d021a0fbc11a807301f206fc350802d004a09f415781dd1c0a094c06786890b4e0b3c149830f00ae0d1c71e8098837f0ddc08640f5802e03d206ec17301b9003e00788e4837b003c43b41b7801e0f6a0d5c00f0d0506a600787e48217003c08540b5801e02d20bdc00f02f50646007819080bf003c02f410d801e04320d1c00f0a4506860078584831f003c2c0418d801e261a0c5c00f1c490626007895282ff003c39e417d801e1e9a0b4c00f0e9d058e007884282c3003c42b415f801e225a0acc00f11690546007887a829f003c465414b801e25ca0a2c00f14a504f60078a84826f003c5144133801e2522094c00f0ed9048e00787f08243003c3db411f801e) (q (ReplayFast.packedGroup 6 0x67c2dc85fb1b86188410c80d100090086240806709920a2c0ce803900ae069401f88990042082415a85b91b86086427784110c4203442fd819f034e001600282cb010d00fe2b985bb00770ad401082b280731044104828b099201e411185a10ae6146c2dd819b08760acc02c8020800f028400340038006001a015c05b000d007e08e8006803b02d4003401b816e001a008c411032a067c0618011033a0824266802100ae016411387890b41004610484cd09de0dac1fe8bc70c9a193c6e186210ae62d0444c806b0ae205da005c46f00a500260038009016e066c3ae82090516010c03987ab058a11ec3d640078036011c021801700360184032805d00360184032800b000e06146988d5306d6012a003c00b003601840038065030a3002005c0070036018438d8aff00160df406381f10099002e005801b000e095c03280af01660044051871a8023006c030800700ca01741af81851802012c6984007800e002e00d8061004a002c021801d003600a40088ac7022a04640238065003e005c015814100a2018c02f400b801600e4012400b8086007400d80290022011c03280170066015400540398036011c00e8ac7022a04640328043003e0504015c0d300ba013a00fc313062a00ac058810e803b010c00d80610002007400f80170076010401f890107f600e201fc01704ae050c0ee862f017a0bdc0c28c01024a05742058c6c8077007c00087550e35007600d8065002e007c021803f003a002c02f803300360efc1048071171201dc01d407180de066c523406f80ce02440a9405f8016006c1df8033033624840cd803b07f62412005c01b077e00cc020800b09de03344b883a108de17942a38b410fc1007601f8043003e039c00e801100a200cc02ac0ed0e662d3c1b840518022014401980ed06e21d641fd876280a306940a980d907f603ca00ec1b50366027c00e8b1c807f018400d403b922a335451b401f808e006e018801f008621a400b800106ea0dec00d80850819006e00d803e804701040cd8a88803f000400f8017008601bc057886900361d5410b816505f6004404c810f00be009402a871b043e01d4020401f808600c40008869007e01bc05786db0eaa085c02e816500a2003c12c809901521f7a00dc01b1806007c6a6401b8036008c600403780e20092009c3f707fe00da005c01300750026009800a800f002400340d382b6001a065c013027d000e00980028193004c0a340c18026041205eca97000d02ee00984be811b004c04640b9955a001a05bc24f000d02d62738006815f135c00340ab802626aa053c0130ff9025e0098096814b004c3b8409d80260a9204dc0131345026600982aa812b004c400407f802626a203ec01311c501ee00987fe80df0d0c003406d802621d2034c013135901861f18006803313bc31d859b05160064030406780260302026c901012a0fec026406587ba001a020c831008201b442240418b7e0ddc00b884d08ea010403281c9104501960038017109a034c42a8413071e1f8c104883109a601a2023c3e1000d010639f807d000e16d43f18831004a01042278850806f001c229806514f100ce01980371045010627980d6806f001c0198453006d00ce0228032806f066c50f4033806604c40034035800e114c40d403383362052009c00704a2001c01b8013106213bc021815308ae114c01988288027001c01b80670026114c04c4013800e00d401b845700de004c229807a802700d4009803700de17942a3856f07f61cfa01ac007002600dc033816b00820efc023807e8027001c01b806702d601041df8013013a011c01a87db0702026c052409d802600dc04e83fb0fc502760038453000e027401b809b00de029c1fd873f05e21fca053c03700ce026204ec00700de00dc03384570b2e14fc00b807b0133206c645819d0f8101ee0038041077e01ea009c007006e019c22b806f00820efc39988150fae026c3f48013019a020e00b882880ff335401a4037800e114c003819b08ae01bc03f800702d6019c0cb8901012a02f401b8b8901fa026c42e403780ce00da03fc04301e1011e023806f00ce184a03dcda5172e033439c40018002001a03bc0cd166501be13f82c280cf01dc003404f809e036a014c1b5036602bc014810e80c70694041402780c6009c606801f1ac5009e00d8027181d018e6b08c0b0046357a02fcbff1a92008c00f8d471ba2351202ec23d000d013e0b380270131003e0038457009e00941f7800f000d013e1f78025000e113c229808313c213cc019400f889e114c1fc800e8087113c003403b8e721ff441e87dd0b2a2132018c457000d003e279808307ee00cc523400b8e62066c3b84007804a002c012803b07fe001c0db811f0332046a003c00f000e009401d803107fe010c0c44031801e00ec018802507fe0172003c007021900ee01d804f027900ee1bb803a809f01b40a2403388ea00ca021c1a3006206dc021812108ea013a021c1a3006206dc0558043031e11d409540318062017a02ec14505120622003c05d000d013e257855308c636ac09682d88087010c018804f008a0302027c4ef034237ec08d804587fe0092021c4ef034200c4003815102d2326429d8158807f301c6a880271aad00ee0db80d300dd00ce06988a880630094022800b807e00c2003c03b0066) (ReplayFast.packedGroup 4 0x1b200cc001006a00560cd8001002a00640128089103d006600a819b0002208a00ac19b00920102009c00309062b4a008c1a505162f1c162864f092a06ea007c0a705161f72006c28b168208ec2c88dc31af616e45e382b3056a000c1b581568017060400a4001801e005c00080c50a7600da000c01b006201940078001080a002c015812702ca0962005c00d0696032c00e800a801b00740078001013a0d441d684ad096a009400f800d07ee0302006c0bf004d000600080170176066c0644001802e010c00681530a76019c06a8903147e28dc2d480010822022c5788935026a194c0c98010801b14ec00980248017005c006400580860014001800b108e2a1c001807f08e20062005c0050006066c03d800b109d00160018005000f010c48e40058006010c0cd87de800711ec000801b1cd9000624084c909de082400084110006001c145803900ae06940024007800211ec0cd8094800b00fc44c803b0b7218841dd800480070674000c0170002077423d87768003082410d847b090210cc01081a5008e0a2c675823b0ae6039c2dd82b30096005c45d8007013a0004001802917d1001e003827903de00040e68003011a2fa2023c017015500860228082800b019c264828b033a1044104848109de00e402b81a5034e00fc44c80210566))) (q (q (ReplayFast.packedGroup 3 0x5400f4003802e00640098003002202e400440118006006400a80b90f5d000e00d8013002a00840018011005d008600a8a79002a340a00cc0010066005400b80190036248426880250222105c5464019800200cc00a84ef0032370c24c856f0036005c04740198006005c00a864d178e006c02289048027003c00a80190082005c009801b0fb9004e00b8677014e000c0ee8bc70c9a370c5a0803d01d6009408383830025007620b80aa801f003c0208015002e024a007c0150992000c00e8017014e1f2400d87dd001e38ec0f4857c803b005c00e801b0e05007e00b801b00f9007600180150412069426d8017032e) (ReplayFast.packedGroup 2 0x2862007c0011039001e0018006801300240018043033601ea004c003008601fa001c01b001e00240098003002a005c03e81a5003200941bb801100d10066140802500d2033c04080ad00230fe404d4009802e000400480130006025c00a80a501da15bc2c880010412025c219806900de007401640098006)) (q (ReplayFast.packedGroup 1 0x211c00382091c7606e426d400b8036001400480cd033613bc00d80030fbe19ec104800d099a2f1c26d80ef01d61934012800b070610540d640018002) (ReplayFast.packedGroup 0 0xc400b804300060014000819b001d001600180230036002400180050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21986 : (runProg 6 (evenMask 217) (s21986,get4 s21986 0) p21986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h15 h18 h23 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u40 := (R u104 Z2030 104)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s21986 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5123 u84 84) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1203 u23 23),(R Z5759 u107 107),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u47 Z2415 47),(R Z6840 u28 28),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3782⟩,⟨⟨Z247,(R Z5249 u107 107),Z247,Z247⟩,⟨(R u126 Z1546 126),(R Z5848 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2842,(R Z7058 u28 28),Z2842,Z2842⟩,Z4199⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5473 u107 107) u109 109),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1765,(R Z6196 u28 28),Z1765,Z1765⟩,⟨(R u126 Z3205 126),(R Z7457 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4627 u109 109)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z5610,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u57 Z2086 57),(R Z6538 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3505,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5155 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1359,(R Z5779 u117 117),Z1359,Z1359⟩,⟨(R u121 Z2535 121),Z6889,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3835⟩,⟨⟨(R u71 Z322 71),(R Z5283 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1591,Z5968,Z1591,Z1591⟩,⟨(R u121 Z2953 121),(R Z7121 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4371⟩,⟨⟨(R u76 Z588 76),(R Z5498 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1833,Z6280,Z1833,Z1833⟩,⟨Z3326,Z7612,Z3326,Z3326⟩,Z4687⟩,⟨⟨(R u18 Z887 18),(R (R Z5631 u109 109) u127 127),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6652 u119 119),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3577,(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5174 u84 84) u117 117),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1389,(R Z5802 u107 107),Z1389,Z1389⟩,⟨(R u116 Z2647 116),Z6926,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3876⟩,⟨⟨(R u7 Z340 7),(R Z5303 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6028 u119 119),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z3019 57),(R Z7241 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4455 u117 117)⟩,⟨⟨(R Z651 u109 109),(R Z5531 u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u116 Z1864 116),(R Z6336 u80 80),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3385,(R Z7714 u88 88),Z3385,Z3385⟩,Z4922⟩,⟨⟨Z1023,(R Z5671 u127 127),Z1023,Z1023⟩,⟨Z2243,(R Z6737 u88 88),Z2243,Z2243⟩,Z3620,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5222,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1471 u30 30),(R (R Z5824 u109 109) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2735,Z6978,Z2735,Z2735⟩,Z4115⟩,⟨⟨(R u65 Z428 65),(R Z5435 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1703 65),Z6120,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7358 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4562⟩,⟨⟨(R Z700 u80 80),(R Z5568 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u7 Z1990 7),Z6460,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3447,Z7772,Z3447,Z3447⟩,(R Z4962 u117 117)⟩,⟨⟨Z1079,Z5691,Z1079,Z1079⟩,⟨(R u76 Z2287 76),(R Z6785 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3712,(R (R Z5098 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5129 u84 84) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5763 u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6847 u28 28) u119 119),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3789⟩,⟨⟨Z287,Z5256,Z287,Z287⟩,⟨Z1557,(R Z5856 u127 127),Z1557,Z1557⟩,⟨(R u57 Z2940 57),Z7064,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4218 u107 107)⟩,⟨⟨(R Z519 u15 15),(R (R Z5480 u107 107) u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1787,Z6212,Z1787,Z1787⟩,⟨(R u47 Z3228 47),(R Z7580 u88 88),(R u47 Z3228 47),(R u47 Z3228 47)⟩,(R Z4643 u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z5616 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2095 57),(R (R Z6568 u28 28) u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3545,Z5014⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5159 u84 84) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1368,(R Z5788 u127 127),Z1368,Z1368⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,Z3858⟩,⟨⟨(R u71 Z327 71),(R Z5287 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1603 u127 127),Z5984,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2957 121),(R (R Z7136 u28 28) u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4399⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5511,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u104 Z1845 104),(R Z6304 u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3341,(R Z7639 u88 88),Z3341,Z3341⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R Z938 u23 23),Z5638,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2183,Z6713,Z2183,Z2183⟩,Z3593,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5179 u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1393,(R (R Z5807 u107 107) u117 117),Z1393,Z1393⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6937 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3880⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5309 u117 117) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u1 Z1666 1),(R Z6044 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3029 57),(R Z7253 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4484 u109 109)⟩,⟨⟨Z657,Z5549,Z657,Z657⟩,⟨Z1897,(R Z6410 u28 28),Z1897,Z1897⟩,⟨Z3412,(R Z7737 u28 28),Z3412,Z3412⟩,(R Z4929 u109 109)⟩,⟨⟨(R Z1047 u23 23),(R Z5675 u107 107),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2248,Z6744,Z2248,Z2248⟩,Z3649,(R Z5067 u84 84)⟩⟩,⟨⟨⟨Z164,Z5230,Z164,Z164⟩,⟨Z1484,(R Z5830 u109 109),Z1484,Z1484⟩,⟨Z2743,(R Z6986 u88 88),Z2743,Z2743⟩,(R Z4123 u84 84)⟩,⟨⟨(R u26 Z446 26),(R Z5445 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u38 Z1723 38),(R Z6132 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z3117 116),(R (R Z7413 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4583⟩,⟨⟨(R Z704 u80 80),(R Z5577 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u7 Z1996 7),(R Z6492 u119 119),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3456,(R Z7822 u119 119),Z3456,Z3456⟩,(R Z4971 u109 109)⟩,⟨⟨(R u18 Z1089 18),Z5696,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u47 Z2308 47),Z6809,(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3729,(R (R Z5106 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5136 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1274 121),Z5768,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2509 57),Z6856,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨(R Z296 u102 102),Z5271,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R Z5865 u117 117) u127 127),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R u57 Z2944 57),(R Z7075 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4227⟩,⟨⟨(R u76 Z574 76),(R Z5486 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1814,Z6244,Z1814,Z1814⟩,⟨Z3318,(R Z7588 u28 28),Z3318,Z3318⟩,Z4651⟩,⟨⟨(R u26 (R u18 Z866 18) 26),(R (R Z5621 u107 107) u117 117),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6600 u119 119),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3563,(R Z5022 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5164 u84 84) u107 107) u127 127),Z35,Z35⟩,⟨Z1373,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1373,Z1373⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z6900 u119 119),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,Z3862⟩,⟨⟨(R u71 Z331 71),Z5292,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1614,(R Z5992 u28 28),Z1614,Z1614⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4419 u127 127)⟩,⟨⟨Z609,Z5516,Z609,Z609⟩,⟨(R u116 Z1852 116),(R (R Z6312 u28 28) u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3355,(R (R Z7689 u28 28) u88 88),Z3355,Z3355⟩,(R Z4908 u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z5646 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2188,Z6719,Z2188,Z2188⟩,Z3610,(R Z5050 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5186 u84 84) u127 127),Z88,Z88⟩,⟨(R u76 Z1439 76),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6942 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3884⟩,⟨⟨(R u1 Z396 1),(R Z5422 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1678 1),(R Z6062 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z3033 57),(R Z7298 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4498 u117 117)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5555 u107 107) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6424,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3424,(R Z7744 u28 28),Z3424,Z3424⟩,(R Z4936 u127 127)⟩,⟨⟨Z1060,(R Z5680 u109 109),Z1060,Z1060⟩,⟨Z2256,(R Z6754 u28 28),Z2256,Z2256⟩,Z3658,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5239 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1496,(R (R Z5837 u109 109) u127 127),Z1496,Z1496⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6997 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,(R Z4142 u84 84)⟩,⟨⟨(R Z462 u12 12),(R Z5453 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1746,Z6148,Z1746,Z1746⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7427 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4594 u107 107)⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5583 u117 117) u127 127),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u71 Z2016 71),(R Z6502 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3471,Z4985⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5703 u117 117),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u126 Z2390 126),(R Z6819 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3739,(R Z5113 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5150 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5774,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2521 57),Z6884,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3823⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R (R Z5277 u107 107) u109 109),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1582,Z5958,Z1582,Z1582⟩,⟨(R (R u57 Z2948 57) u58 58),Z7100,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4315⟩,⟨⟨(R u76 Z581 76),Z5492,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,⟨Z3322,(R Z7593 u28 28),Z3322,Z3322⟩,Z4667⟩,⟨⟨(R u18 Z877 18),(R Z5626 u109 109),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z2151,Z6614,Z2151,Z2151⟩,Z3570,(R Z5029 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5170 u84 84) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1379,(R Z5797 u107 107),Z1379,Z1379⟩,⟨(R Z2635 u52 52),(R Z6922 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3868⟩,⟨⟨(R u7 Z335 7),Z5298,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1633,Z6004,Z1633,Z1633⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7194 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4443⟩,⟨⟨Z646,(R Z5523 u107 107),Z646,Z646⟩,⟨(R u104 Z1857 104),(R Z6322 u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3375,(R Z7701 u88 88),Z3375,Z3375⟩,(R Z4915 u84 84)⟩,⟨⟨(R u18 Z971 18),(R Z5664 u109 109),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u47 Z2200 47),Z6731,(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3615,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5210,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1461,(R (R Z5819 u109 109) u117 117),Z1461,Z1461⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6972 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z4076⟩,⟨⟨(R u65 Z415 65),(R Z5427 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1695 65),(R Z6100 u119 119),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z3059 121),(R Z7322 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4511 u127 127)⟩,⟨⟨Z687,(R (R Z5562 u109 109) u117 117),Z687,Z687⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6446 u119 119),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z3430,(R (R Z7753 u28 28) u119 119),Z3430,Z3430⟩,(R Z4957 u107 107)⟩,⟨⟨(R Z1074 u117 117),(R (R Z5686 u109 109) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u76 Z2281 76),(R Z6769 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3677,(R (R Z5094 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5243 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 Z1535 126),(R Z5842 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7012,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u76 Z481 76),Z5467,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1760 u102 102),(R Z6176 u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z3181 62),(R (R Z7444 u28 28) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4617 u107 107) u127 127)⟩,⟨⟨(R (R Z781 u12 12) u15 15),Z5592,(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6520 u88 88),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3495,(R Z4993 u107 107)⟩,⟨⟨(R u71 Z1167 71),(R Z5754 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u47 Z2404 47),(R Z6832 u88 88),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3763,(R (R Z5119 u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5125 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z5760 u107 107) u127 127),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u47 (R Z2426 u15 15) 47),(R Z6841 u28 28),(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,Z3783⟩,⟨⟨(R u38 Z263 38),Z5251,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1547 u90 90),(R (R Z5849 u117 117) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2850 u23 23) u56 56),Z7059,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z4206⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5474 u107 107),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1767,Z6200,Z1767,Z1767⟩,⟨(R u126 Z3206 126),(R Z7461 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4631 u109 109)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),Z5611,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u57 Z2089 57),(R Z6542 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3517,Z5000⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5156 u84 84) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1363 u28 28),(R Z5782 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2541 121),(R Z6890 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3837⟩,⟨⟨(R u71 Z324 71),(R (R Z5284 u107 107) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1600,(R Z5970 u80 80),Z1600,Z1600⟩,⟨(R u121 Z2954 121),(R Z7124 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4374⟩,⟨⟨(R u76 Z592 76),(R Z5502 u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6292 u119 119),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z3333,Z7614,Z3333,Z3333⟩,(R Z4691 u127 127)⟩,⟨⟨Z917,Z5632,Z917,Z917⟩,⟨Z2164,Z6660,Z2164,Z2164⟩,Z3579,Z5037⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5176 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1390,(R (R Z5803 u107 107) u117 117),Z1390,Z1390⟩,⟨(R u116 Z2648 116),Z6928,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3877⟩,⟨⟨(R u7 Z342 7),Z5305,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6030,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z3020 57),(R Z7244 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4467 u127 127)⟩,⟨⟨Z652,(R Z5542 u107 107),Z652,Z652⟩,⟨Z1871,(R (R Z6348 u80 80) u119 119),Z1871,Z1871⟩,⟨Z3386,(R (R Z7717 u88 88) u119 119),Z3386,Z3386⟩,Z4925⟩,⟨⟨Z1032,(R (R Z5672 u107 107) u109 109),Z1032,Z1032⟩,⟨Z2244,Z6739,Z2244,Z2244⟩,Z3642,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5227 u109 109),Z141,Z141⟩,⟨(R Z1472 u30 30),(R Z5826 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2738,(R Z6981 u119 119),Z2738,Z2738⟩,(R Z4119 u127 127)⟩,⟨⟨(R u65 Z430 65),Z5437,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),Z6124,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7361 u28 28) u119 119),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4566⟩,⟨⟨(R Z701 u80 80),Z5570,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6464,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3451,Z7778,Z3451,Z3451⟩,(R Z4965 u127 127)⟩,⟨⟨(R u18 Z1082 18),(R Z5692 u127 127),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u76 Z2288 76),(R Z6786 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3713,(R (R Z5101 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5130 u84 84) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5764 u109 109) u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u104 Z2491 104),Z6848,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3792⟩,⟨⟨Z290,(R Z5257 u127 127),Z290,Z290⟩,⟨Z1560,(R Z5858 u117 117),Z1560,Z1560⟩,⟨(R u57 Z2941 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4221 u109 109)⟩,⟨⟨(R u76 Z522 76),(R Z5481 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1788,Z6220,Z1788,Z1788⟩,⟨(R u47 Z3230 47),(R Z7581 u88 88),(R u47 Z3230 47),(R u47 Z3230 47)⟩,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5617 u107 107) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2097 57),Z6576,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3547,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5160 u84 84) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1369,(R (R Z5789 u107 107) u109 109),Z1369,Z1369⟩,⟨(R u18 Z2570 18),Z6894,(R u18 Z2570 18),(R u18 Z2570 18)⟩,Z3859⟩,⟨⟨(R u71 Z328 71),(R (R Z5288 u109 109) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1604 u127 127),(R Z5986 u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2958 121),Z7138,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4407 u117 117)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5512 u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u104 Z1849 104),(R (R Z6306 u80 80) u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3351,(R Z7648 u28 28),Z3351,Z3351⟩,(R Z4731 u127 127)⟩,⟨⟨(R Z940 u23 23),(R Z5639 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2185,Z6714,Z2185,Z2185⟩,Z3594,Z5042⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5181 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z1426 76),(R Z5809 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u116 Z2694 116),(R Z6938 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3881⟩,⟨⟨Z387,(R Z5312 u127 127),Z387,Z387⟩,⟨(R u1 Z1668 1),Z6052,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z3030 57),Z7258,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4486⟩,⟨⟨Z663,(R Z5550 u127 127),Z663,Z663⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6412 u28 28),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z3413,(R (R Z7740 u28 28) u119 119),Z3413,Z3413⟩,Z4931⟩,⟨⟨Z1050,(R (R Z5676 u107 107) u117 117),Z1050,Z1050⟩,⟨Z2250,(R Z6749 u80 80),Z2250,Z2250⟩,Z3651,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5231 u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1485,(R (R Z5831 u109 109) u127 127),Z1485,Z1485⟩,⟨Z2744,(R Z6988 u88 88),Z2744,Z2744⟩,(R Z4131 u84 84)⟩,⟨⟨(R u26 Z450 26),Z5447,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u38 Z1724 38),Z6136,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z3120 u128 128),(R Z7415 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4587 u127 127)⟩,⟨⟨(R u71 Z742 71),Z5579,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R Z6494 u28 28) u88 88),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3458,(R Z7829 u119 119),Z3458,Z3458⟩,(R Z4975 u117 117)⟩,⟨⟨Z1092,(R Z5697 u127 127),Z1092,Z1092⟩,⟨(R u47 Z2310 47),Z6811,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3733,(R (R Z5107 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5137 u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1277 121),(R Z5770 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),Z6857,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨(R Z297 u102 102),Z5272,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5868 u127 127),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u57 Z2945 57),(R Z7078 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u76 Z575 76),(R (R Z5487 u109 109) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1815 u107 107),Z6248,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3319,(R Z7589 u28 28),Z3319,Z3319⟩,(R Z4659 u117 117)⟩,⟨⟨(R u26 (R u18 Z869 18) 26),(R Z5623 u107 107),(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨Z2136,Z6602,Z2136,Z2136⟩,Z3564,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5166 u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1375,(R (R Z5794 u107 107) u109 109),Z1375,Z1375⟩,⟨Z2613,(R Z6902 u80 80),Z2613,Z2613⟩,Z3863⟩,⟨⟨(R u71 Z332 71),(R Z5294 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5996,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2962 121),(R Z7189 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4422⟩,⟨⟨(R Z620 u15 15),(R Z5517 u117 117),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u116 Z1854 116),(R Z6316 u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3357,(R (R Z7690 u28 28) u88 88),Z3357,Z3357⟩,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R Z967 u84 84),(R Z5648 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u47 Z2194 47),(R Z6721 u28 28),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3611,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5188 u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5816 u107 107) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6959,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3886⟩,⟨⟨(R u1 Z398 1),(R Z5423 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),Z6068,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3034 57),(R Z7299 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4500 u117 117)⟩,⟨⟨Z683,(R Z5557 u107 107),Z683,Z683⟩,⟨(R u38 Z1930 38),Z6428,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3425,(R (R Z7747 u28 28) u119 119),Z3425,Z3425⟩,Z4952⟩,⟨⟨Z1070,(R Z5681 u109 109),Z1070,Z1070⟩,⟨Z2259,Z6755,Z2259,Z2259⟩,Z3663,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5240,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1498,Z5838,Z1498,Z1498⟩,⟨(R u62 Z2781 62),(R (R Z7000 u28 28) u119 119),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u76 Z470 76),(R Z5464 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1752,Z6154,Z1752,Z1752⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7436 u80 80) u88 88),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4595 u107 107)⟩,⟨⟨Z774,(R Z5586 u127 127),Z774,Z774⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6508 u88 88),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3472,(R Z4987 u117 117)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),(R (R Z5704 u117 117) u127 127),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u126 Z2393 126),Z6822,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3754,(R (R Z5114 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5151 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,(R Z5775 u117 117),Z1341,Z1341⟩,⟨(R u57 Z2522 57),Z6885,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3824⟩,⟨⟨(R u71 Z319 71),(R Z5278 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1584,Z5960,Z1584,Z1584⟩,⟨(R u121 Z2949 121),Z7103,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4319⟩,⟨⟨(R u76 Z582 76),(R Z5493 u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1820,Z6264,Z1820,Z1820⟩,⟨Z3323,(R (R Z7596 u28 28) u119 119),Z3323,Z3323⟩,(R Z4670 u127 127)⟩,⟨⟨(R u26 (R u18 Z879 18) 26),(R Z5627 u109 109),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6632,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3572,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1384,(R (R Z5798 u107 107) u117 117),Z1384,Z1384⟩,⟨(R Z2637 u52 52),Z6923,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3873⟩,⟨⟨(R u7 Z336 7),(R Z5299 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6008,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7195 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4446⟩,⟨⟨(R Z647 u109 109),(R Z5524 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z6324 u80 80),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z3376,(R Z7705 u88 88),Z3376,Z3376⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u18 Z973 18),Z5665,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u47 Z2202 47),Z6732,(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3616,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5215,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1464,(R Z5821 u109 109),Z1464,Z1464⟩,⟨Z2723,Z6973,Z2723,Z2723⟩,Z4082⟩,⟨⟨(R u65 Z418 65),Z5431,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),Z6104,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7354 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4554 u107 107)⟩,⟨⟨Z695,(R Z5564 u109 109),Z695,Z695⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6448 u119 119),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z3443,(R Z7755 u28 28),Z3443,Z3443⟩,Z4959⟩,⟨⟨(R Z1075 u117 117),Z5687,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u76 Z2283 76),(R Z6780 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3707,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5245,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 Z1536 126),(R Z5843 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2836,(R Z7026 u119 119),Z2836,Z2836⟩,(R Z4169 u84 84)⟩,⟨⟨(R Z491 u90 90),Z5468,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1761 u102 102),Z6184,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z7446 u28 28) u80 80),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R Z782 u15 15),Z5596,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z6530 u88 88) u119 119),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3498,Z4995⟩,⟨⟨(R u71 Z1169 71),(R Z5755 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u47 Z2407 47),(R Z6833 u88 88),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3776,(R Z5120 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5126 u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5761 u109 109),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2454,(R Z6842 u28 28),Z2454,Z2454⟩,Z3786⟩,⟨⟨(R u38 Z267 38),Z5252,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1553,(R Z5852 u127 127),Z1553,Z1553⟩,⟨(R u57 Z2938 57),Z7060,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4208⟩,⟨⟨(R Z517 u12 12),(R Z5475 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1770,Z6202,Z1770,Z1770⟩,⟨(R u126 Z3209 126),(R Z7464 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5613 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2091 57),(R Z6548 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3519,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1364 u28 28),(R Z5784 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2542 121),(R Z6891 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3840⟩,⟨⟨(R u71 Z325 71),(R Z5285 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1601 u127 127),(R Z5972 u80 80),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2955 121),(R Z7128 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4376⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5505 u117 117) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6298 u80 80),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z3337,(R (R Z7633 u28 28) u88 88),Z3337,Z3337⟩,(R Z4695 u117 117)⟩,⟨⟨Z926,(R Z5634 u117 117),Z926,Z926⟩,⟨Z2177,(R Z6670 u119 119),Z2177,Z2177⟩,Z3589,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5177 u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1391,(R Z5805 u107 107),Z1391,Z1391⟩,⟨(R u116 Z2649 116),(R Z6931 u119 119),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3878⟩,⟨⟨(R u71 Z361 71),(R Z5306 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1659,Z6032,Z1659,Z1659⟩,⟨(R u57 Z3021 57),(R Z7249 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4474⟩,⟨⟨Z653,(R Z5543 u109 109),Z653,Z653⟩,⟨(R u38 Z1879 38),Z6404,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3388,(R Z7733 u28 28),Z3388,Z3388⟩,Z4927⟩,⟨⟨(R Z1044 u23 23),(R Z5673 u107 107),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2245,Z6740,Z2245,Z2245⟩,Z3645,(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5228,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1476,(R (R Z5827 u109 109) u127 127),Z1476,Z1476⟩,⟨Z2740,(R (R Z6982 u28 28) u88 88),Z2740,Z2740⟩,(R Z4120 u127 127)⟩,⟨⟨(R u65 Z431 65),Z5438,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,(R Z6128 u88 88),Z1712,Z1712⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7364,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4575 u117 117)⟩,⟨⟨(R Z702 u80 80),(R Z5573 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u7 Z1993 7),Z6468,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3452,Z7783,Z3452,Z3452⟩,Z4966⟩,⟨⟨(R u18 Z1083 18),Z5693,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z2289 u107 107),(R Z6787 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3715,(R Z5102 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5132 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5766 u109 109),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6849,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,Z3801⟩,⟨⟨Z294,(R Z5268 u107 107),Z294,Z294⟩,⟨Z1566,(R (R Z5859 u117 117) u127 127),Z1566,Z1566⟩,⟨(R u57 Z2942 57),(R Z7073 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u76 Z525 76),(R Z5482 u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1791,(R Z6232 u119 119),Z1791,Z1791⟩,⟨(R u47 Z3231 47),(R Z7582 u88 88),(R u47 Z3231 47),(R u47 Z3231 47)⟩,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5618 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2117 121),Z6580,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3548,Z5019⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1370,(R (R Z5790 u107 107) u109 109),Z1370,Z1370⟩,⟨(R (R Z2581 u52 52) u58 58),Z6895,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3860⟩,⟨⟨(R u71 Z329 71),(R Z5290 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1605 u127 127),(R Z5988 u88 88),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2959 121),Z7145,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4408 u117 117)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5513 u109 109),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R Z6308 u80 80) u88 88),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z3352,Z7656,Z3352,Z3352⟩,(R Z4904 u84 84)⟩,⟨⟨(R Z942 u23 23),(R Z5642 u127 127),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2186,Z6715,Z2186,Z2186⟩,Z3595,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5182 u84 84) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1427,(R (R Z5810 u107 107) u127 127),Z1427,Z1427⟩,⟨(R u116 Z2695 116),(R Z6939 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3882⟩,⟨⟨(R u1 Z389 1),Z5419,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1672 1),Z6056,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3031 57),Z7261,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4490⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5552 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6416,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z3415,(R Z7741 u28 28),Z3415,Z3415⟩,(R Z4933 u117 117)⟩,⟨⟨Z1051,(R Z5678 u107 107),Z1051,Z1051⟩,⟨Z2253,Z6751,Z2253,Z2253⟩,Z3653,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5233,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1487,(R (R Z5833 u109 109) u117 117),Z1487,Z1487⟩,⟨Z2745,(R Z6993 u28 28),Z2745,Z2745⟩,(R Z4138 u84 84)⟩,⟨⟨(R u26 Z459 26),Z5448,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1726,Z6138,Z1726,Z1726⟩,⟨Z3124,(R Z7416 u80 80),Z3124,Z3124⟩,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u71 Z745 71),(R Z5580 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6496 u28 28) u88 88),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3469,(R Z7839 u119 119),Z3469,Z3469⟩,Z4977⟩,⟨⟨(R u18 Z1095 18),Z5700,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2320 u46 46),Z6812,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3735,(R Z5108 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5148 u84 84) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1282 u90 90),Z5772,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2515 57),Z6863,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3808⟩,⟨⟨(R Z298 u102 102),(R Z5273 u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1580,(R (R Z5871 u117 117) u127 127),Z1580,Z1580⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4245⟩,⟨⟨(R u76 Z576 76),Z5488,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1816 u107 107),(R Z6252 u88 88),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3320,(R Z7590 u28 28),Z3320,Z3320⟩,Z4665⟩,⟨⟨(R u26 (R u18 Z873 18) 26),(R (R Z5624 u107 107) u127 127),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨Z2140,Z6606,Z2140,Z2140⟩,Z3566,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5167 u84 84) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1376,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1376,Z1376⟩,⟨Z2632,Z6909,Z2632,Z2632⟩,Z3864⟩,⟨⟨(R u71 Z333 71),Z5296,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5998,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2963 121),(R (R Z7191 u80 80) u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4435 u107 107)⟩,⟨⟨(R Z621 u15 15),(R Z5520 u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u104 Z1855 104),(R Z6318 u80 80),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3372,(R (R Z7693 u28 28) u88 88),Z3372,Z3372⟩,(R (R Z4913 u84 84) u109 109)⟩,⟨⟨(R Z968 u84 84),(R (R Z5649 u117 117) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u47 Z2196 47),Z6724,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3613,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1447,(R Z5817 u109 109),Z1447,Z1447⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6961 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3935⟩,⟨⟨(R u1 Z401 1),Z5425,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1692 65),Z6080,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z3046 121),(R Z7300 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4506⟩,⟨⟨Z684,(R (R Z5558 u107 107) u127 127),Z684,Z684⟩,⟨(R u38 Z1931 38),Z6434,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3427,(R Z7748 u28 28),Z3427,Z3427⟩,Z4953⟩,⟨⟨(R Z1072 u117 117),(R (R Z5683 u109 109) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2264 u12 12),(R Z6764 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3672,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5241,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1499,(R Z5839 u117 117),Z1499,Z1499⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7003,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4162 u84 84)⟩,⟨⟨Z473,(R Z5465 u109 109),Z473,Z473⟩,⟨Z1758,(R Z6168 u119 119),Z1758,Z1758⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7437 u80 80) u88 88),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4603 u107 107)⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5588,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6512 u88 88),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3473,(R Z4990 u127 127)⟩,⟨⟨(R (R Z1127 u82 82) u118 118),(R Z5707 u127 127),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R (R Z2396 u102 102) u109 109),(R (R Z6829 u28 28) u88 88),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3756,(R Z5117 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5152 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1352,Z5777,Z1352,Z1352⟩,⟨(R u57 Z2524 57),(R Z6886 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3830⟩,⟨⟨(R u71 Z320 71),(R Z5279 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1585,Z5962,Z1585,Z1585⟩,⟨(R u121 Z2950 121),(R Z7108 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4322⟩,⟨⟨(R u76 Z586 76),Z5494,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1822,Z6268,Z1822,Z1822⟩,⟨Z3324,Z7601,Z3324,Z3324⟩,(R Z4671 u127 127)⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R (R Z5628 u109 109) u117 117),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6638,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3574,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5172 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1386,(R Z5800 u107 107),Z1386,Z1386⟩,⟨(R u116 Z2642 116),Z6924,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3874⟩,⟨⟨(R u7 Z337 7),Z5301,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6014,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4447⟩,⟨⟨(R Z649 u109 109),Z5526,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u104 Z1862 104),(R Z6328 u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3382,(R Z7708 u88 88),Z3382,Z3382⟩,(R Z4919 u84 84)⟩,⟨⟨Z976,(R Z5668 u117 117),Z976,Z976⟩,⟨(R u47 Z2207 47),(R Z6733 u80 80),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3618,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5216,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1469 u30 30),(R (R Z5822 u109 109) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2729,Z6975,Z2729,Z2729⟩,(R Z4091 u109 109)⟩,⟨⟨(R u65 Z424 65),Z5433,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z6108,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z3071,(R Z7355 u28 28),Z3071,Z3071⟩,(R Z4555 u107 107)⟩,⟨⟨Z696,(R (R Z5565 u109 109) u127 127),Z696,Z696⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z6452 u88 88),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z3445,(R (R Z7765 u28 28) u119 119),Z3445,Z3445⟩,Z4960⟩,⟨⟨Z1076,Z5688,Z1076,Z1076⟩,⟨(R u76 Z2284 76),(R (R Z6782 u80 80) u88 88),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3708,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5246 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1541 126),Z5845,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2837,Z7045,Z2837,Z2837⟩,(R Z4171 u84 84)⟩,⟨⟨Z493,(R Z5469 u117 117),Z493,Z493⟩,⟨Z1762,Z6188,Z1762,Z1762⟩,⟨(R u126 Z3198 126),(R (R (R Z7452 u28 28) u80 80) u119 119),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5597 u127 127),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6532 u88 88) u119 119),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,Z3501,Z4996⟩,⟨⟨(R u71 Z1172 71),(R Z5756 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u47 Z2409 47),(R Z6835 u88 88),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3778,(R Z5121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5128 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5762 u109 109),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u47 Z2461 47),(R Z6844 u28 28),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3787⟩,⟨⟨Z268,(R Z5254 u117 117),Z268,Z268⟩,⟨Z1554,(R Z5853 u117 117),Z1554,Z1554⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4215⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z5477 u107 107) u117 117),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1773,Z6208,Z1773,Z1773⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z7578 u28 28) u88 88),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R Z4641 u109 109)⟩,⟨⟨(R u65 Z849 65),Z5615,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2093 57),(R Z6554 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3521,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5158 u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1365 u28 28),(R (R Z5785 u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩,⟨⟨(R u71 Z326 71),(R Z5286 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1602 u127 127),Z5980,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2956 121),(R Z7130 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4387 u107 107)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5509,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6300 u80 80),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3339,(R Z7636 u88 88),Z3339,Z3339⟩,(R Z4715 u117 117)⟩,⟨⟨Z932,Z5636,Z932,Z932⟩,⟨Z2180,(R Z6672 u119 119),Z2180,Z2180⟩,Z3591,Z5040⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5178 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1392,(R (R Z5806 u107 107) u127 127),Z1392,Z1392⟩,⟨(R Z2665 u119 119),(R (R Z6936 u28 28) u80 80),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3879⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5308 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u1 Z1663 1),Z6040,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3022 57),(R Z7250 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4478 u107 107)⟩,⟨⟨Z654,(R Z5547 u117 117),Z654,Z654⟩,⟨Z1885,(R Z6408 u88 88),Z1885,Z1885⟩,⟨Z3390,(R Z7734 u28 28),Z3390,Z3390⟩,(R Z4928 u107 107)⟩,⟨⟨(R Z1046 u23 23),(R Z5674 u107 107),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2247,Z6741,Z2247,Z2247⟩,Z3647,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5229,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1481,(R (R Z5828 u109 109) u117 117),Z1481,Z1481⟩,⟨Z2741,(R Z6984 u88 88),Z2741,Z2741⟩,(R Z4121 u84 84)⟩,⟨⟨Z440,(R Z5439 u117 117),Z440,Z440⟩,⟨(R u38 Z1718 38),(R Z6130 u28 28),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u116 Z3106 116),(R (R Z7412 u80 80) u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4582⟩,⟨⟨Z703,(R Z5576 u127 127),Z703,Z703⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6472,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3454,Z7799,Z3454,Z3454⟩,(R Z4970 u107 107)⟩,⟨⟨(R u18 Z1088 18),(R Z5694 u117 117),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u47 Z2306 47),(R Z6808 u28 28),(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3725,(R Z5105 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5134 u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),(R (R Z5767 u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2507,Z6852,Z2507,Z2507⟩,Z3803⟩,⟨⟨(R Z295 u102 102),(R Z5269 u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5862 u127 127),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u57 Z2943 57),(R Z7074 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4224 u109 109)⟩,⟨⟨(R Z545 u107 107),(R (R Z5484 u109 109) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1813 u107 107),(R Z6236 u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z3233 u64 64),(R Z7584 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4650⟩,⟨⟨(R u65 Z856 65),(R Z5619 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2119 121),Z6588,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3550,(R (R Z5021 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5163 u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1372,(R (R Z5791 u107 107) u109 109),Z1372,Z1372⟩,⟨(R u116 Z2589 116),Z6897,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3861⟩,⟨⟨(R u71 Z330 71),(R (R Z5291 u109 109) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1606,(R Z5990 u28 28),Z1606,Z1606⟩,⟨(R u121 Z2960 121),Z7148,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4415⟩,⟨⟨Z599,Z5515,Z599,Z599⟩,⟨(R u104 Z1851 104),(R (R Z6310 u28 28) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3353,Z7667,Z3353,Z3353⟩,(R Z4906 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5643 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2187,(R Z6716 u80 80),Z2187,Z2187⟩,Z3596,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5183 u84 84) u117 117),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u76 Z1430 76),(R (R Z5812 u107 107) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6940 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3883⟩,⟨⟨(R u1 Z392 1),Z5421,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1677 1),(R Z6060 u88 88),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z3032 57),(R (R Z7297 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4494⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5554 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6420,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z3422,(R Z7742 u28 28),Z3422,Z3422⟩,Z4935⟩,⟨⟨Z1054,(R (R Z5679 u107 107) u127 127),Z1054,Z1054⟩,⟨Z2254,(R Z6753 u88 88),Z2254,Z2254⟩,Z3656,(R Z5071 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5234 u127 127),Z194,Z194⟩,⟨Z1495,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1495,Z1495⟩,⟨(R u62 Z2777 62),(R Z6995 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4139 u84 84)⟩,⟨⟨(R u26 Z460 26),(R Z5450 u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u38 Z1729 38),Z6142,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7424 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4591 u107 107) u109 109)⟩,⟨⟨(R u71 Z748 71),(R Z5582 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6500 u88 88),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3470,(R Z4978 u127 127)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5701 u127 127),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u126 Z2386 126),Z6814,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3738,(R (R Z5111 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5149 u84 84) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5773 u127 127),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u57 Z2518 57),(R Z6868 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3809⟩,⟨⟨(R u7 Z303 7),Z5275,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1581,Z5956,Z1581,Z1581⟩,⟨(R u57 Z2947 57),Z7099,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4247⟩,⟨⟨(R u76 Z580 76),(R Z5490 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1817 u107 107),(R Z6256 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3321,(R Z7591 u28 28),Z3321,Z3321⟩,Z4666⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R Z5625 u109 109),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z2145,Z6608,Z2145,Z2145⟩,Z3569,(R (R Z5028 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1377,(R Z5796 u107 107),Z1377,Z1377⟩,⟨(R Z2634 u52 52),Z6920,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3866⟩,⟨⟨Z334,(R Z5297 u127 127),Z334,Z334⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6002,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2964 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4439 u109 109)⟩,⟨⟨(R Z625 u15 15),Z5522,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6320 u80 80),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z3373,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3373,Z3373⟩,(R Z4914 u84 84)⟩,⟨⟨Z969,(R Z5663 u107 107),Z969,Z969⟩,⟨Z2198,Z6725,Z2198,Z2198⟩,Z3614,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5192 u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1458,(R Z5818 u109 109),Z1458,Z1458⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6963,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z4074⟩,⟨⟨(R u1 Z402 1),Z5426,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1694 65),Z6086,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z3048 121),(R Z7303 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4510 u127 127)⟩,⟨⟨Z686,(R Z5560 u109 109),Z686,Z686⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6436,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z3428,(R Z7750 u28 28),Z3428,Z3428⟩,Z4954⟩,⟨⟨(R Z1073 u117 117),(R Z5685 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2267 u12 12),Z6766,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3675,(R (R Z5093 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5242,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1530 126),Z5841,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2790 62),Z7009,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4165 u84 84)⟩,⟨⟨(R u76 Z479 76),Z5466,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1759 u102 102),Z6172,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7440 u80 80) u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5591,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6518 u88 88),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3488,Z4992⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R Z5753 u107 107) u109 109),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u47 Z2402 47),(R Z6831 u88 88),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3762,(R (R Z5118 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5153 u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,(R Z5778 u127 127),Z1358,Z1358⟩,⟨(R u57 Z2525 57),Z6888,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3833⟩,⟨⟨(R u71 Z321 71),(R (R Z5281 u107 107) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1590,Z5964,Z1590,Z1590⟩,⟨(R u121 Z2951 121),(R Z7120 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u76 Z587 76),(R Z5495 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1827,Z6272,Z1827,Z1827⟩,⟨Z3325,Z7608,Z3325,Z3325⟩,(R Z4679 u117 117)⟩,⟨⟨(R u26 (R u18 Z884 18) 26),(R Z5630 u109 109),(R u26 (R u18 Z884 18) 26),(R u26 (R u18 Z884 18) 26)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6650 u119 119),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3575,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5173 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1388,(R (R Z5801 u107 107) u127 127),Z1388,Z1388⟩,⟨(R u116 Z2643 116),Z6925,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3875⟩,⟨⟨(R u7 Z339 7),(R Z5302 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6016,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z3018,(R Z7240 u88 88),Z3018,Z3018⟩,(R Z4453 u117 117)⟩,⟨⟨(R Z650 u109 109),Z5530,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6334 u80 80),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z3384,(R Z7712 u88 88),Z3384,Z3384⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R u18 Z982 18),Z5670,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2242,Z6735,Z2242,Z2242⟩,Z3619,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5218 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1470 u30 30),(R Z5823 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2732,Z6976,Z2732,Z2732⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z427 65),(R Z5434 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),(R Z6112 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7356 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4559 u109 109)⟩,⟨⟨(R Z699 u80 80),Z5566,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1977,(R Z6456 u28 28),Z1977,Z1977⟩,⟨Z3446,Z7769,Z3446,Z3446⟩,Z4961⟩,⟨⟨(R u18 Z1077 18),(R Z5689 u117 117),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u76 Z2286 76),(R (R Z6783 u28 28) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3710,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5248,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1542 126),(R Z5846 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2839,Z7046,Z2839,Z2839⟩,(R Z4183 u84 84)⟩,⟨⟨Z509,(R Z5472 u127 127),Z509,Z509⟩,⟨(R Z1764 u102 102),(R Z6192 u88 88),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 Z3199 126),(R Z7454 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4623 u109 109)⟩,⟨⟨Z811,(R Z5609 u109 109),Z811,Z811⟩,⟨Z2083,(R Z6536 u28 28),Z2083,Z2083⟩,Z3503,Z4997⟩,⟨⟨Z1193,(R (R Z5757 u107 107) u117 117),Z1193,Z1193⟩,⟨(R u47 Z2413 47),(R Z6839 u28 28),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3780,(R Z5122 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21986 ok21986)
