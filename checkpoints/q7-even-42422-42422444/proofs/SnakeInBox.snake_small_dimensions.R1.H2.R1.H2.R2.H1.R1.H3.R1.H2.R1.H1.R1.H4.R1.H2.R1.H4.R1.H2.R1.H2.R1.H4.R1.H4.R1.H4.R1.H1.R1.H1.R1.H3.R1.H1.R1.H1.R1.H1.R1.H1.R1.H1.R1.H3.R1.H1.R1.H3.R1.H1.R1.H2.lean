import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34090 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080983764853276683) (lf 7969786155846221561878) (lf 155653)) (node (lf 12148121765) (lf 116555346772022) (lf 12148121765) (lf 12148121765)) (node (lf 981897982156300426) (lf 1117024657439916144) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16645021926) (lf 1103512764146368586) (lf 16645021926) (lf 16645021926))) (node (node (lf 614411) (lf 8412580074508629049372) (lf 7453376406470775062560) (lf 614411)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (node (lf 48384216432660) (lf 1103478675661520916) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195173) (lf 7010510420318724866056) (lf 3195173) (lf 3195173))) (node (node (lf 3422773267) (lf 954857687458938924) (lf 12348882986) (lf 3422773267)) (node (lf 34638307581975) (lf 1116998269160849472) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 1130507970812559392) (lf 15369789635) (lf 15369789635)) (node (lf 1116978478823964700) (lf 747674506507796492) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 10738704524) (lf 8855392017465150701620) (lf 8781623067663315697738) (lf 10738704524)) (node (lf 13624713411) (lf 136354475212896) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 16845176874) (lf 1957999) (lf 1957999)) (node (lf 1035930178205564986) (lf 7010483405318030360596) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1138823) (lf 1080989262411497483) (lf 891795196571336726) (lf 1138823)) (node (lf 11745419427) (lf 1080983764853276726) (lf 11745419427) (lf 11745419427)) (node (lf 130305886822541) (lf 134702523547656) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826975227999) (lf 6051162634893771505672) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 112711552966797) (lf 8486511165991677591580) (lf 7010555471708161441828) (lf 112711552966797)) (node (lf 35737416605713) (lf 1035930175990972474) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930389) (lf 1130534358286712852) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309873) (lf 7453277314084833198088) (lf 3309873) (lf 3309873))) (node (node (lf 117110136283283) (lf 1008900881645305900) (lf 972878686393663536) (lf 117110136283283)) (node (lf 34088820293658) (lf 8855473095452583051340) (lf 34088820293658) (lf 34088820293658)) (node (lf 1099004218327990436) (lf 137999715483684) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116987274916986924) (lf 792710503452721164) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 14966595743) (lf 8486511179185817124916) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 16644030584) (lf 14295802051) (lf 14295802051)) (node (lf 1080995317645164718) (lf 1130525564072607792) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1035933476740448320) (lf 101165002211348) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 1409392645) (lf 136348502524010) (lf 855775192826560538) (lf 1409392645)) (node (lf 101166211170440) (lf 126452293746742) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966972615) (lf 1130485979237498892) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 6493929528659879837704) (lf 3318163) (lf 3318163))) (node (node (lf 1433745) (lf 8486313016404165951532) (lf 891803990382428198) (lf 1433745)) (node (lf 12953460881) (lf 954868681233039424) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 1130511268676403222) (lf 1826911) (lf 1826911)) (node (lf 3260747) (lf 7969885227341442498568) (lf 3260747) (lf 3260747))) (node (node (lf 86871553228934) (lf 1116987274044571692) (lf 972886383511928902) (lf 86871553228934)) (node (lf 96114251527134608588390430) (lf 8855419056655101018196) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 135805726941351) (lf 1130534359360454692) (lf 135805726941351) (lf 135805726941351)) (node (lf 1116991672963498036) (lf 7453340366678639755276) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 123708011454623) (lf 1080962875072053300) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468229558381068294) (lf 8486529217773582450784) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 811091) (lf 138004682702958) (lf 811091) (lf 811091)) (node (lf 1080976070084001868) (lf 7453376399873705295892) (lf 1080976070084001868) (lf 1080976070084001868)))) (node (node (node (lf 73735) (lf 9150395794262824747036) (lf 101165807517728) (lf 73735)) (node (lf 26391299309604) (lf 9150449853951027707962) (lf 26391299309604) (lf 26391299309604)) (node (lf 1080987069697327248) (lf 1130514566540247052) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3244303) (lf 720650709988802568) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 837764097147093036) (lf 7453376409769309945894) (lf 2214731785)) (node (lf 12550824083) (lf 8486511185782886891584) (lf 12550824083) (lf 12550824083)) (node (lf 53332690018337) (lf 138001460477978) (lf 53332690018337) (lf 53332690018337)) (node (lf 136348770959367) (lf 7010429357724455305228) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 50031738740763) (lf 105565196386356) (lf 909831585313407038) (lf 50031738740763)) (node (lf 106115691389105) (lf 1117009263874359380) (lf 106115691389105) (lf 106115691389105)) (node (lf 1621361844068098148) (lf 1103512761730449446) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 131950724382774) (lf 8191029990041315360788) (lf 131950724382774) (lf 131950724382774))) (node (node (lf 6644129827) (lf 1008911876090232886) (lf 6644129827) (lf 6644129827)) (node (lf 118760544960648) (lf 1035953267077333092) (lf 118760544960648) (lf 118760544960648)) (node (lf 1859795) (lf 134703328591940) (lf 1859795) (lf 1859795)) (node (lf 1138794) (lf 6493992586751244533782) (lf 1138794) (lf 1138794))))) (node (node (node (node (lf 548871) (lf 1026943869671735392) (lf 909828289865531414) (lf 548871)) (node (lf 15369412773) (lf 14630469686) (lf 15369412773) (lf 15369412773)) (node (lf 42336231399437) (lf 1103464381204840456) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121139304) (lf 134704670769240) (lf 8121139304) (lf 8121139304))) (node (node (lf 24740957921293) (lf 112160655638556) (lf 8191327234213792120864) (lf 24740957921293)) (node (lf 4228243495) (lf 981886980462428218) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109380) (lf 1103486372243030036) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260711) (lf 8191102041038283653128) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 11543593004) (lf 999903577189629994) (lf 14161191059)) (node (lf 531458844581576726) (lf 954875279644983372) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1035953273856082082) (lf 1130512368859136032) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 864785695783780396) (lf 891789696731136012) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 2214846491) (lf 123157382692916) (lf 8781650096957661364312) (lf 2214846491)) (node (lf 14161600707) (lf 131956697071716) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929839) (lf 138001058758704) (lf 62129856929839) (lf 62129856929839)) (node (lf 102263910383674) (lf 8191075026037589147668) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 1204363) (lf 125353386295396) (lf 8191327228716233981974) (lf 1204363)) (node (lf 11879637157) (lf 123152416636982) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 1103489669972656136) (lf 6375989323) (lf 6375989323)) (node (lf 69826908110942) (lf 7305541231908302716936) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 7527046286980976582794) (lf 8855464061865049227292) (lf 972878685588357156) (lf 7527046286980976582794)) (node (lf 11215908654132681342992) (lf 1080966172667363386) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 1130491477466808342) (lf 1794139) (lf 1794139)) (node (lf 3309887) (lf 891813890416492552) (lf 3309887) (lf 3309887))) (node (node (lf 117110136283269) (lf 1026915280154820652) (lf 8781541988576371720240) (lf 117110136283269)) (node (lf 16778748082) (lf 9150666036628746534988) (lf 16778748082) (lf 16778748082)) (node (lf 61029942616163) (lf 138001058660388) (lf 61029942616163) (lf 61029942616163)) (node (lf 864790093830291508) (lf 972854491231895564) (lf 864790093830291508) (lf 864790093830291508))) (node (node (lf 999903581619609750) (lf 1008905281033994292) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125908377182403) (lf 8855446081551400173658) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974385) (lf 1130534360165761072) (lf 1974385) (lf 1974385)) (node (lf 1116998269764829248) (lf 828759098391920660) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 4630683653) (lf 1117024658043895920) (lf 891817184522125338) (lf 4630683653)) (node (lf 58827831877675) (lf 1117024657037197366) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174932173) (lf 1130493675819008012) (lf 16174932173) (lf 16174932173)) (node (lf 3211529) (lf 7453160220494521352200) (lf 3211529) (lf 3211529))) (node (node (lf 1695883) (lf 864785690750533676) (lf 855785095410728998) (lf 1695883)) (node (lf 8855301943827497320592) (lf 125357211287616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825364451407) (lf 1103500666028621846) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277151) (lf 8191264170624869285896) (lf 3277151) (lf 3277151))) (node (node (lf 1543675913) (lf 1035926877187260468) (lf 111063023288394) (lf 1543675913)) (node (lf 864796144299262110) (lf 9150593983432754987092) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108016365720846502) (lf 134702523793446) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 105562444922934) (lf 8781541968785162420236) (lf 105562444922934) (lf 105562444922934))) (node (node (lf 123708011454609) (lf 12482723894) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 1026943868799320160) (lf 15503843527) (lf 15503843527)) (node (lf 2023669) (lf 1130514569895690302) (lf 2023669) (lf 2023669)) (node (lf 14228217940) (lf 720658405899059222) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1122439) (lf 1008892084880850972) (lf 7231916398394055458848) (lf 1122439)) (node (lf 130304007577765) (lf 918836585679126586) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 1103512759985618956) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 7969714090555602108424) (lf 3227927) (lf 3227927))) (node (node (lf 10805715085) (lf 9150449846254446313516) (lf 8191327237512327004198) (lf 10805715085)) (node (lf 3557179412) (lf 1026926275271098432) (lf 3557179412) (lf 3557179412)) (node (lf 53332622901280) (lf 138003608223770) (lf 53332622901280) (lf 53332622901280)) (node (lf 837755301926486044) (lf 7969660049559096819724) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 85232590957989897410068490) (lf 7822338320538517733428) (lf 8781650082664010203198) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 1117009264277127252) (lf 106115624272048) (lf 106115624272048)) (node (lf 58830516477995) (lf 16443179050) (lf 58830516477995) (lf 58830516477995)) (node (lf 136348770959414) (lf 81366679240724) (lf 136348770959414) (lf 136348770959414))) (node (node (lf 12013854883) (lf 1116998268757737526) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 9150666049822886068324) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040053) (lf 1130514570432561222) (lf 2040053) (lf 2040053)) (node (lf 16644104312) (lf 7305658333195195957270) (lf 16644104312) (lf 16644104312))))) (node (node (node (node (lf 548883) (lf 1117015862219309152) (lf 1071957876451164182) (lf 548883)) (node (lf 125906229436549) (lf 868406) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980293) (lf 1130491476527284232) (lf 13758980293) (lf 13758980293)) (node (lf 136905708437688) (lf 138003608305758) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 80999653353768227677749252) (lf 119857237147676) (lf 828753601907441700) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 8412724206189379584058) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070629994644) (lf 1130512368053829652) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195179) (lf 855758700152176648) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 8265123224305089069100) (lf 972886377069330474) (lf 1220629)) (node (lf 16711622837) (lf 136353133035596) (lf 16711622837) (lf 16711622837)) (node (lf 57731139018789) (lf 1130522264463933472) (lf 57731139018789) (lf 57731139018789)) (node (lf 1008900883591462956) (lf 7305631306099873546252) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 2080595991) (lf 131953475846196) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 131956831289446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438324303) (lf 1130511270421233712) (lf 69826438324303) (lf 69826438324303)) (node (lf 102263910547514) (lf 828752501322055700) (lf 102263910547514) (lf 102263910547514)))) (node (node (node (lf 1597587) (lf 1080990363466727526) (lf 87963749056538) (lf 1597587)) (node (lf 11879637129) (lf 1035953265466703926) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 1130514566271811592) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 666607513386516488) (lf 3162371) (lf 3162371))) (node (node (lf 647185) (lf 9150620974244193681436) (lf 7453340379872779288612) (lf 647185)) (node (lf 11879702701) (lf 1080966173606936634) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 1130494776001740822) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342661) (lf 7305766411889671651336) (lf 3342661) (lf 3342661))) (node (node (lf 954862087049461892) (lf 8855473077860397006892) (lf 8781623053369664536624) (lf 954862087049461892)) (node (lf 69823350956087) (lf 125358553464916) (lf 69823350956087) (lf 69823350956087)) (node (lf 65427989127239) (lf 1130512369127571492) (lf 65427989127239) (lf 65427989127239)) (node (lf 12080021515) (lf 7010555458514021908492) (lf 12080021515) (lf 12080021515))) (node (node (lf 6509830173) (lf 1026919679543509044) (lf 6509830173) (lf 6509830173)) (node (lf 14295801989) (lf 1035947768177016922) (lf 14295801989) (lf 14295801989)) (node (lf 7584153648) (lf 138001998348358) (lf 7584153648) (lf 7584153648)) (node (lf 1008918476045942860) (lf 891813891221798932) (lf 1008918476045942860) (lf 1008918476045942860)))) (node (node (node (lf 13221568645) (lf 136348502573176) (lf 118754235842586) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 7822284280641524072506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843405) (lf 1103478675124649996) (lf 1843405) (lf 1843405)) (node (lf 3326217) (lf 8781325793804024987656) (lf 3326217) (lf 3326217))) (node (node (lf 1433759) (lf 1008900880973873196) (lf 972878685722574886) (lf 1433759)) (node (lf 3557187619) (lf 136352327729216) (lf 3557187619) (lf 3557187619)) (node (lf 123710025195727) (lf 137998776467478) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309929) (lf 5534689831825006821388) (lf 3309929) (lf 3309929))) (node (node (lf 5972877321) (lf 7822257255745224917044) (lf 122058139566174) (lf 5972877321)) (node (lf 105565935485086) (lf 8855464092651374805076) (lf 105565935485086) (lf 105565935485086)) (node (lf 9076870067985174806694) (lf 1130511269750145062) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1105974) (lf 972854492306014220) (lf 1105974) (lf 1105974))) (node (node (lf 1008911880453079184) (lf 1035930175722176566) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277897) (lf 1080987063388291168) (lf 13356277897) (lf 13356277897)) (node (lf 2007219) (lf 134702925938750) (lf 2007219) (lf 2007219)) (node (lf 1117009264881107028) (lf 972859988789903382) (lf 1117009264881107028) (lf 1117009264881107028)))) (node (node (node (lf 1122313) (lf 1116978477548355612) (lf 891813892027105312) (lf 1122313)) (node (lf 129754184655012) (lf 8412670162993851039802) (lf 129754184655012) (lf 129754184655012)) (node (lf 14698569875) (lf 137998641610772) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 6493992579054663139336) (lf 3195163) (lf 3195163))) (node (node (lf 1187977) (lf 9150503889449974857772) (lf 855780690384781354) (lf 1187977)) (node (lf 101716973625493) (lf 1035933474525855808) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101321377) (lf 1103473178908606496) (lf 15101321377) (lf 15101321377)) (node (lf 10470088732) (lf 675616911664529420) (lf 10470088732) (lf 10470088732))) (node (node (lf 15944730714125) (lf 8855355988668131672116) (lf 909835983359918150) (lf 15944730714125)) (node (lf 106115221553312) (lf 14630600794) (lf 106115221553312) (lf 106115221553312)) (node (lf 58830449360938) (lf 138001863180330) (lf 58830449360938) (lf 58830449360938)) (node (lf 864793392365174842) (lf 891794094777647124) (lf 864793392365174842) (lf 864793392365174842))) (node (node (lf 55528894341157) (lf 1035940071326974006) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1117019159479009382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 138001997692998) (lf 2023543) (lf 2023543)) (node (lf 1138814) (lf 792716001010860054) (lf 1138814) (lf 1138814))))) (node (node (node (node (lf 1138821) (lf 125353386131556) (lf 8781532967083465801750) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1008926169741606966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871693) (lf 1130494775062216712) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056379) (lf 5460866824533992112136) (lf 2056379) (lf 2056379))) (node (node (lf 95118293082253) (lf 131951865233436) (lf 909817289648717860) (lf 95118293082253)) (node (lf 16040583343) (lf 1026922976736215098) (lf 16040583343) (lf 16040583343)) (node (lf 8120901717) (lf 1130522263658627092) (lf 8120901717) (lf 8120901717)) (node (lf 3178801) (lf 1071931485487185928) (lf 3178801) (lf 3178801))) (node (node (lf 5704687637) (lf 8855419034664868462636) (lf 118754235842602) (lf 5704687637)) (node (lf 34638576115739) (lf 8486529206778466173004) (lf 34638576115739) (lf 34638576115739)) (node (lf 57181383196708) (lf 137999447556128) (lf 57181383196708) (lf 57181383196708)) (node (lf 94567328989228) (lf 7969732107153134878732) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 6375596055) (lf 8486484157588052852788) (lf 6375596055) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 16643981418) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 132507192058063) (lf 1130514568956166192) (lf 132507192058063) (lf 132507192058063)) (node (lf 12886040640) (lf 7969741118750436147220) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 872488965) (lf 126452897923174) (lf 90162772344858) (lf 872488965)) (node (lf 12416491657) (lf 125352782102582) (lf 12416491657) (lf 12416491657)) (node (lf 1958095) (lf 134699302060040) (lf 1958095) (lf 1958095)) (node (lf 3227907) (lf 675614712641273864) (lf 3227907) (lf 3227907))) (node (node (lf 81605370723245044590002182) (lf 1080949680932519964) (lf 7969903257133114802212) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 9150503900445091135552) (lf 132504104607919) (lf 132504104607919)) (node (lf 137453853434066) (lf 134702523662358) (lf 137453853434066) (lf 137453853434066)) (node (lf 3260743) (lf 855758702970912776) (lf 3260743) (lf 3260743))) (node (node (lf 3691175955) (lf 1116987273641803820) (lf 972881985465417790) (lf 3691175955)) (node (lf 69823216705591) (lf 136353669906516) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808136231) (lf 1130525563267301412) (lf 61029808136231) (lf 61029808136231)) (node (lf 1026919680415924276) (lf 972878683977744396) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 53330676293649) (lf 1035926878798266420) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172895966150788) (lf 1080983764853407834) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507124990128) (lf 134705074077790) (lf 132507124990128) (lf 132507124990128)) (node (lf 1035940073810214988) (lf 101165002719252) (lf 1035940073810214988) (lf 1035940073810214988)))) (node (node (node (lf 11074183301) (lf 9150359765465805717532) (lf 828753601639006240) (lf 11074183301)) (node (lf 26941055131685) (lf 8412580091001303466042) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915729) (lf 1130507969470382092) (lf 16174915729) (lf 16174915729)) (node (lf 3260685) (lf 891787497707880456) (lf 3260685) (lf 3260685))) (node (node (lf 1187857) (lf 7084387488397454164012) (lf 7305766428382346068006) (lf 1187857)) (node (lf 12550840499) (lf 981890278997311552) (lf 12550840499) (lf 12550840499)) (node (lf 1008928926708908190) (lf 137999849668634) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342703) (lf 6124985642184786214924) (lf 3342703) (lf 3342703))) (node (node (lf 5972959241) (lf 837768493851426868) (lf 7453376422963449479230) (lf 5972959241)) (node (lf 35738289045536) (lf 8855473099850629562452) (lf 35738289045536) (lf 35738289045536)) (node (lf 66528037642341) (lf 1103500667102363686) (lf 66528037642341) (lf 66528037642341)) (node (lf 125353386082358) (lf 675621310784782356) (lf 125353386082358) (lf 125353386082358))) (node (node (lf 2885984291) (lf 102263037575222) (lf 2885984291) (lf 2885984291)) (node (lf 1777861) (lf 1117015861346893920) (lf 1777861) (lf 1777861)) (node (lf 2023603) (lf 1130514570298343492) (lf 2023603) (lf 2023603)) (node (lf 15301927012) (lf 7969714098252183502870) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1138699) (lf 837755299711893532) (lf 7305766425083811184672) (lf 1138699)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1130493676355878932) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178785) (lf 7969732104954111623176) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 8412670155297269645356) (lf 96764002959402) (lf 1204243)) (node (lf 1098979476296204436) (lf 1080969471202246720) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6913040483) (lf 1130500274231050272) (lf 6913040483) (lf 6913040483)) (node (lf 1026906486276390940) (lf 7305586270103599759372) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 17594132365324) (lf 8265096207105371308084) (lf 999907975907491910) (lf 17594132365324)) (node (lf 5033746499) (lf 125359358771296) (lf 5033746499) (lf 5033746499)) (node (lf 15906676941) (lf 134704670638122) (lf 15906676941) (lf 15906676941)) (node (lf 981886982677020730) (lf 1071938082556821524) (lf 981886982677020730) (lf 981886982677020730))) (node (node (lf 12148056227) (lf 981901273039798326) (lf 12148056227) (lf 12148056227)) (node (lf 120410282221763) (lf 1117019159881777254) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 1130522267282505802) (lf 8523800679) (lf 8523800679)) (node (lf 1035947770123173978) (lf 972859988790034454) (lf 1035947770123173978) (lf 1035947770123173978)))))) (node (node (node (node (node (lf 286725) (lf 1080983766665396314) (lf 855785094336987158) (lf 286725)) (node (lf 11611185285) (lf 1080980466318344246) (lf 11611185285) (lf 11611185285)) (node (lf 981896882577490058) (lf 1103458883646619656) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2039929) (lf 1130534361910591562) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 8486367050803601473564) (lf 7969885240535582031904) (lf 1155211)) (node (lf 3154468903) (lf 12483280954) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 1130500273425743892) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162407) (lf 7305658325498614562824) (lf 3162407) (lf 3162407))) (node (node (lf 5570256915) (lf 119858310889516) (lf 882809985133166634) (lf 5570256915)) (node (lf 65425170161703) (lf 116561923440716) (lf 65425170161703) (lf 65425170161703)) (node (lf 15369789603) (lf 1103489671583268896) (lf 15369789603) (lf 15369789603)) (node (lf 810742500255236140) (lf 76968632729612) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 10537304204) (lf 9150539922645040398388) (lf 8781650089261079969866) (lf 10537304204)) (node (lf 14161584323) (lf 15033417824) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 134706147213354) (lf 62129856929895) (lf 62129856929895)) (node (lf 102261695397895) (lf 7305631310497920057364) (lf 102261695397895) (lf 102261695397895)))) (node (node (node (lf 1204359) (lf 1080989264223535204) (lf 8781541974282720559126) (lf 1204359)) (node (lf 15503515811) (lf 119855223881782) (lf 15503515811) (lf 15503515811)) (node (lf 1062962225558880396) (lf 138001058430984) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826975227967) (lf 630578717441228808) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6346382602072256233604) (lf 8855446047466539712540) (lf 7969786163542802956324) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 8855473085556978401338) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711885013) (lf 134700240945174) (lf 16711885013) (lf 16711885013)) (node (lf 3211583) (lf 7969786148149640167432) (lf 3211583) (lf 3211583))) (node (node (lf 99516339626117) (lf 8855446056262632734764) (lf 101166881767472) (lf 99516339626117)) (node (lf 34088820228122) (lf 9150621000632472748108) (lf 34088820228122) (lf 34088820228122)) (node (lf 9003074083391570215076) (lf 1103478676735262756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 94567329153068) (lf 855760899175432204) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 12819095703) (lf 1008905279691817012) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 8412724223781565628506) (lf 15369543875) (lf 15369543875)) (node (lf 131957436039342) (lf 134701986414640) (lf 131957436039342) (lf 131957436039342)) (node (lf 105562445267008) (lf 855765297221943316) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 2483134469) (lf 136348770959466) (lf 96760244813850) (lf 2483134469)) (node (lf 101166882275464) (lf 131948912394294) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714439) (lf 137998104739852) (lf 16040714439) (lf 16040714439)) (node (lf 3326211) (lf 828744803935240200) (lf 3326211) (lf 3326211))) (node (node (lf 1695889) (lf 8855247897879028072492) (lf 909818389160345638) (lf 1695889)) (node (lf 16174817457) (lf 954868682575216704) (lf 16174817457) (lf 16174817457)) (node (lf 69825498701915) (lf 1103490770423824406) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293515) (lf 8191246156226359771144) (lf 3293515) (lf 3293515))) (node (node (lf 10134634630) (lf 918833285130797108) (lf 999907981276201030) (lf 10134634630)) (node (lf 96114251522628260181950494) (lf 981901275455766612) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143297191) (lf 137999849701414) (lf 131407143297191) (lf 131407143297191)) (node (lf 98965375664180) (lf 8191210129628363997196) (lf 98965375664180) (lf 98965375664180))) (node (node (lf 106113677893777) (lf 1116991672091082804) (lf 106113677893777) (lf 106113677893777)) (node (lf 1468229558850871302) (lf 1026943867457142880) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 811059) (lf 1103489673596534846) (lf 811059) (lf 811059)) (node (lf 1117004867103031372) (lf 891794097059708948) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 188423) (lf 864776894657511452) (lf 855771894291709984) (lf 188423)) (node (lf 24741830492172) (lf 864793391492759610) (lf 24741830492172) (lf 24741830492172)) (node (lf 1728595) (lf 1103500665357533196) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 6493974564656153624584) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 105564659515436) (lf 8191246172719034187814) (lf 3288473609)) (node (lf 837768498751226002) (lf 8855446067257749012544) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510329944) (lf 138001863180314) (lf 6510329944) (lf 6510329944)) (node (lf 774704907143184412) (lf 7231790286609372577804) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 85231410240267290920763402) (lf 8412580087702768582708) (lf 972881980096708670) (lf 85231410240267290920763402)) (node (lf 106115691389089) (lf 116556689129556) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076801099) (lf 1130534359494672422) (lf 61030076801099) (lf 61030076801099)) (node (lf 136347495350279) (lf 720657306387431444) (lf 136347495350279) (lf 136347495350279))) (node (node (lf 11208532131) (lf 1026926274868150326) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1080989262411546724) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 1103512763743715396) (lf 1859763) (lf 1859763)) (node (lf 16107233392) (lf 7305649325995941199894) (lf 16107233392) (lf 16107233392))))) (node (node (node (node (lf 286731) (lf 1035951068926492768) (lf 972878684648833046) (lf 286731)) (node (lf 15369281669) (lf 15033172022) (lf 15369281669) (lf 15369281669)) (node (lf 5167988804) (lf 1130485978969063432) (lf 5167988804) (lf 5167988804)) (node (lf 8121139288) (lf 1103512765085892696) (lf 8121139288) (lf 8121139288))) (node (node (lf 42333143965709) (lf 116558702215196) (lf 972865487422292000) (lf 42333143965709)) (node (lf 7449468967) (lf 8855419042361449857082) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109332) (lf 1130507970007253012) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3309863) (lf 8781397851398063046664) (lf 3309863) (lf 3309863))) (node (node (lf 12013723795) (lf 131952938975276) (lf 104460584468522) (lf 12013723795)) (node (lf 531454995955236886) (lf 123158993305676) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1876069) (lf 1103492970118201376) (lf 1876069) (lf 1876069)) (node (lf 954857688331354156) (lf 909804095509053452) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 2214846487) (lf 125356405981236) (lf 1071975465952804952) (lf 2214846487)) (node (lf 15235342531) (lf 136354743648356) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574823) (lf 1103486374122078256) (lf 69826572574823) (lf 69826572574823)) (node (lf 1080966174479351866) (lf 8781370836397368541204) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 1335435) (lf 125352782102539) (lf 972859989864153110) (lf 1335435)) (node (lf 12416508069) (lf 1080987063388209206) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 1103490769484300296) (lf 7449731147) (lf 7449731147)) (node (lf 69826908110910) (lf 7453115184498247565320) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 7527046286980775231620) (lf 9150611967044938924060) (lf 101166076461092) (lf 7527046286980775231620)) (node (lf 11216124826914795126800) (lf 1116994970223198266) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909905995) (lf 1103472078725873686) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 972878683709308936) (lf 3350935) (lf 3350935))) (node (node (lf 810733704834072708) (lf 8855464070661142249516) (lf 7969903263730184568880) (lf 810733704834072708)) (node (lf 1564735) (lf 1117004866230616140) (lf 1564735) (lf 1564735)) (node (lf 57731273482279) (lf 1130507971080994852) (lf 57731273482279) (lf 57731273482279)) (node (lf 918833289358835764) (lf 999876089398771724) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 1318945) (lf 8486529193584326639668) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 8486529214475047567450) (lf 14295867589) (lf 14295867589)) (node (lf 62129856913457) (lf 138001461477438) (lf 62129856913457) (lf 62129856913457)) (node (lf 1116998270033264704) (lf 7010555462912068419604) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 4630814725) (lf 1117024658312331376) (lf 999903577189629978) (lf 4630814725)) (node (lf 58827831894059) (lf 131949851967542) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843407) (lf 1130494775330652172) (lf 1843407) (lf 1843407)) (node (lf 3227913) (lf 7969669054559328321544) (lf 3227913) (lf 3227913))) (node (node (lf 1302663) (lf 954857684640120876) (lf 882806693175001126) (lf 1302663)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (node (lf 12913153249393756454942) (lf 1130522263792844822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163))) (node (node (lf 5972877333) (lf 98963160481844) (lf 999917876880851032) (lf 5972877333)) (node (lf 105565935583406) (lf 1008922873220038740) (lf 105565935583406) (lf 105565935583406)) (node (lf 1071983720075411622) (lf 138001058676774) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 112159514787894) (lf 7969903243938975268876) (lf 112159514787894) (lf 112159514787894))) (node (node (lf 864779649745649808) (lf 981886979388424246) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 8855473106447699329120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056437) (lf 1103500668712976446) (lf 2056437) (lf 2056437)) (node (lf 1026937272601968724) (lf 82466190868502) (lf 1026937272601968724) (lf 1026937272601968724)))) (node (node (node (lf 1237127) (lf 1026906483658768412) (lf 7969786161343779700768) (lf 1237127)) (node (lf 130304007577741) (lf 9150503897146556252218) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 8191075019440519381000) (lf 3277079) (lf 3277079))) (node (node (lf 11879456909) (lf 864785694911365164) (lf 972868785957175334) (lf 11879456909)) (node (lf 29140413874196) (lf 8855464081656258527296) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510280736) (lf 16845176858) (lf 6510280736) (lf 6510280736)) (node (lf 864776899690758172) (lf 8191020978444014092300) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 1286173) (lf 112162266251316) (lf 1071961172301643838) (lf 1286173)) (node (lf 106115624272032) (lf 123159932829786) (lf 106115624272032) (lf 106115624272032)) (node (lf 60480320979018) (lf 16845832234) (lf 60480320979018) (lf 60480320979018)) (node (lf 8456159239) (lf 792714901499101204) (lf 8456159239) (lf 8456159239))) (node (node (lf 1017911383462019235) (lf 105561572507702) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 58829979623499) (lf 1080989263351119972) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 1103500669249847366) (lf 2007269) (lf 2007269)) (node (lf 16643981323) (lf 7969741119849947774998) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 548899) (lf 123154363039840) (lf 7969849206241004863510) (lf 548899)) (node (lf 8412526040113556504708) (lf 16107044918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906480331) (lf 1103472077786349576) (lf 15906480331) (lf 15906480331)) (node (lf 1121531563521802424) (lf 1130534363252768862) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81000833945388945089052676) (lf 123155772080156) (lf 792723697592254500) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 8855446063959214129210) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 1103492969312894996) (lf 1777753) (lf 1777753)) (node (lf 3244331) (lf 891787497708011528) (lf 3244331) (lf 3244331))) (node (node (lf 29139004465171) (lf 8412697176895033917484) (lf 1071965570347876394) (lf 29139004465171)) (node (lf 16711688377) (lf 13691240524) (lf 16711688377) (lf 16711688377)) (node (lf 57181383442500) (lf 1103503965234642976) (lf 57181383442500) (lf 57181383442500)) (node (lf 1008900883859898412) (lf 7453205258689818394636) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 4228112411) (lf 136351522422836) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 69826438324271) (lf 1103490772168654896) (lf 69826438324271) (lf 69826438324271)) (node (lf 918839886428602432) (lf 738671709728833556) (lf 918839886428602432) (lf 918839886428602432)))) (node (node (node (lf 1597603) (lf 1080990363735162982) (lf 855771894291628058) (lf 1597603)) (node (lf 12416508041) (lf 125351439925302) (lf 12416508041) (lf 12416508041)) (node (lf 1695947) (lf 1103500665089097736) (lf 1695947) (lf 1695947)) (node (lf 3187075) (lf 828743704423596040) (lf 3187075) (lf 3187075))) (node (node (lf 647175) (lf 1035913684658733084) (lf 855774096133701668) (lf 647175)) (node (lf 132503030849709) (lf 1116994970625966138) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154083914) (lf 137998775959574) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162439) (lf 7453340364479616499720) (lf 3162439) (lf 3162439))) (node (node (lf 7822230220957683957892) (lf 9150620983040286703660) (lf 882809992917844030) (lf 7822230220957683957892)) (node (lf 69823350956079) (lf 126458065109076) (lf 69823350956079) (lf 69823350956079)) (node (lf 65427989127207) (lf 1103492970386636836) (lf 65427989127207) (lf 65427989127207)) (node (lf 981883684142137396) (lf 7969786150348663422988) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 53330676293661) (lf 1035926877456089140) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543813) (lf 8855473103149164445786) (lf 15369543813) (lf 15369543813)) (node (lf 16175194349) (lf 134703731900490) (lf 16175194349) (lf 16175194349)) (node (lf 1026932874287022156) (lf 909828289731313684) (lf 1026932874287022156) (lf 1026932874287022156)))) (node (node (node (lf 10000375941) (lf 136348771008632) (lf 6493992592248802672672) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 105565599039546) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1974477) (lf 1130500272888872972) (lf 1974477) (lf 1974477)) (node (lf 3178765) (lf 74769609474056) (lf 3178765) (lf 3178765))) (node (node (lf 1695903) (lf 94565113970732) (lf 999900283486847014) (lf 1695903)) (node (lf 3557187603) (lf 12885934144) (lf 3557187603) (lf 3557187603)) (node (lf 123160269373646) (lf 1130534358420930582) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342697) (lf 666609712409772044) (lf 3342697) (lf 3342697))) (node (node (lf 2214764553) (lf 102266661453876) (lf 130854232637544) (lf 2214764553)) (node (lf 105015844126878) (lf 9150611997831264501844) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129454243941) (lf 1103490771497566246) (lf 62129454243941) (lf 62129454243941)) (node (lf 1138742) (lf 8781623033578455236620) (lf 1138742) (lf 1138742))) (node (node (lf 1008911880453062800) (lf 102261695397942) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1777863) (lf 1117015860944126048) (lf 1777863) (lf 1777863)) (node (lf 2056439) (lf 138001460822078) (lf 2056439) (lf 2056439)) (node (lf 1117009265149542484) (lf 999881586956779542) (lf 1117009265149542484) (lf 1117009265149542484)))) (node (node (node (lf 1188959098322862084) (lf 85770363125788) (lf 972878685319921696) (lf 1188959098322862084)) (node (lf 129754184654988) (lf 8855392020763685584954) (lf 129754184654988) (lf 129754184654988)) (node (lf 981901281160872082) (lf 1103469879568367636) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244315) (lf 7010501413119470108680) (lf 3244315) (lf 3244315))) (node (node (lf 11879587985) (lf 918828890439909420) (lf 891809487940616234) (lf 11879587985)) (node (lf 1098979476296319140) (lf 8855473088855513284672) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101272225) (lf 1130494776672829472) (lf 15101272225) (lf 15101272225)) (node (lf 10470121500) (lf 6051207673089068548108) (lf 10470121500) (lf 10470121500))) (node (node (lf 18143888187405) (lf 9150503893848021368884) (lf 8781560015069509140550) (lf 18143888187405)) (node (lf 1597507) (lf 131956025983066) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 134703462531114) (lf 16175177957) (lf 16175177957)) (node (lf 918836587893719098) (lf 909808493555564564) (lf 918836587893719098) (lf 918836587893719098))) (node (node (lf 10773132750418740527108) (lf 1117004865827602486) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 126452293779558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523817079) (lf 1103512763877933126) (lf 8523817079) (lf 8523817079)) (node (lf 1008926172627337306) (lf 101165136429078) (lf 1008926172627337306) (lf 1008926172627337306))))) (node (node (node (node (lf 1204357) (lf 125351439925259) (lf 7453376400973216923670) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1026940568519524406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906480325) (lf 137997836435464) (lf 15906480325) (lf 15906480325)) (node (lf 2056429) (lf 5534653800828964536328) (lf 2056429) (lf 2056429))) (node (node (lf 95118293049477) (lf 136349911810076) (lf 972867685371428900) (lf 95118293049477)) (node (lf 1071961176731410598) (lf 8855464078357723643962) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967257) (lf 1130525562193559572) (lf 8120967257) (lf 8120967257)) (node (lf 3211569) (lf 7010555456314998652936) (lf 3211569) (lf 3211569))) (node (node (lf 46732801187861) (lf 981879285223211052) (lf 1071975465952673834) (lf 46732801187861)) (node (lf 34638576050203) (lf 8855464088253328293964) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307497435301) (lf 1130534359092019232) (lf 130307497435301) (lf 130307497435301)) (node (lf 1080958477897957420) (lf 738667311682322444) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 6375858207) (lf 8855419039062914973748) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 1032298) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507192058031) (lf 1103500667773452336) (lf 132507192058031) (lf 132507192058031)) (node (lf 981890277923356679) (lf 8191102047635353419796) (lf 981890277923356679) (lf 981890277923356679)))) (node (node (node (lf 1409359877) (lf 126452293746699) (lf 792723697592205338) (lf 1409359877)) (node (lf 12416589961) (lf 126450951569462) (lf 12416589961) (lf 12416589961)) (node (lf 13893198023) (lf 1103512759717183496) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 6051207670890045292552) (lf 3252619) (lf 3252619))) (node (node (lf 1187979) (lf 1116978477951549468) (lf 8781623046772594769956) (lf 1187979)) (node (lf 12953460909) (lf 918839885556187200) (lf 12953460909) (lf 12953460909)) (node (lf 137453853434058) (lf 138001058545686) (lf 137453853434058) (lf 137453853434058)) (node (lf 3293511) (lf 8781505937789120135176) (lf 3293511) (lf 3293511))) (node (node (lf 3691241495) (lf 94566456573996) (lf 999903583229689918) (lf 3691241495)) (node (lf 69823216672815) (lf 14228111444) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143526599) (lf 134701181108260) (lf 131407143526599) (lf 131407143526599)) (node (lf 1035926879670681652) (lf 101164465848332) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 87046201075363972919820304) (lf 1116991671688314932) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 1117012562409242714) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 138003608961118) (lf 974947) (lf 974947)) (node (lf 112157300195339) (lf 1071957876316946452) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 13221666949) (lf 810733698457960476) (lf 7969741125347505913888) (lf 13221666949)) (node (lf 26941055131661) (lf 8486367067296275890234) (lf 26941055131661) (lf 26941055131661)) (node (lf 1974497) (lf 1103490769752735756) (lf 1974497) (lf 1974497)) (node (lf 3293453) (lf 909801896485797896) (lf 3293453) (lf 3293453))) (node (node (lf 1140957193) (lf 102266124582956) (lf 8191210143922015158310) (lf 1140957193)) (node (lf 12148170915) (lf 8855419045659984740416) (lf 12148170915) (lf 12148170915)) (node (lf 123160269275294) (lf 16844668954) (lf 123160269275294) (lf 123160269275294)) (node (lf 3252619) (lf 666609713483513868) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 8855274923874838855732) (lf 8191246185913173721150) (lf 32437539397651)) (node (lf 4362584112) (lf 9150621005030519259220) (lf 4362584112) (lf 4362584112)) (node (lf 1621357445551800420) (lf 1130525563401519142) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 126453166161974) (lf 828744804740546580) (lf 126453166161974) (lf 126453166161974))) (node (node (lf 2886000675) (lf 954868679756480566) (lf 2886000675) (lf 2886000675)) (node (lf 1613961) (lf 1035953265735155812) (lf 1613961) (lf 1613961)) (node (lf 2056419) (lf 1103500669115629636) (lf 2056419) (lf 2056419)) (node (lf 15301959780) (lf 8191075027137100775446) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 106507) (lf 9150422815860589019164) (lf 7969849211738563002400) (lf 106507)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547396) (lf 1103473178103300116) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244321) (lf 8191093033839028895752) (lf 3244321) (lf 3244321))) (node (node (lf 1543675923) (lf 954857686116761644) (lf 1071953475719790634) (lf 1543675923)) (node (lf 34638307680295) (lf 1116998268758081600) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181475939) (lf 134702523744288) (lf 7181475939) (lf 7181475939)) (node (lf 1035913685531148316) (lf 7969669056758351577100) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 88521223348365) (lf 8412670159695316156468) (lf 8781650087062056714310) (lf 88521223348365)) (node (lf 5570650179) (lf 126458870415456) (lf 5570650179) (lf 5570650179)) (node (lf 15906676909) (lf 138003205521450) (lf 15906676909) (lf 15906676909)) (node (lf 1008908580441292858) (lf 6125039689778361270292) (lf 1008908580441292858) (lf 1008908580441292858))) (node (node (lf 15369281699) (lf 1008922871206674486) (lf 15369281699) (lf 15369281699)) (node (lf 120410416439491) (lf 1117024657037197418) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523800631) (lf 1130525565817438282) (lf 8523800631) (lf 8523800631)) (node (lf 1035947770391609434) (lf 1071939182068580374) (lf 1035947770391609434) (lf 1035947770391609434)))))) (node (node (node (node (node (lf 548869) (lf 1117012563684425818) (lf 882806692101259286) (lf 548869)) (node (lf 15369347237) (lf 1117009263874179126) (lf 15369347237) (lf 15369347237)) (node (lf 981897982089117834) (lf 1130480481410842632) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528440295513) (lf 1103503968992739416) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1663115) (lf 9150449837458353291292) (lf 891800694129475616) (lf 1663115)) (node (lf 4228243499) (lf 8412697184591615311930) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 134702523645972) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211559) (lf 7453232278088559411208) (lf 3211559) (lf 3211559))) (node (node (lf 10134659219) (lf 123156845821996) (lf 891817184522125354) (lf 10134659219)) (node (lf 65425170161687) (lf 8855392030659290234956) (lf 65425170161687) (lf 65425170161687)) (node (lf 15504007363) (lf 1130511269347491872) (lf 15504007363) (lf 15504007363)) (node (lf 837764092583575559) (lf 792710503452590092) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 87971467526284) (lf 954862085505450036) (lf 1071967769371410506) (lf 87971467526284)) (node (lf 15235326147) (lf 126459138850916) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574827) (lf 138004682096682) (lf 69826572574827) (lf 69826572574827)) (node (lf 102263641948218) (lf 7453205263087864905748) (lf 102263641948218) (lf 102263641948218)))) (node (node (node (lf 1335431) (lf 1117018060974129252) (lf 7969903249436533407766) (lf 1335431)) (node (lf 15503581351) (lf 1026943867054456886) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 1103486371437723656) (lf 1695823) (lf 1695823)) (node (lf 69826975096895) (lf 6493884492663606050824) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7526974222789667537028) (lf 9150593952646429409308) (lf 792723701350400036) (lf 7526974222789667537028)) (node (lf 62125695672337) (lf 9150620990736868098106) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950553) (lf 137998775828502) (lf 16711950553) (lf 16711950553)) (node (lf 3244351) (lf 855785093397463048) (lf 3244351) (lf 3244351))) (node (node (lf 117108525670533) (lf 9150593961442522431532) (lf 7969849220534656024624) (lf 117108525670533)) (node (lf 137451705688242) (lf 1035940072937799756) (lf 137451705688242) (lf 137451705688242)) (node (lf 1099008066820014244) (lf 1130500274499485732) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 98965106638900) (lf 891789696731267084) (lf 98965106638900) (lf 98965106638900))) (node (node (lf 14966579351) (lf 8855446060660679245876) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 8486511200076538052698) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080995317645164718) (lf 138000521297968) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1080969471201902599) (lf 909808493555695636) (lf 1080969471201902599) (lf 1080969471201902599)))) (node (node (node (lf 4630618117) (lf 9060728938) (lf 104457765732378) (lf 4630618117)) (node (lf 101166882259080) (lf 136347495776310) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040845519) (lf 1130491476795719692) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 7010438362724686807048) (lf 3350935) (lf 3350935))) (node (node (lf 1302667) (lf 9150395803058917769260) (lf 1071947978161602598) (lf 1302667)) (node (lf 16174686353) (lf 119859653066816) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701903) (lf 1130512368188047382) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342667) (lf 891787499989942280) (lf 3342667) (lf 3342667))) (node (node (lf 10604437638) (lf 12080037940) (lf 108864000032838) (lf 10604437638)) (node (lf 106115691405487) (lf 8412724220483030745172) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805189808295) (lf 1103478676869480486) (lf 135805189808295) (lf 135805189808295)) (node (lf 102263909990454) (lf 855760901994168332) (lf 102263909990454) (lf 102263909990454))) (node (node (lf 123705863938193) (lf 864793387331960886) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 8855464099248444571744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 679987) (lf 1130511271360757822) (lf 679987) (lf 679987)) (node (lf 112158642372619) (lf 972858890352525332) (lf 112158642372619) (lf 112158642372619)))) (node (node (node (lf 319495) (lf 954848888547098652) (lf 909815090625462304) (lf 319495)) (node (lf 26391299260428) (lf 8043699252721969889338) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107603027) (lf 1130525561656688652) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 828750301493461000) (lf 3293455) (lf 3293455))) (node (node (lf 3288604689) (lf 8043645201829859950636) (lf 909818391173873702) (lf 3288604689)) (node (lf 1482805) (lf 9150593972437638709312) (lf 1482805) (lf 1482805)) (node (lf 53332622901280) (lf 138001997414426) (lf 53332622901280) (lf 53332622901280)) (node (lf 810733704162213916) (lf 7305577262904345001996) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 85232590831888008332066826) (lf 8486367063997741006900) (lf 8781623061066245931070) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 9150666041026793046100) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076801067) (lf 134701985955882) (lf 61030076801067) (lf 61030076801067)) (node (lf 136348502523958) (lf 738671705165348884) (lf 136348502523958) (lf 136348502523958))) (node (node (lf 12013838499) (lf 1035933474257109046) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 1117018059967381604) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 1130534361507938372) (lf 1728691) (lf 1728691)) (node (lf 16107266160) (lf 7969732112650693017622) (lf 16107266160) (lf 16107266160))))) (node (node (node (node (lf 548875) (lf 123154631311456) (lf 999900282413105174) (lf 548875)) (node (lf 125906229502117) (lf 15301640246) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167988748) (lf 137997836304392) (lf 5167988748) (lf 5167988748)) (node (lf 8121024600) (lf 1130534362850115672) (lf 8121024600) (lf 8121024600))) (node (node (lf 42333143932933) (lf 8855392004271011168284) (lf 1071944679627227168) (lf 42333143932933)) (node (lf 7449600047) (lf 9150566947541339553850) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 1103489670777962516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326247) (lf 792708304429465608) (lf 3326247) (lf 3326247))) (node (node (lf 14161207443) (lf 136350985551916) (lf 1071961172301299754) (lf 14161207443)) (node (lf 12953526453) (lf 125358016593996) (lf 12953526453) (lf 12953526453)) (node (lf 57731139264581) (lf 1130514567882424352) (lf 57731139264581) (lf 57731139264581)) (node (lf 11543863340) (lf 720652909012058124) (lf 11543863340) (lf 11543863340))) (node (node (lf 4228128799) (lf 126455917625396) (lf 1071978764487688286) (lf 4228128799)) (node (lf 14161633475) (lf 15301853284) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574799) (lf 1130507971886301232) (lf 69826572574799) (lf 69826572574799)) (node (lf 1116994971498381370) (lf 738671705568083988) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 1597579) (lf 125353654730852) (lf 8781623039076013375510) (lf 1597579)) (node (lf 11208532105) (lf 1117015860944044086) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (node (lf 69826907979838) (lf 8190984947447971807240) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 139271) (lf 1026906485403975708) (lf 7231979450987862016036) (lf 139271)) (node (lf 91882494649641645491191824) (lf 102263037968442) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909905947) (lf 1130493676490096662) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178821) (lf 999900281473581064) (lf 3178821) (lf 3178821))) (node (node (lf 954848892909928580) (lf 9150611975841031946284) (lf 8191327243009885143088) (lf 954848892909928580)) (node (lf 35738356244535) (lf 119860995244116) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616135) (lf 1103489671851704356) (lf 61029942616135) (lf 61029942616135)) (node (lf 954862086377865268) (lf 76972793610252) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 4362346527) (lf 8855464075059188760628) (lf 4362346527) (lf 4362346527)) (node (lf 15369609413) (lf 1026940568922259546) (lf 15369609413) (lf 15369609413)) (node (lf 7584202856) (lf 134703329247300) (lf 7584202856) (lf 7584202856)) (node (lf 105562445430848) (lf 7969786154746709934100) (lf 105562445430848) (lf 105562445430848)))) (node (node (node (lf 9463472261) (lf 131950456062064) (lf 104460584468506) (lf 9463472261)) (node (lf 58827831861283) (lf 136347898544182) (lf 58827831861283) (lf 58827831861283)) (node (lf 1974479) (lf 134699569987596) (lf 1974479) (lf 1974479)) (node (lf 3260681) (lf 8191029983444245594120) (lf 3260681) (lf 3260681))) (node (node (lf 1433735) (lf 11543167020) (lf 891813892429758502) (lf 1433735)) (node (lf 3691421747) (lf 12885770304) (lf 3691421747) (lf 3691421747)) (node (lf 105785658228184424664121374) (lf 1130525562327777302) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178857) (lf 972852293282758664) (lf 3178857) (lf 3178857))) (node (node (lf 2214780937) (lf 1116991671687888948) (lf 118759604682840) (lf 2214780937)) (node (lf 105565935583390) (lf 8486529211176512684116) (lf 105565935583390) (lf 105565935583390)) (node (lf 1108012517094375590) (lf 1130507971215212582) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 116557292929078) (lf 8191264172823892541452) (lf 116557292929078) (lf 116557292929078))) (node (node (lf 1008894837821505680) (lf 1008908577555300406) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630405) (lf 9150621011627589025888) (lf 1630405) (lf 1630405)) (node (lf 2007267) (lf 1103503967247908926) (lf 2007267) (lf 2007267)) (node (lf 116557561544788) (lf 101165136298006) (lf 116557561544788) (lf 116557561544788)))) (node (node (node (lf 1368199) (lf 1035913683047727132) (lf 855785095008075808) (lf 1368199)) (node (lf 130303739076749) (lf 116560715481146) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1103464382010146836) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 720650714149552136) (lf 3293463) (lf 3293463))) (node (node (lf 1187981) (lf 112161729380396) (lf 999890383721447462) (lf 1187981)) (node (lf 3557064724) (lf 9150611986836148224064) (lf 3557064724) (lf 3557064724)) (node (lf 15101321433) (lf 138004682096666) (lf 15101321433) (lf 15101321433)) (node (lf 918820095219302428) (lf 666609717644263436) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 18143888236565) (lf 8265060178308352278580) (lf 7969903275824812474438) (lf 18143888236565)) (node (lf 106115624206496) (lf 125358956118106) (lf 106115624206496) (lf 106115624206496)) (node (lf 60480320978986) (lf 138001460477994) (lf 60480320978986) (lf 60480320978986)) (node (lf 8456159243) (lf 101165002080276) (lf 8456159243) (lf 8456159243))) (node (node (lf 1351717) (lf 954875276826345526) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1117018060370149476) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 1130525565549002822) (lf 2007253) (lf 2007253)) (node (lf 16644137080) (lf 8191102048734865047574) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631475296) (lf 8191210135125922136086) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 16643981366) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 1130493675550572552) (lf 13758980237) (lf 13758980237)) (node (lf 136905573990584) (lf 134706147213416) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 81000834017446539126980612) (lf 125354795368476) (lf 855774093314965540) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 9150593969139103825978) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 1130514567077117972) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 909801896485928968) (lf 3260715) (lf 3260715))) (node (node (lf 3557007381) (lf 8486484153190006341676) (lf 972888576092618794) (lf 3557007381)) (node (lf 136352328261812) (lf 8855446073854818779212) (lf 136352328261812) (lf 136352328261812)) (node (lf 57181383442468) (lf 1130525562998865952) (lf 57181383442468) (lf 57181383442468)) (node (lf 1035922481624170540) (lf 738667307521572876) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 6375596059) (lf 12080627764) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 15436071014) (lf 55531042086981) (lf 55531042086981)) (node (lf 110620845065368920025317422) (lf 1130512369932877872) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 954868683447631936) (lf 747678904822841364) (lf 954868683447631936) (lf 954868683447631936)))) (node (node (node (lf 7158066364012550996100) (lf 1117019160485757030) (lf 891800691847462938) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 1080989262411497526) (lf 12416589989) (lf 12416589989)) (node (lf 1695943) (lf 1130522262853320712) (lf 1695943) (lf 1695943)) (node (lf 3195139) (lf 7969660047360073564168) (lf 3195139) (lf 3195139))) (node (node (lf 647199) (lf 1116978477548781596) (lf 8781505953182282924068) (lf 647199)) (node (lf 12953460911) (lf 112163071557696) (lf 12953460911) (lf 12953460911)) (node (lf 51683154083866) (lf 1103478675795738646) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211591) (lf 7969849198544423469064) (lf 3211591) (lf 3211591))) (node (node (lf 954862087519248516) (lf 1035922480751755308) (lf 891817192172601406) (lf 954862087519248516)) (node (lf 69823350956063) (lf 14227947604) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731273252903) (lf 1130514568150859812) (lf 57731273252903) (lf 57731273252903)) (node (lf 1008905281637974068) (lf 792710507210866700) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 4362346513) (lf 8855473082258443518004) (lf 4362346513) (lf 4362346513)) (node (lf 125908377247941) (lf 9150621008329054142554) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175194289) (lf 138002266783818) (lf 16175194289) (lf 16175194289)) (node (lf 1026932871938015243) (lf 972878684514615316) (lf 1026932871938015243) (lf 1026932871938015243)))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 828752502127362080) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8043645209526441345082) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679505) (lf 134702523580428) (lf 1679505) (lf 1679505)) (node (lf 3195149) (lf 792708304429334536) (lf 3195149) (lf 3195149))) (node (node (lf 1695919) (lf 1116987273641377836) (lf 101166210678822) (lf 1695919)) (node (lf 3959873587) (lf 8412697187890150195264) (lf 3959873587) (lf 3959873587)) (node (lf 1008928926708908190) (lf 137999446966298) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3285391) (lf 5903624713299868942348) (lf 3285391) (lf 3285391))) (node (node (lf 5972959253) (lf 8264979113515059462196) (lf 8191237178713918963774) (lf 5972959253)) (node (lf 1581121) (lf 1026937271729553492) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 1130512369261789222) (lf 66527500755045) (lf 66527500755045)) (node (lf 123154362794038) (lf 675621309711040532) (lf 123154362794038) (lf 123154362794038))) (node (node (lf 1335331) (lf 1080966172666970166) (lf 1335331) (lf 1335331)) (node (lf 1630345) (lf 9150666047623862812768) (lf 1630345) (lf 1630345)) (node (lf 2023651) (lf 1103512763341062206) (lf 2023651) (lf 2023651)) (node (lf 14630838362) (lf 828750302432985110) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 1122437) (lf 7527109337371195686940) (lf 999900283084193824) (lf 1122437)) (node (lf 129753983254668) (lf 9150539925943575281722) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 1130491477332590612) (lf 1744981) (lf 1744981)) (node (lf 3277083) (lf 7305649318299359805448) (lf 3277083) (lf 3277083))) (node (node (lf 1319057) (lf 116559775957036) (lf 909823886718533674) (lf 1319057)) (node (lf 1098979476296319124) (lf 9150620994035402981440) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709958062240) (lf 137999447048224) (lf 123709958062240) (lf 123709958062240)) (node (lf 981870490002604060) (lf 675616912738271244) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 17594132414484) (lf 918833288486420532) (lf 8191327255104513048646) (lf 17594132414484)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 16175177933) (lf 138001997414442) (lf 16175177933) (lf 16175177933)) (node (lf 12483387450) (lf 972858889278275604) (lf 12483387450) (lf 12483387450))) (node (node (lf 10773348923200854310916) (lf 112158642372662) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 9150666050922397696102) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147495) (lf 1130534361642156102) (lf 8121147495) (lf 8121147495)) (node (lf 1026940570868416602) (lf 891795194289405974) (lf 1026940570868416602) (lf 1026940570868416602))))) (node (node (node (node (lf 1335429) (lf 125353654567012) (lf 7969885235038023893014) (lf 1335429)) (node (lf 10847144912193109417990) (lf 1035947767908483126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758931085) (lf 1103478674856214536) (lf 13758931085) (lf 13758931085)) (node (lf 2007277) (lf 630578716367486984) (lf 2007277) (lf 2007277))) (node (node (lf 112710479093893) (lf 10470015004) (lf 90166933143588) (lf 112710479093893)) (node (lf 1450033) (lf 9150611983537613340730) (lf 1450033) (lf 1450033)) (node (lf 1549304248956297300) (lf 134700107366420) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3244337) (lf 7231916385199915925512) (lf 3244337) (lf 3244337))) (node (node (lf 99516339626131) (lf 8412724198492798189612) (lf 855785096081817648) (lf 99516339626131)) (node (lf 32439015923739) (lf 9150611993433217990732) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820260036) (lf 1130494776941264932) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1116987273641295879) (lf 747674506776330252) (lf 1116987273641295879) (lf 1116987273641295879))) (node (node (lf 10805829783) (lf 9150566944242804670516) (lf 10805829783) (lf 10805829783)) (node (lf 11953940565910645915652) (lf 136355548954736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957436235982) (lf 1130522265537675312) (lf 131957436235982) (lf 131957436235982)) (node (lf 981890281211904064) (lf 747678908983590932) (lf 981890281211904064) (lf 981890281211904064)))) (node (node (node (lf 2483101701) (lf 126453166358630) (lf 91262283989018) (lf 2483101701)) (node (lf 101166882275492) (lf 1080990361923141686) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966972619) (lf 1130534357481406472) (lf 14966972619) (lf 14966972619)) (node (lf 3285391) (lf 6124994647185017716744) (lf 3285391) (lf 3285391))) (node (node (lf 1187975) (lf 810742494550982700) (lf 792724797103882278) (lf 1187975)) (node (lf 16174686381) (lf 116561118134336) (lf 16174686381) (lf 16174686381)) (node (lf 137453652033738) (lf 1130507970141470742) (lf 137453652033738) (lf 137453652033738)) (node (lf 3342663) (lf 8781532959386884407304) (lf 3342663) (lf 3342663))) (node (node (lf 10256632915856606773254) (lf 9150666019036560490540) (lf 104465953521726) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 8486484175180238897236) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526567) (lf 137999715991588) (lf 131407143526567) (lf 131407143526567)) (node (lf 98965375500340) (lf 7231979437793722482700) (lf 98965375500340) (lf 98965375500340))) (node (node (lf 106113677910173) (lf 98964503085108) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468216364241534982) (lf 119855224012890) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 974931) (lf 16443179112) (lf 974931) (lf 974931)) (node (lf 112159515033676) (lf 7969849205141493235732) (lf 112159515033676) (lf 112159515033676)))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 8191102054232423186464) (lf 13221798021)) (node (lf 24741897609229) (lf 864793390150582330) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843345) (lf 1130512367516958732) (lf 1843345) (lf 1843345)) (node (lf 3162383) (lf 972852292208508936) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 8043618180232095678508) (lf 855775195645329446) (lf 2214731789)) (node (lf 12148170899) (lf 981890280339488832) (lf 12148170899) (lf 12148170899)) (node (lf 122610177917086) (lf 138000520839194) (lf 122610177917086) (lf 122610177917086)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 9150422829054728552500) (lf 891817186803892286) (lf 50029725442067)) (node (lf 4362584096) (lf 1035944470984310868) (lf 4362584096) (lf 4362584096)) (node (lf 1621361843598311524) (lf 134701315325990) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 9329000502) (lf 7010438369321756573716) (lf 9329000502) (lf 9329000502))) (node (node (lf 3422871587) (lf 12885426230) (lf 3422871587) (lf 3422871587)) (node (lf 14564237449) (lf 8855473108646722584676) (lf 14564237449) (lf 14564237449)) (node (lf 2056403) (lf 1103503967650562116) (lf 2056403) (lf 2056403)) (node (lf 15436144742) (lf 720658410730946582) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 221195) (lf 105563585773596) (lf 8781505950983259668512) (lf 221195)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (node (lf 48384216547348) (lf 134700106858516) (lf 48384216547348) (lf 48384216547348)) (node (lf 3277089) (lf 747672307753074696) (lf 3277089) (lf 3277089))) (node (node (lf 1812111379) (lf 8855392013067104190508) (lf 104465953177642) (lf 1812111379)) (node (lf 34638307680279) (lf 105561572851776) (lf 34638307680279) (lf 34638307680279)) (node (lf 7181492323) (lf 138001058627616) (lf 7181492323) (lf 7181492323)) (node (lf 85771235967004) (lf 720652908340920332) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 87971467526284) (lf 8486457135990288580660) (lf 8191327257303536304202) (lf 87971467526284)) (node (lf 6644392003) (lf 15033253984) (lf 6644392003) (lf 6644392003)) (node (lf 15906480301) (lf 138003608223786) (lf 15906480301) (lf 15906480301)) (node (lf 1026922978950807610) (lf 720657307058569236) (lf 1026922978950807610) (lf 1026922978950807610))) (node (node (lf 125905692565667) (lf 1026937269984591926) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 131949851967594) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798647) (lf 134703731245130) (lf 7986798647) (lf 7986798647)) (node (lf 119855827992666) (lf 7231916392896497319958) (lf 119855827992666) (lf 119855827992666)))))) (node (node (node (node (node (lf 286727) (lf 119856096591962) (lf 891813891356016662) (lf 286727)) (node (lf 12148056197) (lf 116556688949302) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 1103463281693196296) (lf 1679437) (lf 1679437)) (node (lf 66528373178456) (lf 1130525566756962392) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1155085) (lf 864776898818342940) (lf 7969903254934091546656) (lf 1155085)) (node (lf 7449468971) (lf 8486484160886587736122) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 138001058529300) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227943) (lf 7969741112153366380552) (lf 3227943) (lf 3227943))) (node (node (lf 12013707411) (lf 125355869110316) (lf 909831583300042794) (lf 12013707411)) (node (lf 531458844581576742) (lf 9150539935839179931724) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15504007331) (lf 1103490771094913056) (lf 15504007331) (lf 15504007331)) (node (lf 837764098019508268) (lf 855760899175301132) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 1302559) (lf 119858847760436) (lf 999917871512141912) (lf 1302559)) (node (lf 13624729795) (lf 15301689444) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929871) (lf 134702523875376) (lf 62129856929871) (lf 62129856929871)) (node (lf 102261695397899) (lf 7969714097152671875092) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 1597575) (lf 1117018061242564708) (lf 8191264178321450680342) (lf 1597575)) (node (lf 1035923583015338118) (lf 1035951066443415606) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1130507969201946632) (lf 5302214727) (lf 5302214727)) (node (lf 69826438225983) (lf 7010393326728413020168) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7527046280383705464964) (lf 1008892086894460956) (lf 855785095276511268) (lf 7527046280383705464964)) (node (lf 62126769446929) (lf 1035930177333149754) (lf 62126769446929) (lf 62126769446929)) (node (lf 136354476007636) (lf 1103469879702585366) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277119) (lf 882806691161735176) (lf 3277119) (lf 3277119))) (node (node (lf 117110136348821) (lf 1008900882987483180) (lf 7969885249331675054128) (lf 117110136348821)) (node (lf 16778772667) (lf 1117004865827848268) (lf 16778772667) (lf 16778772667)) (node (lf 1892455) (lf 134702523777060) (lf 1892455) (lf 1892455)) (node (lf 98965375074356) (lf 909804095509184524) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 14966841503) (lf 9150593965840568942644) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 1008926170412744794) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407076245678) (lf 1103512762401538096) (lf 131407076245678) (lf 131407076245678)) (node (lf 1080969473014235200) (lf 972858889278406676) (lf 1080969473014235200) (lf 1080969473014235200)))) (node (node (node (lf 2483200005) (lf 9329164394) (lf 118753161723930) (lf 2483200005)) (node (lf 32438747504683) (lf 8456585270) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695949) (lf 1103472078054785036) (lf 1695949) (lf 1695949)) (node (lf 3178761) (lf 7231799291609604079624) (lf 3178761) (lf 3178761))) (node (node (lf 1433739) (lf 837764092583657516) (lf 828759099599880230) (lf 1433739)) (node (lf 132504104607889) (lf 123158187999296) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825498701855) (lf 1130514567211335702) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277145) (lf 8781541966586139164680) (lf 3277145) (lf 3277145))) (node (node (lf 2214780949) (lf 1008905279020384308) (lf 1071965575314260038) (lf 2214780949)) (node (lf 106115691405471) (lf 8486511196778003169364) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108016365720846534) (lf 1130500274633703462) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 105562176487478) (lf 7969885229540465754124) (lf 105562176487478) (lf 105562176487478))) (node (node (lf 123708011454621) (lf 954865381221548086) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503777987) (lf 9150612004428334268512) (lf 15503777987) (lf 15503777987)) (node (lf 64877763379250) (lf 1130512370872401982) (lf 64877763379250) (lf 64877763379250)) (node (lf 14228185172) (lf 1071938082557460500) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 581639) (lf 10469425180) (lf 1071944679626719264) (lf 581639)) (node (lf 97318390243469) (lf 8486421110491804434490) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 134699570495500) (lf 5704933395) (lf 5704933395)) (node (lf 3326223) (lf 7010483398720960593928) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 864785693569187884) (lf 8781559997477323096102) (lf 9731940489)) (node (lf 3557179428) (lf 1008911878103760960) (lf 3557179428) (lf 3557179428)) (node (lf 6510329888) (lf 138002265882650) (lf 6510329888) (lf 6510329888)) (node (lf 85771235541020) (lf 7453151215494289850380) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 85232590957989897477251082) (lf 9150449850652492824628) (lf 999903577860980798) (lf 85232590957989897477251082)) (node (lf 106115288670369) (lf 1080980467258097748) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076604459) (lf 138000520839210) (lf 61030076604459) (lf 61030076604459)) (node (lf 136347495350283) (lf 747678904554307604) (lf 136347495350283) (lf 136347495350283))) (node (node (lf 15235063971) (lf 105560230330422) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 125352782151780) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224480056518695862450) (lf 1103492972668338246) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 16643981319) (lf 828753600967917590) (lf 16643981319) (lf 16643981319))))) (node (node (node (node (lf 286739) (lf 1080987065200279648) (lf 101165136936982) (lf 286739)) (node (lf 125905692565637) (lf 15435874358) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167939596) (lf 1103469878763061256) (lf 5167939596) (lf 5167939596)) (node (lf 136905708437720) (lf 134705073422430) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 42334217805837) (lf 9150539909450900865052) (lf 747687700915863588) (lf 42334217805837)) (node (lf 11879702695) (lf 981886981804605498) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 1103490770289606676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162411) (lf 101164196904968) (lf 3162411) (lf 3162411))) (node (node (lf 945853788350218387) (lf 11543756844) (lf 972885277557686314) (lf 945853788350218387)) (node (lf 136902151184565) (lf 13691076684) (lf 136902151184565) (lf 136902151184565)) (node (lf 57731139264549) (lf 1103500666699710496) (lf 57731139264549) (lf 57731139264549)) (node (lf 981879286095626284) (lf 7010483400919983849484) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 6375612447) (lf 12080463924) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 15435907174) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 1103489672657010736) (lf 69826438324327) (lf 69826438324327)) (node (lf 102263642112058) (lf 6493992585651732906004) (lf 102263642112058) (lf 102263642112058)))) (node (node (node (lf 1335443) (lf 126453166194790) (lf 1071939182069088278) (lf 1335443)) (node (lf 12416589991) (lf 123153758814262) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 1103492968507588616) (lf 7449731143) (lf 7449731143)) (node (lf 69826371108926) (lf 5534689829625983565832) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 385041) (lf 8855473069064303984668) (lf 7305766427282834440228) (lf 385041)) (node (lf 11216124835161333678096) (lf 9150666026733141884986) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909840411) (lf 1103473178237517846) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 101164197412872) (lf 3195205) (lf 3195205))) (node (node (lf 954862087519248530) (lf 1035922479409578028) (lf 972874283515314224) (lf 954862087519248530)) (node (lf 69823350956091) (lf 123159530176596) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616103) (lf 1103490771363348516) (lf 61029942616103) (lf 61029942616103)) (node (lf 12080701492) (lf 1071933684510441484) (lf 12080701492) (lf 12080701492))) (node (node (lf 4362346525) (lf 9150611980239078457396) (lf 4362346525) (lf 4362346525)) (node (lf 15369674949) (lf 1026940570264436826) (lf 15369674949) (lf 15369674949)) (node (lf 7584202800) (lf 134703463465030) (lf 7584202800) (lf 7584202800)) (node (lf 981896878281670732) (lf 855785094202769428) (lf 981896878281670732) (lf 981896878281670732)))) (node (node (node (lf 10000343173) (lf 131950724497520) (lf 999917870841004058) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 7527136375461634375738) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16175079631) (lf 137998104870924) (lf 16175079631) (lf 16175079631)) (node (lf 3293449) (lf 675614717875765256) (lf 3293449) (lf 3293449))) (node (node (lf 1695879) (lf 981879282806997036) (lf 909828290939273254) (lf 1695879)) (node (lf 3959857203) (lf 131954281152576) (lf 3959857203) (lf 3959857203)) (node (lf 12913288357382577569822) (lf 134700241584150) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3228009) (lf 8781623031379431981064) (lf 3228009) (lf 3228009))) (node (node (lf 5972959255) (lf 98964502659124) (lf 1071975470918910040) (lf 5972959255)) (node (lf 864796144299262110) (lf 1026937270387376212) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108016365720617126) (lf 1103489671985922086) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 116557561364534) (lf 8191327223218675843084) (lf 116557561364534) (lf 116557561364534))) (node (node (lf 1008911880453079196) (lf 1026922976333217846) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564253893) (lf 1035951068054077536) (lf 14564253893) (lf 14564253893)) (node (lf 2007251) (lf 1130525565012131902) (lf 2007251) (lf 2007251)) (node (lf 1080980468130512980) (lf 855766396733440022) (lf 1080980468130512980) (lf 1080980468130512980)))) (node (node (node (lf 1630343) (lf 1080949679992520732) (lf 882806692772347936) (lf 1630343)) (node (lf 96768634421388) (lf 8043735281518988918842) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569923) (lf 1130485979774369812) (lf 14698569923) (lf 14698569923)) (node (lf 3162395) (lf 738665108498317320) (lf 3162395) (lf 3162395))) (node (node (lf 10805715081) (lf 8486421102795223040044) (lf 8781650069469870669862) (lf 10805715081)) (node (lf 99517816152213) (lf 1026926276613275712) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025179297) (lf 1130493677161185312) (lf 123710025179297) (lf 123710025179297)) (node (lf 954848892238331932) (lf 8781316788803793485836) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 18143888236557) (lf 8486421107193269551156) (lf 8191264204709729747014) (lf 18143888236557)) (node (lf 869299194036617376) (lf 126458467762266) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 60480320782378) (lf 134703328297002) (lf 60480320782378) (lf 60480320782378)) (node (lf 9329164342) (lf 855765297221812244) (lf 9329164342) (lf 9329164342))) (node (node (lf 29140078338083) (lf 13690830902) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 1080990361923174502) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007221) (lf 134703462809670) (lf 2007221) (lf 2007221)) (node (lf 1106046) (lf 747680008495218710) (lf 1106046) (lf 1106046))))) (node (node (node (node (lf 1106053) (lf 1035953267681312868) (lf 8191237156723686408214) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1032246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713566560397) (lf 1103473177297993736) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 138004682096744) (lf 2056411) (lf 2056411))) (node (node (lf 81000834017453136398098442) (lf 10469851164) (lf 891802890870800420) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 1008908579568877626) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 1103500665894404116) (lf 6510288981) (lf 6510288981)) (node (lf 3309867) (lf 999873890375516168) (lf 3309867) (lf 3309867))) (node (node (lf 5704491029) (lf 981879283881033772) (lf 999917870841004074) (lf 5704491029)) (node (lf 1531963) (lf 9150593979034708475980) (lf 1531963) (lf 1531963)) (node (lf 55531914428452) (lf 134700912672800) (lf 55531914428452) (lf 55531914428452)) (node (lf 94565113888779) (lf 7010501415318493364236) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 4228112407) (lf 8265123228703135580212) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150469) (lf 16107044970) (lf 55530505150469) (lf 55530505150469)) (node (lf 110621361578709332299202606) (lf 1103492971191943216) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 12886007872) (lf 828753600833699860) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 1089541) (lf 1117019160754192486) (lf 909815090625380378) (lf 1089541)) (node (lf 11879620745) (lf 1117018059967332406) (lf 11879620745) (lf 11879620745)) (node (lf 1827023) (lf 1130525561388253192) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 8191020976244990836744) (lf 3219847) (lf 3219847))) (node (node (lf 647215) (lf 9150666010240467468316) (lf 8781541981979301953572) (lf 647215)) (node (lf 16174686383) (lf 8486421113790339317824) (lf 16174686383) (lf 16174686383)) (node (lf 50033282596890) (lf 1130500273559961622) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227975) (lf 8191210127429340741640) (lf 3227975) (lf 3227975))) (node (node (lf 1237015) (lf 1080958476085968940) (lf 909831590682116158) (lf 1237015)) (node (lf 34638576148527) (lf 131955623329876) (lf 34638576148527) (lf 34638576148527)) (node (lf 56631493189671) (lf 1103500666968145956) (lf 56631493189671) (lf 56631493189671)) (node (lf 1008905281906409524) (lf 855785093665898508) (lf 1008905281906409524) (lf 1008905281906409524))) (node (node (lf 6510092321) (lf 9150620987438333214772) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182341) (lf 1035947769519194202) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177905) (lf 134704671424600) (lf 16175177905) (lf 16175177905)) (node (lf 1026932874555457612) (lf 999900282278887444) (lf 1026932874555457612) (lf 1026932874555457612)))) (node (node (node (lf 13221601413) (lf 8855211860285916020764) (lf 8781388857392947822624) (lf 13221601413)) (node (lf 1417261) (lf 8265006138411358617658) (lf 1417261) (lf 1417261)) (node (lf 16175079629) (lf 138001058463756) (lf 16175079629) (lf 16175079629)) (node (lf 3244301) (lf 855758700152045576) (lf 3244301) (lf 3244301))) (node (node (lf 7600842271574581133446) (lf 94566456148012) (lf 1071957877524906022) (lf 7600842271574581133446)) (node (lf 3959840787) (lf 8486484164185122619456) (lf 3959840787) (lf 3959840787)) (node (lf 123160269373598) (lf 137999715434522) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309935) (lf 6051198665889813790732) (lf 3309935) (lf 3309935))) (node (node (lf 5972860937) (lf 8486340042399976734772) (lf 8781532989073698357310) (lf 5972860937)) (node (lf 35738356162593) (lf 1035944469642133588) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642343) (lf 1130514568285077542) (lf 66528037642343) (lf 66528037642343)) (node (lf 123154631229494) (lf 5903633724897170210836) (lf 123154631229494) (lf 123154631229494))) (node (node (lf 2617548835) (lf 1116994970222805046) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 1080987064327864416) (lf 14564253833) (lf 14564253833)) (node (lf 2023635) (lf 1130534361105285182) (lf 2023635) (lf 2023635)) (node (lf 15033491552) (lf 7010483406417541988374) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1187977) (lf 8043618171436002656284) (lf 101165808025632) (lf 1187977)) (node (lf 1062946280693858444) (lf 954865384040333370) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 1103472078591655956) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293467) (lf 7453223270889304653832) (lf 3293467) (lf 3293467))) (node (node (lf 1450129) (lf 8265096202707324796972) (lf 972874282441244714) (lf 1450129)) (node (lf 1098977826827436180) (lf 1035933475868033088) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1859683) (lf 1103478676466827296) (lf 1859683) (lf 1859683)) (node (lf 1008892087766876188) (lf 6493929530858903093260) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 15944663597068) (lf 116560312827956) (lf 972886378143219782) (lf 15944663597068)) (node (lf 5033730115) (lf 14630764634) (lf 5033730115) (lf 5033730115)) (node (lf 16175177901) (lf 138002265882666) (lf 16175177901) (lf 16175177901)) (node (lf 981886982408585274) (lf 999880487445151764) (lf 981886982408585274) (lf 981886982408585274))) (node (node (lf 11611185315) (lf 14227767350) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 1080990362862747750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 1103500669518282826) (lf 8121147447) (lf 8121147447)) (node (lf 1026940571136852058) (lf 909809593067323414) (lf 1026940571136852058) (lf 1026940571136852058))))) (node (node (node (node (lf 1597573) (lf 1080989263955099748) (lf 8191246163922941165590) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 119853881704502) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906480269) (lf 1130500272620437512) (lf 15906480269) (lf 15906480269)) (node (lf 16779215084) (lf 5903588682303826657288) (lf 16779215084) (lf 16779215084))) (node (node (lf 112711552835717) (lf 8412724189696705167388) (lf 1071946878649974820) (lf 112711552835717)) (node (lf 35737416622125) (lf 1026922978078392378) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272277) (lf 137998642249748) (lf 15101272277) (lf 15101272277)) (node (lf 3260721) (lf 7305703361494888349704) (lf 3260721) (lf 3260721))) (node (node (lf 117108525670547) (lf 8486511174787770613804) (lf 909828291610361904) (lf 117108525670547)) (node (lf 34088820293674) (lf 1035940071595622476) (lf 34088820293674) (lf 34088820293674)) (node (lf 1099008066820260004) (lf 134701180600356) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1116987274648551468) (lf 828753600296828940) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 12819112095) (lf 8412724202890844700724) (lf 12819112095) (lf 12819112095)) (node (lf 13758931139) (lf 16107159664) (lf 13758931139) (lf 13758931139)) (node (lf 131957436235950) (lf 1103503966308384816) (lf 131957436235950) (lf 131957436235950)) (node (lf 1026926277485690944) (lf 792714901499232276) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 4630585349) (lf 131950724382826) (lf 101166210138138) (lf 4630585349)) (node (lf 96768164659336) (lf 1117019159478976566) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714443) (lf 1130484879725854732) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 675614713715015688) (lf 3293443) (lf 3293443))) (node (node (lf 1302673) (lf 98967589650476) (lf 101166210170918) (lf 1302673)) (node (lf 132504104607917) (lf 8412670166292385923136) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868874) (lf 1103489670912180246) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195211) (lf 7453376393276635529224) (lf 3195211) (lf 3195211))) (node (node (lf 86871553228934) (lf 1080958477025542188) (lf 1071961177267748926) (lf 86871553228934)) (node (lf 96114251527134608856825886) (lf 981901274113589332) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 135805726941383) (lf 1103512761596231716) (lf 135805726941383) (lf 135805726941383)) (node (lf 1080962875944468532) (lf 7305766414088694906892) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 123705863954589) (lf 9150666023434607001652) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 1080983765792981082) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 134706147819630) (lf 974899) (lf 974899)) (node (lf 1080976068271767563) (lf 882786897804951572) (lf 1080976068271767563) (lf 1080976068271767563)))) (node (node (node (lf 7231862348606289805445) (lf 8855247889082935050268) (lf 747685506053357600) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 8855301948771138011194) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974417) (lf 1103492968776024076) (lf 1974417) (lf 1974417)) (node (lf 3211535) (lf 999873890375385096) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 837764095804915756) (lf 8781505954281794551846) (lf 3288473613)) (node (lf 12550824099) (lf 8412724209487914467392) (lf 12550824099) (lf 12550824099)) (node (lf 1843297) (lf 16845832218) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 828743704692031500) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 7822284277342989189172) (lf 8781541996272953114686) (lf 50031738724379)) (node (lf 4362469408) (lf 1080980466318524500) (lf 4362469408) (lf 4362469408)) (node (lf 1621361844068098150) (lf 137999850209318) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 131950455947318) (lf 7969669061156398088212) (lf 131950455947318) (lf 131950455947318))) (node (node (lf 3422904355) (lf 981890277923356726) (lf 3422904355) (lf 3422904355)) (node (lf 1777801) (lf 9150621013826612281444) (lf 1777801) (lf 1777801)) (node (lf 2056371) (lf 1130525565414785092) (lf 2056371) (lf 2056371)) (node (lf 15436177510) (lf 738672805079711766) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 352267) (lf 8043645193033766928412) (lf 8781532972581023940640) (lf 352267)) (node (lf 4228259887) (lf 131953878499386) (lf 4228259887) (lf 4228259887)) (node (lf 46734747664404) (lf 137998641741844) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178789) (lf 828753600028393480) (lf 3178789) (lf 3178789))) (node (node (lf 1812127763) (lf 9150539918246993887276) (lf 118759604551722) (lf 1812127763)) (node (lf 30239992635415) (lf 1080969472141819968) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504023779) (lf 1103486373048336416) (lf 15504023779) (lf 15504023779)) (node (lf 1080949681804935196) (lf 738667307118837772) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 10738704532) (lf 954862084163272756) (lf 972888577166475338) (lf 10738704532)) (node (lf 13356277955) (lf 131956428636256) (lf 13356277955) (lf 13356277955)) (node (lf 1080994217999302828) (lf 16442523690) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1035930177937129530) (lf 828750302298767380) (lf 1035930177937129530) (lf 1035930177937129530))) (node (node (lf 125906229436579) (lf 1035944469373550646) (lf 125906229436579) (lf 125906229436579)) (node (lf 927853687049044106) (lf 136347898544234) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 138002266128458) (lf 16712130791) (lf 16712130791)) (node (lf 119856096428122) (lf 7305703369191469744150) (lf 119856096428122) (lf 119856096428122)))))))
set_option maxRecDepth 524288 in
private def p34090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x159c1bc84af07ed24fe30b84dc8013186414a80091263061c1a940b3926224fc49b4009a3e648d400482950c3202cc92dc19f06a524fe2c7893e8167186492582950c3208ac119834b06a60d540d381a30166496c69a8c4518820534602525b99f2307c92cc14d196d34d603f825b01be001a059c617016610ac218842f1a6a495e5948deca46b0a548f98619246a0d4a92ac6170862468c6be525381fe336a928cce51652339a920d2410171493e04882a90caa493636f869aa487021421980d68013002411586192486067c925c3710695492657f8af90b1e2bca923c669248b1b6c3305243852a483a920c665055a48fe32086a0a47b48f46748199194948f60c88195199948ee00283be800f0a0430b82a923f21a64003806300ce18cc6598cc50d1e2ca412892398ace331a91bc07d00fe336a004c2950c3200241a951e799b606446594c79810605ec8f740098346067c0048cad19de05346948233182902b6041816b02da028c0298c788013067c0d1800919f232dc0a68c1f04663622004d1f3052a002491a81d9050e01fc0cf81a3034e061c069861b04e201b430c86170bb6174c12c80ad0696089c1aa82a90a8e1a6459486330d1e09442b38cc700c634d2056c0830c2e02b407291e72426343291ac19f0346069c0c38d6719b632cc6be8cf5050201f4031843101ca02e432e86330d320a0430c834b06aa0abc919c5ab1b0148c636a8674a3cf0a1c03f86170856159c48b82510d2218dc32f80b901ca33542578d14801300cc00e861b052a020c13891f30c32185c111834b23ce0d4c1aa80a70146034c0c381a70346067c203816b080a0dc411985b9001248c465b8cad194a331c66682590ace12bc48b523180c634d42b39231127624dc2c5892ea463159c30b923104b2335c69c8d3d095e16ac5dc523199f2053460f4009801232ca69ac28700fe366469a8d0d1bf60964072843123f1002667a8d6719b635f46bb80e5050201f407f8431095e0022917c1d900fe107420a8de51c06012c1bb8014a43b149c1e252038c3248728fed1c3055147ce8f98da90c3247f41a551f3a40647cc30d922d853a09c2913c27d00ca186491591f8a407480c0c3922723e6361403f82671b5209ec0d38e1323da068c6698063033e346c07280b90cba18cc34c825705521864915c3550695484614a8352a41348243415203a40648449158c3ca423483c0669210a45708e46e052298dba1a0a913d1f32446485468d861b04ea489c0d18cd3029a48a2913d1f324460a4430c9226a45308dc61e5227a3fa0d3a912c6df0ce1488e30d8272a44310f426e521f8dba1aca90cc165017219c431ec6df0cbd00260b286710cea18dc31e865f0d8202e400483f0a42b067c30c829106ca0d3a8f9d1f31b8147c68f8816f010631aa8f9d1f300d2033461e921b2432346a8f9c619242a486c8f98da9243b0d841a5521b8c32067c1b1834ea3e736148f982591a82485468d8239187a486690781a3242f05346695215a3e6361430c80d1052236a412c8d4106960d8c68d9211047230f2908c153029a32846698689820a04fa335c66b0daa1a22904c6dd0c8d47ce8f98617120547ce8f98d84a3fb0d846e051f3a40a0d5490491fd0c2e01fc9088e13241e030406380d504f20a541488d631b5201948f9521180fe48141aa920923fa18641a991ed0c2e031c06a8279052a0a446b18da919da01948fc84af01be48447015213882a1002908c401082a31aa8f9d1f32346346a907c61906a54836320868aa41713ec2b552098c2e02fc06280d3034e067c7098ced1a3612bc8f88e030802215420a8180a40f1a2c05c86410cc9481630c834aa3fb47f4901cd1b1b82480630c91ff86c60d2a8fec18919d947ee0ed8216a3f30aa48fbc0b923eb1a6436e865ca3e7185c07282a90d321a7c319863d0cba19f405c91ed1c26136426f81bb19da47c60b5816d02de328463591ef80a6028a8f6c617085a10a48f5cdf51652380a8f4c619019603341a951e78c3202fc8f2c0c106a5478e2fc862aa3c3082459051df888213721a6c5f30c110d2e1a680d1069540862f683ab09113fa68118fe90a5e40828eec5e906261842307c5e90946183a8edc1b109c947660af8174a3af17cc31651d58bd218420f3c1e70069474e2fd862ca3a306dc1ae51cf83660d728e6c0f506e10c9e2f4860e858f186419342b9858e0ae406b51cb805e00c428451c98bb6173430f51c78bf60cc418341e583ca0ca2594c08508760e1c2024b218bde0c341794b1b96362c7658e85530ab22c8a58ecb290aaa2c8258dcb1d1636155c58c51c58556470e34191c18dba1a62194c619065146fe06180d3039946f635c91bb8daa19aa8dcc2d905e546de06480cf0069079e0f281e70bcd46d6178812aa367111406b51b181de46be0ce81cca35b12a48d191a483a7041409641cf83a602fc0e74615894a18528d5c5e90c2946a630c8aaca34f0a4c2d251a5986212bc61b44d78bde082429243fd810a0e041fe44d389ae034c26951a3834213c421b84d887fb104421983fc83ff08440ff8034a34317dc24d860aa33f0fac259519d8afa187a8cdc44b08ba035a8cccb7f092a2cda8cbc5f70c154656235846d0069464e30585bf05cd16262c385890171464615185b0a31f0b54196831ea1b745a48ad853921b5) (ReplayFast.packedGroup 6 0x310a930c17302de31c263acc7519aa05c462249319262492c14c82150bb6174c90780d30b4e489e1ea854c926324c49258299243618dc14c827d042a01942ed85d3241e034c0d385a70b4616a42a692370776489c8fb91ff085235f2929c06b034604fa913c29904fa019491384250b4e168c29385a9238a49ba498d24b05321864498524b853a02ca923c2cf05cd48f636e868e98af315c9588c4ea457185c5949223829a33128ffc6171aee2ca46ba4d3d8c2e10048f384070072024a690c6db0d0d315e12f825b1a412f7636d864a925f159c6ab46418c2e10ac217863b9aae2ca46aa463380c602e4923813c816702cc00486331aae47cc93092650c2e2ca46aa842f196218641a58355255e350c69a92a683171a6415740b3a4ca47cc93082810c32185c03280b324960d2c95680c701aa062c594840506e618ec6628cb3085e14e4937868b0c821aec1df463b8c2e2ca41aa8d6b1b62337c21781911a6a484c62b418b816618cc6da40b380ca062c319926523e6498414080090c36176c2e980b3047216e42a4863b1bfe16ac2978d7724da4a3231dc2390c2e2ca4952863b125e484c911463b8c2e2ca4952863b05022f742d59285049236025eec06517ee49b42c88c1b1aea32cc0a6814919ea31fc940819f24360d8c62780c124d502ce0c5863324c200248f9861b0bb6174c2dc8549016634f42d5852f04e23484936892e8167176c2e5861b0a3e08fc91591ff04e202cc2d585831b02096449740b3810a02cc12c825f1aea313c6c0853901ce01345ee80a70a22105c6b851ff8c364aac8ff8271125d48ae30b8b291bfe16ac2978bdd0a220f446ec51ff84b235da6f8c0f509e6074231dc0e301be484c602418b8c320d2c0c58633001247cc30b85db0ba635dc59485510c76350a5f7c0d306a518ee30b8b291aea0bfe29c8b8e831718cc0c58db524ca062c92592ad01aa0d548f992610c2e2ca490991a3247a0bfc8f38ded086234d217fc42f1a6a315a0c5c07f0c664994930800923e6186c30b85db0ba60d8c2dc854917de4ae495b863b031637fc07282ff165210bc6f851e78c2e02145948401082a31725f7c6171aae357c59485ab1aaa14b45f7463781ca038c6084633a4c200248f991ff256a18dc2b3863301ca48141b1863a8c6747cc31b8567257a4ad48ff842b01024984140800905fe062c0c886330c760d8c30d85db0ba616e42a491e705462fbc2978ceaa3cf2bc4924858b15f918ce0ed861904a21a3c319869924560aa231dc61b0bb6174c2dc8549256e346217fc0650502186491380b904b2197433086330c761a64343926f23f60bfc1a58355061a0abc2c582e7137918de95e92b523fe01948f9842b0102498414092bf258618dc67a818b0172198431d8687029a306c11c8d811a4214bc0eb82188c6f47cc9309265085647fc95a92bd257e4b0c92980650502067c90d8363018203540e5816b0102185c8f38cdb0172197c31b867102ca12bc26e8d7ca587036407280e301be33d460d8c4f033e0d8c0268083014e4b0622881d0a57f4ad48ff806523e610ac040926524c20a0430d825704e208e46c08c1b0b56038c8f391f6a57b47fc8f9926524c20024659856725714aee348924d05554ae630d85db0ba616e42a48cd1256f16ac2978beea56b492c8f986171ad6159c66f91a31b764ace2578b70a563096462451ff801247fc6a552af832233628ffc0090c324abc8ff8cf2a55f47cc004926124ca350c65880630856020414080e50316357c2d591f704b2347411c814d18314ab630c925aa557355c29c8de88cab1b7c32a51f7a3ee0aaa954c52d1abd4a9e9098c4aa54b14e42978df0a547185c66c8ce70a724a865948ce4a53f03b494ec05501454a6e03f806503b649bc128868525331b7c34852978a922ec2922d2450d0d4a560e38370a52701949375291888224fa936c61924da2fba947c585176d4a366ab8c3124de038c8e2492f925e24d42c280b2a51706240b780b901264a2632e86dd0ca54a1e041804d01454a1630c8aa70b0a2a82941c04d009e060a940c039247601cc10c8647002618cc35983bea42710cc909527f885610bc6f446458d7a02e43228666a4771a0c34586330c82191c35d923aa4fb18ec93dc661017149e605c865d0cc218cc31d86470d6e48ee91d8072a4ef02e41df866124eb1b6c35b52738346483a938c68b0d961aea900cd15240236ea937c1db043149960d1926380d60512909c0830c2e484a930d26524c2307c070926319f149ae0bd81caa4c300248f9926124ca03646c4804d1a8e359c041861b0bb6174c2e582390a923694692851f04e214bc93580a6a4db0924551526b883a10546c88d990a22159c5ed524b8c32492a934c379078949968f9925f0012351c145806524ca061c66e807d0172198431d86871b4a14bc10c81db1acd49960048d4723e649946b3920f01aa076c145806524d2337492f828b00ca1a1c31d86610172065449f8da0a4cb01f466e52638c32498c1a55261a3e6497c0048d470516019430c8c5300f6359c932926b24c202e41a980d50c2e33740ca84dd1b4149ae0ed828b00ca198431d868724d30864933c52f1b49499630c834b18a6037467c926386c63622930c07b030e067c05c80dd19f1497e30b842b085e36645948d94a4bb035c0148140a46b)) (q (ReplayFast.packedGroup 6 0x1f40c380610cca02e40718358a6734c7407f818700c24cdc3368216a66f0a0c6b6466d8d161b2c336813ca66b373c9568d14a6574cac9925333830e034c06886172666087434586cb0cca02e41f685911bf6384c594928ca667034c06885270b1e169c7095331863635f298dc13700e2068498d8ccaa65f095c127531b8c2e4c6a996cce903423352995c301265524a636d8928a6574ca41978a16a65318644e45325829a034430c8cd919e64ab46a693251a860c6c4e4833115054bce30b861925e60cb41988a8ea64b4c946a153278c2e18644ef8add06722952992c14d19e603449568d4d19b2186418d8a5301a2053467992ad1a9a0a1406993251ac6168c2d481a11ab618ec0de93271a8e0d9c6a5532799b201f40c380bf018a0184071924104ae096c12c8c4b253a3472992c14d19e606846ad80d1255a353466c86190c4e350c18d8a82a36b01648da532386360cf2990cbdd0d394c7e18d8d42a63b076c6b6531b89da134a98cc41d01494c5e29385a6a62b169c6d453138a864c4697e8de8a61f484c6bb530da586359a985c28504f63632984c0d301a2109c2158ded1c264c1e2a185a6a60b384c981c5671bf518ee30b863aa6030a346c252ff86ae0aba97ec45308014bee1b983bea43b034c06880cb018a185c6e48b29080a48746e352f986e60ef26e0cd410456370290ec03306e6487411352f7a3f632ca97ac43123d94916922821ca5e7185c30c8a23065e272a978cd0d16523422977c0b90682198c36a86a6a5db4b0c66952eb8c2e10a42168cc716523312974cd8d060232da31ec015017218f431a52e78cca093c34bc6cb0d2d4b9608292e4a5c74b8c67652e580d606940a052e386363612970c4051b314b7e08292528d7b1aac35e5289a51202e296ec65f017134466b3831b1b19332e6888ccaa5b728f419c8bf6a5b30c6c0b152d797ba195a96ac31b049d2c665d583eb16314b4e03f824e8b3316642ed85d3086a151a968c32f06b5196e34b86cb0cb54b3e04180eb04ce4a7231fc697002a1b2c31f52cd999a189c66952c98daa198a688cd11195205646054d1182a2053c6084ccb999634440a68c34a58716d42d152bf88ca4af624c847ca4e7199405c51c1828e0ba2554c2cf05d1239e4738dd6926f10146e448e78b56374a3c1c22b1b550ac61aa86190561091e49b861919c2091c1aa82b18f064b0c8d44247848e24dc67088e70562337413f861b12b20da466d9237155209c466c823903b6303412880e30d1f1a3c8e082a892b318644ac4aa999c2186c47382710456337a473c61911ce237a54cd2c92351279e03291fb19b525663c18a5c926f0ac4123893119b924a634382168563091c4ac8a9905621e0c15d88e792760ce446947838f060cb419c8afc8f07291c19789e685632aa414e8dd306b6176c2e582350c36147c494822f0ba6239c57482bd05622be42a9878315e124a615d8313058624dc494855912712aa654c8aa9057624ec93988d295532a6455489e715fa49ce19c8daa95532a646d5832f065a291a54cc6192352237c15e82bb056229744ac92bf0c322aa48d485cb0bb6174c30d822f046a147c4e98a990662374c2a98aa10f0715242a684430b45091e123878312b3337c90a8cd5256a08ec93992bc848f1e0c12391a90b96177c2ed861b0c32338466f823519ae147c54c81f112b22c8496452cb86620d6a964ca5d25870cc44e952bf93a60cc46d5478399be33743c18cd704b2336a3c3c1c706d91e0e12392c319c2337495f822b047230340718cd901aa338466e827f0c321e1c3c191a919b60a6c0ed92c784aa1a4c34886db0dbe1a1c34d91fb24de0cc429392c5855e16a42ce52bf84fe186412387870f0646a466d8259257e335c606822b01c6336467581db04aa1a4c34886db0dbe1a1c34d91fb24de0cc4293852f055e33b42d4859ea5874ad466d8cdf243649cc95f8cd5257b32940a68c0ca57336ac115822f1a5609646c649bda3ce3722422cdc90856375a123d2bd19b6095c1238845148e0cbc4de8cdf257e08ac11a8c0d19b2337403080e323f6096c3458c430d96020c02a864f01da029c20e8ce318e300fc03949bd99ae337c2e585db0c36147c4f38a3303e24ae2422c32b04ae172c2ed861b06720cb4423884515fa4b0c66f822b046a0c3466c8cdd06da26f4180825b194a310c0ce813f01d2015463c802f014e31c410981190a3a0ed45b152c38b96177c2ed861b19ae2c844de81f10a3e2f9a95ec32106460b5416792bd181a337c95fc23b0472337412c8cd6a57b338430c92b5257a0d3c0d1819f194a053466a52bd99be4ae6186894aa56b0a64958c29101654abe16a8339064131e60748c78a54b336c2b38ce6a4b711942e351a5a34a3032498c93124b54a362ed85d3250315342d3526b8872035a930c27b04fa350a92dc29d01660a6430c920524b60dc2498c29d126202cc14c921b24e6483c0698187034e169c2d192370b52498411985430c6e4a046598c0b1952333413d806124d647da940c63700c64a0467a8d151a1209ec21691f6a503018c936827b23ee49ac0a68c36a4db053460d526b885a10a4616922b1bd1498630b85db0ba632c46a18cf31ab61534031827b01ca2ca48fb84291aad18ee21684290c7547be073928698eb02fc06291ee987f31d49308c3f02da) (ReplayFast.packedGroup 6 0xc0c2d385270b460d040ce818700c2185c03e933f268a4d1c3598429085a4bc29a3c0e30b6a33e29a2c1db19e94cfe03e931d266a034c06883030b4e149c2d1818700c2185c2ed85d301c215341dd8b29267e003c0ed91ff085212bc05c865f0cc2198c36f86db0daa19c434386c902d2059410e8339268306c4266533f8b521acc10c84290d061b742da869925fe366299dc0b906ae47d68fa82aea63b4cd406980d10606169c2938341033a068c2c4818700c23384680931d1b9e01f407086b32673185c214842d1b924cde5948dc6a66b0d040d1933505124cda99ac341034635341428d4286070d040d183031a6b34d4145828d1a9934d66b182891bad0c0e69a8341033a068c2c483031ac6346c6eb8e131b0a33b403e818700c247b405c865f0dbe1a4433880d3017e031430b831b03b6093c12b91f102c6059c00084af1c061004203928b2667484c63543039a6a0d040d185890c2e0c0c6ad8dcf19d235f418d9333085610bc92bd2571bf54cce6be81db19d201f40c380d3018a018430b80b90cbe198436f86db0d221adc12a85671bf62ca42028ded06e64baa994c35715b94c962578d98860710c469a818701a6031403086170606091c91b8cdb254a02e42b38b29080a19849518ce506e61b6c98dc6b7077d34f605c865d0dba191c0394303868206741818cf5086234d40c3806100fa02e433086db0d6e0c0c69e86630daa1b241a081a3263635b43139325095e35da992c187099a13846ba8d7b87a635ea98dc4311a6a061c030807d0172198436d86b7060634f433186d50d920d040d185db0ba60eec2a892ed1a9a355c97bc627095e133a976c5391aa3185c6b68d770c4e12bc5db4d3d81a60314030861707c610141b98d4325d647fa181c4311a6a061c030807d0172198c36a86a70cc21b6c34386b70cbe1b7c35f865d0dba194c1a0819d0346034c062861706062ca42008405080e0dcc1c0921325da354497b8c5d02de34f26a8c07d1aa2312c01f816f01254bde03092ef8a7249ba976c06119e63424975c539077d0c0e03e8431030e185c30c83031b9212bc956c56715122ef41fb831d19a3188466843038c2e1864313831b151e0d0c55684af095a15946ab830324570bec2e3468b8c2e18643458d00a40f159c5444d35868206740d185890c2e186407080db19aa340468a8d1b188a484c67a868b9a1a0c6c2b384af15110d061a0868b19651ace90382188d170d042c48ccd25d632c469a8ca500fa061c06980d100c20a0c3598cd30b4e168c29382190d161b2c33280b901c616d465b46b3868232c41418589199a4bac652807d030e034403086170c321acc66384af0ace2ef454486210c4e0c7465e92ad1952038405c865f0dbe1afc1fb8cd186f60df42e346b39a6a329403e818701a603140308617165210042028cc5080e00c400f8373070214e4660803f077e1acc35a86b70dba1b7c36d86ad0c6a19841cc8015017211d407e80e101b631bc6548c4102f604b22c4c341034a32c40d38cbd034232a406980d10b120d5c15892f3196e4bb469a8ca500fa0a24070818700c2334434586cb0cca02e41f6842f2456331a668c289043214bc6684589868206946588d35194a01f40d38cbd0512068465480e1030e034c06880610c2e162410c85270b4e334c29c8cc51652331c21580b90cbe1b7c3488cb30636159c12a4d3583b632ca2c4c061068206940d38cbd194a32c40d08ca901c234d403e8289030e034c068868b0d061b2c36e86650d324bbc974836d055e25642d485890b46334a977c1a50682068465480e1194a01f465881a7197a0a240c380610d161b2c33280b90d0e1b6c352869301a6034465981db06360cfc12a859125d934d6144818725ee1a1c36d86a5067a0d6618d8cb28683053499283591a6a4bbc1a04863830e19b21a0c30106820cac09b931b0352218c994532d8c2e10ac21792f0a6530cac30c81a91b7636841b3933113894bbe0a6932506b234d4180834100c2038c977931b00fa0a2430b86191afa0c6c4e589d92666274a977c06105120c0407189e7068201f40c3932925c6189c21892ee93cf034c06885a70b46149c2d4934104390d06144818701a6034499689e70d061a1c36e86db0d321a941a0862719da168c2d4932b19ba038c157532b81a603449614863a6520c6c6b38d6b06ce4c9c4f5815f0986218c0df89e09a6b4cac670814d1a024c9498e813701a24cf499a835900c24ce46d58d352676375c99f92e901c64d0a99fc0d301a2168c2d386170bb6174c30c854d165237242578a5515b20af447282491ad94cee670931d00c2185c145933b04321a2c36586bb267e37242578ad9253b159c6b64d3599c201f498e8187017e031403081bd06ce4ba4071827d2686375c21891f904ae35b469a825918b24a74695534384fa034c06885a70b46149c2d482192683470c157532b81a205341ac9325255a4814995828319e94cae06980d100c233f41b08cf901c64cac68d85a70b46149c2d482af0d3a1b6c343926f19e94cae2c080b286b30534068932b267a0d6467092ad19a94cf60d081a71a010d66068814d26564cd41aa9325240a4cdc98e8061267a086434586cb0d764cfc6e4842906b14cfe06980c50c2e2ca42028dc706e610b41e2533d81a6034429385a71bae4cee2978dd286b3))) (q (q (ReplayFast.packedGroup 6 0xfc1cc809308ea04b461f4a5f850a24dc91b806115fe06946748ddf14be319257fc285126e48dc030814d198231046528a5f807e4a2a49bc8d9085e10b4473ce130342069490b8d1a91b34cac0034669880a35da325d33d1b9e067c68a4645a40636ea158d2031975001e00382b11b1a067c0d1925919f10ac6181800701a6034406286170562497c6d485a3260e365421392fd1b310ac618180071ace0a1466e831b246e061c06980d100c2185c30c80b90cbe1b7c34882b11b2a2ca46cc93071b5207862b38aad1512077e12a8623096207840ef85c687df0a1418d8011002605a41f78254856348dc0038d67050a061c03080b90cc21b6c35b80d3018a185c6d282b1077e0dcc1bc92e08563034c06885270a5a4c52156c6271505001e1819237030e034c06880070b4e168c29385430b520ac413f82ad033a0684322837b246e09fc0c380610172197c36f867101a633946f68d75198a0c6c07f816923ee12bc12d91e71bd1191606980c50c2e19146f684292621191606980c50c2e10b421392fd1bf50ab6158827f01a6034400385a30606169c2a18527055a48dc0c380c50c2e34241bd842725fa34321bdc06124f10ac6003830301a603442d385430a4e0ab491b818700c24cf41bd8cf51a12345413d82b086f70ab499e80070606034c06885a70a86149c91b818700c2067c8fa8dc71b9e0ac621686450785001e1568303246e061c0308617001247d41bd82b1060600248fa82ad246e061c03086190cd20df405c80070cc2335467a836d0db60c6c5318a5d0d6e159c46c437d8856192a003c1a1055a0c0c00491f5056219a491b818700c202e432e86dd0d32001c3138d7d1b7608ac1be8d38800f0c0c91b800923ea061c03080b90cc61b54353819d05620cfc0038cb306363292003c303246e00248fa818700c202e433186d50d4e0ac419f865d0dba1a640ce82ad0cd2186c0038d6b045609c41548c57029231e463f4007a46e061c18d82470492001a334c303246e061c0308d1b1b0a068470991ed0172197436e86991b820df612c82a885630c0c00491f5055a48dc0c380d3018a018430b837d056233b468d92e3033a06846698e1301fe47b405c865f0cc21b7c36d86710d6e05a42578e031652101497c8df48563018418182ad001247d41be9237030e034c0628617056219a42b3864b0172198436d86b711b2215c6738b29080a4be467248d98c96034c06280610c2e189c2c788d903423434594840525f6342246cc0d3018a018430b8dfb1652101497d8dec8c97185c99684310c95215e18d83058c322a0a17ec30505fa171a334d237030e186467a8cdb24aa06740d080b9196635f433080ff0c4e1b6c334813d065a2a0a325c42f0342495a310cb291bf50df691b81870c2e0dee99e8d0119c2375c6b68dcf033a4ce465e80b901fe197c36f86710d7e16342b384af07ee0dec5de816906fa188418e85c68b1b061c99c80b90cc21b6c35b921c8b0f35b491b80d3018a018430b803d03b2005412883730ace24da156c30301a6034415685a30012192c2c3835711cd161e156830301a603442d1800903560db4325885723ea48dc0c380610c2e186c30c858d0b0e33b46c292e30f06295452e827323f20fb49098e028b0f48dc0c380610b0d163691b818700c2375c2c3d1f90b0e163457e485781a603442d188e70546256415180d301a2168c181861910ae298c2c28d8504b2370242bc0d301a2168c97182492465192e0d5830301a6034415685a300120db430c885711b22bfc52f8af9049236146b686270c9526f60d2834091b30d5c95c8d6c90af0c0c06980d1055a168c00491f503560db40c380610c3626f41ab88d919c2021c0b7818104e6215a4ded2370c32490457f8a5f15f216449718dd691b3034c1ab8dd711b210ac21789bc91b348dc0c3806123ed0ab630d82ad0b711a6e93f8df5084e380a2c4cdcf034a32f2156c589055a1a6c12c88d8a63b197405c48d9860623640d28d39045636ea936d2131b9123660a68cad045632ea34dc5890c9701c46be81a524da32ca156c61b0606034c06885a70a8616242d49237030e018446c827324260ab46be8d751aee069c21391f523ed0ab630d830311b209cc90980d301a2169c2a185890b5248dc0c3806104f6192c0d392f1055a0d5c6728ce7084e4902325c30301a603442d38543246e061c0308ded1bf6109c8fb42ad84f616242d4923700c24bc41ab831b055a1a7434d86db0dbe192c348824f2627000c03948d98b1206ac30c893106da4bc41ab88c991b223ac19c88c8a5e3373c0d29205829a32f23c1c357063623622c4c30301a6034406286170b1210c4214842d23da4c4c2d345898b520c0c91b818700c216248fa80b90c76197436e869925fe1e0a8fad30b04fe35b231dc0b923ee197436e869925fe35b412c8d2a8b1348dc0c38061240a0d542c4827b23ea02e22c4c1a3068305346594303830e034c06880610b120d040d1819d0606168c2d4933525e233646798d4d1ab618ec03e80e10172197436e8699263a4bfc6a3531d81a603449618302a5e30c0c1a0819d0b12018498e92f11a2a03849958da106ae4d0c0ed8d7ca5e34cd406980d10606169c2938341033a061c03092f119aa0384928933fa46e336c0ed86b2a4a3185c214842d24a14bc699a80d301a2) (ReplayFast.packedGroup 6 0x197c36f86710d220d04594930706fa1ab40b1800f01fe095491c8cd28d5b161c1be81a709820c6c9788d0086fb26f467a4341998a35d46e380ff25b105762c381a5068223640ae825386fa346a0aec0ad0d5a001c91b80d3017e01840b7815d0856479c660415d82de02dc0ae815f0c320ac48f88c6b07da0f9412b826714d2094c6a0922f0d261b6c31c46ada3fe10ac6c243418b0e06940d3893706820fce63f92588683161c0d2893702be05ac0568007246e061c05f80c500c2185c05c865f0dbe19c434886bf0682078459486ad1a364cf468683ef0ace0fcc1298407011e095c0548c448d5b057c0b581a5000e48dc0b6816f029a31bc62092cf0d5907860b58d0902da05bc6488c5d259e31d40f08d30926f02b418180d301a24c1c49b45878b0e47ac666814d1a2947ae2c38617095e32945948d0d198305346634ca5815a24de9118d088b0f0c0c00380ad0b1a056c91b818700c2068c0d4831b050a02e42c3865f0dbe19c40b18001246e061c325c0611a79163606980d10c2e4b0c97a8ded261218822c3c16b015a056c0d181a9050a0c6c91b818700c2185c05c865f0cc61b7c36a86910d4e23642c38ded1c263454594816d02de37ec64d8c650ace31d412b82528b0f06a4142831b0c2e12bc1588627067e06bc6848b290d150ac630b91ea8353185c6e38dcf165212bc6e4415ba3fe12bc6be40ada46e061c03088d9126e02b46768cdb194a0a1c05c40ad815a236430b86190562056c2c68a890352069c6b68dd70b0e16262b38dc88353185c158815b0c3216345448a8f0b1223641dd85db0ba606a48f9858f0a8e2a1a2c6c589015a16340d39205267916361588589126e236491b818700c2163491a80b88b1b1634158c0ad11b2185c0d5819f0c9635b46eb85871b92159c959415b82b61624056893711b248dc0c3806119820ac405c92790c2e06a490b91f2856316240568007246e061c32f86df0ce2059407f82b1197933062c480ad126e236491b818700c2330405c923524f3069c92ccd6d050e375a91ac1a923e60a1c1a0c34119e93306056858d0982069c978933c8b1b162400381a9240633f40a6858901a6031430b8ccd095e331c2028aff070233022c4c0ad126e236491b818700c204dc0d185891ada375c14380b90cbe1b7c35f8587246a37222c3d237126e061c03080ad11b2375c6b682870172034c0628617080a2bfc1c08dc482b702b446c8303246e018430b815f02b6161c0d5819f0c9635b46eb828716e2159c2c6521796e2164c5bb45878b0e068c0039203197733f40a68cba8b0f05ac056893711b2001c91b818700c235b46eb8d01050e05b40b780b91916316432f92cf18ea1b7c69582570c6a1a442c351eda46e185c30c91ed151e05a407f92cca3db4b8c18d8d7d195b189c2674ca591b2034c062861724aa101457f838119c53126203840091cf159417e46ad996631046568c7503c3076499740ada46e24dc0c3806111b231fc05c86630daa1b243569255015a32946c240ad91b21ab492a9237126e061c0308c7f0172197c36f86910636078412782570159078646c9237126e061c0308c7f0172197436e8647262502b60f088d90d5a495418d8303246e24dc0c3806111b231fc05c865f0dbe19c432e86dd0c8e001c05f822900e6000401c803d02c633bc0568c4890af018442b41e191b21ab492a831b246e24dc0c3806118fe02e433086db0d6e197c36f86bf0d2219c405f80c5033a06840f088e71bbe33347098dfb06ee03fc2b3816304a60fcc0b58257080e023c0548c6491cf018418286271bca380c1bb83bc83c306840ce88d90d5a495418d9237126e061c0308c7f0172197c36f86710c6a078401b805b00ba015c47383050c4e380c6698d4106f203fc0ec801491cf333464d8c6501fe05c40b141e1834223643569255063648dc49b818700c231fc05c865f0dbe1a440f081d504aa496498241e18342236435692550636078491b8937030e018463f80b90cbe1b7c33880cb018a00d407c816911ce0c1425786271c05239e46c86ad24aa0c6c0c39237126e018463f80b90cbe1b7c33880cb03c2031401a80f902c605ac90b86bf0d22239c6fd8c6506f249e20f0c8d90d5a495491b8937030e018463f80b90cbe1b7c34886710776176c30c85dd003e0dcc1c891ed0636496447381e1033a06846668dfb01fe159c0b481df83be2ab20f0c31b246e061c03080b90cbe1b7c34886170c3249fc0d281e11bf549fe18d9237030e018405c865f0dbe1a4430b861924fe0784663527f863648dc0c380610172197c36f86bf0d2219c407f816302d6485c0a68c451a1a49e62b38253011e0fca92cc31b0c2e186418286271c0612bc53c5255848e4a94676523398c231ac257921d8ace0fda90bc0bf018a4c628f6c6ad246e24dc0c3806111b231fc05c86630daa1b246c28cdb194b35dc8f68cf5137a32928f6c1870342329697b8d7c98ff0a1498046ad926e236491b818701a603140308617080210142089213080e1ab46c28d71051a215e57f80b88d5b0dcc00f8031126e236491b818700c20a1405c86ad15fe3794671862710ad2bfe32e86dd0c8e018463846ada46e24dc0c38061050a02e432e86dd0c8e1ab40d08a5f98e2377a356d237126e061c03082850172197436e86ad0ca6060452f8d05188a)) (q (ReplayFast.packedGroup 6 0x36346a686691ba514ae0f08297052609e406a80c7095a12bc0ca802100fa185c2958b290802484c20283730a661a8422980610b3a149c3458d550c7e3652345c061085a49f434546a181c6036c629468b80c24c6a299c4af032a01f4030863923fe036c01c842d1a7914ae14b829304f201846bb8d991aae038c0ed8dff0cd237a41e68dd9007e01cc32386dd0d0649bc10b85330a5648aa334c0e3085a14d41bd463f83b618642ce852704321acc34384c90db62ac434986a5049e0a8c19f41e1895e065403e800700c218640f084390b46169c2d485b50a4e16346e48d771b320d3c071827b06aa0abc34e86a10db61b2c343866524de02e46ab842d260e37a22c6c6170b1907862578021000e185c21c85a30b4e149c0f085890b1b021420280270559162600384390b4616d42c3858901ae01b4037928c8b13366430d86190b110786257819500fa47fc31c81e1085a036c13f837a8b13020c630827304b61c1a2c3cd991aee0cac30d861901ea03b4686836d18c209cc181c25b0f050ab630b8085055a1002010c02106060a649988dce8607001c30c933102c30d4c6e7402182be058403e806100420c0c13c82930532199c6b693391b1a036c01c825b25120242181c439000e185c2d18303010a10042028459060b009c06b4303804212bc0038619015b0d4c6e44021895e185c18d80ad0042009c0678668855b116406b40ad863602b40ad415d8a4e1aca056c31b095e057c0b0807d000e018430b842d015a03d421c8d770c72021420080db0072035c203809304f24a22056c42d095e01f40308617087235dc67a8639010a10040708039080e4a2c13c827f2619001e06880d3000e038c06d80ad19ba310c90992c324a902b615686190c2e29e418280d101a60c0c00380e302ba0d0415680db23ce02b40cf8617063616246eb430581a2034c181800701c605741a082ad015a06840cf83048683168c98385b51b290ab600380db01a605748f380ad0342067c07180d10c3206a40ad831b0682161c2c682ad1bf516360ae80ad0342001c06d819d0c7e12bc6f683d302a2381a1a0c31d0b45057605681a1033e001c06d86170c320d040ae83050b1a185c6eb8c59242616262c48b70860b185c6b68d7d1b0a189c5bb415d868202b40d0819f000e036c07186390cce0c6c182868b095e05746d04305a6660c14356d21318c91a2e7018dfb060b189c182415d8606001c06d80ad034218e40cf86670636067431f80ff068202bc91b8379095e384c2b3815d045234e2333cdcf18b212bc936463f937a484c62046399afa313c257930e868302b40cf800701c6034c06886170c32168c1a085b51a2229e22c6c31b14f10d0600380e301a603442d180ad0342036c18ec5b518a63684909932483c316d46b340ad800e038c0708cf9015a480c67e40ad800e038406d8c452426343467a80ad1a36159c30b86191a02078418d8377151234141f4841d14d1078600380e101b631149098d0d060633d40568d1b0ace038c67c80af246e3404345831b1a2a069465480ff02ba08a4677415d80c200f40ec863f04a902b600380e101a603449a385a2800f0c0c06980d10c2e02b40038ce516524c1c92a4007815a001c1819237030e034c068806102ba07840ce819f03420d042c680b90cbe198c36f86d50ce21a4435f86c90c724c1c30b86391652199c1be8c9101fe05a418d831d1b9e37242b3921d19a22ef21beccd306fa375a333cd6d23fe35f497b8d848c7333146ba8dc706fb03fc18d816883c305740568303246e061c06980d100c2185c30c8667034e06941a088d903c21ab4594837d0c7219c436f865f017224dc422831b151e2a240a685911a3518e60b2816701fe0c6c65e41e191b2199c0d281a702ba02b41819237030e034c03086170c32322c0f088e7165224dc42280ff06362a3c54481690b2219cc68d82b10db605bc1f3863918d629949178dc091cf342434d816f23cd078664588d901a2034c18180ad0cce069c1a081a502ba001c91b8187017e018430b80b90cbe1b7c33886910d7e239c0f08b29192203fc0b4831b029a3402648ccbd198e0fbc90e41e19b8e0c6c0f04c8b86fa199e181866711b2034406980ad068247cc1438007240635aa333c8d90606001c056858d02ba48dc0c380610172199c90181a31975199e33186d50d92197c36f86bf0d2219c491b81870c2e199c0b381650022322c18d8dc71bae2ca490e8dc89917198c36a86c91ada35d467a8d7d1b0a189c26684e11af5199e0c380bf018a185c0b5866711ce32446e38d01165205b40b78dc9191631642b3805307ea101c0524c918c2e186418d81e1151e2a245948c6f8c4e4c0a473cd1b1bae47c418d825702d2003c12746679ada33d46be8d850c4e4d02129c667017105760568007060648dc0c380d301a2018430b815d033a067c0d081a90682056c2c680b90cbe198c36f86d50d221a9c46c82531652161c4de831b03be37ec25686272352239c1a141df863618642b381de937b33342578cc68b0f384c25782b084a708bc6d8415d815a0c0c06980d10c2e161c0d381a5068205743568b29260e24dc0a68252926f334c2158cc68d5b0694652434186820a141438dc7260e375a1a0cd6d1aea4c1c63f415d82ba161c0d281a7015a0c0c91b818701a6034403086170172) (q (ReplayFast.packedGroup 6 0x35f2684c19300fa018405c865f0dbe19c400486170c32384c6c2843314ca0c6c5448a8f02d215a431281030202171a668c6b5199b1b7c35f4401810a10021bec14106f9330603080b90cba1b74323807300061aca65ec0091977185c30c8ded1bea189c547831b1ae932962998d628a570a642954c8b8c2e322a648c5db0ba609e494040058172197433086dd0db6191c35b80050779322e8d18d0098ff18640c483531a01312630b91a29883185c57fc08508092ac68f480d6954718649428aa295430c04534c56713a5297e036828f01ad24a630b91a319f11e3e30b91a319e91a4e2ed85d30d251e1614b93068eff0cac30b86191b2a468c684836d0d5b0d5c52e46a58d4a13720aec06102b900860c9807d00411a9622084451be9001600280728d270a4c9404667810a185c21e800709b2199622884008c8b001c49f4009801218fe003858d8c2e161e21b84dc895b35d4143c4271aed077e13f82891a8d02b630b8007015902be30b80ad888a1372010c0ff060218ca004c617004202b40578b291bda077c256833f1b9e00240c492008013384c0048287085e01f403081db0a721aca19fc4ad00fa064c18d833e895b036c356433f9c260a1c30b8b291bda10bc04280610172197436e8653067e3684909843303c2319219fc6171652384c6f6842f050e018405c86610db61a1c2568e13050e37b400380610bb6174c30c8d5b0aa2076c29c821f0efe0c040a28ccc83bf02b46be40af804202b4709807d000e176c2e986191bf6077c06c80e101c6036c68a8da118ca48540418dcf1afa159c18d8785015e0a3c06b84351bda151c70882558a5a2a82057cd7d015e384c6ad81db04aa1a4c36d8687067e14bc708433f815e018493742fd9ab6384c2ed85d30c3237b42a8828d8a722a820efc0ad1bf6077c1468dce8013356c3228008851b008405680b3000e1864148863f069d077e01080ad1c2610ac03e806103260a3405c865f0dbe1a440ef8d7c8353158c2e340ad8042001c05682fd03520cfc2c380db0cce0a5418280088b0f0bf401080ad03520cfc2b28287010a4bd40ca807d00c2185c05c865d0dba194c2c680091b1a161c33341e184b607822c6c0ad035212b6003828f06090cfe0ca807d06361a9414784ad010a185c35280d5080a0dcc147828516524bd4030861b0c3202e42c686610cc6199431386db0daa1b2c35b86a70dae0cfc909827311c224a42cb878f05463652494c6190c362ab42c185b915611e3e03083be8d4b01b430b8085000e10cc200859988aa035a2c6d2f5050a018405c865d0dba194c6d480850c2e4ccc2c3c25b0866078662481e083530bf405680210b0e16340d480db0cce0a4425641a9804202b417e85870b1a021430b80d5080a0dcc13c92f5032a01f403080b90cc21b6c35b92b10042159403081a925d635322c6c0850c2e0354202837304f2174c59485db0aa24bd40ca807d00c21864195831b0536163405c80db23ce4ccc3138aa70a724a9a2c6c5d30bb6154430c858d0c4e2a9c5568583056e2ac22c6c6610db61adc97a8061077a37d22c3c0ad000e161c18284ac8b0f0bf4010858d0c2e02b459485870b324bd403e81950aca0a1c03080b90cc21b6c34392ef016635322ccc0b31b8d161e2c380ac860b021430b83048b1b008405682fd032a01f418d85990c4e186455685d30c2e2ca42ed8551154e160c5588007086616322ccc59901b64cca2cccd6303b60a1430b808525ea018405c865d0cbe1b7436f86470d22093c2c38da90686096c1c08c6b082e100a2c3c617010a001c182c43301ee0c1420245338a6a385a17ec0070c320bf429992111ad915968f98dd68a6700846c28d43051614ca256d2130d410d0e0308c711bc90bf6056802125ea065403e80610c2e0bf463f80b907fa2bfc6b842fd81b618e20f0c039012902b625780ad03c212bc6bb80ad04f203340108e03095a4bd40ca807d000e018430c831b0c4e2ab42b28587051e366407180b90cc61b54353834305fa16622c3c021095e380c3138d77063602b413c80cd032a001c6ab81db0b0e0c042ccc1451379161e030834312521a92056c021095e380c00386190b3202b46bb86190636189c3c8878f01ae03dc2c34599804212bc7018d77050e4bd40ca807d00c210d453480b901c2038c6868d99242a372418d862714be10d46f486190b3237fc2968aa694d300842578d77000e18640568a658cca1b2c36b8e03050e4bd418d8627086a37a47018a5f0b52165c2968dfe94bf186455685db0ba62ac42c18547154d058670185db0ba618640b041e1a56a37220b0c55125562a9a010c07d000e018430b802103c20584042843f080a35f41c08ddf007e484c63280db11ce09e414982971b42356c12d81db049e01cc49bcbdd0d25239e042843f0c2e101401382ad855a168a0b0c1e1004201f40308dfb0872058413c8293052e0a646d08d5b1b9e35f407181db0326239c6f6893707da4b1c8d4493780c202e432e86dd079a191c52f48e7884e1acc29a8e1082c310e40f08dfb004201f400386190b4616d46d08d7d02c209ec07185a70a4e018446c8ded260e356c0ed926f0d661a1c1f686db0d26095246cc0e3084e0dea0b0c19302c11a2e15791c323f518fe1b08dba8a57001c90741e180fa06540f0827905260a5c14c852b0352) (ReplayFast.packedGroup 6 0x197c36f867100da0024003861725e64c9c1b691a3028a47b21a1c66500fa01841588101053647d405c865f0dbe1a44338829706860df421c85a70f0a149c1bd8dc686fb0a5c036800900fa001c30b861906361de40b4800f049e096c21c88e70b4e035c2c4852701da1e1446c8c5c86870a5c21c85a70f0a149c1bd8d7485371994158800900fa018430b869b1a6a02e432e865f0cc21b7436f86db0d3219c434886bf0d0e0d0c14d837d1b8e15945948dc9243a0ddc1e68dc486fb00241f98d350cca01f430b861906362a240b4800f049e096c8f3837d125e358a1bec66500fa002418d816901f2186430b8777151e001c030926f0c7e0df214dc3430cca01f4030869b1a6a02e432e86dd0c8e0a6c638463f8c2e18642c7858b1a122a2214dc3430d360ac40808009000e185c14d8d851aea0fcc037863f19fa189c40380d701ea0db49948cf48687199403e80610d3634d405c86610db61a1c32f86df0d2219c432e86dd0c8e0ac41dd864506860c6c6a692ef0ac90d0e2e985db0aa2002403e86170c322a24547877902d2059c543800f01fa05ac2c7824f19420d0c12b825b00b631ac625c0ed014519166b68d4300121a6c332807d00c234d405c865d0dba1a641588c4b196e174c2ed83bb0aa2002430b86450a7231fc312464580fa0ac43228e130cd2385a625c69b0ba6176c1dd85510cca01f40308d350172197c36f86bf086e10cc6c292ed067d1a6e332810100fa0184648869b261602e432e86dd0c8e312c638cdc7079a31c46e24c4b80fa018405c865f0dbe1a4433884390562002430b861906362a3c3bc816902ce003c0b5824f04ae096c12c8c4b1917018405c86610db61a1c32e86dd0d3247ec0ae833125891a6e6b6866508720ac413f869a8ccb064c0c48c8b0cc93246648810126160ac4004807d00c2185c30c80b90cbe1b7c33886911b82353418d877902d2059c007816b049e095c12d82591897312c94f8d1c9b83198436d86870cba1b7434c843900c249bc29385350b3a16a415792f31ba532461dd82b1087232446b681930d350ac608082b1016614ac1584d95977e160c6bdc549176d0ac60808d8d03260ac46b34d3d86360c044e54d09865e0aba65bc5a925e60aba63fd28f176131263138539176d0ac603e806102024c2c05c865f0dbe19c400480070c2e1864688877702d203e407f82b08d3701f403080b90cc21b6c343865f0dbe19c432e86dd0d32191c0048d431ada330403985270002000c2ce8169042e16a419682ae8c4b185c5df8bb90b1e2eca1a0cd8d10ae36a2158c141196d040600480070c2e0a74158806d051e0404212862506821a6c2b280f701ae201c2c887fe8d374bd4004800719fa14de94885368c4b109414783bb060a35c434d410185620a3c0038101032631fc90a8c490cc90406158828f000e18641a9810105620a3c036829d0012001c1f98341195a342431287f8995b159407b83051a7a035a312c6170c3218923fcc6171b0a35b431380f7100e035a1f9c43708720fcc3fc8a6510ae33f2532c4351b8d215e30b86190636189c54747f9887210d46fa43f3886a35d2080c2b1051e001c30c83530201040e05c8ccd0cbd0406158828f001201f40038061020235c41f980b90cbe1b7c35f8103195a01f403082b1051e04046b883f3017201b400480070c2e18643fc862586361de41fec0f701ad040603e8061020210e41f980b907fa10dc6e743fd8cbe1b7c35f8439086e0cfa080c2b1051e002403e800700c210e41f980b90cbe1b7c35f8101020735b42b28305122a3722080c07d00c202e432f86df0ce2002430b86190ff20c6c5448a8f10ae05a431386251bca040c08083fd14ca15a42e34d3d8c423722684c009000e185c26e8cfd8c2e18646f68d7d1c262ca418d92071bf532b632f86df0d7e001c30b8c6f89ba0cfe004807d1c2635f419f8dfb122b0de490e47f98cc61b543648009195a3612332c193032a373a1a7c007052218641a78361242a33f21f7d24501710ace14191fa85630ac40038291241d0ac600480070c2e0ac407b83ef084a35c442282b3266d0fbe15880070c2e0fbc2c38dce87df0ac407b800900fa001c03086170c3206541f78d711a6a159405c865f0dbe1afc1598dc7165237249568d6c8c43185c94e87fe856715946a686170bb6174c30c83bb0a7215443fc87fb17622a1c5db80d70b0a2ecc6b682b3049224521f7c2b11a9a01f40308433086a10e46e48dc71a6a15941bc853924ed0ac600480070c2e0ac421284dd07dd14de30b8425000e136434d80850cc90fbe30b83ef25ea384c217842b0c4232ea1f7c4251ae10ac631f80090c2e18646848d710562356c6b18627263e2a3a158c19300fa01846848d711a6a02e433186d50d92002430b86190a6e0eec59482b107de0c6c5448c6f151d0fbe6be8193001232b2158c19300fa018405c865f0dbe1afc34886710012185c30c8d85056203dc18d81db07de0fc43bc8167049e101c047816b04ae02a463545378012185c2ed85d30c32154465d8d3d0cbe1b7c3388193001201f430b86191c26361418d8a8f02d22a1c3128103020214dc2e34d7185264b0a684c4391a6a342421a8cbc9a13002430b85db0ba60eec2a88d091ab6358c31392a9176d342600486170c32342469ec539150e2edc18d8d318c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x186429983f30ad22a2420285670602358a2b4c3bb0a66185c26e853687e711041f94537895e26f41808d5a8a670c6c30b86191396274c25785670d4a384a17ec00705fa14ae2998c2685fb174c1a085db0aa2056c92a92630c320c6c17e8d57198e380c955830113a10bf60ad834124aa163417e428d8c320c046628cd3080a0a3218cc0070c3230646058aa11879056e1a0925524c6185c6b68d771a8632cc6c2830103520eec8ef86171afa056c3138a228353361430b85db0ba618646ba85510a56274450e8a4114760c642588623035114ce11d8daa8957001c30b86191832302c61391a51a790fd615a80d6856f0adc06b42fd863618641fa8567155a189c17e43f58ba6176c2a88df51c2612bc1fa43f3886a0fcc6e48dfb1c060c6c313816087e70fcc6e78e130636159c17e43f38ba6176c2a884af07e60fd429b85670ac90fd630b86190636215c6528a86860b12bc6dd42ad895e0a1a0aec24f001e076c0b48d57095e356a004c0d506a5001e00492b50c32001c1a9800880230a441a94009801233841828009000e185c0ae83f5077e0ab4008861716520024672800900c2337491b8ced01c610bc05c86610db61adc21992f918810ab6036843f052e0ab21fac61702ba002400383f50023488400843f58c2e0574594800919ca0c140ae81df07ea0f8c004806119da337466c92a3085e038c660923b001608621fac61716520024030843f18820e046718cdd19ca336466d803f01c601cc32386dd0d060fd4937415d82ba1622202c53319a50bee6cc8d670ace36a20aec009087210140ae878519c90576182843903be0024003861719ce336426e800919b6076c12385690102337407180610c2e18640088ce924a21acc05c815d191619842ce86db0b521a1c8fb91fb049217f417d8a8f0956171a202c439060a002430b8cdd19ce09fc0408405052e169c29388d9031a00448d18cd4880b0c140048cdd000e185c26e800919b2020413f801119d219a467543bfa61647d46b34305801233841a083bf051e0c121dfc0090c2e0efc9508610877f1884003861709ba174c1a085db0776154469a86210012018430b80110c220f8c042840506e633b467492a3085e189c1df883b0d6e1b6c33080b901b6484c62143058012091c0038ced060a4a92310c0d5000e0c14308c3410b13002492a45338ace32ca295cd850a72350a1fac53519d50d3e90f8646868310e46b84011833633a2004c0070022036400483410d42020c059829908722ac21a0c009002203841a740098022038c070800907ea14ac299892906823682299c52b000e00241fa86170bb6174c299806d051e0c142c48565195a372421a8a650ace374c2a3852d176116260038009002214cc14783050a56036430b861906362a243bc8a5f086e162442b93028b13001c004801107ea036429986190c2e1de452f84350b96176c2e9861b045208bc28f8e170a8e18445428a870aaa2a32299c52b000e002400880db07ea036430b85db0ba614cc62c85650106484c6e48567177a1ff429b843501ae0adc5dc858b252d14de6a685650c2e176c2e985511b8e14e45d845338a56002400883f501c2185c30c831b151214cc1dd8b290a6e215c2b38cfd2346343229bc617000e004406c8619001214ac18d87790eee0fd4071853701ae0adc2d78a8a8a67186430b80090a560c6c1fa8a8f1512176c2e98551150e163c6b185331be914de30c8617151e2a242ed85d3086a0fcc2a88a870b1e3292295c01101c6359c003800900220fd407085db0ba636143c78d6d0a5601b41478d7d060a1fe421a83f31b02151c2968d508a5700446a180e10f1e0fd46c280070012036430b85db0ba614ac29b8cbb00de35f43138bbd100e035c15b8d948a6f185c2ed85d3077614e42a88d31176d14ae00483f50bb6174c21a8551197a14e430b8bb1176e1614226862487eb10e46b8801101c6001c06c86a10106186430b80091ace363418d877701ae0a5c6a389cb028a4ba21a1d2250d6904062a68a868023040400880b30a56004219fc0610d1502b61ab8a548023004421280070c2e02b499c84dd1b9d02b6056831b0c32002430b8a788537096c46e4287a5e64c9a056c011084a001c05692f5050e10bc215853705350ac61ab93268537185c92b4287800e185c70984d9234613b468d81591c19078692f8da8815b00440f091ff085202b46be41e1885a0a1c3338d7c8023040400880b30a5600461588101001201f400380610c2e19948fa80b90cbe1b7c33886910d7e0d0c14d81e1067e15946e38b291b9218842b3921d07ea0044009840702ca09440b5825704b6316407680a8867f0fcc8fa866500fa185c30c831b15121de40b48167001e03f40b5824f04ae096c12c91e70b12215c2b38cfd252237a20f0c29b0686199403e8061056204048fa80b90cbe1b7c35f865d0dba194c0048617067e159448a8dc9010a484c21981e118b10cfe14d83430cca01f403082b1020247d405c865f0dbe1afc34886710012001c30b861906361de40b481670022003c07e816b049e095c12d8259067e162442b8c6e8b1332846358d4100b2312a19fc6190c2e002418d8779151e01f4061843708660cfc91986270146328402c8d4086fb16ac5df429b853635b41a1866500fa0184158810123ea02e433186d50d92) (ReplayFast.packedGroup 6 0x176c2e9861b187a358c7098239095e16e42a4851f1c2e0d641808cd3033a0c621acca1d1442154c50d4319800e30f4034814484ab36a46d084af0c4e36a46a386170bb6174c9338d7a83c3096446e416182ba056c0ef861906da07840b08d571b323434032835701ca09546fd81a5198e0c041ac89c482c307840ad815d02c206941b681df0c320bec18c8cf319ea346c65483010ad10c66143819300fa0d5c072895907da101403180b90cc61b5435383190ace00846a143198326358c6c2830126450bee30c82fb1a222a620f0c15b03c20c6212ac00718623434701819300fa185c30c92f50c4e02e456e8a630cba057c36e8679037613841ef8df883530c6c0d441e182b6057430b81e10b0e056c1b6815d0c2e12ac1be83570992358c3208d5b095e1e6c12a437d8c2e186c68d8d15095e189c2dc837d1a3113261b684c9032601f4072806503be10ac05c86610db61adc1b6825507aa10ac0328ded06f24baa264ce13095e0ac2255c0070c2e30f460891a5186e0d5c3138adc83c30db430b8d4719f207846d4806504aa161c6d042fd80ca086212ac1df032601f430b84af0c4e2b740db81b5099a02e496486c8849f001c30c8c3d183630442b3831b0d5905760c9815b02ba034406985a70a4e093c6ab8d7705fa067412a8cc685fb35dc0ed80651b3234341ab80e52685093e0ae80d301a2169c0ad85db0ba6093c0ce81a105fa489c25542fd833a149c0ef8d431966019407f830110c60872127c15d01a603442d3815b0bb6174c1b68161034a093c18d9227000e186460c8c1f1822302c1ab83011389093e0d281df1ace350c67a8cb300ca0d5c072830113cd05860ad836d015a058418d85890c22356c257858c82c316246a1415d82b6077c0c9807d0c2e05846ab8d7700ca076c18d8319049e468c0038c310636355c0ef819302ba1b7c35182fd053710e4077829b03a10bf60038c3100d2064c1aa932306020514663415d800e30c4077807d0ce21a440ae8257250e31e40b582fd1929093e6bb8d990c2e186c30c827318c2096c06f88dd049e238434886df0cbe02e426491a31bf50c666bb831b1b320db4686835703510a6e2ed85d307aa116c29541a98c32294a0b0c15b0c2e176c2e9861b087218fc8d180f5099617740d480830536013418c864502c10c662ee831b01ea185c8d181df032601f430d8619095e356c03283190dbe197c34286a30cca02e429b8667054236ec31191fa8ccf0c6c07a861914ba0fac9608a4e8a6f01a430b91a303be064c1aa9323028a14da332c6172346109c1ea8dec863301f433886910632057214dc0f50c2e468c0ad81df000e306425591a503b60584143806b01060c6c0c9807d000e172c2ed861b027e00bc00d80f902d219d436a8695049e095c12c80a7182a1074186851d042506a618d815b03be064c03e86170c361864139829b0352096c06f88dd0e0a237c25783ed1ab602e40ed92e68537001c30b8619234a0a6c60245dd863603d430b91a3000e186c30c85dd183e368425781610ef208e41388d2511ba0974629804d014e31e41ed83df2042320c6c88d9d08f229ba265c0f50c2e468c21c81df0326001c2ed85d30c36306c6b38d431afa019421484af02c2132c041804d0c8b08e41ea82710a9a029c229859c8997001c60d8617234635f407a807d189e037c05c865d0cbe198c36e86df0daa194c33886c90c8a073426f84ca8c8b037c03e816b02ca08e40008c57012118fe21c815b0c2e18641b6863f1a86351c679831b06ae297452a83eb095e293c6ad845109b118fe21c861709ba1622311c33111c208e413846218cc602e22c4c06502b60db40ef819300fa186405683030b120c6c308858d095e34541ab80e514ba0fb405c865f0dbe19c4348815d04b234e411c8dba8b1b0db42e586170bb6186c30c816114aa0d5c1ed82390a463414677858d1a3118462e586170bb6186c30c8da1095e05841ed82391b22148c6928da50b1b14445424589810e0db46b38cf50c720ac2181c61b0c3209cc0c085890636163430884af1a2a0c0c63246118c2e186452a88dd06ae096c622458d8c2e186467c8c531b4205bc25788768b13185c6b38c4f19ea35f40b78357095e21fa056c0070c2e186460d8c1f1822469418d80ac8a5715342ce431984ae4a1c63c816b19360bf607e81628353186c13986170c32314c63284af11ba315c11c816186d20a1a0adc15b068249520adc1a902b6001c618823b1b69056e0ad834102c20f5418c428d8ace2a620adc34102c2056c0d283d5000e30f48d28c3710ae306a12ac30101fe0a2403281db0cda087a0b0c1610353001c29541618ba6056c06986930bb6154430c81a91aae380c955858901a61a4c70181a51bf6189c1ac81608353056c069869305fa16342e985db0aa218640d4828d1aaa350c6af831b0ace09522c6c5d30bb6154430c8d6319a637d41808e170a6a4b8c4e842fd82b6034c349819d034a0bf411d836b060a0a1a2c4ccc7060227441acc31b1aed0a361808359051906a630c81a90ad30c6c5344319800e306c18d83188a6703dc21a80d687e703dc1ddc43701ad0bf62e985db0aa2001c30b8c19187a30b48d28c49186d056e0039263068249540ad82fd0a56185c30c831b0776355c6638e030602276431391df1bf50eee18d83bb0c2e)) (q (ReplayFast.packedGroup 6 0x87e032821e843b019410e413d80c604f21f8c08107e1024e03d8092812f01ec04b43f781020fda32fc6db0d9d197636e931c8c271b7430946538d561b62322c6ab0da5190e35586b08c831b2c36b463f8d961b4231dc6d50d9118e636a86c68c6b1b5433e46238dbe188a318c6df0d5d189636f8680802b190c00a46238c6a0052309c63100290ace03282b28c2317fc30740ab810602aa053c083014d147e2f5851e85ef17bc17b43ff810a0ffa201c0850805089e0368226891717b424544b98c2e12e225dc617097512f630b84bc814b020c05240a38106028a054c0830151050603581408a3b17ac28e45258bd61492290c5eb0a41148e2f58522892317b4248448d8bda1232244c5ed0911123e2f6848e85eb17bc17a42f98bde0be2179c5ef05e517762f48612864b186419244bf8c2e12fa0f0c3e303c1172e2ff83268b1b17bc8dc4589800e30da2b4c007186915960038c308a6f001c60f452b800e306a277c007182113360038c048997001c60644c9800e309a1dfc17b077d12c614c926a895b1a3c12844ab833a01ac3444405820a050e035814287db107c30f43cb8c3e15e41868212877f03a404180a5233a028a09fc06b027d0d661ac816f02da3b9a1accf1302e23e1218ec27f01ca0d5c154414580d606740a24319a49a1a42182c4f3039d0c0e0d084ef03990bee03783ca856313bc156c1a109b50a6e8df84da851b1b2c354424fa19e0c0480441e1815a0a4430c835301a60d2c30b85db0ba607841468bbd0586168c5dc8549049e47ca146c1e1051a091a0f0c0ad2406337c05682910c320d4c069834b0c2e176c2e9828d0586168c0f0428d815a0a4430c8353034e480c182424f8b162ec210cc6ab0d8907862a491f30c4a16141ac41df8dba19ba0eed1fb049247f20d4c07b01be097c021809082b700c41dc40b9800e308a057c06300ca32c2056c007015e02b4606823319bd02b60578007017202b405786170c36056c0d481dd046608b41388db523460c6c30b86191b1236ec25788dd04b234a20eec1a90636056c05680af000e07740ef822b1845077e0038c1f0c2e186c30c8c1504e2078209fc19d027d077600391ac835302bc0038c1b046635aa0adc0af0462056a0b0c19d01ad057601983b882b7001c1178c22815b02b405780070173309c1198daa815b05741b680ad1b3234346bb8357035102b60ae836d015e186c30c80ad0172056c116827105f60a3468d8d4104b21e0a0adc19306da0efc91b861b1ace361467a842b01ca0d5c11685b91b0216ac3d2863a817302bc0ae836d015a064c1df92370c360a5c0ad84390b4616a40b081dd0636077c119822d050e09c4127829b043202e41568cf901be3112156c0e501ba314a14dc42707da1dfa127c0671b61086607886170106029c22b84d2817302e432e86dd0ca6086467c8d2518a605bc021825d0121086662b91f683bf185c30d8619009e01349418051187e108c43b887907d621d20eecd6719ea12b46ba80e500ce4cea0b0c2970872168c1b686190606021c14384af0c720c7468a831b06ae058452e40ad800e185c30c8c1b183e3044056831b049e0d5c14b844514ba29542d1816187d6114c527415d815e001c0b080af000e05741a080af0462001c61e8007183608bc1b5828c82c308c4613415d846230c20adc4430f0902be30b815d23460574057815b19c233a40b08ced0c4e337c6768cdd000e30342e585db0c3608e41ed8cd70b7233ac28f8ce30b5614445f5416182c210e40038c0d05360f54068928c82c333640038c0d0b96176c2e9861b06d208e41ed8cd719c6148c67583d50a2233942a68535170905760578ce702b633840ef8cdd06da33540ae925519c23364123816107da0ac20b0c081063203940c68065267505760ad80af19c233640ef8cdd19aa03946738081031a019467492510172197436e869925fe16a40ae8ced0b5633aa0aec06508721674293933e815f056c30b815d1b9205848d182ad03ba068405741dd9b9e12bc6d58007184e172c2ed861b04720f6c6e285231a56363430b861b1ada09c412c89130a22374a0b0c15d02b637246808161108a15946c680e50312353413e806500fa176c2e9861b0b7215246e982190b5614bc95b84b117ee1acc1f7856303ba0df62fd85c6855b373c25782198aca36342ed85d30c3616e42a48dd30b5618920b0cdab1b1a34040728d4d04fa01940038c2702c2111411c8d2b03ae0ab42d4893f01a2169c29382190d061b7434c82ab04b235b2156c4450c2e0ab218cc4450c2e16a4156c5a301a213720b0cd01031201f46e78429000e309c21c8d8d01ca019413e80b90cc21b6c3438d6d02c208e431d416184fa01942d4859d0a4e49ba0aec61702c2468c0ae428d8c320c6c14642558962171a0aec15d02b609547018dfb0c4e380c6cc8d570bb6174c30d840484ab0c640ae815b055a09541be8d5b0bb6174c30d85b90a9238442d5852f24922a8c1978bf686fb176c2e9861b06f90ab61568e12863305740ad85db0ba6186c18c8d571b32380c6fd8627080b16e42a48dff0b5614bc5fb431982b60da40b0815d0bb6174c30d8319080a356c1bec5b90a920df2202c31904aa176c2e9861b0b7215241be8e110b5614bc96d8aa286fb185c25786270c4a2ef41acc583176d0c6600385cb0c2e) (ReplayFast.packedGroup 6 0x49ca0c5c30d19a60d9c1b187e106aa031c042808300560f2c84a8ce31fbe3c5484c909303260cdc113823300c6037c84e85271cde19c484b8543213e16ac32e818a8797468412b80190056084c2f5822b19a6071c1b1808300520f2c0c187b1026233743ab47e18106092463e831b19ea1f8263ec24919e61f86923873c8e970c3412b8ceb1962020c0148019005604ac3f0836706c61bcc3a5824918fa33646828cf30dde33442f6822b079633f404787bc99b300a400c812b0106057c18d8d0d1dc2096c7d54c7d84921d723a5c36306ce00a400c812b04ae020c0158cd90e4e045463e8edb1f3e023c12f874b07963e3266cc029003204ac0418d0902be33e46868edb04be3362686c6ef19ba04543994cd999b23e8c7c6830104563e52684cf031f96410c822830104be40f411590388fc31bcc1868029003204ac66083e984921f821f2c3e507d218f2682c0831da6096c12e8f6b046a3d92680cf4504ba42ca67ecef11e020c047834cf981063c840b88f9e99eb097412c8f3099e7020c12e82591e0933be78b825b214133b61248cc1998233b40b781711ef933b666080831db605b47864ceb818e03140428353015933a60e381808eaf02143ab87f319ae2032672c495149d338e84a8fdf0602423a670c4971951337e0418111030533760428cc699b3336466e83631eb91bbe3778117022a1cb2377c6e502321bba66ecf551da205bc7ab4cd99eb20c6c7aa4cd784920fac8838ff70602430a2b8c4fb04920fac2b84cd588ca125c08c847c99a7020c0c04cd181063bfc81c825b2075331e23484bc998b15dc1394cc181063c0c81881731ed132f665e876f065e1d2265ec32d0f5b0ce43d64cbb807221e62138878994b080413a4ca1810632946508f8102e23c3a652cca5206532de2f7861e896b130c25a4cb3865a0d72658c029018a0502656c495232d32a6232847c994b3dbc0b98f06994305b40b78ee09937130c3bc4c9580ae029a648c58f23c5322e124831e87ef109c1bc83c519a20fda641c0f708c131fe06f80e51c3d31e60cf80d698e3068406b40419e7601047dc4c6fa31643ac29c91768a33156428c4c6b89f6145a632c2a306b5317677481511da1316612c92d298af12bc1f8465b84b6196a629c0590261196e048865b25a5312e2a182269893064407f8162988b4b5c0484c43883e029c2bb8460987f188c3244c3d84b60aaa61bc1d904ba4b4a18cc27b05520c64969425184f6076412c8250986b10bc29683c49863023c207426b84d630b607580a6984f09242c2910c98470fcc1b84c1f888a469a60dc4f90a29306615d8370982b0c4c8d5413584020bca097c135003604ba608c5850c5530362f0851c981711a48104c0586260da48ea832b0be218aa5d8c46909112ac60768460955b03b40534aa3864e175428f4aa1859a0b9a54cc46909152a3e16c8328951b11a42474323865e0c8a545c20d05ed2a1e0508182950b0b0c2dc4a79875e1242537c20905f115be2c2856e94d3071c1b54a6586560c9252ec5f30c1529561618370949f11f44f3c5bd0c15274e0db84ea938b140c2808034937b11a425f4959810201fc2b7493f838a06fc06b4937824e0bda497c20905e524a61d78488922b020403f88de922717c430548e785760da246fc4fb0ae112de23284b68017019435d9275241a49ec00582fc8cbb0204215865c91bb020c07480d691b3015c052487f91b2064443f48d991b23f3c0cc904a91b3065c0c9819b1fa521fe0ca8193202921e61bc8877878a21d61a780728777068407a83ba90c7018c33291bd0279215e01f833d81c601ca146c27f06ae49cc146833c908b0134052483b852616d4403c4390b411ff606180c10b451a5612c81d90d291fe62e4861e8f4b067c0e8478f807a01ca3c2c43709b51e0e018810702120bec29d853f0bcd1dfe1b3877798f205ec029826b04ce1b3c382c5ed0c3d1b7e1c583890bcd1b7620d861e849f093c89b469b84d61a6a363c5d523a9086e363821a8db713c40e8416180d6058236cc5b505911b5e27c85168b6f16dc30f46d58aea187a369c34701ad0fce14881a707e51b460d386c88d9f04b409a810705e51b2e1ba83bc8963068c03584b08883110417d46c9853246ca363d27107851b168c0843122f91afe2f4861e8d6f09f429785ab238a0bf2359c68d0d7a0f02358c2990b491abe01782128d5b04740fc80348d570c5c1a446a980e61a9e90482b28d4b2f7403946a38bde17a418a46a1886a0bea34dc41f014d1a6622180d68d2b09ec95d82508d270a641a84691805e042c17a82128d1f0eb42bc91c90a391a2e076841d014d028e02980ed014512b612d827b00fe19e400184ac8d1301fc12c81d909591a1e49b807287070e141c185e684db09b430f468381be010c12f8678877f014c1df4681843a19f693883c483bb01940ee44ad84f612b233cc07b249d19d603286b287df01941f746718102236219fc27d067d19be033923a8cdb01fc96a466984fe4bfa333c0811229008614480208ccb10a4934453380de14ca331c2832535198600391a48c2b17a430a407380c201ca0b1c07d02c5085e0328216812b01ec04a425180fe09420b2c07d02c905a603e81688783019c1e0409180f602421dec06707790f1603383c48787019c1e1416780fa059a10dc0650435))) (q (q (ReplayFast.packedGroup 6 0x310a336c2850cd919a607286688ccf109c333466580ce1992415c0e318fd20862a98c1a90370a5c6254693834e1a4a3e2c30d14dd1a6e076869a8cc3032c0348617019e198426e85888f7f0e0424747bb803e1ed621983fe8e6312e438bc5e5065115be398856f010201ec206456f810201fc38b85730af21eec3df856f0f891c5e38b87b50aea208440d808100fe15bc4154717922a1c5c2be8f08922b01fc03d81f104c51c5e48a87169e1324543dd4f078bfe4772782c4a30912175c1934f018bc6153277fc0e30cdd3bc616c83249d9f0dd41e04ecb84b20c72337c0030cdd3b0619681b31f013a268a491530ace4402735c5590aae2f6a70fc39518d52c8e5ad839516451b2603480e70d91211607388449c2f11a425c4e138a0e00d2708c32906a5167e0f182268b3b167406a859e9c1b17d43044e03859a171a6b1c5391ac537fe232847a9bf712e457f4df986021d426fac2a306bd37b603f81db0c4537a62eb848a8cc313040678069004e185c62086610fa9025612f80949bcb15cc69e4ddf8492463a6ecc58b0662478a6ebc1db0ce9374e1418c369b9f0a0c94947a990920a8c3d44dc98aee187a6e3c3491d61371601180170bde17b40984dc18b7e0ba22a7c4ff0a3d06e60dc86748a97153c2ea854a9b7740140a6906e9b6b16dc1214db19b6240d40b88f109b6305cc0b68f089b5317cc3144d6b83ae35aa43bc0cf004e15d41ff40038026000c43b4da58ae614721cdc39b0c6219226d0c2bf06e135ee03580691af504ee09d81390c7936662bd861e9b2b01bc0348ecf0a723b026c6d32105551d1e6c087469b0b01b403580691d0e3fac0a6905a8e8f1d1c6c680690fae36546cc8ecb1b0a1e5c06580bd00d206dc0e88e6a9b0b01ac0348e4d0ea2053c6c283631cd536666c683131b3136762d1854e9b331f5c3cb8d99019602f403581b703a23f6a6ccc7470f2e1f5c06580bd03a206dc0a890889b2b01ac036806921d23a240a88fec9b1b1d1c6c08d8c9b2317e42c586289b1b01bc036914321a617742ff87dd0a6a45426c0c0cf0196136a6beceab029e390a6bdcd771af638cc0358069028e390a6bdc06b1aee01a47324d779aee05340a98f5a9aef3dfc0a48fd49aeb053483a4747819e032c05e84a309b635d43a38d77062607423a3c0cb019e136c01180171af604c418787469af701ac0348d7b1c9a051c71b4d7b80d636040a98f608e8f032c06784db1af603340358023002e0d443a38d851b02054c6be8f609b0b01ac0348e4d06023ada6bbc06b00d239ac6c08fda9aeb35dc25180cb019e136c6bd806f00da01a467c87dd1aea16d41214d778196033c26d8d771b0a33e43ee4d858196033c26d8d7700d216242f480bd00de01ac6c28e4d203e0f642309017007e0c4c0e88fdb01c221e48138d898826187a6c2c0cb019e136c25180690046005c6c08d85061e04c471b87c702321cba6c2c0cb019e136c05e80690046005c0e88e6b028e35f471b4d81819602f401180170292053418981d11f1235f618881309af7032c05e806d00d601a401180171d123fb40a4814d21a63e6c82e8131061e07426bbc0cf019a01bc03685270b4a35d487690e30a5a43ba6bacd7522f214bc8bd4d758a6a14e48c647558662474a3a3c755036e1d1a6b8c29d047d13a60db84e89adb01bc0358069200e3aa40a690709ad709f433a466f8cde0bf26b3c1d71ac70a2c17e4d5f891204c233bc0d30186074232dc0c30182169a0b1c0fd02e20592000c31b04b619dc0b18001001e196a33bc67724621a5c32c866d000602426adc4af02d1196e13d865a827b064407f813c8cc70d8c1924653871e179a2cac5390102159c0ed867505fa198c34682a50ca616526abc43f071e0ffa6aac5f714253546035925c9a9b186430f46a18d420f826a3c4a32041350e2dd86088b8334e42e0856a88ef170423b85169a8306040bf8053014d34f627f851c9a73130c2594d358b0613f42b54d318afa02841394d2b87460ecc01a415b8036056a694c33106b9349602b80aa9a3b346c1f4420d810615ec10682749a37020c15d820104dd346610082f89a2b0ebc1f043e98eea1d4c386818b1a320fa468a4d1986721fc268ac0c7018a0d4c87e4d11908634244294d0d8bfa13f42e34d0985aa341619c8c8a99fb021425d4cf98bfe4752613c339184d33ce1ca851298fb15cc30f47278412147a0c5c3130fda062c63e87270e1933ae08c82e899c702142318465097a1c3a66cc11119c91c9e15d8757010609cc137857b03da1c9c18692470e7d334624f84888e4f07b43934cc58bee1822393c30d198a17dc9238726998b18242ac87da98fb062c18987ed01061d1438385f70eae1e2c304855905761df43f0c20504dd1d5e04182bf19891d2e166865d822a0ba2320c2cd05d1165e04181828317062c3ba4337810633a20c5c3130fda33ac6588083061a1d2c669836706c61f8419b818b1a110cde3938cdf1551062e1868cd306ce0d8c3f080c7010a020c03c802b0316165c19b864104be3bd41808f1c8c833fc418090bc866f089c11983368b2f020c878825f1e450cde2938193066e0ce43208f271dea3c847968e2300c619c40718f250a863cbc2d585968c83149c12f80431fe23a3487a806301b621e4879854321f6197432380728b2f10ac1e5c5970c82) (ReplayFast.packedGroup 6 0x10f426d525f8a9a151c11285a2a4bb26542618986a4b302f40678460a4af244c2f3525589362622928c36b046a0db2927c19f02fd460e261858f07d6460a926c0a70309492617482cd1429491605d80c503a2334a909c3290f530b7c17080348e3f1ea438f51e982fe060c07481d0a02f405c2114cef8bee282a63ec5eb18f9027604e84691c2e2dc625e843d175a136a58ac5850bf618a2571c5851b510e361f58d3883cb0fac2e0409d96e22b8c04e8b7707262e6c7c283b51625027604e8b1516ee0e342498491024a124c24485e10fde1fc48ca81e50a410e366778b9b071a2c4c1f58ba1173e34d47838b94a1c708ac8ea438d871a13aa677c6191c1a2e8258ac09d0af2186435f8ba0871b06dc569409d875e2e6c04e8b7709362c4c1f584eb081a06ac04391e9030902762bc838d08461fbc04e80830af22c525b8c3af16e130162c78a6523c52dc6871921319de2dcc5b8858516ea240c2d7829d0546301456250e395c6130c27384e30356124c0bf84890222179417483250b7e438a91ac61918f9484e57191eb8936297281ac49309212b8e5718b829c1b15cc35f4ae395c62daa58ac51d0bc2140c2809035091d2b8e8f583b516fa38346779213076a2c545718bd507d6425c7838bcaa3d72df467791eb16fe484e585920787d6481a8f5c5791f3743ac28e4e0d875e38327c2c3eb0815383652e91eb09261784248852102223832677c57319dd0e361c6843d09b22eb60d382c68a4715e47c2438da2a22eb42918e172426385c7cd8403071a0e0424781112457190450b521387c6425c69c92130b0a3e6c2b5840309ee170c1c68381091e044491a82eaa42728845d982cd1f3613fc173840303da0e042904d39898634e42de91ed0c591efe116854a8a47454470b8bad24560f8c2918f070f7e2f5c69a8bce8f7f425c5bd45238a462f6451785f7059a182c1748493022229e2291c3e3248a0b343df82cd0af20ed490990710a4549169038a2aa4570f8c571922b15ce481e8f69206a4570f8c70b8ae31a6a2ca4922922b179e13fc2ff8f610a9a10fc14b85a2a45748ac90352458bd61864922861f059a15e43dfc2e9080604441c687bea48b17ac30c861f0af2100c1c6838123d628b2571cbd715c628ac184c2cd0bf60cc418491c106b948ae1988a0aa42b15e41da8d3ca40f16142b585bb0c5546ce0f88aa114214606174835f1fdb04440d5817e975b1cc41f192152456481c59a91b31fda2eb40f88aa12301481e9159206a47717ac2bc8d4ca36746cc49d52398546489a91ac1ed0a4148ce15185aea45f13fc290522b8e6248aa5abcb3f243a2d5a915c5eb0c32187c2bc91429fdb3fb45de51e7a3ce05fa913c1b306bd485670b9214a447097c1765215a2860eac90a522183e2145a90acb7d242a12245b8849309c6130c5cd521587c62dc42319214a43b130c6c852178be62e6a90acd391735484e1c79016a4230ed4907c5790a393e6e1da85791f354826261862ca40f24845e18a29a14228a2902c5771a99480e1c087b4a403130c5b651ff8462152a8e2c1f1238947f62618754a3f7130c5c051f58aea40ca8f9c5f5172947c6249860aa3db0cac16351eb8912123c24991e9822237028e2c2eb238a145a8f3c1110c81477e28181fb0a3d37066e0860aa39315cc7c041fd8a0607f428f51c58726044424751c397b2425c5e651bd88d2017402c848e91f723ec0f88aa1140146e62ba86bea367245c7a28920975b2eb47a28bc2a35b13ec70188d0a3530e5423d51a58b1e17e43144a4f8232293a8c0cf45143d45e6219845708013c3e787856aa2ef17242e68546a2a31cc42299142a29317642f18546a28710cc20051378c7e1aea87dc5c505d543d61f1840aa1e712544d050ef85860da2876c65f24f543ae2f18328a1c70cac31650c383e237b285ec2ed05d217142df847f0a22182215bc2c5056d1b5e0f886d6a167129419340ab80aa02aa1bec2cd06f942860f88aa0a13f11e46354653871a194a84cc1f105d93e067c087b4a12f13f42c7856a84c7023c131509380aa0292847c2bd2075422608d907585d2171423f507183da0b9a7c5c245108a09da7bccf791f1605bc777505d88e212e2825c3950901410e24a8a5ca07b0e1c21d83fea07708141385039882210cc244846b08d22bfa81ac11f006940ce2f68d4ca02f10cc57f5015836213aa804c1b111013fb67a28b9a9fa7046495f4fcf82220ba27e5c2bd04ed3eae2fd83310c553e8e018801f02613e6e219851d071e2bfa7cac1d103013e061c78f809f0b0eb469e4cef8c3233ba7c0c3810a393dfe21f85a29ed715643064f699b8218227b2c3ad1ab53d8627f8af89ebb06cc0bc4cf5857633d257cc5ff0a8d2bc657c858b15e13d5e2618b2c9eab16142c789b49e8b119469c4f3181a20742797c32f14fd3c9615d82769e43046c6724f1d8c2e187a78ac11b08f93c3e2e182e89e13162c8f14e0d83da0bb21a6c559069937b608d82ec9ab708142924cf5840a09da677c5eb0c3d31fe1e9854a989711f42e282e8929f465c4a7459584f61652000c27f00011ab610386ac8d230414348467981be19e2621c5551c19218e67a8cee83330664431478388861e0a256c0df09590cfe071833e8d93020c36440958086025260dc0651bd917062c285c094df06546ad491581da)) (q (ReplayFast.packedGroup 6 0x253c8cb8add11ad2b6e1a8899d85320a542a54969960a25a41c6890c92d32b6c5478329059617941c68b3f12320e344dd894d09f617ec4b4925b13392cfe165891913852c361c6899296132a845024215860e0d6c10a8d70960b0274578c38d17152b760f89099213e464a2ddc5bb0a292b6e1c68b38956f465c4a349dfa32e233248dcc6b121711e417644c78afe187a1c6c4c7071a242604e8b78898f0e34482838d151e26240f88aa114150e3604e84c7170e02742638851171a277c9008b6d0c320e343148585161a46e45c444c79236131c428890b23662422485c61915b62adc1c6890b237223b485089ee9217242c8508a1295b7240c8508a08898f246c263890e92d707c4410491b9236186456d8a8f10a2497456e91b9131e25ac8d28f07133125ae1c6896a95bb2694314898f0b0a264256dca8f13292b66260862c95af0b841944ac180b21aba263c1f1098d2aee0db8d28956f130c2c291ed0c5d292e24b8800948704641764a3b8622177250fc3930a2d28762618b7294030cc451949df8bf628324d2c5fb128925d62618ac492370ca42ec832706520b6417084a31236245c0cf82c692d32dc425c495989f615b248dcdf1122d166622385988d3301bc34c491983e20b9a48bc17f0302014c09848f387b2369204ec09d10a31cc45d683290bca1cde93384bc8e6b136c25d45c1821a050a25ac0f503a206e60698460813b02743018916813b02745cc81b911e6263a04ec09d122e06e44798986813b48ec04e8917037223cc39a89a8813b48ec04e85c1096a0b648f045c183722a3c4ca86190b8238344c845c18b820fac4b5409da4761cdc04e84b510a62c0442889411de22dac1958c65180102760dc809d123223cc4c2491983721194479897524ba467a39bc737122f2a3c25a473783720274479873708ca130c8cf896a91e70b64188892e91cb082429042118246084417b48cf803a00bc098428d826212da0dcc2e5051a06e48ee85d90651200608c8c4a8b272774294c2cd05d2046455e43e7896e0a9602b8182837302740dc873121d648ec19485e505c212f421e83ff003e0e044b484b683732df41f3809d0a52164c48b85270bfe148c0dc82a514462d0c3cdc2cd19d50a9629384ff0bfe06e45cf82a507d6102c1c9852103da131e5508a16854b27d455d89a511e506e6301850b123606e42c28959100223944ef879b0bf62c5431584c7098a16b42d7833b054a3d12400cfab2466233a0dcca211232200456d82cd03722a8248dcd3909860fac51d8b05162a27b248bc5930a522df404e923b12362bc448b846514022fdc49a8af7134a2902500ca1d059a280250ecd0d1403292c52189f49237246c50085f90b1e47b43154a019766287456b893b8b0a3eaa48dcd3909860fac8d28ab70eaa27c248bcbbf176e246c56e85832465164e1f386191c1907be115854c83733eac3aa91c71a5207bc2c98591098e06e2409c5d923a914a65be83e7013a204c294891715fa24ec5fe89a5148d245e2ff8a0114762ee456c8917134a287a51dc46509860c9c249847d1fda1392294c813013a2d5c51d8afd12762ff45f98bbd148e0a8c2fe84650b6216bc2948e029477336451d8bb915b2269448b4a3b898628ea500cb3f158247f45004af196122d0c5ae8b6714870fac69a4a3b947617ec3aa8af10c5128ee5218d911475336650f8a43243a28ea5bed23b21d6282c16682e905ce04440f684b712db0ecc290496998a6148240ac3eb212d204e87585730652147c165907087cf027425a828d07ce260c4d3849721d90f9e04e84b5051a0f9c4bb849521d90f9e4c4828da47612d44b487310982204c40a8317173225b41468b1517410a364f98a4d0ec623543b3858509ce18bc31485af031a16ec152828d07ce15aa4b6cc01149247b48e9481597a62f545168b1517b1204e25a8731098248ec4b48813013a205424a84e5035633640bf4815902a25b457184e7140e06ac8f3496da33225b240aca01059a46042734813896a48ec4b48b7f21d61cc42608b7d15c628bc4098815059a0ca417382df05c207b46958520a3033fb417450ed89c613043984fd3887a0ffa7cdc11102fd269616682a3230125b68cb8a0292d343ac6d2832907660e8c2f282df05c246dc1ff84bc896b12d44c984b5131202744bb849524e11cde4b4838d13091cd64d1873512da1cdc90389a516d715cc1948f9b05be0b8469544b5a4762dac25a8b749e8b43b42ae44b59fa612d45cc8b1107d6102c23c92488ac7088c2a644b59fa637fc1c9927d238612d42b183eb1e8a2e828e1cb1717b20fac90391c31bca2f5293ecbd324fa2ffa7e9c09d16712dae7e98b6b250a12548cb8a08a50f153411683e0a50b02745b591a113f149fe24c8a4e9fa748ec7e9927ea50715cc2a7527f813a49fc59a89f7059a0b9c0f68f85072643ac29052818ae6149293fc09d1605279e4f3847a8ac72c9c59589f31a7217ec26182cd04aa158c314527d8986138a25bc17f030603a405344b5896a12dc59583eb17fd12d623284b4a4f3082c2924b4b89362d2a5abcb5f16ae2d8a93bc7a9064947ce2f991f2813b0ebc04e4f058e6e1cd4909409d9e0a0272937c11f091d027604e82d9024e082417b409d813a49bc4c9809d24e349a4305526fa4aa264a936ccef0c1549a62fb8944a4cf) (q (ReplayFast.packedGroup 6 0xc4410492b190260bca956c54b07aa090a2ddc5590b754aae30b86bea55323fc24b892491ef126c24c88f6a54f2bc448652a58b0a36a458a8a2ca54703bc0e652a1a32a122294fc2c3250616e429284390b4e0a5c1ed823ea53b150c1f051d7857e0db2558c415156140a629c852f22893bfe13e8efe812f0de421380670102064412992dd04324a6432a83f125a6057c04b4fe58d7a0052365c42d0d953ef6213837907793e660a68fe49bf3434418091389a7b1a3c92c4747875e15ec69e45dd8bba1d1c3eac7ef0be647c23a3c7e910ee47543eb87ef0fd20c4c3cb8ead23a1177643b87d720521d1c3ea85dd0fd11f56035806909363aaa3a3c7470fde297494e87479bf21f5c81487e90e8e1f5454c84970f8d37e6814806b00d21cbc3f487470faa2a643e381191ebe3f6406580bd00da074408c83631f7a37e47cc50298fde008c00b8131019e032c26d87d7253e1f543a387e923ae1d4424d9028a53f033c06584db1c2d3ab63cb83310ea135d68068d751d5919f621781d70cf94a7624d87d6a05301b403590e9060240a2489c0cf019a15dc2d048778fae21dc24d891286430b3c190487790ee1fa26c0c535205521de2eb86610e8e36043ea84bf0d7e21dc20992588fab1f5c3f784c30fa94a6e03680690586090a94bc3af1b494a4e2498e0ca5230b3c2e34c3f987e01ca183c2d5065a0c1a947c577057e16e2946c06f00da152a945c57325130ebc69e4d5b8af6356a364c1a70d91025606f809483fb15ec0fe413b80c604ea1f2c08107c9077612581dc8cfb14e433e8d62a447488c1af5285840a153a93ec49f09e949c62768326a4db14748ef8d2aa4cf03d4935525b88ca045c23e472789fe1c9a755cfb51d56052480552498986474a91dc0d101a6168a90ec083010a108a903c085097947f62eb85d9021d47b606280c706a20b1a073c0e7014d0ea628083a90a39000606f8000a3cf15cc1db9278a38b031426d51c389ba13d28dcc5410bcd44860e381849e630304798509980b604c2295d09916010c8e124832284c3092413044cd8a6e14ac26650f7a28602b2851c25906b5426e2b9851e9e7343fc890825b1e713cce43190f11e46097c84a4f29834e0c9278ccf1921ee3ccc12e90a29e333c6412c825f1e513c6678c825b2135231e198832f118d46ce3c284baa35b3cc42d349319e6e097c853452b9262096c295518185b20bd24bfcb7512fe2e627ecce4b1f0e38d40a68f5e9c97460472581531fb146060a381491cd126ee4dd88c49883310405650eda3f62dd2420c0bf108143ae14c85a6a13f05fc0ce810e9eaf3d5c4a0509995660cb45265071865e0d727f6c47109723f3e7e984bc9ae30e345ba4bb3976635c27b5d1212152096487f49bb92ba09244dd4f5797fe09245594f458a3e178c280850305ee3c1608e80349c270b6c16e80349c1b47cc305468b80ae1a2a6c8c297044d35c6530833913d134e67ab8b2e9a6b2aac2c78aa4967f2cfc5684bcda32a00d408f848a8c5f18bc8f18bb509862f3266cca77248e2612635c32f066227224e3c495138d2ff61978a6c97e744e4890835720e52ef6197831e97733a947d7815320d92946528833913b52ece198832f13ad2eb608381090bcd24262f9890896fb0b3c16689cc96e325d452b4b6b834e0d42369c3450da52cfe24c8abc961b005c013806900de0ee41f04b058052246a578c49911e92ade52e9197142d291e2aa8559136928a608882ec93bf0ba44c94919818202fc1a847118e2224624d1c3ab0921246648c809d0bda18644cbc61f08a215fa4bfc3eb1621246638889188c0f47cc3034969861a29524a7c29106a1246648c89471ed624622ddc5bb0c0d252e56e82f2928f3554305492188ca2b1248cc32912320b64165899319d62ce248dc0190262165a48cc09d0bb242ca488c93d03e226fa484c5fb142923ee187836a91a717fc859485186261852420c0c309b91c4622d809c8ac70c341b5438d88ca2ce216fc451013b0b7c04e890885c30b344a79196813b0b8404e82df23422832170c09d15e20b7e1c6832905b20b7c4d18a2912410b7e1c6832905c20b7c2f285631082124c2458489024a0e4c42889df0e221c4c4a548518ac60ca42f288410926122c0928489071a0b641d08f04908321042b184fb071a0ca416585e5238a2412420c32905b20e3455b8b0c8ac7234c4208969071a21442b188f711a224442fb84652359158e48d856291a725a427d838d06520b64165894712f217dc428925b132d21064b4926d071b0ca417082df0bca0e3448c88fb11a6124c2458489024a126c421884112970e8401a48d3865224644a5897f05960b9c0f888d292ff252c48c838d127223ec19485e5143d252e48c832905b20e344a589ba91f7246419482d912d2291c24a88fb12fd291e4b48919232e2974523494ba32e252a4efc1f118d5253e2498fcf091524664a78919161a13ec19482cb0bca471424d89de929f2c3419482d9093649c248cc94f161a0ca41658919160a277a4a7cb0d06520b6459f897714ba253a586c38d121a2c344b484fb06520b2c2f291c4961b0ca416c8b0c96af1414709491b83e2246a2b1d0a113f5141e283856296870e9424748d3a32e234a59fc49712ed2c1624a88f4943f07c417682e70222170c50f848e95bb07e41038034929f) (ReplayFast.packedGroup 6 0xac11380851d66392474284c706021d6a007c00f018a2b6c78387ec801f1a140338085010601e44318cb107ee04ec43f808b1c72386c71f8e4d1c9212bc2168379001e199c1f88e5108124bd41ec8e46801f0a14257831b0d861b0410c86972462094c53781670112003c336408b99f232c41fb8527010600a40458e2d1cbe3a5c18d8285032e1ad494c9225186e312473d816b02e246d471b4197810a3f44764408b832e149c042842d0116396c74a831b050a0f0c0428e95010638ac216806700f21ad493a929924f630dc06f8e77046a3a82045c5270106199435a9225099e022c70e831b01fe29ba267c6650d7218ec8dd842d032e394c07f84af027a388c19c84ce8117149c3329275085a065c03380c9018e01e4142808b24f6037c72a822f2586152a1fbc527010a020c03c8e271d66395c748813b1c8a022c75b413b8bfe49c406491c48117064407f8379084e12bc0cc866507ee1ad49128ccd14de05941f8824b049a022c046813a90c73a0c42985270d0a1da473787ab06620c540428eb306f2109c74880831c4e0b941e286b50d7618949068dcf1d0208ac1178e7310c6010c0ec81f29d07214c3b48e7511ce1eaa73ac3311d49239e16388e707d139be163818a9c47394c74b83438cca0d0c5374dc78e3620fc124878a8d4b388c737825f1d191a1697b86850d4a371c9038e298192031426e4dd386363ac26e3c0c7018a17947088e591d263ac41928dc68d4b396404286a49b8f0c6c3c646858bfe47542ff8f0706224bec2938e591d26031c062801900563a0c2a681db1b9e178c34292991ba639d41098257065219b46e34dd39d26076c72c80831c52031c062825d1ba619b418b8dc6a5f73a4c041822f04563a7c1378e7504b21c3297bd2f70fbd4be601680190f860ee41f58cdd10091a9625d86a510094bde06480c70056169c1138ec79d8e14bc74152f58192031c2e585a69d7f3a4c0428ebf1d8e159c4218f61105d4bce2bb86bea5e311bc25e52ef8926268a075c27501d60292169c20104e1044e169811305d14b8e9718982a5db110c0b04a47948e26ac2ab89ac8e9b17b42f7874d02321c92971c39512e5297e52f85488b87170c173522da45a04649714d439a86144a971c5e90bde12644c9522da45a17a42f6849b167148b62f68b2f25c648b42f485ef02aa36f468b81c706294bae0e384f4a5c717b42f792e30932222c08a8976a5d3075c13e82fc882f105c1dc52e787c22366076841d11b14b961e68de0a5c717a42f789930bd217b459c811b11352d4e2f585e90bda2d4a970c4990bd617b4599855516614b6e447811910c12d4e5a98b650aa62d6a10ac2cd0bf60cc455081ed04292f062ab855917814a162f585ed250a155c2ac8b4ca50b17ac2f68b510aaa2d62916c5e90bda17bc916899302322ce2916c4990bd617b45988559166e116c8c2c49b165d45c62fd83390c5544d686a900f060244f2873c5570c11439618690eea1c30cb4916835a9fb72eb401a4fd9840a15ec28f4fcd876a12224d9c191031206547ed49579182255c12489b29f330d5c13f86829f0700cc0158025003a49da7bbc5ed1e3936a62618da881cf01340734f7580aa2ab2679c4fb19e53d9e19c82d5063d3cbe2c2856c9d8715ec9424445888a09a2751c5790a4939e620a8053155938ee08484b895ef44d429a90c88d0314d4144868094b72bdc52d833913c90e6e01f837708120e6c665c0db00e51a7e25083268cf72b3c7978b9e8ac7131c87291710a724612263c4c721c214b487344c78a6a14bc8b9416f82de3b92243c4871db105be7c1816f1ee1121e7b3816f1ef5120e413872103e21d02048c1ab010e060404842698532168a048c0dd07b6158c243867b1afa06ac66584f500b6120c1aa84df0bda131c12b861f012238ec13482f11c820db409581a70052008c8cd8f7504f206241548659837618d434f409181ba010c04886590c6a06ec0c48f749afb35f40ac814d2015131e1ed8563090e06ac33d8ccb090a17b481083af08b6131a720ce4102b205348004e419cf2390271dce3b02b23e6273cc14f1d4538ee73c814f1c753976017812a9c6b0a5411f4e2f975a04aa33dc1ab0ac6121c97284f48ac70f6c0d5867b02aa127c27a85631fb11a9676184af1d7d19ee1ed8e2f1c6a19ec0c4818f1eed19ee06e83db090638bc01c835509be06ec352867a9c6b0534276856302b23d7a717c1ab24fa13b42b18e35029e38ba2b1c4ed034a122c2368140890706ac96d85630906121c96d812107b606ac27a81a702de050472e814f061a3f3296dc483090e0f6c02d816f02d604ac0828f759eea39727e8c379084e0f127bac159029e38e272ece5d029a3f42241c4831c63127c245448387b605cc0b784831c6205647ba52d9834a498a96ad23f0cd10c660ec825906311a2676e8ed70d123b6a969c90d011e2c42966c5670959228686683012269220e45081b711054b260ce81d0a3d347a40ce817ea58f013c0984d6781de07425e0cbc1169a12545ef443b88760e1c17d400d8a5e359c34686450ab5002e00583c5001a19d60098674914f06dc0d8887c910f229c57381b1110d229e0db81af114d2a161c08fd2861715cc542406580c6019418552c58aee09c2960c4d1086612fa95dc0e31b1a01ca95cc2970b3d4ade02e8212a567)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd2007c00f019200b417d8167001d093612e825b1f1d059e1e985ca8113003c064802d0fda234c17d407980720d3c665400f849a01e454780c7018a00ac11382850692003c3c687710f020c443c8862115ed003e03c8285049a003c03881670f5602243d04285951e34720b3c24d00f2003c0388355050a1fb4044c0c7018a2a3c1a4802b044e0324042831104820c7c100854f23aa059c26e85a70ac6022486d84af01be1c3a142c0c7018a01e45478355069209340158227001e01c441b875b06220cb4120828504021c54124882e849b01e412684cf862233e218fc31f0f5a1d2218fc621065a1dba142c083063d09362938079151e003c041878d0ed209342a59149050a0fa439083f70f560cb44218249063f3c8c01c80db010a441c43c9104850b020c1008135045e09ba126c00f00f21da4547878d0a4e0b9406380c5010a020c2c0828504ae346c100820d0f560d2413a8827065a15f442184cf063e09344ac44cf904e02140418f411e2e4be42888f3c863f036c01c8ccb0c9218940f990af10f242c2142c7690f1a3444390424f8072158466586450ca105be836814d200501e600787ed063e05bc26780c5018e02ec0e58351003200a409580c5028201e40a481531f9101e6042808300f2093c7698f731ede3dc47b180db00720a140c684270c95188619783310e89153e8248535208105be0b784cf99a60c7c0d591ed0eea1e6483887f082df0c7c06280bb039605ba18fc0c7018a477404585d91c2105be06480c7018a02ec0b786ef1aa2128c03881571c9505be00c80290256021404184cf02de0d6418f8799018e020c01581af1daa036c01c88790a4e14d41138f7a899f1b9432086e6863f03140148313028235da127cf7d029a3d6209dc579075a487206fc77904921ffa046c2490ef20fac3b94089811214bc29690c08113444c29a90c4801f003c06480c7011a022406f823704624a0c18f40df89fe3f6412784cf018e02ec164813b250608a406f44cf89fe032406380c5058e38442ec82c324bd093e27f824f1fb20fa218fc5a30a95093e27f80c7018a0d247ec813b818e02ec1649283046a133c3b487ab1cea214a044c54f063e0fdc007808d049e032406385a70276022475f431f801e17ac05d80c70a9e023418f923505910c7e007808d0a9e093c1f4831f0651153e007857b011a093c06380c5010633d47ec82bd0bc60ca41a4813b0a9e1e82127c083049e15ec67a8fd904761882127c2370476031c05d824f059215cc28f86218bc6175431091d5018e03141a4802b044e1da43d5878d106e0cb457b4621818e03141a88324849f239c16183e906560ca44098853106e3c24425408d818e0314046832b049e188470885d923ba210c4298c91106d188606380c506a112362f1852082df36c40b7431f827617648ee8836849f023400785eb0192031c06284ff090e0fdc70885d9246a497a06fc0c7018a086470840978d4a025c71082591c49025e12d825d1ce102360078085010601e4246824f0c761b843b488430f560b1c658878d063e0cb472b8e911c4e3acc74d8e450496092412680df084e0de40c880ff012e188431e83eb246202340b2463b801e093c246863b099e04ec3d0463b801e093c06480c7099e169c09d854f0ae616e209dc0c70192169c015822702763b1a2a7c0c70192169c419883d0eb620bc2c283311d75133e06480c71ec209542b985a28113022409d882e863f3a4c6e98e58827714d409d425589fe17fc2a690e30a9d093e3f6831f099e32c4042863b065e199433382d50bf64acc3368239045a1a148ea824f0e7a17fc0b382490e661cec82284fd04a91a160f692468cdb020c799466781061d741248f2321e2097c84a823921f91996243870c8c771dbc31d84870e4518ee6ef8846899f0b1c3ba431f858e12343b8848d0f461d2416a84870e1209243d6831e898f08cc2a6448d81060b1c3f083e8890f020c3f0408b9cde239a007c00f01161fb21fbc0c7018a0fa41a442198bb23c02045c08b0622065a045c08b032f0f7c8d5408b811600a4189819704324b1c251860f0bae0fc61ed848884330314041817d08b6359a0cbc3130466022c00c80bb0b52031401481cb0256065c37784a30c1e175c1ed848c832f0064014812b0de6020c660848702de14d46e7855f0c8a1a320c5ced70a223b8a0b3c0850bae12f2045c08502ce175c04584bd1c51022e01480c502ce0504063802b0bfe089c2ce85d91c220c942eb8085010612fc1ef91ab047608e40c5831104de022c22882190ac6065c1f883eb0fee154c40143f1903a154c41f4219818e00ac11380850ff61e043ad87b9105e335c38a408b810a175c25f80c7018a176470883250bfe167404180290116359c6a392c702fa1bbc10c87810eb6202c3d08ec10df5086610c882d0aa6213a10cc21910461d8439f90a10e350866041817d0aa6162c7bc86f881171674045416787be0c9a045c08b02ce065e3db85530f81059e0428167109e203c41f91831005059e2a9882d101220740f287f6811720cc405882f107a1fec0f287b8801f003c342808b0277031c06485a7018e00ac11380851d0a04ec745852d105d022e29a87de811332c4063802b044e03242d38089011604ec29a875b107a0ce43c0413b9cfa159c745408b9d22159c75d4089818e) (ReplayFast.packedGroup 6 0x6bc1ae832d0ec118f61238261001e1cfc2ac8738863f020c0be86ff1b8e3302123c08919a6091c18f8261001e3374396849914ba1d0a18fc089048e18ec54782850c7a0c7c379462181122a3c142831f8c76031c0628349194218843c8863b018e03141a4831f194118f614286eb19822a3c3b886e10dda09243d145718f461e743c9866d0ee1091e0448453048e18f436086e1151e1bb44b487a30f3a1e4c3cf85710ee11bb64b487088d83022422982470c7a2a3c04286e10dda1bdc47687190e1e1b0438346f78dee1ebc3b9870b02be06bc81846f78106023c06f86f70f1206bc0af8efc81bf020c06f81af1e191bde047808501060fac0d78f128ddb1bd437486f90dda1bf42b886e28dc3020c2bb8ca48d83057c0d783eb206d19b612486c28c7b114c13080890052006431e424788a6098404480290032091c31ec12b0cc9091e336857308a602240428a8f041a1b0412386e90dda1bf4371824907d6419431e86f7036e0a14375463d8ae618f2123ca8f010a091c47687190e0e0fac0af8ce7196d091e547808501061b84385808f048e1e241f58c61196d091e0af8249048e32da385c77304921ef2370ca8f0d861dcc0af8cdb196d1b0e0428083011e3c9c78183eb02be1e22360ca8f01061bd43d7870f011e037c6278cb68cdb114c1308089005200640968665151e083433686f50e1e037c660466d811209842298019005204b43328a8f018a021433686e90dda1bf437183eb04923e94832814702823fda336ca8f0112020c6608359011a1f343de87890e32045c047815f1da50236547808d0d81199639986e50e561cf41f5835888ff082494142618cca0454007826108fe006401482e502d604ac04483591b82337400792ef0936116c3f9880d07d61ec21acc08501060d6434b903702e63c2a332c08919a61bca23fc2e5003200a4098847f0112020c0be86ef001e19b433282e9059a42f43a7447f811209841728019005204c4041817d0dde15cc17485c5059a0bb40f68525072611fc3a7466d801e02243364697810a020c1ac8f728cdb0b9400c80290262020c0be86ef1b81098600782610276370408a86f28c7b0ebc6068cd084c3003c31e82608ccb12643e5463d801e1f942ac82e50052006409d812b0fb6124c53c43e9876a487209dccd3011319b43f28089001e156409d87da869f003c39f85590aae1ce4291873a811319b431e80890356003c0428083005200641f4834f0e7e1ccc39585590aae1ce439d84ff0e7a3f641f587030cca071c09586e5090e023c3778ee68ccb1ca41518664869f031405d834f0396337c336869705d20b2c16783290a9d1a5e007866d069e02240d586970d861b843c987c10aae1ee427f8fd91bea23b2370c00f07d61e8c41f8557105e0d7c27f82a31fb21c62361c00f0f3a200c2ab87fb09fe3f646fa870e8d2f0d3c34b82e9059a1d7234bc66d0fca003c336863d017606ac30180c7010a155c34b835f0f4213fc7ec82c9062a447a34bc5ab1e1d0d3e1f481c70d2e0d3c00c80290c7a04ac3778487893e29e21a7c019005218f41f481c702560224042834f1eda3e847d9848706ca0b1c7d7831b0ef21dcc1f58788890f020c76f80851f663e847d4848704b61c6438786c187d623b234bc019005218f41f481c7025619b404480850d2e200c37f8115069e3db47d984af23463eda34bc3e9038e02240d5800f0ab21be43fb811505d2476416583290ef90fa60d5800f07d21b042ac869710111b06336800f101e126c8cb876087d3031405d81d107d2020c352c57b19e90fa606280bb039a027406280bb07d2074234bc49b09d519b606280bb08b607440e6875707d2199e3ab809c8ccb0d7c39446518f3a1e5424c8dfe8c7b031405d828503a2116c0448285018a02ec0e585970222049c007863d0ca2156440192bf0f9d19463fb92bf0f951916007879f0ab21e9a31ec089018a02ec14281cb0b2e049c088800f0c7a1e7495f87948c7b0a1406280bb0396165c0888127041a06ac007863d0f9e37d4385463d8c7a12646fa89468c7b338c95e454f801e1df42ac878a8113031405d80890396021425e85e50652120e06380c506a6022a1a7c3631cdd098624c87c8811302240e38cfd09821fc43a987550f310226062802919ba02ec31e81d0801f031405d80290112003c4088261100a33741a7854f0906073431ec2851235120e66e87d3092e020c31d817d090606c4380463b99ba020c014801909a9153e4088cdd0fa6125c06280bb010600a400c87ab03a206dc24184d5830204b2241c08302fa3e1c08b8700869f337425342eb951e0fa2130c00f069e1c0404484d504c234749224261801e0d3c3808cd3001e022426a878d0192031405d81d10a9e0bac14e82bb0e42098424182c302761182175c00f069e1c0404484d50f1a1d0416780830c7609bc2cb81ed02220baa31dc00f018a02ec04481d109aa0fa22a7c00f1085135640882c70ed20cac9248852869f003c421800f011220440d880c5017605ac0e6834f01060fac3e184d52062153c547878d04921c842be8ca48a9f05ac01480190e8204ac08a8f6289ab20440d880c5017605ac0e6834f095203240148019095e057c3c68a8f0e8204ac08a84d51f110d3e0b58085010600a400c903702be0d643c68a8f0255059e06480c5010a)) (q (ReplayFast.packedGroup 6 0x3b7c7758ee706c21aac1a140138ab63b94217810f1db214e41628ed1032201f403181f524e6094c90686bd1ac6004c1e2437b8ab63b9421782c51da206440fa807d021e3b6429c83ee8333156c77282c51da203e401180290016036406b843708663bac0cc8ee6821f00bc087837b0e1e3b74335c28f044d0dee087866b058a3b440c8807d0ab63b940fa86b31dde3b7c1198eed1c3214b41bd46b3821e00bc6c8466b8ab63b94017842f1b223bba319c2c51da201f40c880f903ea18ca087c55b058a3b4401180290016043c14b866b0d03109410d80d68cd70b142ad810f052e19ac29382c51da2064403e855b1dca07d476f823306f63862087d1fd2292151c2f0810e8ceb0a4476e8edb0e1e1bda09ec13d1db119ce42b8ee28ab70b141e983d518ba386210bc55b1db1076e3398d2103b60c0410b466b804600a400580d924d514f633a83c4858b002c931421b81ea03c476a814d1c3107d610d81f51dde0a0433541f58872086c13c80230052002c06b8edb04f63b7416281f50e110b1616285a0843b14f48dc421b8e063b620d1c29324d5002e0058edd03461bec70c400b9dda068c70c800d1daa1bb476c818704fa03941ea83db1dca3b8c29a837500161acc10e41a39dda1bb476c87150346038476a819d1da2067c7708719060214d434080130435068e38a86ed1db2061c3868ee50a6a002c1448ee1033e068c38947158e2a3bac21687199dca1c361e9870c843b02dc3768ed90a6a10b410e8eeb034a069c76883011dc11c560d281a10e273b440a68ed48ddb061c3768ed5001a06740d0819f1c3231747698eeb1dc201f476f822f04563b7476b80e304fe1c4a376c6ed030e053438680e11da23b7c0d181a5045608bc7708ed31dd63b5c76e827f00fa1c4e01e83d31dca10b4325470f81ca038c76a800d1c311c367748c5d02b2067476a470b87a63b92376c13d1c3119ae2ad8edc8c4b096476d455b845e3b7a159c297088616820c5cee306ea156a006c13d0019058614b92ec827b08cc76f400d9db63b6477683d51dca14d400683db1dc6003c0778069027a034414c8ee10dda0c04159868d0d7a3b3a09eced903b60a0c21c926702c2067c7688ee11da60c0498b813c801b0f6c7768ed91dde062c377800c83173bb42d586fc801b3b5c0c5800c843f09e414782911db23b840ed8301027b087c335813c83eb07d40788e1883eb07640f685431dca3bb429380d9018600f403988790c923b9c07b86251dba09640fa818b070210441ff47099dbe08ac76b47078dde3b5a381c2831db51bfe0ca8ed28dfb3b7437dc23b1dbd1be629a82fc85570964155455b8a5a062c61a91370ab51bde03f8dd68deb104490146f3801e3bb2377c2391dbd1bb69318ed08dd7050476846e984563b7a32cc42f1dde1b446ab84590ff90c7618e8357031a1962317c62b0be618ba373c8ad16aa496c5d746e58932126c5a246e394ea125c54a46e185aa322a169c577057a0b4a361ca5b154e0cb452046c194722bbc1968a9e8d2f1a5c4f1833914b11a5e198832f139d199652d8331065e2742328c8c9118e235c19688e08c8b167c122463da0e639940a88fd48a572ecc295463b8c760cbc0ba8331138d18ee528849513c2188619c8a568ae32b0c57384951601153e4a08927092a240226ac4d504ba096477b44d59de6096c7f0446591ee4aa220bcdbb1d4d0d661ba8c34869f2c8c5ef43499c2a37bc29c8d5c80bb01741dc431f80ae17ac2f6831e8267016c099431f8702105a0aec5eb0bda00740ae42619bd648b46474247848e14bc29a8df2848f35842968d5282fb105481e417788ca12ca0bac32f066227320b3c4d902ce035a09dca0714ee0cb456140df9506285c1968ad281230b0c122408d83e2491a044c1270b2d003e007808301120984123813b011a024406f87330e7e1cf431d855702fa1cec37284ff19823f64124870281bf023409d82470112003c04180290032037c31d854f1006155c3fd922f03020ebc09640df827608340488317011a091c044800f010605f4142831f0aae05dc10487270af20bdc2f292070dea1c3c3ce87af011e037a048c08d01120244547877919a60a1437486210ee10246046824704c2022406480c701061ccc39e8cdd0c7605fc37786e50d2e33042b385a31ef102360448029003212a4046834919a604aa046c08d0276091c044800f010600a400c8a8f0f161e242ab87810412148c917877303020ebc1f586e9025a0d62046c4a90276091c044800f062e02441a4820d011a0c7c2ab817502ed0d26044808302fa091c130834f0cc902360448083012205f409d820d050a023437e86e30dd6377c373408d818e024414280c5062e04ec044820d001e091c18f855702ee1c9c1a484ff11ca0e4c2bc84a919820d646508651011a0cb43ae4177810605f437d882f19da1c52048c2470112020c048817703021bfa0bbc09102760984044800f010600a400c855702ee13522a7c209027505de041817703021b920bbc1270df605d610483af245d024608883170276091c0078029003205ac0af812b025a08341f4854f0aae47640bb83e9095205d40d88091050a15c2048c20d0e2a1c4c38484ff012223922a7c71b1b8e1b0c3e043e98af20fa20bac1af02e904ee123863d151e153c00787db0ab204ec37f82850c8a) (ReplayFast.packedGroup 6 0x1f540ee4793a32e1d423c5c1270f13123c2f282f4882f01ac03484168f0312942ee477d8f2e033406580bd00da01ac03483510c2a1f5c3a881d1036e19c40b783011fa91de606780cd00de01b42ff8d9c8eeb01bc0368c6e854b016c1524773892a26a23b8c5f70ea11dbe2eb84a312511da68b591610ace442a3b0d25d13111d7612482628eb7127c2484753a32a123a3a7c3c722911d263a4901b0852407a3a4c42d084e409a024c47900920e723a2c6170bce11c6238846f00691d0e84690850a72417a3a0d19917391be603987090076002a0ebc1d70df11cfe0718d8d10ad1cf68a889bc8e7701a40278fda8e73454c81490d48e6b002c7d3825b1f591cce4fb849914290936126800a8e5b2fe4600855317d91cae5b4849717b119d6909834a8b1724cc49e85531259083e2c5867483fb15ec10781fd1a551ca62f2846b08da2b7449b4727893e3344248872388da04aa38dc5f924111c660af92ae8e2b020c137420f8a3a2714107852482e307dc1018034800305c40004117a5b6045c08a89828d830b3c675409f813e04aa34bc6970d8117ce2fb85f3142d1ace07a86b2868708241a1471387f24bc236dc1a10db51c462b9929e8327142c388400183260002387c57d1ec90ace2a182b2816f03dc05b4667866e199a386d28516a51c2e15f92c48e1300e4665470788662ac2052c17b014916562e985db0b3a15342218617165209a4056442f885e1652381c0e310f11a4600d86908c8b15ec84746278c8a090a0f3c05903cd0f2e0cd862707951bfe2bb87048dfb1b6404e46fb9a8e175c30746f78582070c1b8429b83420a6a379c4a109151bbe082810d09151bb66118a688dd715f438246e997621bd44de46d98afa353235bc5eb1b311ace21c818a8d57128460a469983f60f0a34ac29704851a261da8de48d0315ec15d903a8b17162c5fa858f17f5162e2c2858b17e119d65fc8c010b062ffa0b7c16f1d49099604782648ce7116c253463389322cea10bc58b042d135631984d51de919c682c8fe7029a39fa337c295044d0ae615c836c8cb30b041b8450985fa14248e5801d025518f61d68ea28c67021c26a8fdf04be3fc2312c2f118a502a607480a88ab710a462b453d80b201540c1448d90ea3ef21fec5771eed0296074805301490fbe40982f4879f31ac4ee43c3938a14821bdc57704063f2a1abd26d23be27146959278868712348f0431b8a42178c17b431989fe25b218bc1af06b90bf6018801f02550b1616281170232217a162c88d022a2602129c253055712648c2428b89322cca141c085087a31c209ec13d1e6a3c6c12c8f2c84a72e0424b8b38843f3aac10f8f5b02ae390a10fc151029638ca10dc2bf06d1085e2a985ac83eb0a0c37b41dd9afa18f20edc2dd023a2a2a0d1c48b07b2123a0ccc1a709b50646876862883170a6463c417380d20f745e6416982e63e6209ec13d21f20974852413d84be096c84e40b785261b62009c4150f762ab2005c2c51da2086c005400d892a2af2005c00d1c320b1462e870b0026002c0a080b7027a3b640068e191dda14d476d8dcf2452191c42b8c5d07b23b8a002c061000904f609e8edb052e3bbc05b870f001a386477685ab0dd23b5c34a810f0ace1a747738bdd0dea19ca09ec06d0016490c7738169027a3b920b4c06d001610d40b4413d80da002c09e8eeb086e05a637980d6827b01b477680b7001a3864005800f01ae10e4777852d05021bfc338410f84f60aaa05bcedd1dda085c05b800f001614bc29a8eef1dca0a4c34c40b7801a386409e806b00da01bc0878ed91dca3b7c11a8ed703ae00f40398647243e48a417e80b7078504f610b813d1dde003470c828b1db605a46e792290c8e062c772842f0cdd062e0068e1900e600fc1628ee3079e317209ec00f00160362006c6fd0dde00347778ed7027a3bb438781d70c4a1ada006ceed001e01a4078800b031610d406b870f053a003476a8013052e0a6476c8edb1dc20d5c3778ed70d120c640ee83010dd5062e0788eed001e003476a806900163b940c8818b1dde10e406b829705323b6476d8ee11b9e348434e8ecb0e0d062e7728eed0b561bbc1ed818a832303c4776800f00d2002c29a852d1db23bbc14b926a82d33864162810f81c23b543878edd00163b7c1b38df118b9036607b81a28027004c76940218a4e089a009c55b1dca0b14768806303ea01f40c8810f1db2004c76e81990e1e149c0108eeb085a094c35e853c8043008477080290026008c0cc810f058a47f42ad8ee501b2109c77386590a9903660108ee10052004c76e80d90046002c38781db01ae0b14768819100fa018c0fa80f925ba48941a9831702d212a442040218026008476e401380263bbc011802900160a4c1fe81db802610e4777419980263bbc21c800b00263bbc76e80d90052008c32d80d680430364387810f1db20b147688021058a3b44011802900161a0206cc70f00263bbc0878ed9058a3b440c8855b1dca07d407c803101aa0a647708edb06020c6c0ed863302d2109c2548aff1dcd004e0878ed9058a3b440c8855b1dca07d429c842f0026036476e870f06f60c0433a8ee081b3004c2ad8ee5021e3b6429c82c51da2087c76d40138ab63b940878ed90a720b1476880f9004600a4005801301b21c3c0cc80d71dba0c0421b84331dc2))) (q (q (ReplayFast.packedGroup 6 0x4a8234cc01724ed1a3600b926686af005c1ab4661802e3d122eec0170da516c600b8bcc8b33005c709451b802e166228cc01715b911d600b87a8882f005c6954413802e23721f9c017127d0eee00b83ba8783005c35643a5802e1b421a1c01707e507fe00b81fe81af005c06b42df802e466a01ac017006904e600b9194819f0fac90540cb8db20b7a05ec575196d01be2f7919c80db15f4050827480d7005c4a54069802e1a62013c3a509110096052817b025604bc08490208047005c0918f04802f032c00b8023002e032c60a8781002d008e18792b10196005c189801703da008c3c080cb002e33e43ee929b25661f8c41087d88047005c60a80ca802f01bc00b851b004e008c1dc80251b8a198436e40238196005c28d8023004a04c4186806d00d21c92012c0cb08ea146415d80bd002e01ac926806b004a01bc23a8661030a108430f406b804a146c0658475038e01ac3e284a70ee901ae065806b08e9009623a80cb0bde0094035c1c70bb9009600b85ef0a32032c15d80250bd6084c036806900d60d84120406b80d201ac067871f18e633fc180874c819f01b403483c080df146c06584750a320b0c33080cf00da01a4011801700de0c341b38235026204e492c8ea3030a16c448a861f00d60d0c18083c199e2053460b434381961464037836706c2005c28d8023061a04c4034813908ea061433080cf122a187c67f8c8902a63092035c06b00d2329c6368153181104e628c806f002e146c01180cb061a04c423a82bb017a1144053912080df01bc036806b00d204e48038fe71c86403c80283750a6a00fc7f98dcf0d1a48a435e8647078a02c4039413980de01a403681391d5e3a9c7548e7f0a6a0dd4034806d1cfe01bc75483c10d7648346e78e8e827301bc03485190de2032c2f7847505861984036806b029204e433890cd21963e5c0e3877f007e187c92c8f1f0826036c24690ce8273032c378834300de05342d8813900da01ac1808417226a22848998af706ea00fc1e086b5183643f220bc51901960d9420b8d6d20ee00fc1ba853507821ad460d90608b63146406582c3053a1d943ac875f0ab216c2378c0170a36008c09884750a32032c15d82c300da01a40128241042635ec0e38d3c8a37032c23a8519057602f428d86f10f1617740e384511a811bc628d80cb00de01a4186879f07c1146e1d787e90a320a7428d85b10ab21f6228dc0cb0a320b0c3f1447588ea1d44378874b0e5d11d63f4851901960c3423a82f900da01bc17a82190ee2146c30444758fd2008c00b812d01960c343c984930a32032c161806d00d601a40ee87510fc60d9423a87d90ab244d233ec3750cf91dd6330806f00d20f8436e8b0c8a37082406582c30eea146c3d387758aaa1564418451b81960b0c104881e8a331fa43bc87d50bba01bc03483e100da08fc013801708a214641dc85eb0a361e5a28cc45b00de01a41f0839300da08fc0f686610046005c01285ed075e4adc3cb826d0eea1e840958a9909161e5428c89131886158c3d987f507d620623d0cce901951e660d584e68f2f198430f4779819601b4034830d04850d7e1af82f48eeb033c013857d07fd1c7e0a68147180d11d603780691a290d7e2f2848a869b13540a68096819b1a7c2508de8819711d406585dd062203343f440cb819a032c25287e8819b1f54065c0cd01961de43f487e300de01a43c987ef07c21e641a683af0fb1033606687dc8197033423a806f00d20d7c38f883907c2116c94685b50dea032a38fc45b0fae0334067806f00da009c229871f0a960ffc2da80cb819602f40e887d7019a1e5c0db877509361fa23bac06f00d236147349083210e41ac2138efe8e3f47ac41a435f88b60c442ee40cd86be033422d87b8819b1ec43cb80cd1052207c6ec8758819b1c7c0668527019e16943d0806d00d61dd43d587af1fde14e481747af819a032c1a8806902a23ae475687ee8f5701bc036806b00d23b140a88fe88f431e5c2a9884d1a521d7a38fc0cd0a4e033c2d2806f00da01ac034871f0f763fa40ac8e4f0a6a38f238fc14f029a1eaa1afc7b10f5e1e5c06680bd00d601a441287a106be06dc3eb845b05921c7c72047a180d211d4293806d0f4208fc10083148f430a7415e88490f4216c21afc82509f201a43cb806d0f7a08fc14e835e8f7b2094034806f07c20e4c0f685168f631ebc3d887e88f7701bc036806b1fd6360480e47b18f6201a403783e1075a02f406784612166175423a80cd00da0c447ec82c9047e07b43978aa10ea11ec6037806907c20ebc3d7845b0f72032c05e81d10fae1e5c037806d0fa206dc24b87b08f7321dc19347b7a2d6437c29a915e8f5f17d43d790e70fc51ebe3cb80cb017a01bc22d87d703a2126c0db87af1b091ec682d87afa10614d484547ad865a428c8c747ab80da01a46ca8e868a3320c428c88168f4f155c40b47a18ab2154c41a47958bc2175c037806d0a991df6050857d04ed1c96104824088eb1df43ca87a10fd201ac0348017004611d4098821f09261e9c52787248f4f01ac0348017004611d4098821f0f47124c8cb47a18f8e1e5403580690f3e087c08887510c821cba3cfc49f0bb91e766fc900a8f2b1df43f487950ea2465c3ccc4990f8d1e5606580bd00d601a43ca81d10396127c093821e8f2b1df43f4806b00d2) (ReplayFast.packedGroup 6 0x26c23dcc7b912691e9e22d84e10efe00348f9809d0c0a124c22988251022202c22f876d103e208c0888a990f4d1db6093876c904b1dfc302849308a6138404e800d001e030c3b6880b0222049c40f88238936267c5548a90903f155440f849b123d207e85091eb1341206618686e88eff003440c877f0c09206622d800d0fee2972409d03d0dea0f82408c6970aaa1992270c45b09c11ee65f090a113711dfe3bf855509322d523bfc49916b9138600691f309c21e5430547739472155452044e18ee6297424984e10da70ebc3eb44e194ba00343b986d310161ee42aa84e1212e46942c783e309823eac4de877e8f731ee424d8ae08f730cc43dc835c8da7003452e880b0da61dcc40885550936227c3a5899e9023202c5c286d30936204c4d0480b8936289c2aa8a248fef0a2c2aa86e489c313845008ae88fd343cc4be47bb944e12544ff44e18fee2f0c2708ae88ee7180c12986048da725a418690e5033e4a8c1be4605801a38321bec2c305570914121859f052a0da2006c45b001a0aac0078ab709260df409386d286fb0aac55b800d25160df43ca809d0926181492a87731552491c0888a990916118c948850f0d2e1e9a3b9ca7d1392428446d437d85562adc2498453001a027400780c30f2a1db4088925515520df23b6c491192a060a1bed255251629f43b6846313922a84287837c8edb0b8450f88cc8dd3049c3c582f50c430ec41d085988247048c10381f90c410aae22d82aa8b7b33645508772865b28bc24a8a0685570aac1968de525060e4c0f6820914ba279c3dd432d88a60cb2091c2f305f2048c2cc432d94ba182c8cb85bd065a28e2310c0230b320bd21e5c60304a62ada196c9f52352281a0bac2c321de0dc40cf83530b36089495640c3818202fc06181c306a60ae2006c7e908fe116c006889d001a20448f58868801b116c3f4817505b200345328316801b202c0ba88250bee182c249800d0f2a0cb419586e923a50cb677887e882eb202c31081750eea221c1ae832d23422a5a0bac6210a4e16a41e5831702ea126c5174175893605d21e5c3cb10311dae196813b092a2a5a1e5c60b14ba16fc90b876d14721dac46b89d9145e0a7c1508249191606cc272895908620f2a40cca5d244e28ba310c80b103e20942fb86210c1620648e984930dd313043748822904b27ac8f589e0904725d45634621a3421884573481f903e17dc006860a903f27ac4f0904313b5207612490629033298c4f588eb0dc22bf2405c80b0fd120468d08892901725a4872819f08b6117c0e647e99022148c6f28393103220743f4845b0bee4a2c305880f10151fa60078811103237941d183b3089a117c34c928b0a4637941c9881d0616160422d87e90bee203c305481d9286216c61888bc9033204494181ed10322a84433481990224a0c0f68de50726148c9458aa103da37b44658c3113d9204640889450bee182c22d9254902f13043aa48119022225440888172142215240bc86710231d2c4084813859a17dc173850f0ffe171a408ca0d119a07c4408440d8ace1032408c11505d9203e24a8988901b046c87d8f14901726144af84e112f1202630585f7141d200e1668d0d0fff118c17046b38d6609c23fdd19714611f365ac87cd179503a6074827289c31d5419884e106b91d4e19887528fef278c43591cf14491fd691d83528fdf464c0f687ee8fe704bc00547f18d1644823f7d22f0726279a3f4c98522e225423f2cd0915351f8e0e3809c8fc3030c16447df8526090a1d3c3a7241d1f765d6812c8f9f263c3e7855712de0fac4cc47db875e127c3eb47d984120c6a3ebc00f0a061224235846d0f911f5615d92948fa7046467247d18bc613dc2b68249180a256a3e7c971131e0fac4cd47cd9e4222ba3e5ca5d17ed1f2610581fb00691f1e1b5834309e91f0608490988a0714842f084888637003c290831b0a02140c094451f8182035423043b79906473423041e780360edc28f83a90bd6003c28e85e10bb617540f347bd892a2c2a3ddd193130900360068ac68f7306bc44146b3a12609ca28fc00f0a4a147c1db86ba88b30ed46068fcc885f413c8ba917d21d244b488b9189136610ba10dd28f0d66086a224c4590892035a3d9d1cb17591ec624c8b308f5f2c645ed47ab874216c23d3c7a716f11ea670b843d198d1e9e900862c8a13142471747a1837a35023cfc44d08be035a3bfcadf1b522b52094c1290efd079e0f3848e8f2f12644bb479589362e0a3c9c3e313791e0624d8b7e8eff048401a465991522d4479089ac8393072432c46998bba1a623bcc2d9061a04d23bac1af1a511dc619c92488ecb43944b4875f833e47940e6475386ba06ac3a94759824e0224369475395b213d23a8c0a103011d3619c91d30982385a369c6d309151b460e383370da24baa3a2d0131d6a053483d44d58dfe027204bc4d502a2025a397c393022240d2209c41304dd1ca609c848a8e4b2ab40c0471f824e4602378c2930d291bb607a81cc87eb0b041fa4017802e1d4a36ec0170e8911c600b847083cf005c0f346d3802e1ca20b8c01702e107f600b81fc8ceb005c33a46b3802e1aca368c0170dd90ade00b82b68787005c1e14283802e0a0a35ec01716ad0ae600b82b881b3005c06c418b802e062a35dc0171389059e00b816687eb005c1fa46ad802e)) (q (ReplayFast.packedGroup 6 0x27c0fdc6030e65005e06c8557001a005c0fd820513fe289c3e98948840b003400b81fb02420eb40ffc60b24d21fbc4fb41fb801a005c1d680d90aae048400781fb144e082422c8b2113a627920fdc017001a04841d6809f89fe23941c989e713ed005e06c8557040a202409083af245e07fc04f8747013a4a2430d84ff040a17ac007820b03f604e400b811f05c6495a102c33b024107fe302812181b21564506800d8bee182c06c8121040a07fc090849f0bee03642ac800d013e2e1c5c68ae31822130419892eb1591003606c81ff0242156431d800d112a2e343ba8ac8801b03642ac812103fe003431d800f092a15c453e8895171a1c645b641ff8242465c20580d8824307fc09042f7817e1e82090c1210c06094c8cb41ff875e1e8c3eb41eb96c629dc5618ddf12010486090809f03d617dc3ed860b09263b0c30187970c822a8408881ed245e1fc459f87530c6507ae3ed831a824307fc0908209001e116417b811d04220f0c20b86bb0636088c0f5431b81b2155c145919683ff0484007845923c2082406c8603232e07fc761820b05ee04b456b8b3f15e2124c2fb875301be31920ffc0d90aae0a2a090c00f075e121c668831b024211ac0ff445596be2d9c47e8d0914e50c665f5855517ed036600680d9001a284c18c800d0c86115431d8d55172e2e244c884fb0ffe380a321c7db063118ee24f875888b3178c16d82dd082e2392133c2671859115622c809f001a18146aa863b001a1154305463b801a116404f86050796465a302c3af0fb111660068899001a284c0068459159e06bc6948b9e8a0f1bbc0a14459801a22640068a13001a003c04f831908b212542834571893e2ec460584692582331c1d083fe8a0f2e7c53f87190e9a2dca24ac49f061a17bc6a687790b1a15fc0fc82070272408222cc00d01b31e0406c44558932280a18cc00d07960362105c20b0631102e2ac87b08797126459b43ad8f4e12544fb439d8aae1fea19dc4930da50cb6196880f12f10cb624a8976802b0054321839c813f102c19685230af2027c9498458813f102c19683ad241e140427b863d03da0034228852308aa111c04f800f04160cec2ab83cb131e26e44608f551e5e48cc4ab869912c90f2e550886d13fe1eec406433b83da0cec461898f138226d47aa87d086770cec44688a3195a21ba19dcaa11456280c24a880c865b102c19d85f3075e0cb219dc33b12ee17cc24c860a86770f2c2f985070e96465c3208aa1113a225c2c28c110b5e3eac19d8683111611e420788888a0f285c301873314b90f2e0068a1313220b14320409f88160f2c04f440b88161564506898b0e962252205c00d142626443a588988797356c46c86a4840b15641024215972215545c4420589362de206cc00d128d027e06c820508a208542f686d907561c3c04f83cb204211ac35043cb8c0600342498315079615542ab8b8887970d2c006859d0f9611942ac8e6b227e0b862c28be0813f0f7c04f42158e1e47cc301800d0c1615c45e087cd0aaa0b82102c205042a0dee1d78d5a842b036410283cb093e18ec409837b0726331c006860316360854205437b893e1a842358cd0842b00341bd87cf0f5e15645798bf7042a28f21e5cab7001a0f2c2ab878087972e442ac8b8486f715542ab86651359081606c83cb040a356c46c860504de0a74006837b0a0d18161e580d90af60814163827106560a74283c00d06b62b2c2ab8ace86f711942ab867a85c319645e240d98c0a3b0c06c809f07be0b8204fc3ab0afa40844d18c0b08d611b404f901685c311442f9800d06f6182a06cc6050d8618ec06c41a3801e175c283813881b31b0c55b8ec3001a181430180d9079a33443ad81110e2e0c54202876d0ab226441748aa9059a275206cc00d0c06003c0d1854b2476036418a824283471c9c3028ab709260f841d886c31d860034301800f044604e40d18e31062a0444082876d0ab2264455482e113a91db61a586970ed7400c0a88ea48e4f2adc24983e10c0a0e8400783b108eb11d419446c3801a1b0c28f81f707aa21148ff84e104dd1b0e0068ab71d860dee1bd87948ccb2bac51a821517d518ee03a83db0e4d181676183cb801a2adc3d88559132249fc59b437b86f615645678a13042a26421bdc98b1592085450641f78872168a006c4530019068e09580350742005a006c00d057a0f2c2bb800f0c0a0dec13885f303ee04e40d1811f02e20e848f886ac8c0b003422f82bd0aee1aca2ded20116f115c63f48555133e12544bd454f969612545c144e187aa1efa1bdc09b06f50f2e22d83ca88cb1994361432da3e21f5a0f3ca7113fa2d3c47c8ddf157d003622d84e10c0a079c23285eb0ae6353400691f30c06003c229845f06ae006c053862f0c16153c19685bd03da1c441a583150ae21dac498835a8c5f003c31741e78ae6003c94b83af03ce178493786ba88cb116c30284e10ae6003c232876d042218be104866088cb114c30285eb0ae6353400691f30c06003c52e84650516117c1ab801b00623fb4053862f06960c5431d862b1e6e43f4297825b04ba432488e8229214d18be18587110b0207b4301849b0c5e1e9c550833912a91e9e24c89fa8ee72dbc2618b7a8edb178c16d82dd082e3692302c00d0f4e117c3b984e10efe181424984530eda1ee42aa8be71006) (q (ReplayFast.packedGroup 6 0x15a63ce8a148a8b0f1c1c19286840b0814303451989ae452a1fcc2430a8a0f82180c66122950bfe1868011151e1b4a0f0c5f7168e492459e4011812208040f0809d002108162ac8557169a4afc5d54011850a02440f08089056a08dc1048201061a17bc1e18011182a094c2b4820503b90bde23783f905ed08160de845880230a1404881e10782022416082b5061a129c8ea85d70022081406b83fb097908160de84b9034e23ea008c30d0122078404484a7041233e41e1822909a6081417f80110a321b9c1808a0f0aa6283228cc6610602284a17fc30d0122022425384d3041233e411b81bd05fe1b9c6ba441b88320e42102c30d0122078404484a723aa174c1e18285056a08dc10482010bde116418681bd073907fe5da8ca916b5078615a828503c207fc1028532873b3abc83b814d201d07fe0f081ff061a0e7467c87b905f50e7604881e1050a07fc28c830d0402082434881f9040e1aec16082b5046e17bc25382530ad245343c1839d021212f471d828303b90e7612984a71652134c006871909ae1e9a1a1cb1b0686106c1ce892d04ca22aa20dc5530ab222c413289328687383445b8265127908161a38ef083c3024414281ff061a08240fc82070d764b3c11b85ef040a0f841dc84110836078430f420581220a14102829b06864942102ca8f04091b9e37386ef0aa648045c646ef8ee62e52373c6e70aa62de2373c773179d0bfe3308d74840b0c3404881f9040e0a140ff86bb094e33e424985190212080410486910f72469c1148dfb097e0bfc37781ab06ca0814373873b09c61f2a39dc55309d62dea373c73b0f964804373473b8aa61dcc2758bce840b198427182048ddf08a411b8d750eea1dcc5ae8bb724b622ca0ffc091259e08dc14282ef040e17bc018812d00d60e840ff8c1507170e2c1f041ff8122081c018812d09460a1403585ef05de08dc967838b061a124c0ff44598c3e146c2bf438b878e10ec1c5860103c2179a0ffc031025a0e8411482b5046e1bbc30081ff03ee331c39d800d041e116239dc4d30c0e083c26b918c877f16bc5ce41ff871e02e42f34091861a163417982db01220b0c872823d02ea19ba048c1ff061a0be404883bf0efa1e8a26bd0ed17410efe18684d681230c340ff823d0f7e022417985d923aa094c253809105b61b6c186858d0bde0be417985df0bb2178c16d82850e7647541e391490532005c1b783bf1e3224323dfc30d03fe135e2c686d288b32e840c8c909032107fe22c8089061a0bcc04885ef05f2177c2ec85e305b60a1439d81ff23aa129c129914d001a135a22cc30d050a024403a82f305f21b3c31085e509120c3417985d923aa0a14048807505f21b3c31085ef0bbe178c16d873b03fe11642f283d707220f8c3df800d041e2e649058b8a8f7f0c3417980910bde0be42ef85d90bc60b6c142873b03fe4754249859d0c0e1efa0ffc3c70f2902461868091061a07fc12247cf927a2fec5578a491a1230023e6c439190507fe18682f30bb247543e681ab03fe094c00b84eb17011f3618683c303fe0b7625381dc83ff0c3415a87bb05e60b6c16e828503fe0f1c0fb9148899b133449547cb944a2a445e1891d184e2f22266ca3517d61f945f141e1815a1594266822903c11f064398a2324b6281a3dfc20f22a51c6638c8a448f770bcc12082db044d1ee632c91bf11f51ebe30c87870a6e0a6492544cb8312132a3a6d17f0e9a4462000d12f20a244648b18fc500023d423d4c61721ed1e9e8be91890ace445a2dbc5b70489086e10d8da08e332ffc45a8aab0e322eea17fc2ff21a91e8e1b880a504dd1e86387836e8f2f46fc1b846bb8b321aea3cac23104311e062eb83908ef343440a88fe68eeb1dd42978535228d1dd6866852d21ad1db6484862a861f0c3c1b84753a1163b340a6902a84371d5c10d42ff9d12451417f9152860344ec806830121a51d362b3918a8e8f00c400f812c8e4f1b3c17c470f818203440e646ef8a0a152c7bf839085330a643fa46e984861b6e33783688da70dc43af83688cc319845bf46c38bc60e4235dc12905e91a962c18585172919965c081b11135198650e8b9e8cb303545f74009834e00240cc41d385e60bd402c81d289af083c26b4275810609d2321c921157918ee01982bd02e24b121fcc3f90979047e092811f0d751816124858f12b117de4fd89ff140e1c6c4fc45f397c62f6c6ec8be689af16748a7420d8ae6135a0fec2110cc1076e10681db03f915c60a192630216427a205c40b035e402456f40898112206226ac61909a911562f084548aab02243744485890a1f0227fc0f50db5126e0188fec874f14041d3449588d62d0a243c061187d05ce028817288db00fc246431d81ca0c7222ac38f1bf50a2e1458b92881722040db889e878710140a182dd05e90eb666387a907fd016e02d83b88677027c668431b8c063314399420b88aa280a102c92317a228ac5eb8d09152507fe094851905f107ee12984a7229904860068cc480d70c342f2846d08d601aa00bc00d002d03663068609093633ba04fc3b1074204a409c8e30802f17cc304400d81b2155c090800d002e1f6c04f81fb13fe49fc4a441fb83f6048400b809f001a1f6c0ff41fb802e003409087db03f5027e006801701b204842ab87db013e27fc24c8808813f003409080170fb6) (ReplayFast.packedGroup 6 0x46ac0dc83df02dd06e60dc84d308a63f3a0dcc4b92356124c09d80df08fa31ac32140298412081c09691cb021200a43a382ef03f200040f685ef03721b742f884b9098211041a581d3227a167431681cf110e2e5483c852d20f906e61a584d3037207fa102d14d0012452a0f0c1e116b9077628a80090c5a474c2fc8a0e83a71a5c23284f90a2a154c33d41cb899e04a20dcc0df03720f3c19c833116e106e633d83cf0eaa2c545664129951e04a20c8c16f03a60bbc5dc412981b20804000834b0412073c0138129039207741298237045a2fcc3ce89dc827306c40d78ae481b3009c17c82f301b21c9a094c027094d036603a8001039e10140ee85d901574754253406f84a644e2013c06f03f2081c05580d919ba0324062849f06be0804000802700ee072c8e140d982720cea013c61505de127c01380bb018a003c65881cb073902ae547806f032200040fc8207235602ac17a8129001e0362094c139037103661a580d881571794177848a804f17bc0948139004e0e84055838a83232a3c000821905ea06441ee878883231794102819084330f7c20284a300020d2c0e780170a5605ba0dcc1290742122205fc0bf037101be179858d00de00042ec8a3b06960864310800f056a44f210cc2f30bca01bc24440d9a27a0364295420586963374102406f85e60be424f84a3080a0bdc03782bd0aee114c7c5406f8002073c2c6834b0bbe01bc00b852b02de44f442283d7043208c41374219802e08642ce82fe85ef0bcc2ef85ef07be16dc12280f705ed0bfe3ba8b9285ef00041208245051e0b22175c8d513d20a8c52442dd81a205dc31342db96c2322c53a42b5802e14aa09dc13b17fa294214dc52b050b083c89f42059962032406281cf09b205bc6ba8cbd0ef6326c3c841ffa27a002489d41c98d22050a0bbc0d1017e0b2204fc909012330445cc406b8632155c2ac8be080131b9c33040018012116c0004009861a00042f780090f8a346417a85df132d00260488201061a00040e485ef00d64a5411b80b9001101ae0008091050a0c3404f823706d20dc40cf806b068a0b7a035c29b00020c34048809f046e0da4142837103f201ac30a832b040e04b4084811102ee13c425c8b9d17423c2414581fe82ef02440f68209000207e4142806b061a027c11b829b06e21854103812d021213c425c81770122082400081f9050a01ac088820514ba22e45df925b16cd0a6e000830d0122027c11b836906e2072414286590316138210fc9090c59027e048830d05de027c1b48371033e384414a824282ef0a2c1e588210f61027e0008285061a0ad404f829b0f8d027e048800103f20a14035820904020c3404f829d05de074c2798615092607b422883430739027e0488001061a08a414e84930c2a05dc63f406b813e01ac668409180020c342f78b210b1a17942ef85d90bc60b6c241833b01221f7403a821f061a091210fc001061a1634241821f05ba0d943e342dd856a120c1b5829b83820b7a10fc30d0002163424185ef1642178c2f282db067617642ef80910fba01d415a829d0f760c3459085d923aa0f4c249914902ef160455b83be8123072494a82bb0013071c30f8181083e3502000c30d01220804104820700120bd48c085d923aa000422982c314aa1d940e1855502ea029c1be83df04a645343bf8f3912190006186800905ea17648ea809104020bac10385990bc6177c2f2918103f217bc1e1800102ee19bc10f8555094e0c0412183d5096e060c30f839f0835087e186800923021b4c1868091040e00248c082f504020bac2cc80010cb21d7c1e185d923aa08dc16e8495190505de32c85e30bb20f1c92f4001861a00241e182f50bb2475404880010aaa129c18083688187178c2ec83c7229210e492f4001861a00241e182f50bb24754048820105d6081c2cc85e503f2030c17b82ff044e0c041b7829b091612e4129879d0f82087c8f7817700010c0611b821e85ff178c2ec83c70432497c114879685ef0c34004809104020bd42ec91d505d6179425381918c42123a0bbc00d041e0642061c2b50f41008e5ff8b2b16d2387c5f6401189a61462004c09105de082410081f9061a0d542f782eb0022114c1618a5521de02940cf817702d6008c093809d018619641a981750012062c95a837d07be305412986010ca646cc21784d70efe44bc88c8f510e9a12b20bbc30d002243bc52a819f0dd90226124858f0ad90046048820105fe0274048820105d607e417f8023040e004417b84710439004618683c305fe049c048820105d607e4011816b01120044177820906aa17bc2698177182a094c300830106d219bc32c86b101661b7c329830f02f60f04217d12d22fa3d3c8c492cd222d0f0626b86e70c0d0c3e269842f0dce4532180cc1504a6134c1804177861a0bfc093809104020bac0fc80230112004410481ed0926129c8ea830f0dd20da42eb85d50be206ac1ee83d706560e441f183c102ee15145c684e510421bba0bbc177170515163168f090ee505de7848ba5168e1dcc0bb43c18cc213945bf42e18b060b82044c09105fe080404e8091050a0bfc1e08201011211bc17b821d8e6e12e2044c2ff01120c3467c85ef0122081c1778285023a0f0412984a707861af4008820109a6005c3e784d71c0e44b48c385450b56175c8c4821d0532))))) (q (q (q (ReplayFast.packedGroup 6 0x246000806f026a006417980770012133c49781c9002e14ac1a585ef07be00b42648243044a05bc0df845880ef08a42a587fd030901be26780190002030c013c1230192031c00b85a3004d002600c800905b204d404e406da356094a004c019000200240554027801e02141a588430a561da2004c00905a60024036801900de1554000834b0122009c22991ab23aa124c2eb85d90be217fc179913f03da01dc05b80bd072a047205ecb85170e32445c640b7816e2c3c2c78b12816f2c7c4778a6713e23424592407783d618b426084b91a7101b61d1820c804f0064000834b00de002404880bd002e117c096802707260e041bf839f192a01b4011807709f2144c28b852d22b2441479f856704ba24e2036c34b22d644348af8f57016e14c43154027803200040378009002e15541a58091017a117c1b9801f08a60d2c09680a70252008c036807709f206441ca85132206145c79e81ed004d064655c89f311e2377c5934129a2ae443459191e31ead02f62aa8031078e1d3c2a582f3045a050c25380d8816f2a9403bc93317e22fe46848a3e80db2d845ad858f16d1008e69a8ab28013008c1cf806f0046006403683a700ee00040488009017a02dc26640bd800201bc011834b012201dc0048017041e02f41e991aa817b0e9c38984d3017a456c8b391550a5a144428681dd172902f633086ef0b063c245cd4009874e0d2c8b587130012134c8b440b785c22ba42f98a3280db08040364077804601bc00c8505073e0f1c0fc8af9032100a62d58b9c804700cc000834b004600a404880b7040201dc09440b7804600a4000802d07aa0b7428f85330c4d01de03b82f28123000406f40778bb2072c1eb8a3a80530f1c011c03300de006403b80230052024409a82010bb2072c1ee8a3a812301dc011800107b6074a014c031006600b420b85550002005c1a5852b041e00a410081cb07ba02f2011c031006600b403b8417070a00642aa8001002e01bc57c874f0a8e14ac09a82f30be21f3c0f68091004501de00c855500ee01bc05b82f3041207e40dc81e103e628ea0f0c01900ee02dc1798001026a01bc0fc8555041206e417a811103da124c06f81e10d8e0e420f3c52f0a5a43620e9c51f03a6189a0f0c033003e00b4231847108fa07840f38821041507e628287810a8d07ce2eb85d5072106e60008017041e14ac1a580b722ae04d41a787cf221a3c247ab40b78bca1b0a03bc06f071e02dc57c81b900ee450c1fd8460837310cc641851f0c4d02de00c83810f160e3c1f18001002e01bc1a5852b11ca064410780b722ae45ac100834f00d642d484b851117c906461c0878b071e152c3a7854705e6129c116822907f102f61299164816f005c014c52b037200a2037c019000201bc055d245024501be00c806f0156110c019881b016e02f48d591d50bfe169c1eb87de817b0b4c000801707120d2c29584bd032102de03783c70b3902ae0428387024501be000834b015602dc05680bd00dd04b654e8bed146e04b4496411d890211dc23d406f80de133c2ce406f80020d2c05b80ad015632dc00b87fd247614ac0378421003200047ca406f80321e2c253806e816f02ac2298019000210fc2d187fd24760a5c05b8595196d02de20c8f94815700041a58019015602dc95991ab23aa175c2ec85d50bfe04d417982f5039207e4103811d0cb607cc1c883dd01be05bc33b91ac83e7048c8db80c70b4d02de05b82d30002006410c8759016e04d41298d190bc608041a580ab1fb207cc102826f02f62fcc10fc01715a108162f28795183e12fc10241f38f9a091205bc001016e0d2c05580ad0bde0a1205bc219016e0f6c10f418585260b2205bc001069602ac05680190bde0f8415e868b087202dc23081f3048a02ec07a854102460e0c1778184843f10e410f42bd8de216943f08626843300642aa84a6815700640428123087e355c00085ef01560bcc104828f0be20f8c2c080df0c5608620f5c1eb140d08665cd920b1719037e10c80de851f007c01980850dba1002055c019010a048c1c0843f0bde177c055821f050b16cc30f421f88c201dc1f040ab8bb20064042812307021e2c0554219879e0ce46358a5283ff3ca426d41f38a9602dc12141d381ee0b22075cb650b0a2da2021c0eb04e1009e00b8f5700f614ac1a582e505e642b4165850f008609740ec80270e3a23540f985fb0cfe171c23386128373005c107852b0372478c5ff8b6900d633cc59541cb848a19ac12041b9802e083c5fc8af51f5628fa0c8c4d709a6442410f8f5680532a7451b8be505aa00a20bbc72104921e32096cd0917c900a654e8c8b1259009e16d88fe80332a3c01480270c2a00641008d190e4e01d4000834b002e14ac20280d909e605ba00cc02908b6006204fc09f1739006600c82090392000401381ed025a0d2c0bb80d9046e08b40c88b3f2006053c1ae419186961e748928ab705d505de0138001003207b4104812d092605dc55b822d07ae2e843b685810a962e747848b9282ef000400c81ed0412009c014812d069613cc0c8412d8d2e14ac0968b3f0e660cc4319412d8b7619ea094c0170b3a0a12035c06b0e5903663b5913880330004013872700ea00640148245048205dc14782de80532a3c0e5812901b2009c1f780010696081c0e78111025a1d1c20281090052) (ReplayFast.packedGroup 6 0x4334007806100ce01b4868406780e2416481f90cb06ea019c0018f1f008a01ec0fa8bb103aa468c25590d31fce1b2c07f8fe480c304bc095810909110056088807120b243440a58fe72362060c001c003083e35246a5861e8007005400180bd0481000e038905900c205ec7cb80151cfe055c86883d3219a0f64865837521aa05247f392d9045240fc188819d007601f407e8083218e038c243864b000609e43468774802b030c038905900c240fc03e817b1f2e03f407883db01ce0f7c1ea90cb0922434486a90cd08f2052c03383751fce00548f490c70436118418684390b56435a061c07120b201840bd8f971a92352c27983ed0c3e434406181571cfe0134135823c80c301c482c80f103e639fc03081cd09e643440ab8f9708a20292030c1f31cfe018446c90cb00e241646a581870342067c0ce903f21a643247f3807d02923e5c3bb80a5218e101c20a80e304fe433c1bb84290206156a0f9c07120b2013442283df0002114486881f3025e46c47cb814b1fcd0c460ca92d921a50c3e25790ce861b46648d58b9c860f43443bc815709563e5a038c0711cfe0c347f3814f060d005611b9091217e012c28881d900290c360388e7f080a3e5c0aa830787be434207bc001026101e61ba8079077901c603881ab02a63e5c202867081e303c407b82428603327c64e861e85ff132c2774179a44605e217ed24703da0d6c14e92c483b706ac0ed42f7a5a20a74342877c85eb005c08b42f38bfa17e45264201846a46aa013c20105d5002e005802685df007472e42eb8002262a170c6c903010b7666983a48573005c5244209841223120e1c2b90386035a011c33900461b8a16dc54f0e550b6607491d68103019c040842724f50b5e1f3849085ab16f45c642d380020c52164c14f02a239b215ece1f03da1c2a151c6b70bb63f6214dc1f105350a7e1a580ac853700044a64285807621e2061c26d018501de03b874484cf194c3da424d805e006c1094229a19a10b4869417782ee210a10cc4930da2094a10ac3af023e1472074c0e90d65084627e856c841b476c45b420b898241743b0420991fe046c42c420783e2290a005c00b049a097c7cf4205822a21620afc15f0641080e17e8494836324940d88858824b04941d8848e827304e40b74201937e154c4db41fd934e125c4c141f98f7a2c0a02cc0590425034e041827281a3034406985a680bf026c10180750762049402f41f58f561ab20f9d0210e46268a0f5d2d70e1107862e987f883bb041448b41db9f362aa20e4d2df02fd06968ae853921b904b60068001034a07240d281db198a04b44fb41db998a219424c860c83a71abc09541c98c1a350c3978f688373118c94841b5800225120d6c001132106969348608832700ac31d4069803a01a20c8c43f08a906163b7860e804b014c0124069805601a20b9c3a102e505be234821c823f178408f848e8273069470b40b3857602ca09ac61f0bb6426a096c11b1ed104a655b8129001a0c6a094cab70926027a08ec395120d03665d08a810ee22852061c53d096d02f602a8266816f28542fe8b9281472d241ca8b16813f0ebc281408990861c043c687210f8619b4402407f91fe2c1c047888e80df14445c54065973a2e2c2a98b928087028c80b4027849a3e32011c49914d900262ac8214800300040218064800300040048311151e027c0328209002e14ac84d85e309ee15cc23f92810696009c03784571a4a01fc011894111763d5c595808f1e45008e01180b7062e22d404488b0816f0c5c42c402393ae008c7d5407f802e23a457a8afb160202245304027841207f4108862f0106009c390406f80120c440008a8f002e14ac1a5806f06ba06dc0d788a480df073c4748afb14c202f440e406580020194547800906220ad2032c0d900022a3c1a5809f00ca15dc08e4065802e00241888ba100120c445478017016e0364000834b013e01bc0b5811d0aea01944f9876313ae1d9c51b88d5148a0d740d681b504920d6c4ac8c8b11be0a7c2c882d707d648641914065813e00241888017016e16a40948b8b06ba06b40da82d50bf60d6c315862d050210c418380651ece01fc0fa80c323ed04a60048a8f0622048e00b8a80823b17bc65b8f1d22f202b2037c0b700120c4400b806f062e21c2037c0b700120c445478017000201bc18b88b50dc2216206cc0b7000200241888a8f002e14ac04f80d917a62a5451686e1124a08042bb90e081b302dc000800906222a3c00b852b23a1030e27c85fb0c560c1c3d6852f0a2902f609c88848087082431e857b03b6356c1d98042816f00040048311043d02ae2ab8214813f00241888017174200040048311002e02ac00482d90622005c5d08a65002e027a055c52b013d024609c88a7114901de03b8159029e391203bce6702a23f5a037c87b062e2982035c3cb173900c62dc86950c4d00b600e81ca804f34048854019806237ea004c00908b6006401682d9026a163400080270412002430a8017041e167438f915300d601bc1458b3f0e6637645ce406f83262e2a016c027001200041a580170b3a185414d4027951e00042678019004e0f1c0008009099e006400b852b00de0bcc09a802d05ea049c49781c90696024403b854b045a036203bc077247602ac11282de815714ac1a58569167e4a9c5ce82a32239)) (q (ReplayFast.packedGroup 6 0x3d4c12e825b217644c411a914e81df095c2608431085a10a40588013228e3d24889825b04ba076489440b18d8a0f4c0f94055885a10c402a81d52059015621484c100aa03bc8124055800e10b412b80b1203a330c80380551ffe16d411a8d891aae0f6430f85210afd02c621d80b10a4e150c0f4803b07a63fac03986472452373c7fc41e984ae0f4c7af8e791df60d04800825b1ff1077e31282f11581076611a90b683ab0f4c81140ef87a61d2202acff504ae096c12c8ef91fc6015407741cda1720fb47ba4163810e3c6412d910f1762215c32381df02c61cd4082862482c712a40b19046838345b489381c11e8e096c88841c184ae004a0dec5a9032f149c006855e82eb00044c7413182620f7c60a413199f20aec155404d93122df4026412d8aee4aaa094c7b11715045e0888a86821325cc430808f1189041e38783ba80870ed42bc80f7074e385c021409f802e027a07fc49f03e9027e04f87ea81f7046459740ef882a2ab2073c1811c2e06840b7409fa46e000404f40cd8222033204fc56f0d7d022e00089608017002c22d90ef068e0d1452a80f5039a199c3cf400b82ea0df4161808b047a0f7c005408b8116024411683d5089a059487590ee8123005c5c9408b99f2065c1be40698c320a7a031c2d3039e41dc028c091025a102a027c577057e0b62026c2e7131101063a9803585920c52008c1bd06d9002e60a8233001608c41b880ef06d20a540cf8011045a086c073803501ae113c8df87e30cb100d600782f880230f6c119823100160dc42ba8369033e0a5490e84488017002c02782310466000460a8011044a0f6c24880350da20dc417a8fb90382003c28d403586e2124460a80350b2e06f428d403585ea03fa008c00b009e08c41198001045a0894111801101ce060c116800b006a005c11882330002013c11282230022039c0058223009e08cc0008c1506aa08c4116804705ea01040078050808f3214643861e806b08b411882330002013c0058225044600442bf83db245d0046045871500a21b4460a801104ee013412981e90da211c401a836f037a0c6a01ad24f0439004638a80510da201a42938c1506d20dc42b7924f001a104c2128075079203f41298fb52152402c8a0804700c603ec0088373078a1ad431181d921fd004601a849b0021022e422826e80d31c5460a8fb900d2014417a4069982a1b4402881fa8017013c1188233182a022c017806900161a041b8813f00ca3ee48a6814b201d01a6119809e8017005c034804f046208cc000822d182a002c22989a3020e3ee47d48fa11f2209642c5410780ca0944855912304b24402005c069009e08c41198001045a30541aa80e700160104032809f813e43ba020c13d1e76448c8808041118a09ec08a8678813f022c110802b046629540cf879e8017002c1818641118901a604582210056013c1188233000208b460a806902520da41b883d11726067c07780d7013e041c10c811703aa10e47dc852d1f75041e7da8f6b04a1022e11882330db5014624880510e51013e118823306e2041c0278111046200041168c15004a0c840848485026204ac281846b037a022c01a822304420ca4137879f063204f4013800906472aa454043218466013c11683f10d9e06f43688c1504320c6e60a821d03d3005c008417392122e82045c08b06521c541fb4107809e08c4000822d182a17940f48107026204ac6af817302f607d4007871505f304f417c4173809e041c098812b19a605ca18cc0171219042e2e0810b0bcd0c5672781591fb90c4602e86a08157406475e814d20fd01960328009801202ac5c2430f8ab22e4a186c5c30a2d0c1e08c90748607005c46a416d864205b455442f9802e1c82179c27b03b2316214ec35b248e0a740f68270854f0cc4965835d054e0b12085c10b028502de8f980b6832700bc0c94069805e01a2162c2cd1f561d5455091c70862063c6b542158ae6085214dc62909821e4c2b5426b81b6311437c4251918a046447f4241a4463d7208fc11f11a908a62ff869e83fb149428e85010f9107ce0f98429086245ca0f9d16f085645ea0eacfb105f2045a0cad2d31135061e1b382d28193031c06485a682cb1dd439c411f853628da081cb0117b206cc45d40ff84a63ed207ec4050b8215c207bd211076a0fa408f40f1822e1fca061c345058d0306019801f0425009e52380268127038c128803d0d0d019e96c806680fb129c03dc2531c1101e6353870880e317d4179406d81820a4c52f40678b8212e2030c32d03f90126082804f01ed005600b84d6800701c482c80151cfe0c1c0018f1f002a39fc038905901e2012418183d307b243341148079219501260b5807120b213cc0018f1f002a39fc01c80db1a92352c1ec90cb1b6a0f4c38490d504864334323864906ea487c32a8c350126435c20387cc802b0f7c1ed8067002a1244027800100c10056033807120b2005427890d321a20f6c86583d508b6185486a90cd06ea1b2c35a8631000204bc7cb82c50092156408b4067a1a20f6c86580671f2e11e400a807120b213c486984df07aa435486686cb0d7218e4006849c80cf05ac0389059002a13c486983db2196013c1ea8451000240fc86a90cd032a003c36580670d6a4b1c7d1922501f238ec201830f02c900561ed80151f2e013c1ea800121aa) (q (ReplayFast.packedGroup 6 0xdc022822b0b9217341e6854d0bd2005c5c9859d00bb091c1a44045806e020c022805c81df14d45c9405d80ba0682022c045006e00242f585e90bda0f4c6198d9b1bb6038c42b864f247e03e464b822b03be356412b827d01dd03e62f485ed0bde0bd407e81491991011601b80f918520114603814b02aa30240a28c0e808b002460e85eb0bd217b42f7822b0c4a077c0978c17020a095c0b5827d1812053c607817b180601140ca867881f300242f585ed02a204fc115862503be041412b8cb5195e09f407c413f82b2055c0a88c6d028a31ca090c00902ae320207cc0f90d3a2f7442b8151197d03e607185e901df06541544083806e17b430e808307a630e470480ef0602189408280f382a2333a077c08307a638240ab8c38810700dc004861d1872368c6f08def007e0dd404183010292333c11580ef0c920cf2077c5e90bda17bc6ae8d7f183603e409f891705e9020e0048da30bda08ac6ae8625067a03e43248c1b1afd01762e685c903dd011e2f585ed070210441dc4037806e30846d680ef1b7a0f346d780470a4e14b495c8dbe808f36b41e68daf0012361c07185eb0bda18742f7808300ba0e046d982851f46011a041c0091b0e038c6d68411010632ec6d940ef8012090a02cc5e9041d00de01b80090bd618742f78d87184236fc140803f048636f40f185ab10ae4aec3238257243e01641ac80471b5e0f4c0ab8db6806f002412180ef08720a5c01b812101e61682090c3930e0e0f842798186806f078c00485eb0bd217b430e85ef0242084c02c80371b0e308462a8d69008e096c135816b002e0822090c0090c3a09ca079c5270012361c6108daf1b6600fc38140ef80120acc12140839b5a107462a4079807e00f4696400980f200240078dbc80f3002430e85d10652003c04185e9045e08ec11a8d5d187235fc633827502ee048403c406d8dca2e2a004c5e90bda17bc03680f3045e08d411d80ef001204bc17a8c7718f631cc603803d01c205340ac8073039a325c32392652452322414481d707a6323a004c0f3047608bc0c4806d181e03bc2f485ed02fe054c604814f1866129c60b85eb0b9a17242f483d308b60024615418980da03cc11d80ef045e17ac2e685c90bd217b40c48cf102fe054c65381511a1e129c1e9845b1a0e00262a6853500122e4a0c4c06d02fe01b40798159029a038411a85e90bda054c6648cab094e1e3c26f864d0c6a03840b585e9194606240dd819586aa0b4a0a9c5ed0bde0772077c5ed0c3a17bc68b8c3903aa054c66780ef060103ce03680f3030f308467d85ed0c3a17bc0d28153008e03be08280ee81e736f42e685c90462000c1ea8daf0a6a1534086406d81e6061c6de8195001a01b40df83c9087245da0dfc0f3030e06546de800d00da03543cf81a18bd617a4032406d8b9a17241fa82b701ae01b40e041958b9e06846dc84b9032a06fc0ec41878bd2061a03ec5e90bda01f20ecc5e9002906960d28cb883ab053411d8c38832b17a42f6861d0bde04bc0ca41cd8bd217b42f782f518d907062e885e905220a4c192852b041e37520d2cc21029a33ea0cac2f5008d0646197829c809f0cac027409f9bb2027a0c7c53d0425050e00b8b3882730304188413583f22c4206ec017032902065ce890d12d62e2a018d17f230e12bc828401b8062116c3c28031018a15cc8ef845b08a60d5c26991c9003611c425e4041821a06443db40318ae617ac09a85730062010411a91d50baa23ca026c19f129d01061008aa2806301041ef804107a601042b9825500620c4c24980010b7210e4322860308b617ac28585a90102149428e81ed0bc2114c2518f751a9a12e406490eb03fa037402680df02720464105404d8002116c0a1804d00020bb43b084e88287190c23e40dd957a274c597408187b201062b985b90872191422d85a91546172c60a8327235608e42ea8da50d160f3487580d10cb6169c37a926303a209e4301850b00ee01042b086cd0cbe487c34e808101ba19a477b814d1c4903767888fbd1e2502062b0865f0d3a093c0408e611cc620ac61e40818d3a063433480dd1d42020474f41399e863adc1279166821b04e45ca40e59f561d542188331059a0d6c1ae8aa1238e03940c7810c827304e45658a0f066200044c6835b06ba03940a141398002024450781a5131a3054249831300162e440e08b7b09d6138c3cd8b8f0b3a47043778b330d4a04e480841c18122000460a84a11666263408c82e9034b00044c682cd141d002e189800a8323079c0d2416383da00045848982813f027c1534143813e0b12002c09f0009050604f864a821b027c6b5410b813e490205ac09f23f102c659388f1049229aa02ad24714f5006600c825d04be359200ccd1f04b6348a003c05501620d0400380b480270db43514007885a13042128429021a001c2eb80190285001e003842d085204341e9825700260504085842d098210a40c8810c8283316c6b9825b1b2504361e98143020a3f040a28153210103be48b812e816b001c2148257016a37dc89580ef1e96445412c81cc81df096c88a40b5885a10a40e080b501de366c6db82571652004c37a816318c503be21684290382130421d8425070e03bc2f28dfa81df40f429d853f000e179c086845324760502058c431085a130421480b104ae004c07783d32236) (ReplayFast.packedGroup 6 0x376c681800f033a05840e882db0cc635bc6a7835500460cfa01bc3cd006e05646ed4037801205646cd8e09001e215c258864f25aa372a01ac021004e00842f485ed0ce636da017c0210bd217b40158673186500ae01080278bd217b422d8252804300242f58037005600d40108027183a01e411f802f253a30ec2d58b88805f00dc004802b0042009c60e8079047e17ac2f4800d17d216ac02c8c3a804f00d4015802107c200dc0258009004e366c6918d8f0a2203ac327863f005e00246918511086a17ac2f485ed0c3a10ec17d806d1b2e007c228845d0736314413880a6805f17ac2f685270071009e01b8009047e00bc01b80210096038c01580730c9e18fc01a85eb0bda009c293929d032e16ac69f8de30a2200e63d8855c804f00bc01b8021009600ac2f585e90bde009c386800d007216ac1408be9257607c401e4039805600dc2f485eb0e1a17bc013802f004200e401ec90b1a5900ee2a9830e807300ac2f485eb0e1a17bc013802f006a00841f0803900760acc6f1403b88f22aa201cc0370042012c07180730c8e48f417980591b0500be01b80210096038c01580730c9e48fc01a83e11a6e00bc01c85ab0566382a01cc10f1af1008601a80210dea37dc01a8021186600246cd80371a6e00f419e8647243e0f346f5802f00560de43818c350a4e01647054021879a002402d80470072057401d802101c2031467b403b806e0f3401a85eb0bda00e40ad804700b6038c01d803d091a09842f685ef213100ee07183cd0bda17bc697848d0076426463b4021806e00ac01780450012364c691803d004221e201cc04700b600dc01583cd005e011400485eb0bd217b42038451088e107404480391b26348c01e88790e82154c03640398112015c6978c470072123202bc03d067a192432a809518b61c0c293852d0b4231a2023c05b006e00240238407082210746998d970176317a023c05b006e00ac1e6802f008a00d400780090bd617b402380ed25ce0c7c02b8de71a66365c1dc803d067a0dcc323921f186a380421c846107e6056468540478bd617b40ad805b006e17bc0238133002e1bd430e800904ee17a42f685ef1a66365c62f8c9304be0822023c089001205ac0238d331b2e317c3c792d70351011e152804680b700dc01583cd005e011402d8c2f063e104402382a5010501162e685c9052e151c022405b80fa00ac0048c1d006a0f3402d800f010a03b4973868b08c2035c0b5825709be0fcc60784f5063a069c6124085806e304c0048c1d0bd217b430e82771806097c95340839826002460e8c0304be187413b85eb0bda056c2f485ef0266005c1048c0680fb0f34615837900b600dc6098009183a00bc0158407083a300c04a865724ea30d47e88c3b0a4e0a5c2d04079982614446144035805e00d414b81f68033002400c8c51188e09646264059852e201a01ac03700121874138803700560f4c2e485cd0a8e00242f585e9006901162f485eb001218741388035801a162c02c8da71a7e09646c1402f806e020a015c02b187200dc1ec804b0012368c19e8647243e17a42f6802f09da129a017c3d31bde0f646f083751c1e10b41de402b8bd2173c0158433086e112c25f801709ae383a015ce09187200dc015802f0012368c69d83e11bde038c01e80730c8e487c7e886f51bf900be0158c39006e00241e68da31a76012c07180730c8e1924914865525d235746bf8093056600bc70a85671bf900be0048da3102605f4203809518cd00ae61c803700121874293802b079a4b946d1804b01c601cc324863108760bec6fe801f06e600bc18084790732101c2048c6704e22ab2017c5ed0bde3e8a015c0370a4e01141f08009047e19bc14a802b005e057428d9253033e00d202dc5e90b9e10cc21b8447185e12fc00b897e808b30e4022805b0a4e00242e685c900fa0f4c1ec854d1bde45dc6f08da3052e0dd4071878f0c8e193c90f923f078a3f442168dfd1c1e02141dd80791a2d01f601b8d3a808b00dc69d8c3900fa37bc01e805b00fa149c00485cd0b9203e46d18dd10a9a45dc071827f008a0a5c03980c701ea191c707921f05063f446fe40f980fa0f82063c19b018d03ae00485ef00e605640448cf702ae0094640407d806e01f206dc0eb16c101f661c8e0925ca01f469d803d0012368c07180730c921954228861d245a0c0406d80a502b2345a06dcd3b0012368c2f585ed0c3a09dc633825f012a047447a40c7885a0502062c00901c60224052922d1901016e02d859d006e002461c8da31a7637447078e1501c600f413f819b0862050205dc1eb0129022600480e301b63142041c009047d016e01b80090ba217a42f685ef0b9e10dc02d80bb018a031c90387150652059c2288b05002e022202dc437006e002402d804b1bc230e46d18d3b01c6020c07a84f108c2101c03986490caa18c404a8c670e0e37f41bb839901f20f4c2368dee81f318742f78e0908f2009418040838012368c61c80371a76038c02d804b1a2e01cc327923f00f300246d18dd11d9635fa025c0791852012c609405b879a00dc0048c391b4634ec6e88def01c600f402283bb09e2147c0398407083a192463386550129011661c803d0012368c13f85eb0bda187468b818d008a109c6fe831f07021044633805b02d20c02022cc390012368c0718140806f)))) (q (q (ReplayFast.packedGroup 6 0xae5ec92a517a500a61d5871709110036229800d0a4611a401f8029198e0f8c00b8b8b0632000450f804480530eac546800d0a4600ac01f8029237a00040e940299816124c55b83ab151a00ac01f8c0b093e0034291804315ae00040958053088e00dc03a823f044a168c122811100ce00a433182cb13bd00a602b8b8b0096014482b802920a5015e1a681b080a3244428880ab0b563ff4834814d1d39012e09e83188087005c1698051039e2e2c83790550a22018a01bc03f1816127c015800d0a460eac546811119ba111c000804305a601440e7806320de41542888017006d010e16085dd058d00fe30b86ea801b0034015cc0b093e012a006c0030c020004605849f07562a3466e861704060bbc02c800d1ab615f43d9802b02e23c9416981ca801b00040068c0b08a602dc249860b00ae2e4a006c3ab1816127c300805908a6000454681110926019c66e863d0af2010c0f6802b088e041c0cc800d058e00fa02cc00300022a3430b80530a1205bc6ad8c7480af02044c9404b88d2039c20a84bc809308345ea4045931e26bc4dd88de807f1674107803f05da26ea01fce9920ce05347fd403d9326045444d4037800626bc4968be9178e2bb491c88ab15521bf454e40359f7e3e747e18f930cfa3f1a015c42307be40e2006c00d242a181a012d2d104b22ef2009c1c70ea100260008987005600240c28012801300044c3802b001230542518b6d165a081c4818313026100265628001130e009401b81b709be00d410381f11542491c4fc80091bea2882004c00909aa272a012c037036e2ddc6948037036e00d40158df5004900de015803d006e00fc0c28a1a807f00dc01e8b77005600fc0228047819a1902022c02b17462e9400d8dd9175100fe5bb8037007a00ac01f8ba300362ea449d8ba6807f08a40154037807a00ac01b801b16d900de015803711a62ddc01f8b41167a37644fc403796ee00dc50c403f8f36282201ec03d006a07c401f90a105da04644fc403f806a07c401584a1064e175c51486f2807b00d40f88aa1143100d6481800300122ddc1728355007a15f48ce80cb05ee07842ed828700d20d2c01a83e3165213246d590970466040201ec02b06aa00f4979914300d100f65048b73013e2dda01cc32f05f900de55d879b165d00d60048a8905ee263a017c12501fd00ae00b8b74804f07c418640259436006c51040218366139a00cc0030db1004e504879b16590026000898714121d2c44840078002258a002c0011361000e002800307aa45dc004861d0b72001c2f485ed00d60a2c02e82331b7e361c2d58dbc800f000c004861d0b72000c00285eb0b9a17242f480071c1236dc119854900c9001e00280130472001a009c003000a0f5c8bb85eb0bd201946de4007800a0f5c1ee80030026001c70a4013800600141eb91770341001e0028def1bc234ec119867d1ab9000e0028003047200141ef8007245a382400b8003000a004c0108233003100860098003000a17342e484c70bd617a4013806480270f540024007802e000c00280070466004c1ea80199ab238242e685c90bd237ac2a680ee80270f7c0024007801217a42f6861d000e09dc00c92a6800f17a400b85eb0042004c015800700de31da003c4930bd217b42f7812f004a001c27a82528057001424985ed0c3a17bc18080250092345c0a78cce80430f6c0024013800a124c2f685ef191a00940248d03029e32fa003c003000a00241708012800700142e685c90bd20f7c1ea8dbd1b6e36bc00380030a9a14d49708b92800f00146de83db1b5a0f7c6db85eb0bd217b41168d270a2204a2002c02108b6001421b80090ba217a42f681ff055a06641b68007005619cc6e5402b8bda17a42f7922d00c2008e00b8322800f17a415a4005804217a42f686730042009c0118007005e00247028d9b1b9637ac071827f033610b400240238bda008422d85e900f60084226845f005e002430e800f0b7212c40c5802b006d001e0178021079a001c0118035197e05446ed403588a6116c2f585e90bda00e401a8e088073002430e85b9089a117c007818b004e00de664814d1a1d008e0108023004e372a011c021079a008c0138dda804700bc003802301e63822011c02108a6116c00485eb0bd217b40118d9b006b01b409a83950285008e017803f0042008c0cd85cf08a6116c2d485eb0bda17bc071827f10ae1cfc0a0864f04ae10a431f81bd027210ec69984bf0a220b52011c0271c09001e01080090c3a16e41e6845b08be00bc2d48023000e367c6ee8dcd01c609fc42b864f247e0abc33483552592344a011ccb10961001e01085a9005e117c22d80090c3a16e401b83cd089a001c6e18d8b19fe37440718857033a46bc007864f03a2070c91f835504f20aba003c0210b5200bc01a845f08b6002430e85b9006e04dc0cd8039007e008c6cd80e304fe4aec003814080470084004861d0b72116c22f8035005e16a42e885e90bda17bc01e8d171b4606748d782db03a22c143318d7f00460d540b0833f1ab900f6017803f0042002430e85b908a6116c22f80350ba217a42f6800f007a33dc0ce816105b604840e886631aca351401180a501121aa201ec03f033616a4071827f10ae0504327863f037a17ac2f485ed05b61fdc26280a30ac100e61e680090ba217a42f692e51b1e) (ReplayFast.packedGroup 6 0x11c10a813707b20ec427c8087244202da043c19303e9011e0038005016a0004023808b01220e4c0818087026e029c36b8cb3016e010c0564087810a0e4c1da82a3015e30c405b4007800a011c00380fc802b13540274007800a011c1c983d9075e001c048813709f200ec00080150256145a00ac00d026e0054000800d026e13e405f840f0a2e04240f88129010d02fe000813709f2135403a82d70b1e084428b8111025a021e320811e802b000427c8014800f00141d78137000e00ec080801100b9001e002809107262aec1d78137007613e400380bf081e145c04381ed020215dc7e540bf801a03d200ac0150a2d001e09b84f9023e145a002c0bf000a0f640038047072604340a58001132a1b5c02c890e8297183c2e9814b0002262436b86ff1209052e60a805d06621c6c40b8034817f00141ec8c15000e011c00d805d16f22aec5c64005808e001c00283db001a0f6460a80bf0a3e0d4493184b500ee01741988b9e800f0014509801b141a04341c9860f0ba61bfc0da86d7119900160a78005075e2832002c04707b20ec41d783a1029e3054002805d000e03945f04007801a16a428f80bf182a0d446ec8bc9001e474434b874b115a3e0c2d84005800e00040028dd91355011e1d7814b008e0534175814f8aa604320a6c45b0359011e22d804700c9052e1d7845b021a28342a98a128217042c055414980da01020a3c4a908e505162548402801312e400441418976002209fc4bd001104f61fd8008826b1344004411d88de0022079c617001103be00d813481d3000c3f8404d86ca0132029c38f00a5017e5328c1080a307c4027c2e7059e0b3404a401581de07c4079401180ea114c9478011057e15dc22690eb23ae03a4009803e80231d5c15f845b251e114c22f844d0b36035c027805f00a200441958009002a04cc08e919f01d64824057404f88a6116c07e807d054604dc027800907fa03b415e8142809f05ac09980ab009e482209cc4c10e7a0052010c0fd004201f206dc1b30481005e00b80da826f005c5c5403d802e00f209ac01702c502c600b80b08213005c084407f802e01fa099c01702e5047e00b811e81e3005c0784103802e040a096c017137504ae00b89108253005c1024121802e4b8a08ec0171ae1045e00b8664822b005c107410f802e0e32085c01723f5041e00b87ec820b005c3f34101802e2e7207fc017142903f600b8b8081f3005c4c940f7802e2c1a07ac01713e503ce00b88f081df005c4b940ed802e2c42075c017162d039e00b88a481c7005c45b40e1802e216206cc01712cd034e00b895c819b005c4a640cb802e260a063c0171409031600b88fe8177005c49e40b9802e249205bc017128102d600b8b008167005c60040af802e2caa056c017156502ae00b8ba0814f005c52640a3802e2da2050c01714d5025600b89d68127005c53a408b802e270a044c0171109021600b88ba8107005c4624081802e218203ec017113501ee00b887080f3005c4474075802e2e62039d04d22ce12bc8b0406fa0ba0022036c4690011017e00986fe808312fc00440359c2e0022009c0130c360aec13840138c36004c11b80d304720dc41b486f7016610e40c540138172004c05682bb0c2e34c48a140138c2e095c1aa836303020d8411581c905fe02640508537015e4984925863705ba162400985a92286042c2148564802702bc1aa8269084a02d2001c2a3066e071c00982bb0f0e000c93e849f00be069c0fa858700660eb2001c1c708b60aec00187af00821e1c0c08099006a069c19b806d09a238d406b406d838e0aec3c38181013200d419b806d08961772036c1a70cb2137201ac1c70002116c15d80030f5e010400987d50f0e0c4c19b92eb0926117422585dd047e0a5416f924f02222adc5c58b11209629d455489828007000c1ef92ea80071f54119823908b6071c15d878703920c4c0098445034e02cc0e383db00020cdc00182df07aa267401a8fa3258e1ed424d8009002e2e2c5c9820f0ac601b43a1902f029e462a036c03b163a0fac5fd4035838e00d2001c1c707ae152c3008003006b005c5c58b93041e00d401d8b9c806b00d43a18147205d000e00192c680d706bc08a817880cf1eb492340518aee0142031c64114250106020818080bb018c5678453159a018c5678ab500ba238c000896100ce043410f8ad3102a04b40044067843e18442c9405d93ba0174564800121422582031c063156a11445638063156a003455e800114962582031c21f00c62b1c02e8ac911a6043410b8ad280c72b4c045805d15922b3427d858503ca00244ee85fb0f3601aa02ec21f00ba2ad40008961159a2b4c031887d00ce3b0c2ff88e313ba0b346828a53013a1a7c2944067843e006c5678acd15a61614033810c80d70a6c55e4067902a002427e85f90c52130484b873107c6294c0dc84be80c700044b0874b13b90176000896113ba14a407b874b10f9016e08b8aa880b315dc38285d30c1d000e00187b280af000c133405380060a3a028c0031e39012e0018dc88093000c36a404580064672021c00324090106001826c807f000c30f40378006179a006c6fb001900a61a580df008100362288029001a002400b80d9170100ae00186fc8053000c0658451002e40cc2ba800d09ae00ac24980288057012401591db1135)) (q (ReplayFast.packedGroup 6 0x400888ce802b03ec4c440118006128c60a400fa356000a004c1850007000c00c837b0002004402e80150156003c22d800901c2038c01c9232802b02ac007845b002a020c02b80ba802b003c22d802e801f003c00a80210006006494b8501002d00860048023063100260078015000601b401a813f001204f4542801f09120ac4392400f8632008401280f9001e000c00c821500d601f2012c0ab01f2040404f80fe80430c6401091910201008e07e807d24720402010c02308b6042c02180208047008c05b80230246022c03380a68047048c008801900060cbc08380f90066012410a807c8033000401d8023003204dc01283188047013c055802306660cd401d813700aa005408280ed063201f4023800101f207c4089802704ca0b9c1cb845b05421714168810b07ca12ca01dc065009e00f40558309002200ec0288054807b004401d80010079015602a8319026e000c0368a1f00c9015e04f830280ab015407e800300da33441d08015002d0156008803b0246013c055832f23a2013a023c047009d00f6055812301f200f4027405181be021a027c01100b901260b6835c808f0004008802f01c60214040402f835e37d403589908047004402e831700f9004600380750022040405580030266161431484c1021600d200ac00d0005004600a8023000647d4344813700220004012c05101f100560558003002200940008015058601d40178139026604dc023898901d6039c0f8808f0c52103413140478c5a0cac3cc836c805f01d400a8001004a04dc00880ed01f207c401780950eba01ea017c075002202ac6848122802b000c0008025026e004407c81f100290096001928b004500460088318804700940088319008e00bc01280030022001c8f385730e220c2c7c083a91eea032432d80d1089a1e1410a86990292042c06e8022808f001c0128091015601d409b800300e2163c31486050272048a017c453004b001c03a8091004a000c08584c102920f8c84b80aa804b02ac08a809100e218a2011c0751e5600bc7a6401780da0022001c0650006050c027807d02360262001c0470006048c023805b008e01240b58075026e008c2d4802506aa1b049238017011a03da024c6810049011e0128007008e01d402480a3018a342406340498d82011e0218122804700940808011009e011c021804900460314049924703da07c438881368047012408c802280930004066804f008e010c00080d3004a040400880830116342403a40238002040402780231312032c0308ce1090203cc63e8049024204da011c04f008e010c0114047800204bc00082f5008e040402784a704a632640244047809e015402384a704a6045c7c34055804a040400880a9000203e400080250202004402782f501e2094c625807e809f001c012403d83b641c2012c0250202019401e8089014d00f603a805d127603fa01cc58500e9009600080f9009e00f401c9247059e02ac0128318807b00f40568122807b00f40a1908900f900e601e83070076013c01c8092809f000406c8abd060e00f602e8393000200f4056804f0126032c01c8055018900e601c80a280ab024c02b857301de1492027c065007a02b4027857708a601541ca82a3026d015605781910141013e01e804f015a01e422d805480f30e4c0f69281026e07c418c404f8632137c0218393009e07b40f89281026d00f601e807908b60e4c18c8001016203e404d807c816300044c480e70172430c6f6813703da4a0203cc03d0002031403c806b019500f601d8123000203e4554800101f215dc0c8803c815b186463e80188137046c06d409984a6312a046c9590b5a16bc12585110d06103a021c0030139002609f8fd3001100ee021800101f2000c04c80750076023432e4099810a038a044c79b01450216042807b013e022201ec03d0145023616585bf059a017c0534057811a04da01dc0e30e960ae2019c05d0202319418c402f87d602c200cc0ff026e0064850806480330c64001c0c3000647b438b8019024a11d4019802e803300640878133016a04dc03a84fb06520b2c2e340198c32006401d81410012175c2f280568077030c04c8181058e071401d8717027d026616380c3000647b404d80b3013200ec05686748167002408e84748077030c00191ed016a006430c804b026e04d47e98445034e40f41c780d7065202fc14a85d90166154401d81150b59030e0158043019e02ac48481030656030c56c81408187033c07a80c300ea02ac1f1903d1efe425c04880e90bae17842a3410381ea01d406780ab064a179409f80e907c6425c04840f5858e033c05580bf80ea0ca42f285d90bc604fc00483e3207a02fc3499097052a154404840cf8086040401580ab016a04dc03a858501ea033c07540f580ea079407640e9818604fc004903d1efe10f48a481fe817f2dac16340b58c321ada056c11d027d021e03d815f0129001e4288001000e03fc32080f880cb000407c404780020bd201ec08b02360212003c001007a001c42882f4807b04440e3817e800f04443ad80e90d56000401e4005800a001c1ec85ca800f0f341d88005034600341c980ed000e04fc7c28074800f0e4c87a4005800a001c1d78064800f001c0028091008e00040458011016e0e4c1d786d7026d011e0008007000a022c048800f0726) (q (ReplayFast.packedGroup 5 0x26544d28c11132100364ca80190015002603180092456190450886c105d2272416585bf00bd0026320800593ee000e01680330bb20ca4001802d004e141c0288077005a0f6c0024003805a000c002c0050911001e003858f1421001e003858f02e9001e184800a8007000c24580058bae00ca001c3cd07b6000c023803480070e840068145001e000c1178013006620ec2ec8007009a0c92001c00d014a005400484ab002600140238031003a113422d802500b6135400b81270006169c039804f0052025a00ec00d00661764004800f00261674052803f0afe0ca4137822b000d00562e980328027008402e802109e6004c00a8017003a1ea4025401d8026015400ac0150089004e00984530042124c0d5801e802b003c01e805b005e176c02b921b18820e1c229925e8027003c01e805b005e004c2ef80572436014c6204013803a0004010802d007a124c0d58017055a0b1c03780150026139200ec021005a00f424981ab003a1784282809d07fe0ab400a8041004601241ae802a804700042728ca9098604644ca4015800200544c486c114f5007601c8021005a00bc00e401f89d600040118014803b007c00e8001007a02741ff82e3006e0ab40a3814080730084000802d0519004e26180130415008e4c480390f36008a01cc9890f3628ac6fa88d0802b00e40168b2e801f002c03280010086003c02c8989002a1902032c001128a003c0218a0b00c3292c4fb400f805a003a02cc1b7001e124c27540438072003a00bc043002d00a6060859f05f6001a001c0590005001e00380288037006c001405d800e0c1202dc0071e61015e003806880ab001c25a4051800e037a027c0070ca10126003813a808f001c27f4043800e246201ec0070ced00ee4698002807312940014033864e000a017c5ff000500b625180028057001c55e4027800e0d2a012c007039d008e00389e08043172c00140198662251200bc0070f490046694894480170174003c0030626000c00c8c1509262004008800b1116000c0088007165e305424990148027335459d400b800630548ea8023038e0f7c67c800b0002078401083b700261a3c20f8183002e063c0e54021800630548ea81e10bb20f4c67c80d50872009c19280250306005c1138020804f000c06a8c1507be33e4011804d0c4d00960018447182a0f7c67c865906d21a6c05e802c8047306401186f71a81008e001801100020dac009885100561a3c67c800b182a05fc48b8017049a19bc0e5829907ae00860b2810c8017002c0014019800600044288989182a124c80a885d062604c44a28995117e263c04e8d0912a5004e0098044802f) (ReplayFast.packedGroup 3 0x90002002c001800f000e149c072800480130034000800f000e00ec010849310020022001c0070076000c5c1400d8002292c00740038002003c5258002800f043400080068007000c59d400980062cba003c009001a003c008800b000e116c5258b828023000c006802b000e2cea006c011001a2832008c009001e0044001806108b62cba008c01108a60022008c9ef072a0c1c0074007800e3eaa007c00f132a002c4c481b70021003e22d8008801b006c004c0010006002400681191676000c006800902322cdc001800d0012046401580051276000c59a400980020024006c98f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34090 : (runProg 6 (evenMask 217) (s34090,get4 s34090 0) p34090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h85 h91 h94 h100 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34090 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4639,Z7244,(R u1 Z5 1)⟩,⟨(R u84 Z901 84),(R (R Z5469 u91 91) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1921 u117 117),(R Z5872 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6670,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4985,Z7468,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5557 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6126,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3489,Z6809,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z404 1),(R Z5276 u127 127),(R (R (R Z7650 u28 28) u85 85) u116 116),(R u1 Z404 1)⟩,⟨Z1358,(R Z5652 u127 127),Z1358,Z1358⟩,⟨(R u121 Z2541 121),Z6316,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4116,(R Z6919 u77 77),Z4116,Z4116⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5379,Z7839,(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R (R Z5800 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R (R Z6488 u85 85) u116 116),Z2825,Z2825⟩,⟨Z4404,Z7073,Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4683,(R Z7276 u116 116),(R u65 Z24 65)⟩,⟨(R u84 Z944 84),(R Z5485 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1969,(R Z5990 u28 28),Z1969,Z1969⟩,⟨Z3228,Z6717,Z3228,Z3228⟩⟩,⟨⟨Z293,Z5037,Z7513,Z293⟩,⟨Z1196,(R Z5577 u117 117),Z1196,Z1196⟩,⟨Z2280,Z6168,Z2280,Z2280⟩,⟨Z3550,Z6833,Z3550,Z3550⟩⟩,⟨⟨Z476,(R Z5294 u117 117),(R Z7693 u28 28),Z476⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5744,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2610 u116 116),(R Z6356 u85 85),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4248,(R Z6971 u85 85),Z4248,Z4248⟩⟩,⟨⟨(R u71 Z740 71),Z5398,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1740 100),(R (R (R Z5816 u43 43) u107 107) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2874 u117 117),Z6524,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4452,(R (R Z7108 u28 28) u85 85),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4714 u117 117),(R Z7323 u77 77),(R u1 Z40 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5502 u91 91) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2021 71),Z6036,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,Z6753,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z321 71),Z5203,(R Z7571 u85 85),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),(R Z5613 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,Z6204,Z2401,Z2401⟩,⟨Z3666,Z6865,Z3666,Z3666⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5312 u127 127),(R Z7750 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1578,Z5765,Z1578,Z1578⟩,⟨Z2657,Z6400,Z2657,Z2657⟩,⟨Z4308,Z7003,Z4308,Z4308⟩⟩,⟨⟨Z794,(R Z5416 u127 127),Z794,Z794⟩,⟨(R (R Z1789 u36 36) u43 43),Z5838,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u57 Z2945 57),(R Z6568 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4544,Z7152,Z4544,Z4544⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4950,(R (R Z7424 u28 28) u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5519,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2080 104),Z6080,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3385,(R Z6781 u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),(R Z5234 u127 127),Z7612,(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z5633,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2461,(R Z6260 u77 77),Z2461,Z2461⟩,⟨Z3966,Z6892,Z3966,Z3966⟩⟩,⟨⟨Z615,(R (R Z5343 u43 43) u107 107),(R Z7785 u116 116),Z615⟩,⟨Z1637,(R Z5784 u117 117),Z1637,Z1637⟩,⟨(R (R Z2692 u20 20) u36 36),Z6446,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨(R Z4360 u91 91),Z7050,(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩,⟨⟨(R u1 Z830 1),(R Z5436 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5856 u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u121 Z2961 121),(R Z6622 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4608 u43 43) u107 107) u117 117),Z7204,(R (R (R Z4608 u43 43) u107 107) u117 117),(R (R (R Z4608 u43 43) u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4652,(R Z7251 u28 28),(R u1 Z11 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1931,Z5962,Z1931,Z1931⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6694 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z261,(R (R Z5003 u43 43) u107 107),Z7483,Z261⟩,⟨(R u7 Z1146 7),(R Z5562 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u110 110),Z6134,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3503,Z6815,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5281 u43 43) u107 107) u117 117),(R Z7657 u85 85),(R u65 Z422 65)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5716 u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2556 u117 117),Z6324,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4204,(R Z6925 u77 77),Z4204,Z4204⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5383 u43 43) u107 107),Z7850,(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R Z5804 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2829,(R Z6496 u28 28),Z2829,Z2829⟩,⟨(R Z4408 u117 117),Z7079,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4690 u127 127),Z7287,(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R (R Z5490 u91 91) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z5998,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6724,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z297,Z5044,(R Z7527 u28 28),Z297⟩,⟨(R Z1203 u20 20),(R Z5581 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2295,Z6176,Z2295,Z2295⟩,⟨Z3611,(R Z6841 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z486,(R Z5299 u117 117),Z7717,Z486⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5750,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2614,(R Z6364 u28 28),Z2614,Z2614⟩,⟨Z4264,(R Z6978 u85 85),Z4264,Z4264⟩⟩,⟨⟨(R Z754 u77 77),(R Z5402 u127 127),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1746,Z5820,Z1746,Z1746⟩,⟨Z2878,Z6532,Z2878,Z2878⟩,⟨Z4462,(R Z7118 u28 28),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4722,(R Z7363 u77 77),(R u1 Z44 1)⟩,⟨Z1032,(R Z5506 u91 91),Z1032,Z1032⟩,⟨(R u104 Z2059 104),Z6048,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3352,Z6758,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z326 71),(R Z5209 u91 91),(R Z7588 u28 28),(R u71 Z326 71)⟩,⟨Z1232,(R (R Z5619 u43 43) u107 107),Z1232,Z1232⟩,⟨Z2415,Z6218,Z2415,Z2415⟩,⟨Z3754,Z6871,Z3754,Z3754⟩⟩,⟨⟨(R u12 Z548 12),(R Z5322 u91 91),(R (R Z7757 u28 28) u116 116),(R u12 Z548 12)⟩,⟨(R Z1600 u91 91),Z5772,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2661 u116 116),(R Z6410 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4320 u91 91),Z7021,(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩,⟨⟨Z804,(R (R (R Z5422 u43 43) u91 91) u107 107),Z804,Z804⟩,⟨(R u100 Z1797 100),(R Z5842 u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2949 121),Z6580,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4556 u43 43) u107 107),(R Z7173 u77 77),(R (R Z4556 u43 43) u107 107),(R (R Z4556 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4959 u91 91),Z7436,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,(R Z5538 u117 117),Z1115,Z1115⟩,⟨(R u121 Z2115 121),Z6098,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,Z6789,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z362 71),Z5245,Z7627,(R u71 Z362 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5639 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z6284 u77 77),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,⟨Z4068,Z6897,Z4068,Z4068⟩⟩,⟨⟨Z625,Z5363,Z7795,Z625⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5788 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2738,(R (R Z6454 u28 28) u85 85),Z2738,Z2738⟩,⟨(R Z4364 u91 91),(R (R Z7056 u77 77) u85 85),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5441 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,Z5860,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6632,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4614 u43 43) u107 107),Z7220,(R (R Z4614 u43 43) u107 107),(R (R Z4614 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4668,(R Z7256 u28 28),(R u1 Z16 1)⟩,⟨Z910,(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),Z910,Z910⟩,⟨(R u104 Z1951 104),Z5972,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6704 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z268,(R (R Z5021 u43 43) u107 107),(R Z7491 u28 28),Z268⟩,⟨(R u71 Z1163 71),Z5566,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u110 110),Z6144,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3519,(R Z6820 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z440,Z5285,(R Z7669 u85 85),Z440⟩,⟨(R u84 Z1435 84),(R (R Z5723 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2576,Z6336,Z2576,Z2576⟩,⟨Z4226,Z6939,Z4226,Z4226⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5387 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R (R Z5808 u43 43) u107 107),Z1706,Z1706⟩,⟨Z2839,Z6504,Z2839,Z2839⟩,⟨(R Z4420 u127 127),(R Z7085 u28 28),(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4698,(R (R Z7295 u77 77) u85 85),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),(R Z5494 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z6008,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R Z6732 u77 77),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z306 7),Z5049,Z7533,(R u7 Z306 7)⟩,⟨(R u84 Z1209 84),(R Z5585 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2313,Z6184,Z2313,Z2313⟩,⟨Z3641,Z6849,Z3641,Z3641⟩⟩,⟨⟨(R Z490 u76 76),Z5304,Z7729,(R Z490 u76 76)⟩,⟨Z1560,(R (R Z5755 u43 43) u107 107),Z1560,Z1560⟩,⟨Z2621,Z6376,Z2621,Z2621⟩,⟨(R (R Z4279 u43 43) u107 107),Z6983,(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨(R u12 Z771 12),(R Z5407 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1753 100),(R Z5828 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6544 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4528,(R Z7130 u28 28),Z4528,Z4528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4730 u127 127),(R (R Z7393 u77 77) u116 116),(R u65 Z65 65)⟩,⟨Z1046,Z5511,Z1046,Z1046⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6058,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z3359,Z6763,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z330 71),(R Z5215 u91 91),(R Z7593 u28 28),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R (R Z5623 u43 43) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2429,(R Z6228 u116 116),Z2429,Z2429⟩,⟨Z3799,Z6884,Z3799,Z3799⟩⟩,⟨⟨(R u12 Z555 12),Z5330,(R (R Z7766 u28 28) u116 116),(R u12 Z555 12)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5776,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2665,Z6420,Z2665,Z2665⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7032 u116 116),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩,⟨⟨(R Z809 u76 76),(R Z5426 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1848 100),(R Z5847 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2953 121),(R Z6594 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4582,(R Z7184 u77 77),Z4582,Z4582⟩⟩⟩,⟨⟨⟨Z141,(R Z4964 u91 91),(R Z7446 u28 28),Z141⟩,⟨(R (R Z1124 u85 85) u94 94),Z5545,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u121 Z2128 121),(R Z6108 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,Z6795,Z3443,Z3443⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5266,(R Z7634 u85 85),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1328,(R Z5643 u117 117),Z1328,Z1328⟩,⟨(R u104 Z2489 104),Z6298,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨(R (R Z4086 u43 43) u107 107),(R Z6901 u77 77),(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩,⟨⟨Z657,Z5370,(R Z7821 u116 116),Z657⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5792 u43 43) u107 107) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6464 u85 85),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4372,(R Z7061 u77 77),Z4372,Z4372⟩⟩,⟨⟨Z882,(R Z5459 u91 91),Z882,Z882⟩,⟨Z1893,(R Z5864 u117 117),Z1893,Z1893⟩,⟨Z3018,(R Z6648 u116 116),Z3018,Z3018⟩,⟨(R (R (R Z4620 u43 43) u107 107) u127 127),(R Z7227 u85 85),(R (R (R Z4620 u43 43) u107 107) u127 127),(R (R (R Z4620 u43 43) u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4678 u117 117),Z7271,(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R Z5481 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1960,Z5980,Z1960,Z1960⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6713,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z287,(R (R Z5026 u43 43) u107 107),(R Z7506 u85 85),Z287⟩,⟨(R u71 Z1175 71),(R Z5573 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2258 12),Z6156,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3545,(R Z6828 u85 85),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z456 12),Z5289,(R (R Z7683 u85 85) u116 116),(R u12 Z456 12)⟩,⟨Z1459,Z5738,Z1459,Z1459⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6344 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4240 u117 117),Z6955,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u7 Z723 7),Z5392,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2857,Z6512,Z2857,Z2857⟩,⟨(R (R Z4436 u43 43) u107 107),Z7103,(R (R Z4436 u43 43) u107 107),(R (R Z4436 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4706 u127 127),(R (R Z7308 u77 77) u85 85),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R (R Z5498 u91 91) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6022 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3321,(R Z6748 u77 77),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z317 7),(R Z5055 u127 127),Z7553,(R u7 Z317 7)⟩,⟨Z1217,Z5606,Z1217,Z1217⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6194 u28 28),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3647,(R Z6854 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u12 Z496 12),(R Z5308 u117 117),(R Z7737 u28 28),(R u12 Z496 12)⟩,⟨Z1566,(R (R Z5759 u43 43) u107 107),Z1566,Z1566⟩,⟨Z2632,Z6392,Z2632,Z2632⟩,⟨Z4292,(R Z6997 u28 28),Z4292,Z4292⟩⟩,⟨⟨Z778,(R Z5411 u127 127),Z778,Z778⟩,⟨Z1763,(R Z5832 u117 117),Z1763,Z1763⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6558 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4536,(R (R Z7135 u28 28) u116 116),Z4536,Z4536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4935,(R Z7413 u28 28),(R u65 Z69 65)⟩,⟨Z1077,Z5515,Z1077,Z1077⟩,⟨(R u104 Z2072 104),Z6068,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3376,(R Z6772 u77 77),Z3376,Z3376⟩⟩,⟨⟨Z334,Z5222,Z7598,Z334⟩,⟨(R u121 Z1268 121),(R Z5628 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2451 u127 127),(R Z6244 u77 77),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3825,Z6888,Z3825,Z3825⟩⟩,⟨⟨(R u12 Z564 12),(R Z5336 u117 117),Z7776,(R u12 Z564 12)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5780,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2677,Z6434,Z2677,Z2677⟩,⟨(R Z4346 u91 91),(R Z7041 u85 85),(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5430 u91 91) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5852 u127 127),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u121 Z2957 121),Z6608,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4598 u43 43) u107 107),Z7198,(R (R Z4598 u43 43) u107 107),(R (R Z4598 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R Z4975 u117 117),Z7454,Z194⟩,⟨Z1129,(R (R Z5551 u43 43) u107 107),Z1129,Z1129⟩,⟨Z2151,Z6116,Z2151,Z2151⟩,⟨Z3469,Z6802,Z3469,Z3469⟩⟩,⟨⟨Z387,Z5271,(R (R Z7641 u85 85) u116 116),Z387⟩,⟨(R Z1340 u94 94),(R Z5647 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 Z2509 57),Z6308,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4100,Z6910,Z4100,Z4100⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5375,(R Z7830 u116 116),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),(R (R Z5796 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2815 126),(R Z6478 u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4392,(R Z7067 u77 77),Z4392,Z4392⟩⟩,⟨⟨(R u84 Z892 84),(R Z5465 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1902,(R Z5868 u127 127),Z1902,Z1902⟩,⟨(R u57 Z3029 57),Z6660,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4630,(R Z7234 u85 85),Z4630,Z4630⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4640,(R Z7248 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R Z5470 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1922 u117 117),Z5954,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3071,Z6672,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4986,Z7470,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5558 u43 43) u107 107) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z6128,Z2164,Z2164⟩,⟨Z3498,Z6811,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5277 u43 43) u107 107),(R Z7652 u85 85),(R u1 Z405 1)⟩,⟨Z1359,(R (R Z5708 u43 43) u107 107),Z1359,Z1359⟩,⟨(R u121 Z2542 121),Z6318,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4192,(R (R Z6920 u77 77) u85 85),Z4192,Z4192⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5380,Z7841,(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),(R (R (R Z5801 u43 43) u107 107) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,(R Z6490 u85 85),Z2826,Z2826⟩,⟨(R Z4405 u117 117),Z7075,(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4684,Z7277,(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R (R Z5487 u91 91) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1975 u110 110),(R Z5992 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3229,(R Z6719 u85 85),Z3229,Z3229⟩⟩,⟨⟨Z294,Z5039,Z7518,Z294⟩,⟨Z1197,Z5578,Z1197,Z1197⟩,⟨(R u100 Z2282 100),(R Z6170 u77 77),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3608,Z6835,Z3608,Z3608⟩⟩,⟨⟨Z483,Z5295,(R (R Z7695 u28 28) u116 116),Z483⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5745,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2611,Z6358,Z2611,Z2611⟩,⟨(R Z4252 u127 127),(R Z6973 u85 85),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5399 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1741 100),Z5817,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6526 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4456 u117 117),(R Z7109 u85 85),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4716 u117 117),(R (R Z7332 u77 77) u85 85),(R u1 Z41 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5503 u91 91) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2022 71),(R Z6040 u77 77),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3327,(R Z6754 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z322 71),Z5205,(R Z7572 u85 85),(R u71 Z322 71)⟩,⟨(R u84 Z1226 84),(R Z5616 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2404,Z6206,Z2404,Z2404⟩,⟨Z3668,Z6866,Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5316 u91 91),(R Z7751 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1579,(R Z5767 u127 127),Z1579,Z1579⟩,⟨Z2658,(R Z6404 u85 85),Z2658,Z2658⟩,⟨(R Z4312 u127 127),Z7006,(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩,⟨⟨Z798,(R Z5417 u127 127),Z798,Z798⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5839 u117 117),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u57 Z2946 57),Z6570,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4548,(R Z7156 u116 116),Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4953 u91 91),(R Z7425 u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5520 u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨Z3386,Z6782,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5238 u43 43) u107 107),Z7615,(R u7 Z340 7)⟩,⟨(R Z1282 u91 91),Z5635,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6264 u77 77),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4056,Z6893,Z4056,Z4056⟩⟩,⟨⟨Z620,Z5346,(R Z7792 u116 116),Z620⟩,⟨Z1638,(R (R Z5785 u117 117) u127 127),Z1638,Z1638⟩,⟨Z2731,Z6448,Z2731,Z2731⟩,⟨(R Z4361 u91 91),(R Z7053 u77 77),(R Z4361 u91 91),(R Z4361 u91 91)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5437 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5857 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6626,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4610 u43 43) u107 107),Z7208,(R (R Z4610 u43 43) u107 107),(R (R Z4610 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4656,(R Z7253 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5964,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6698,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z262,(R (R Z5012 u43 43) u107 107),(R Z7484 u116 116),Z262⟩,⟨(R u7 Z1148 7),Z5563,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u110 110),Z6136,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3505,Z6817,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5282 u43 43) u107 107),(R (R Z7658 u85 85) u116 116),(R u65 Z427 65)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5718 u43 43) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2560,Z6326,Z2560,Z2560⟩,⟨Z4216,(R Z6926 u77 77),Z4216,Z4216⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5384 u43 43) u107 107),(R Z7851 u116 116),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R Z5805 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2830,Z6498,Z2830,Z2830⟩,⟨Z4412,Z7081,Z4412,Z4412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4691 u127 127),(R Z7288 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R Z5491 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),Z6002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6725,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z298,Z5045,(R (R Z7529 u28 28) u116 116),Z298⟩,⟨(R Z1205 u20 20),(R Z5582 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2306,Z6178,Z2306,Z2306⟩,⟨Z3613,(R Z6844 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z487 u76 76),Z5300,Z7719,(R Z487 u76 76)⟩,⟨Z1553,(R Z5752 u127 127),Z1553,Z1553⟩,⟨Z2617,Z6368,Z2617,Z2617⟩,⟨Z4272,(R Z6979 u85 85),Z4272,Z4272⟩⟩,⟨⟨Z758,Z5403,Z758,Z758⟩,⟨(R u100 Z1749 100),Z5823,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2885,(R Z6536 u28 28),Z2885,Z2885⟩,⟨Z4464,Z7119,Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4724,(R Z7367 u77 77),(R u1 Z45 1)⟩,⟨Z1038,(R (R Z5507 u91 91) u127 127),Z1038,Z1038⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6052,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3353,Z6760,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z327 71),(R Z5212 u91 91),(R Z7589 u28 28),(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5620 u43 43) u107 107),Z1235,Z1235⟩,⟨(R Z2423 u43 43),Z6220,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3756,Z6878,Z3756,Z3756⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5323 u91 91) u117 117),(R Z7763 u28 28),(R u12 Z550 12)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5773 u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2662 u116 116),(R Z6412 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4328 u91 91),Z7023,(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩,⟨⟨(R Z805 u76 76),(R Z5423 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1817 u107 107),Z5844,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2950 121),Z6586,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4568,(R (R Z7176 u77 77) u85 85),Z4568,Z4568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4960 u91 91),Z7440,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5540,Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,Z6790,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z363 71),(R Z5246 u127 127),(R Z7628 u116 116),(R u71 Z363 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5640,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6288 u77 77) u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4072,Z6898,Z4072,Z4072⟩⟩,⟨⟨Z652,(R (R Z5364 u43 43) u107 107),(R Z7796 u116 116),Z652⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5789 u43 43) u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6456 u28 28) u85 85),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4365 u91 91) u127 127),(R Z7057 u77 77),(R (R Z4365 u91 91) u127 127),(R (R Z4365 u91 91) u127 127)⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z5442 u91 91) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1879,(R Z5861 u127 127),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6638,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4615 u43 43) u107 107),Z7223,(R (R Z4615 u43 43) u107 107),(R (R Z4615 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4670 u127 127),Z7261,(R u1 Z17 1)⟩,⟨Z915,(R (R (R Z5478 u43 43) u91 91) u107 107),Z915,Z915⟩,⟨(R u104 Z1953 104),Z5974,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z3120 u128 128),Z6708,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z269,(R (R Z5022 u43 43) u107 107),(R Z7501 u85 85),Z269⟩,⟨(R u71 Z1165 71),Z5569,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z3521,(R Z6822 u85 85),Z3521,Z3521⟩⟩,⟨⟨Z446,Z5286,(R Z7672 u85 85),Z446⟩,⟨(R u84 Z1438 84),(R (R (R Z5724 u43 43) u107 107) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6338,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4228,Z6940,Z4228,Z4228⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5388 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R (R Z5809 u43 43) u107 107),Z1712,Z1712⟩,⟨Z2840,Z6506,Z2840,Z2840⟩,⟨Z4428,(R Z7093 u116 116),Z4428,Z4428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4700,(R Z7298 u77 77),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),(R (R Z5495 u91 91) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6014,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3318,(R Z6738 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z313 7),(R Z5050 u127 127),(R Z7537 u116 116),(R u7 Z313 7)⟩,⟨Z1212,(R Z5586 u127 127),Z1212,Z1212⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6188 u85 85),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3642,Z6850,Z3642,Z3642⟩⟩,⟨⟨Z491,Z5305,(R Z7733 u28 28),Z491⟩,⟨Z1562,(R (R Z5756 u43 43) u107 107),Z1562,Z1562⟩,⟨Z2622,Z6378,Z2622,Z2622⟩,⟨Z4284,Z6988,Z4284,Z4284⟩⟩,⟨⟨Z774,(R Z5408 u117 117),Z774,Z774⟩,⟨(R u100 Z1754 100),Z5829,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u104 Z2907 104),(R Z6546 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨Z4530,(R Z7131 u28 28),Z4530,Z4530⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4732 u127 127),Z7400,(R u65 Z66 65)⟩,⟨Z1047,(R (R Z5512 u43 43) u107 107),Z1047,Z1047⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6060,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3372,(R (R Z6767 u77 77) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5218 u91 91) u117 117),(R Z7594 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5624 u43 43) u107 107) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6232,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3800,(R Z6885 u77 77),Z3800,Z3800⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5331 u43 43) u107 107),(R (R Z7768 u28 28) u116 116),(R u12 Z557 12)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5777,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2667,Z6422,Z2667,Z2667⟩,⟨(R (R (R Z4336 u43 43) u91 91) u107 107),Z7033,(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5427 u91 91) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5848 u117 117),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u121 Z2954 121),(R Z6596 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4584,(R Z7185 u77 77),Z4584,Z4584⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4965 u91 91) u127 127),(R Z7449 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1126 u85 85) u94 94),Z5548,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R Z2131 u107 107),Z6110,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3445,Z6797,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z368 71),(R Z5267 u127 127),(R Z7636 u85 85),(R u71 Z368 71)⟩,⟨(R Z1336 u94 94),Z5644,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u104 Z2498 104),Z6300,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z4088 u43 43) u107 107),Z6903,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨Z663,Z5371,Z7822,Z663⟩,⟨Z1659,(R (R Z5793 u43 43) u107 107),Z1659,Z1659⟩,⟨(R u126 Z2809 126),(R Z6466 u85 85),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4380,(R Z7062 u77 77),Z4380,Z4380⟩⟩,⟨⟨(R Z885 u20 20),(R Z5462 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,(R (R Z5865 u117 117) u127 127),Z1894,Z1894⟩,⟨(R u57 Z3019 57),Z6650,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4624,(R (R Z7228 u28 28) u85 85),Z4624,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4679 u117 117),Z7272,(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z5482 u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1962 104),(R Z5984 u85 85),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z3197 126),Z6714,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z290,(R (R Z5027 u43 43) u107 107),(R Z7508 u85 85),Z290⟩,⟨(R Z1177 u85 85),Z5574,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u12 Z2261 12),Z6160,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3546,Z6830,Z3546,Z3546⟩⟩,⟨⟨Z459,(R Z5291 u127 127),(R Z7684 u85 85),Z459⟩,⟨Z1461,Z5740,Z1461,Z1461⟩,⟨Z2605,Z6348,Z2605,Z2605⟩,⟨Z4244,(R Z6957 u116 116),Z4244,Z4244⟩⟩,⟨⟨(R u7 Z725 7),Z5394,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),(R (R (R (R Z5813 u43 43) u107 107) u117 117) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2858,Z6518,Z2858,Z2858⟩,⟨Z4437,Z7104,Z4437,Z4437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4707 u127 127),(R Z7309 u77 77),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),(R (R Z5499 u91 91) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2016 71),Z6026,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,Z6750,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z318 71),(R Z5056 u127 127),Z7563,(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),(R Z5607 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6196 u28 28),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3649,Z6855,Z3649,Z3649⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5309 u117 117) u127 127),(R Z7738 u28 28),(R u12 Z499 12)⟩,⟨Z1571,(R (R (R Z5760 u43 43) u107 107) u127 127),Z1571,Z1571⟩,⟨Z2651,(R Z6394 u116 116),Z2651,Z2651⟩,⟨Z4296,(R (R Z6999 u28 28) u116 116),Z4296,Z4296⟩⟩,⟨⟨Z782,(R Z5413 u117 117),Z782,Z782⟩,⟨Z1765,(R Z5833 u117 117),Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R Z6560 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4539 u117 117),(R Z7136 u28 28),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4937 u91 91),Z7419,(R u65 Z70 65)⟩,⟨Z1079,Z5516,Z1079,Z1079⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6074,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3378,(R Z6773 u77 77),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5226 u43 43) u107 107),Z7602,(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z5629,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6248 u77 77) u85 85),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3854,(R Z6889 u85 85),Z3854,Z3854⟩⟩,⟨⟨Z605,Z5337,Z7779,Z605⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5781,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6440,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨(R Z4352 u91 91),(R Z7043 u28 28),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5433 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5853 u117 117),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u121 Z2958 121),Z6614,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4600 u43 43) u107 107),Z7199,(R (R Z4600 u43 43) u107 107),(R (R Z4600 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4977,Z7457,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5552 u43 43) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6118,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3471,Z6803,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z389 1),(R Z5273 u117 117),(R Z7642 u85 85),(R u1 Z389 1)⟩,⟨Z1352,(R Z5648 u117 117),Z1352,Z1352⟩,⟨(R u57 Z2512 57),(R Z6310 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4104,Z6913,Z4104,Z4104⟩⟩,⟨⟨Z689,Z5376,Z7831,Z689⟩,⟨(R u1 Z1677 1),(R (R Z5797 u43 43) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2816 126),(R Z6480 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4396,Z7069,Z4396,Z4396⟩⟩,⟨⟨(R u84 Z894 84),(R Z5466 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1908,(R Z5869 u117 117),Z1908,Z1908⟩,⟨(R u57 Z3031 57),Z6664,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4632,(R Z7237 u85 85),Z4632,Z4632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4644,(R Z7249 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R Z5471 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1923 u117 117),Z5956,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3079,Z6690,Z3079,Z3079⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4989,(R Z7472 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5560,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z6130 u28 28),Z2171,Z2171⟩,⟨Z3500,Z6812,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5278 u43 43) u107 107),(R Z7653 u85 85),(R u65 Z415 65)⟩,⟨Z1360,Z5714,Z1360,Z1360⟩,⟨(R u121 Z2547 121),Z6320,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4197,(R Z6921 u77 77),Z4197,Z4197⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5381 u127 127),(R Z7842 u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5802 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2827,(R Z6492 u85 85),Z2827,Z2827⟩,⟨(R Z4406 u117 117),Z7076,(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4686,Z7279,(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z5488 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,⟨Z3230,Z6720,Z3230,Z3230⟩⟩,⟨⟨Z295,Z5040,(R Z7520 u116 116),Z295⟩,⟨Z1198,Z5579,Z1198,Z1198⟩,⟨(R u100 Z2285 100),(R Z6172 u77 77),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3609,(R Z6839 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z484,Z5296,Z7701,Z484⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5746 u127 127),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2612 u116 116),Z6360,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4254 u91 91),(R Z6975 u85 85),(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩,⟨⟨(R u71 Z749 71),Z5400,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5818,Z1743,Z1743⟩,⟨(R Z2876 u127 127),(R Z6528 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4457,(R Z7112 u85 85),Z4457,Z4457⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4718 u117 117) u127 127),(R (R Z7334 u77 77) u85 85),(R u1 Z42 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5504 u91 91) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2023 71),Z6044,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,Z6755,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z324 71),Z5206,(R Z7577 u85 85),(R u71 Z324 71)⟩,⟨(R u84 Z1227 84),(R (R Z5617 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2409,Z6208,Z2409,Z2409⟩,⟨Z3670,(R Z6867 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z5318 u43 43) u91 91) u107 107),(R (R Z7752 u28 28) u116 116),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1581,Z5768,Z1581,Z1581⟩,⟨Z2659,Z6406,Z2659,Z2659⟩,⟨(R Z4316 u91 91),(R Z7007 u116 116),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨Z799,(R Z5418 u91 91),Z799,Z799⟩,⟨(R Z1791 u43 43),Z5840,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2947 57),Z6572,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4551 u127 127),(R Z7168 u116 116),(R Z4551 u127 127),(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4956 u91 91),(R Z7428 u85 85),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5534,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z6092,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,(R Z6783 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z342 7),Z5239,(R Z7621 u116 116),(R u7 Z342 7)⟩,⟨Z1288,Z5636,Z1288,Z1288⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6268 u77 77),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4060,Z6894,Z4060,Z4060⟩⟩,⟨⟨Z621,Z5347,Z7793,Z621⟩,⟨Z1640,Z5786,Z1640,Z1640⟩,⟨Z2732,(R Z6450 u85 85),Z2732,Z2732⟩,⟨(R Z4362 u91 91),(R Z7054 u77 77),(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5438 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,(R Z5858 u117 117),Z1873,Z1873⟩,⟨(R u121 Z2963 121),Z6628,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4612 u43 43) u107 107),Z7211,(R (R Z4612 u43 43) u107 107),(R (R Z4612 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4660 u117 117),(R Z7254 u28 28),(R u1 Z14 1)⟩,⟨Z908,(R (R (R Z5475 u43 43) u91 91) u107 107),Z908,Z908⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5968 u77 77),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6700,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z265,Z5018,(R Z7488 u116 116),Z265⟩,⟨(R u7 Z1149 7),Z5564,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,Z6138,Z2186,Z2186⟩,⟨Z3506,(R Z6818 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5283 u43 43) u107 107),(R Z7659 u85 85),(R u65 Z428 65)⟩,⟨(R u84 Z1431 84),(R (R Z5719 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2563,Z6328,Z2563,Z2563⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z6934 u85 85),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5385 u43 43) u107 107),(R Z7852 u116 116),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5806 u43 43) u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2833,Z6500,Z2833,Z2833⟩,⟨Z4416,(R Z7083 u85 85),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4692 u127 127),Z7289,(R u65 Z30 65)⟩,⟨(R u84 Z999 84),(R Z5492 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6728,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z303 7),(R Z5046 u127 127),Z7531,(R u7 Z303 7)⟩,⟨Z1206,(R (R Z5583 u117 117) u127 127),Z1206,Z1206⟩,⟨Z2308,Z6180,Z2308,Z2308⟩,⟨Z3632,(R Z6845 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z488 u76 76),Z5301,Z7727,(R Z488 u76 76)⟩,⟨Z1554,(R (R Z5753 u43 43) u107 107),Z1554,Z1554⟩,⟨Z2619,Z6370,Z2619,Z2619⟩,⟨Z4276,(R (R Z6980 u85 85) u116 116),Z4276,Z4276⟩⟩,⟨⟨(R u12 Z764 12),Z5405,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u100 Z1750 100),(R Z5824 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6538 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R Z4468 u127 127),Z7124,(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4726 u127 127),(R (R Z7368 u77 77) u116 116),(R u65 Z62 65)⟩,⟨Z1041,(R (R Z5508 u91 91) u127 127),Z1041,Z1041⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6054 u85 85),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3355,Z6761,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5213 u43 43) u91 91) u107 107),(R Z7590 u28 28),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2425,Z6224,Z2425,Z2425⟩,⟨Z3793,(R Z6879 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u12 Z551 12),(R Z5325 u91 91),(R (R Z7764 u28 28) u116 116),(R u12 Z551 12)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5774,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2663 u116 116),Z6416,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4330 u91 91),Z7024,(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩,⟨⟨(R Z806 u76 76),(R Z5424 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5845,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u121 Z2951 121),Z6590,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4576 u117 117),(R (R Z7178 u28 28) u77 77),(R Z4576 u117 117),(R Z4576 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4961 u91 91),(R Z7444 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R (R Z5542 u43 43) u107 107),Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z6102,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R Z6791 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5259 u43 43) u107 107),(R Z7630 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5641,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2485 104),(R Z6292 u77 77),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z4080,(R Z6899 u116 116),Z4080,Z4080⟩⟩,⟨⟨Z653,Z5366,Z7819,Z653⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5790 u43 43) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6460 u85 85),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4367 u91 91) u127 127),(R (R Z7058 u28 28) u77 77),(R (R Z4367 u91 91) u127 127),(R (R Z4367 u91 91) u127 127)⟩⟩,⟨⟨Z864,(R Z5454 u91 91),Z864,Z864⟩,⟨Z1885,(R Z5862 u127 127),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6644,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4616 u43 43) u107 107),Z7224,(R (R Z4616 u43 43) u107 107),(R (R Z4616 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4672 u127 127),Z7262,(R u1 Z18 1)⟩,⟨Z917,(R (R (R Z5479 u43 43) u91 91) u107 107),Z917,Z917⟩,⟨(R u104 Z1954 104),Z5976,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6710 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z270,(R (R Z5023 u43 43) u107 107),(R Z7503 u85 85),Z270⟩,⟨(R u71 Z1172 71),Z5570,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,Z6148,Z2254,Z2254⟩,⟨Z3522,(R Z6823 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u12 Z452 12),Z5287,(R Z7674 u85 85),(R u12 Z452 12)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5735,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6340,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4236,(R Z6947 u85 85),Z4236,Z4236⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5389 u43 43) u107 107) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R (R (R Z5810 u43 43) u107 107) u127 127),Z1729,Z1729⟩,⟨Z2848,Z6508,Z2848,Z2848⟩,⟨Z4432,(R Z7095 u85 85),Z4432,Z4432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4702,(R Z7300 u77 77),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),(R Z5496 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6016,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3319,Z6744,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z315 7),(R Z5052 u117 117),Z7538,(R u7 Z315 7)⟩,⟨(R u84 Z1213 84),(R (R Z5599 u43 43) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6190,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3644,Z6852,Z3644,Z3644⟩⟩,⟨⟨(R Z492 u76 76),(R Z5306 u127 127),(R Z7734 u28 28),(R Z492 u76 76)⟩,⟨Z1563,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1563,Z1563⟩,⟨Z2623,Z6380,Z2623,Z2623⟩,⟨Z4286,(R Z6990 u116 116),Z4286,Z4286⟩⟩,⟨⟨(R u12 Z775 12),Z5409,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1755,Z5830,Z1755,Z1755⟩,⟨(R u104 Z2914 104),(R Z6548 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨Z4531,(R Z7133 u28 28),Z4531,Z4531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4928 u43 43) u107 107),(R Z7401 u28 28),(R u65 Z67 65)⟩,⟨Z1049,Z5513,Z1049,Z1049⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6062 u28 28),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3373,(R Z6768 u77 77),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z332 71),(R Z5220 u91 91),(R (R Z7595 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5626,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2449 u107 107),(R Z6236 u77 77),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3823,Z6886,Z3823,Z3823⟩⟩,⟨⟨(R u12 Z559 12),Z5333,Z7773,(R u12 Z559 12)⟩,⟨Z1606,(R Z5778 u127 127),Z1606,Z1606⟩,⟨Z2668,Z6424,Z2668,Z2668⟩,⟨(R Z4342 u91 91),(R Z7037 u77 77),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩,⟨⟨Z811,(R Z5428 u91 91),Z811,Z811⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5850,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 Z2955 121),Z6598,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4590 u43 43) u107 107),(R Z7192 u28 28),(R (R Z4590 u43 43) u107 107),(R (R Z4590 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4968,(R Z7450 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5549,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2136,Z6112,Z2136,Z2136⟩,⟨Z3446,Z6799,Z3446,Z3446⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5268 u43 43) u107 107),(R Z7637 u85 85),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1337 u94 94),Z5645,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6304 u85 85),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z4092,(R Z6905 u85 85),Z4092,Z4092⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5372 u127 127),Z7827,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),(R (R Z5794 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2812 126),(R Z6468 u85 85),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4388 u43 43) u107 107),(R Z7064 u77 77),(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5463 u91 91) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1895,Z5866,Z1895,Z1895⟩,⟨(R u57 Z3020 57),Z6652,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4626,(R Z7231 u85 85),Z4626,Z4626⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4680 u117 117),Z7274,(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R Z5483 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1963 104),Z5986,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3204 126),(R Z6715 u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z291,(R (R (R Z5028 u43 43) u107 107) u127 127),(R (R Z7510 u85 85) u116 116),Z291⟩,⟨Z1182,Z5575,Z1182,Z1182⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z6162 u116 116),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3547,Z6831,Z3547,Z3547⟩⟩,⟨⟨Z472,Z5292,(R Z7688 u28 28),Z472⟩,⟨Z1464,Z5741,Z1464,Z1464⟩,⟨(R Z2607 u116 116),Z6352,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4245,(R Z6959 u85 85),Z4245,Z4245⟩⟩,⟨⟨(R u71 Z736 71),Z5395,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1736 u36 36),(R (R Z5814 u43 43) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6520,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4440,(R Z7105 u116 116),Z4440,Z4440⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4708 u127 127),(R (R Z7320 u77 77) u85 85),(R u1 Z38 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5500 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2018 71),Z6028,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3324,Z6751,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z319 71),(R Z5193 u91 91),(R Z7567 u85 85),(R u71 Z319 71)⟩,⟨(R u84 Z1221 84),(R (R Z5608 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6200,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3651,Z6862,Z3651,Z3651⟩⟩,⟨⟨(R Z519 u43 43),Z5310,(R (R Z7739 u28 28) u116 116),(R Z519 u43 43)⟩,⟨Z1574,Z5763,Z1574,Z1574⟩,⟨Z2652,(R Z6396 u116 116),Z2652,Z2652⟩,⟨(R Z4300 u117 117),Z7001,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩,⟨⟨Z787,(R (R Z5414 u117 117) u127 127),Z787,Z787⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5834 u117 117) u127 127),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u57 Z2940 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4540 u117 117),Z7141,(R Z4540 u117 117),(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4943 u43 43) u107 107),Z7420,(R u65 Z71 65)⟩,⟨Z1082,(R Z5517 u117 117),Z1082,Z1082⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6076,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3382,(R Z6775 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),Z5227,(R Z7603 u116 116),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R Z5631 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6252 u77 77),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3866,Z6890,Z3866,Z3866⟩⟩,⟨⟨Z606,Z5338,(R Z7780 u116 116),Z606⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5782 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6442 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨(R (R Z4356 u91 91) u117 117),Z7044,(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1859 100),Z5854,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2959 121),Z6618,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4602 u43 43) u107 107),(R Z7200 u116 116),(R (R Z4602 u43 43) u107 107),(R (R Z4602 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4982 u43 43) u107 107),Z7460,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5553 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6122 u85 85),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3472,(R Z6806 u85 85),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z392 1),Z5274,(R (R Z7643 u28 28) u85 85),(R u1 Z392 1)⟩,⟨Z1353,(R (R Z5649 u117 117) u127 127),Z1353,Z1353⟩,⟨(R u57 Z2518 57),(R Z6312 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4108 u117 117),(R Z6917 u77 77),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5377,Z7837,(R (R Z700 u77 77) u110 110)⟩,⟨(R u1 Z1678 1),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2818 126),(R Z6484 u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4400,(R Z7070 u85 85),Z4400,Z4400⟩⟩,⟨⟨Z897,(R Z5467 u91 91),Z897,Z897⟩,⟨Z1919,(R (R Z5870 u117 117) u127 127),Z1919,Z1919⟩,⟨(R u57 Z3033 57),(R Z6666 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4634 u117 117),Z7240,(R Z4634 u117 117),(R Z4634 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4648 u127 127),(R Z7250 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z904 84),(R (R Z5472 u91 91) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6692,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z247,(R Z4990 u127 127),Z7475,Z247⟩,⟨(R u7 Z1145 7),Z5561,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z6132 u28 28),Z2177,Z2177⟩,⟨Z3501,Z6814,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5279 u43 43) u107 107),(R Z7654 u85 85),(R u65 Z421 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5715,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2548 121),Z6322,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4200,(R Z6923 u77 77),Z4200,Z4200⟩⟩,⟨⟨Z705,(R (R Z5382 u43 43) u107 107),(R Z7849 u116 116),Z705⟩,⟨(R u65 Z1698 65),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2828,(R Z6494 u28 28),Z2828,Z2828⟩,⟨(R Z4407 u117 117),Z7078,(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4688,Z7280,(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R Z5489 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1990 7),Z5996,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3231,Z6722,Z3231,Z3231⟩⟩,⟨⟨Z296,(R Z5041 u127 127),(R Z7522 u28 28),Z296⟩,⟨Z1202,(R Z5580 u127 127),Z1202,Z1202⟩,⟨(R (R Z2291 u76 76) u107 107),Z6174,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3610,(R Z6840 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z485,(R Z5297 u127 127),Z7714,Z485⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z5748 u117 117),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨Z2613,(R Z6362 u28 28),Z2613,Z2613⟩,⟨(R Z4256 u91 91),(R Z6976 u85 85),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨(R u71 Z751 71),Z5401,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5819 u117 117),Z1744,Z1744⟩,⟨(R (R Z2877 u117 117) u127 127),Z6530,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4460,(R Z7114 u85 85),Z4460,Z4460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4720 u117 117) u127 127),(R (R Z7339 u77 77) u85 85),(R u1 Z43 1)⟩,⟨Z1025,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1025,Z1025⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6046,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3351,Z6756,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z325 71),(R Z5208 u91 91),(R Z7578 u28 28),(R u71 Z325 71)⟩,⟨Z1228,(R (R Z5618 u43 43) u107 107),Z1228,Z1228⟩,⟨Z2411,Z6212,Z2411,Z2411⟩,⟨Z3729,Z6868,Z3729,Z3729⟩⟩,⟨⟨(R u12 Z547 12),(R Z5320 u91 91),(R Z7753 u28 28),(R u12 Z547 12)⟩,⟨Z1582,Z5769,Z1582,Z1582⟩,⟨(R Z2660 u116 116),Z6408,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4318 u91 91),Z7018,(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩,⟨⟨Z800,(R Z5421 u91 91),Z800,Z800⟩,⟨(R u100 Z1794 100),Z5841,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6576,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R (R Z4554 u43 43) u107 107),(R Z7172 u116 116),(R (R Z4554 u43 43) u107 107),(R (R Z4554 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4957 u43 43) u91 91) u107 107),(R Z7433 u85 85),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z5537,Z1114,Z1114⟩,⟨(R u57 Z2093 57),(R Z6094 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3390,Z6784,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R Z5243 u117 117),Z7622,(R u71 Z361 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5637 u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6272 u77 77),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4064 u91 91),Z6895,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨Z623,Z5350,(R Z7794 u116 116),Z623⟩,⟨Z1649,(R Z5787 u127 127),Z1649,Z1649⟩,⟨Z2735,(R Z6452 u85 85),Z2735,Z2735⟩,⟨(R Z4363 u91 91),(R Z7055 u77 77),(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5439 u91 91) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,(R (R Z5859 u117 117) u127 127),Z1874,Z1874⟩,⟨(R u121 Z2964 121),Z6630,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4613 u43 43) u107 107),(R Z7217 u28 28),(R (R Z4613 u43 43) u107 107),(R (R Z4613 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4664,(R (R Z7255 u28 28) u116 116),(R u1 Z15 1)⟩,⟨Z909,(R (R (R Z5476 u43 43) u91 91) u107 107),Z909,Z909⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5970,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6702 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z267,Z5019,(R Z7489 u85 85),Z267⟩,⟨(R u71 Z1161 71),(R Z5565 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u110 110),Z6142,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3517,(R (R Z6819 u28 28) u85 85),Z3517,Z3517⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z5284 u43 43) u107 107) u127 127),(R Z7663 u85 85),(R Z436 u77 77)⟩,⟨Z1433,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1433,Z1433⟩,⟨Z2564,Z6334,Z2564,Z2564⟩,⟨Z4224,Z6937,Z4224,Z4224⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,Z6502,Z2836,Z2836⟩,⟨(R Z4418 u127 127),Z7084,(R Z4418 u127 127),(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4696 u117 117),(R Z7292 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),(R (R Z5493 u91 91) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),Z6006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z6731,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z305 7),Z5048,Z7532,(R u7 Z305 7)⟩,⟨(R Z1207 u20 20),Z5584,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2310,Z6182,Z2310,Z2310⟩,⟨Z3633,(R (R Z6846 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z489 u76 76),(R Z5303 u117 117),(R Z7728 u116 116),(R Z489 u76 76)⟩,⟨Z1557,(R (R Z5754 u43 43) u107 107),Z1557,Z1557⟩,⟨Z2620,Z6374,Z2620,Z2620⟩,⟨(R (R Z4278 u43 43) u107 107),(R Z6981 u85 85),(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩,⟨⟨(R u12 Z770 12),Z5406,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1752 100),(R Z5827 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6542 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4524,(R Z7128 u28 28),Z4524,Z4524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4728 u127 127),(R Z7392 u77 77),(R u65 Z63 65)⟩,⟨Z1044,Z5510,Z1044,Z1044⟩,⟨(R u104 Z2064 104),(R Z6056 u85 85),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3357,(R Z6762 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z329 71),(R Z5214 u91 91),(R Z7591 u28 28),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R Z5622 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2427 u43 43),(R Z6226 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3795,Z6880,Z3795,Z3795⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5326 u91 91) u127 127),(R Z7765 u28 28),(R u12 Z553 12)⟩,⟨(R Z1603 u127 127),(R Z5775 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2664 u116 116),Z6418,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4332 u91 91),Z7031,(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩,⟨⟨(R Z807 u76 76),(R Z5425 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1846 100),(R Z5846 u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2952 121),Z6592,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4580,(R Z7179 u77 77),Z4580,Z4580⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4963 u91 91),(R Z7445 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1123 u85 85) u94 94),Z5543,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u121 Z2126 121),Z6104,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3441,(R Z6794 u85 85),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z365 71),Z5263,Z7631,(R u71 Z365 71)⟩,⟨Z1322,(R Z5642 u127 127),Z1322,Z1322⟩,⟨Z2487,Z6296,Z2487,Z2487⟩,⟨Z4084,Z6900,Z4084,Z4084⟩⟩,⟨⟨Z654,Z5368,Z7820,Z654⟩,⟨(R Z1657 u128 128),(R (R Z5791 u43 43) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6462 u85 85),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4368 u91 91) u127 127),(R Z7059 u77 77),(R (R Z4368 u91 91) u127 127),(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨Z869,(R (R (R Z5455 u43 43) u91 91) u107 107),Z869,Z869⟩,⟨Z1888,(R Z5863 u117 117),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6646 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R (R (R Z4618 u43 43) u107 107) u127 127),(R Z7225 u116 116),(R (R (R Z4618 u43 43) u107 107) u127 127),(R (R (R Z4618 u43 43) u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4674,Z7269,(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R (R (R (R Z5480 u43 43) u91 91) u107 107) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6712 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z271,(R (R (R Z5025 u43 43) u107 107) u117 117),(R Z7505 u85 85),Z271⟩,⟨(R u71 Z1174 71),(R Z5571 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2255 12),Z6154,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3524,(R Z6826 u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z453 12),(R Z5288 u117 117),(R Z7682 u85 85),(R u12 Z453 12)⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6342 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4239 u117 117),Z6950,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u7 Z722 7),Z5390,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1731,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1731,Z1731⟩,⟨Z2850,Z6510,Z2850,Z2850⟩,⟨(R (R Z4434 u43 43) u107 107),(R Z7097 u28 28),(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z35,Z4704,(R Z7301 u77 77),Z35⟩,⟨(R u84 Z1008 84),(R Z5497 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6020,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3320,Z6745,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z316 7),Z5054,Z7551,(R u7 Z316 7)⟩,⟨(R u84 Z1215 84),Z5603,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6192,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3645,Z6853,Z3645,Z3645⟩⟩,⟨⟨Z493,(R Z5307 u117 117),(R Z7735 u28 28),Z493⟩,⟨Z1564,(R (R Z5758 u43 43) u107 107),Z1564,Z1564⟩,⟨Z2629,Z6386,Z2629,Z2629⟩,⟨Z4288,(R Z6992 u28 28),Z4288,Z4288⟩⟩,⟨⟨(R u12 Z777 12),Z5410,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1758,(R Z5831 u127 127),Z1758,Z1758⟩,⟨(R u104 Z2920 104),(R Z6554 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨Z4532,(R Z7134 u28 28),Z4532,Z4532⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4934,Z7410,(R u65 Z68 65)⟩,⟨Z1076,Z5514,Z1076,Z1076⟩,⟨(R u104 Z2070 104),(R Z6064 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3375,(R Z6770 u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5221 u91 91) u127 127),(R Z7596 u28 28),(R u71 Z333 71)⟩,⟨(R u57 Z1254 57),Z5627,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6240 u77 77),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3824,Z6887,Z3824,Z3824⟩⟩,⟨⟨(R u12 Z561 12),Z5335,Z7775,(R u12 Z561 12)⟩,⟨Z1614,(R Z5779 u117 117),Z1614,Z1614⟩,⟨Z2671,Z6428,Z2671,Z2671⟩,⟨(R Z4344 u91 91),Z7038,(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5429 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),(R Z5851 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2956 121),Z6600,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4594 u43 43) u107 107),Z7193,(R (R Z4594 u43 43) u107 107),(R (R Z4594 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4971,(R (R Z7451 u28 28) u116 116),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1128 u94 94),(R Z5550 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2145,Z6114,Z2145,Z2145⟩,⟨Z3447,Z6800,Z3447,Z3447⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5270,(R Z7639 u85 85),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1339 u94 94),(R Z5646 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2507,Z6306,Z2507,Z2507⟩,⟨Z4096,Z6906,Z4096,Z4096⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5373 u43 43) u107 107),(R Z7828 u116 116),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),(R (R (R Z5795 u43 43) u107 107) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2813 126),(R Z6472 u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4390,(R Z7065 u77 77),Z4390,Z4390⟩⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1897,(R Z5867 u127 127),Z1897,Z1897⟩,⟨(R u57 Z3022 57),Z6658,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4628,(R Z7232 u85 85),Z4628,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4682,Z7275,(R u65 Z23 65)⟩,⟨Z943,(R (R Z5484 u91 91) u117 117),Z943,Z943⟩,⟨(R u104 Z1966 104),Z5988,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6716,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z292,Z5036,(R Z7511 u85 85),Z292⟩,⟨Z1184,(R Z5576 u127 127),Z1184,Z1184⟩,⟨(R u100 Z2279 100),(R Z6164 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3548,Z6832,Z3548,Z3548⟩⟩,⟨⟨Z473,Z5293,(R Z7691 u28 28),Z473⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5743 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2608 u116 116),(R Z6354 u85 85),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4246,(R Z6961 u28 28),Z4246,Z4246⟩⟩,⟨⟨(R u71 Z739 71),Z5397,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1739 100),(R (R (R Z5815 u43 43) u107 107) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6522,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4448,(R Z7107 u85 85),Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4712 u117 117),(R (R Z7322 u28 28) u77 77),(R u1 Z39 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5501 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2019 71),Z6032,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,(R Z6752 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5199 u43 43) u107 107),(R (R Z7568 u28 28) u85 85),(R u71 Z320 71)⟩,⟨Z1223,Z5611,Z1223,Z1223⟩,⟨(R Z2347 u77 77),Z6202,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3663,Z6863,Z3663,Z3663⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5311 u127 127),(R Z7740 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1577,(R Z5764 u117 117),Z1577,Z1577⟩,⟨Z2656,Z6398,Z2656,Z2656⟩,⟨Z4304,Z7002,Z4304,Z4304⟩⟩,⟨⟨Z788,Z5415,Z788,Z788⟩,⟨(R Z1788 u36 36),(R Z5836 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2941 57),(R Z6566 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4543,(R Z7150 u116 116),Z4543,Z4543⟩⟩⟩,⟨⟨⟨Z87,Z4949,(R Z7421 u116 116),Z87⟩,⟨Z1088,Z5518,Z1088,Z1088⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6078,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3384,(R Z6776 u77 77),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),(R Z5231 u117 117),Z7604,(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5632,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2454,(R (R Z6256 u28 28) u77 77),Z2454,Z2454⟩,⟨Z3868,(R Z6891 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z609,Z5342,Z7781,Z609⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5783 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6444 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨(R Z4358 u91 91),Z7049,(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5435 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5855,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u121 Z2960 121),Z6620,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4604 u43 43) u107 107),(R Z7203 u85 85),(R (R Z4604 u43 43) u107 107),(R (R Z4604 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4983,Z7467,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5556 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6124 u85 85),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3488,(R Z6808 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z398 1),Z5275,(R (R Z7648 u28 28) u85 85),(R u1 Z398 1)⟩,⟨Z1355,(R Z5651 u127 127),Z1355,Z1355⟩,⟨(R u121 Z2535 121),Z6314,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4112,(R Z6918 u77 77),Z4112,Z4112⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5378 u117 117),(R Z7838 u116 116),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5799 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2821 u117 117),(R (R Z6486 u85 85) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4402,(R Z7072 u28 28),Z4402,Z4402⟩⟩,⟨⟨Z899,(R Z5468 u91 91),Z899,Z899⟩,⟨(R Z1920 u117 117),(R (R Z5871 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3046 121),(R Z6668 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4636 u117 117),Z7241,(R Z4636 u117 117),(R Z4636 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34090 ok34090)
