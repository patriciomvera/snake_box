import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s40156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060401192) (lf 7969903249436533407766) (lf 57349)) (node (lf 10994736881380184383498) (lf 864785693569187884) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 13624688778) (lf 123152416637014) (lf 13624688778) (lf 13624688778)) (node (lf 136356019617974) (lf 134704671424600) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 221195) (lf 1008922873824018516) (lf 101166211170342) (lf 221195)) (node (lf 12550856883) (lf 9150485880549023481910) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1103478674856214536) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178773) (lf 972852292208558088) (lf 3178773) (lf 3178773))) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 891806190077001770) (lf 12013756563)) (node (lf 12685107373) (lf 1008908577555562554) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 137998642053140) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 738675010679554060) (lf 3473723) (lf 3473723))) (node (node (lf 103914386186389) (lf 1035927976698888232) (lf 972888576092667978) (lf 103914386186389)) (node (lf 55531042054213) (lf 109957203279944) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742765) (lf 138000521789488) (lf 7315742765) (lf 7315742765)) (node (lf 3441003) (lf 828747003763834900) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335429) (lf 100061598367755) (lf 882806692369694746) (lf 1335429)) (node (lf 1351139264859291660) (lf 1026915279752052780) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 5436465223) (lf 1117015860944044122) (lf 5436465223) (lf 5436465223)) (node (lf 25502367852) (lf 1130534361507938372) (lf 25502367852) (lf 25502367852))) (node (node (lf 774704907278172292) (lf 123151745499147) (lf 111063023779914) (lf 774704907278172292)) (node (lf 65424633159703) (lf 1026920777310224438) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 1103463281961631756) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 765686708812726280) (lf 3391773) (lf 3391773))) (node (node (lf 10256777044238822162438) (lf 900805695837372444) (lf 909823887121399856) (lf 10256777044238822162438)) (node (lf 106115691405471) (lf 102263037968442) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789637) (lf 1103489670912180246) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 747687707492532236) (lf 3227975) (lf 3227975))) (node (node (lf 1297071879269613584) (lf 109958276907048) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 56630151028807) (lf 9150593976835685220424) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958125) (lf 1130496976098770982) (lf 1958125) (lf 1958125)) (node (lf 3375481) (lf 972867689398337556) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 1116994970222805003) (lf 118758262374432) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 9150620983040286703660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1035951066711900256) (lf 6510223433) (lf 6510223433)) (node (lf 3162371) (lf 5460866824533992112136) (lf 3162371) (lf 3162371))) (node (node (lf 1695903) (lf 1117015860944044043) (lf 118758262374480) (lf 1695903)) (node (lf 105015642742935) (lf 1116992771199942710) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586635) (lf 1130507969470382092) (lf 6107586635) (lf 6107586635)) (node (lf 3424553) (lf 7305793433487435923464) (lf 3424553) (lf 3424553))) (node (node (lf 14564139145) (lf 1026906483659063324) (lf 972886383511928902) (lf 14564139145)) (node (lf 106115691389105) (lf 954868682575216704) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 138001058578458) (lf 16577847527) (lf 16577847527)) (node (lf 3293521) (lf 828755799320117260) (lf 3293521) (lf 3293521))) (node (node (lf 15235113123) (lf 123151745499176) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 116555346788436) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056437) (lf 134702523826218) (lf 2056437) (lf 2056437)) (node (lf 3359103) (lf 7969876226739257507860) (lf 3359103) (lf 3359103)))) (node (node (node (lf 581639) (lf 954873081225707592) (lf 12348686368) (lf 581639)) (node (lf 11215908654132547092496) (lf 7822284278442500816950) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1531272257522515988) (lf 1103458883646619656) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211529) (lf 738672811387830280) (lf 3211529) (lf 3211529))) (node (node (lf 11879456905) (lf 85770363011100) (lf 882796791798988838) (lf 11879456905)) (node (lf 34638576050203) (lf 8265042167208377647162) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312652178309198) (lf 137998641659924) (lf 1576312652178309198) (lf 1576312652178309198)) (node (lf 3260721) (lf 6124985642184786214924) (lf 3260721) (lf 3260721))) (node (node (lf 102815008792731) (lf 85770363551772) (lf 7969903271426765963326) (lf 102815008792731)) (node (lf 13356277955) (lf 8486529200181396406336) (lf 13356277955) (lf 13356277955)) (node (lf 136354878750920) (lf 138001460477984) (lf 136354878750920) (lf 136354878750920)) (node (lf 3342687) (lf 7453340366678639755276) (lf 3342687) (lf 3342687))) (node (node (lf 10847144912192639614982) (lf 8412535047308448284716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564270279) (lf 9150611997831264501844) (lf 14564270279) (lf 14564270279)) (node (lf 2007269) (lf 909823890007081008) (lf 2007269) (lf 2007269)) (node (lf 85767946993675) (lf 90170020462614) (lf 85767946993675) (lf 85767946993675))))) (node (node (node (node (lf 548869) (lf 837764092583575563) (lf 882790193923620890) (lf 548869)) (node (lf 102816082649251) (lf 900814489246040108) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436432397) (lf 125351439925334) (lf 5436432397) (lf 5436432397)) (node (lf 206716307161176) (lf 909831586588475454) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269899) (lf 1117009264881107028) (lf 91270471614502) (lf 1269899)) (node (lf 12550824083) (lf 8412670160794827784246) (lf 12550824083) (lf 12550824083)) (node (lf 7986667591) (lf 1130507969201946632) (lf 7986667591) (lf 7986667591)) (node (lf 3211543) (lf 909817293809729544) (lf 3211543) (lf 3211543))) (node (node (lf 5704491029) (lf 837755298638151708) (lf 882806693846089776) (lf 5704491029)) (node (lf 12684992669) (lf 1116994970223067194) (lf 12684992669) (lf 12684992669)) (node (lf 7181459523) (lf 1130488178931875862) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 7231817308207136849932) (lf 3244351) (lf 3244351))) (node (node (lf 103914386137229) (lf 102260621656104) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377182341) (lf 109958277021768) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941733) (lf 138001461313598) (lf 1941733) (lf 1941733)) (node (lf 3244399) (lf 693635711844433940) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597575) (lf 864793387331960843) (lf 7305793443383040573466) (lf 1597575)) (node (lf 103915460059301) (lf 1026915279752085548) (lf 103915460059301) (lf 103915460059301)) (node (lf 647243) (lf 1117018059967332442) (lf 647243) (lf 647243)) (node (lf 2007277) (lf 1103500669249847366) (lf 2007277) (lf 2007277))) (node (node (lf 1187979) (lf 126453166162010) (lf 909831589339938878) (lf 1187979)) (node (lf 11437512780695877238806) (lf 100064014581814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210438565960) (lf 1130485979237498892) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211553) (lf 792708306576998408) (lf 3211553) (lf 3211553))) (node (node (lf 12282159251) (lf 8412670146501176623132) (lf 882809992917844030) (lf 12282159251)) (node (lf 105015911309471) (lf 900825484630753344) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074083391570215076) (lf 1130514567211335702) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457353) (lf 855774098549620748) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 116554273030184) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 9150611991234194735176) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007735) (lf 138001058676774) (lf 1007735) (lf 1007735)) (node (lf 3473785) (lf 7969741118750436147220) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 105558888153099) (lf 91264834125856) (lf 13221568645)) (node (lf 12819243183) (lf 1116987274044571692) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 123153758896224) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 7231754255613330292744) (lf 3227907) (lf 3227907))) (node (node (lf 1140957193) (lf 1117018059967332363) (lf 7453277330577507614758) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 7822284280641524072506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388194831515674) (lf 891789700288266252) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195179) (lf 7453376393276635529224) (lf 3195179) (lf 3195179))) (node (node (lf 118759605059720) (lf 85770363420700) (lf 1071967774337515594) (lf 118759605059720)) (node (lf 106115624304816) (lf 105560230510656) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577781927) (lf 909811795379175450) (lf 16577781927) (lf 16577781927)) (node (lf 3424597) (lf 8781415867995595816972) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642914) (lf 8456454184) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 1026937269984641108) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056439) (lf 1130512369530224682) (lf 2056439) (lf 2056439)) (node (lf 3539327) (lf 7969885233938512265236) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1630343) (lf 1008916276754251848) (lf 972881979022753824) (lf 1630343)) (node (lf 11879702701) (lf 8412580088802280210486) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 1103464381204840456) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 675614716265152520) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 8264916049926136627228) (lf 909818389563260966) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 9150485882748046737466) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510288977) (lf 1130494775867523092) (lf 6510288977) (lf 6510288977)) (node (lf 3424565) (lf 7010429357724455305228) (lf 3424565) (lf 3424565))) (node (node (lf 711654513434574986) (lf 94564040146984) (lf 891820483728162884) (lf 711654513434574986)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801099) (lf 111058929401888) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 7969876222341210996748) (lf 3375461) (lf 3375461))) (node (node (lf 1035927981061849222) (lf 7379535393577343860780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 1035944470984310868) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147495) (lf 1103500667773452336) (lf 8121147495) (lf 8121147495)) (node (lf 1035913685262712860) (lf 7453250300183650320406) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 548875) (lf 94565113888779) (lf 972862187813208090) (lf 548875)) (node (lf 837764100167843978) (lf 9150485875051465343020) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7315529797) (lf 1117019159478976598) (lf 7315529797) (lf 7315529797)) (node (lf 1121531563521802424) (lf 1130522266477199422) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3020136461) (lf 6040502283) (lf 972870989006962730) (lf 3020136461)) (node (lf 2523156) (lf 954863185017077814) (lf 2523156) (lf 2523156)) (node (lf 103367511405016791359471638) (lf 1130512367248523272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 7231871349203642138632) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670547) (lf 8412580074508629049372) (lf 972878686393663536) (lf 117108525670547)) (node (lf 69823350956087) (lf 9150593969139103825978) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 137999716368406) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 7969687071156861091852) (lf 3375425) (lf 3375425))) (node (node (lf 990895282651873428) (lf 102263037575208) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412670170696942895236) (lf 1026930672914874440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 138001998184518) (lf 69826438324327) (lf 69826438324327)) (node (lf 3482023) (lf 891794094777696276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 102260621656075) (lf 891797393983979546) (lf 1597587)) (node (lf 130304007577765) (lf 94566456442924) (lf 130304007577765) (lf 130304007577765)) (node (lf 909391) (lf 126452293746778) (lf 909391) (lf 909391)) (node (lf 1941693) (lf 138002265931850) (lf 1941693) (lf 1941693))) (node (node (lf 1695889) (lf 8456454155) (lf 1071964474460454980) (lf 1695889)) (node (lf 105015777091751) (lf 9150593966940080570422) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 134701181403148) (lf 15101272277) (lf 15101272277)) (node (lf 3326241) (lf 101164197216264) (lf 3326241) (lf 3326241))) (node (node (lf 12416376981) (lf 85767947468828) (lf 1071961177267748926) (lf 12416376981)) (node (lf 864796144299262110) (lf 9150485886046581620800) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65427854647335) (lf 1130522263792844822) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342667) (lf 972867688861466636) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 116555346772008) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1035937873914544200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007715) (lf 1130512369261789222) (lf 1007715) (lf 1007715)) (node (lf 3219847) (lf 882806691967041556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 1026926274868150283) (lf 101166881308704) (lf 11074183301)) (node (lf 16040452267) (lf 837769592289312822) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 1035953267077333092) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 5534689829625983565832) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 136347495776267) (lf 891813892429758502) (lf 2214731785)) (node (lf 12953526455) (lf 8412580091001303466042) (lf 12953526455) (lf 12953526455)) (node (lf 123160135106716) (lf 134699570298892) (lf 123160135106716) (lf 123160135106716)) (node (lf 3326251) (lf 7969903241739952013320) (lf 3326251) (lf 3326251))) (node (node (lf 50029725442067) (lf 1008892086894460956) (lf 7305793463174249873470) (lf 50029725442067)) (node (lf 4765294659) (lf 1026926274868363328) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 1130534358689366042) (lf 1892581) (lf 1892581)) (node (lf 3359063) (lf 792710505600253964) (lf 3359063) (lf 3359063))) (node (node (lf 125355869642884) (lf 123153758814248) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 116556688998484) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056419) (lf 1103500667370799146) (lf 2056419) (lf 2056419)) (node (lf 109960223064075) (lf 7453178242589612261398) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 9740205138888510980100) (lf 109958276907019) (lf 972885277557686304) (lf 9740205138888510980100)) (node (lf 11879686289) (lf 864791192469504054) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 134699301470216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 7305604282303086018568) (lf 3260685) (lf 3260685))) (node (node (lf 3422773267) (lf 774704906270769180) (lf 855785095679164458) (lf 3422773267)) (node (lf 105015911276715) (lf 954865382698156090) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401054597152) (lf 138001058529300) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359031) (lf 666609716033650700) (lf 3359031) (lf 3359031))) (node (node (lf 1286173) (lf 94565113888808) (lf 7969903274725300846660) (lf 1286173)) (node (lf 15235375299) (lf 1116998269160849472) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609034) (lf 134704670638112) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 909804095912099852) (lf 3506533) (lf 3506533))) (node (node (lf 162730942472230) (lf 837764095804915756) (lf 162730942472230) (lf 162730942472230)) (node (lf 1663051) (lf 123151745499222) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 134703329247300) (lf 8523800663) (lf 8523800663)) (node (lf 1116978477548142603) (lf 909828289865531414) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567060717612) (lf 7453232287984164061210) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 954857686116761644) (lf 59926672416811) (lf 59926672416811)) (node (lf 1495254454881517580) (lf 136347898544214) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1007707) (lf 1103492972534120516) (lf 1007707) (lf 1007707))) (node (node (lf 6346382602072256233604) (lf 7114244107) (lf 96768029753392) (lf 6346382602072256233604)) (node (lf 30239992635415) (lf 100062672371766) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 1103500665089097736) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 828755799051681800) (lf 3277083) (lf 3277083))) (node (node (lf 954848892909928580) (lf 8412616103305648078876) (lf 882802289357127728) (lf 954848892909928580)) (node (lf 1432213955031851062) (lf 1035930175990972474) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 195720318328930) (lf 1130500273559961622) (lf 195720318328930) (lf 195720318328930)) (node (lf 3547567) (lf 891789696731185164) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 1116998268757737512) (lf 12819095707) (lf 12819095707)) (node (lf 43435608825923) (lf 109959619231816) (lf 43435608825923) (lf 43435608825923)) (node (lf 1648378493627318350) (lf 16443015248) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3473779) (lf 101166076821524) (lf 3473779) (lf 3473779)))) (node (node (node (lf 872488965) (lf 1008908580441292858) (lf 12349374496) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1008900882987483180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130855776895174) (lf 8486529217773582450784) (lf 130855776895174) (lf 130855776895174)) (node (lf 69826975227967) (lf 138003205521488) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1302663) (lf 1035951068658057312) (lf 1071965573972082758) (lf 1302663)) (node (lf 135802102669479) (lf 1026920779055136822) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 1130496974353940492) (lf 15101272265) (lf 15101272265)) (node (lf 3260711) (lf 7305766411889671651336) (lf 3260711) (lf 3260711))) (node (node (lf 14564139159) (lf 85769021210652) (lf 972885284000301124) (lf 14564139159)) (node (lf 35738356162593) (lf 8412670166292385923136) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563297027211302) (lf 137999716401178) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178833) (lf 7305658327697637818380) (lf 3178833) (lf 3178833))) (node (node (lf 11476983971) (lf 125351037157416) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 116554273046612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811059) (lf 137999850012710) (lf 811059) (lf 811059)) (node (lf 3441021) (lf 7453340371076686266388) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1105927) (lf 105562445267008) (lf 104465953177632) (lf 1105927)) (node (lf 1450033) (lf 837769593363054646) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 126452293779558) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 7305577260705321746440) (lf 3514795) (lf 3514795))) (node (node (lf 5436088337) (lf 900805692213231644) (lf 7453340380972290916390) (lf 5436088337)) (node (lf 136352328261814) (lf 864793391492759610) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510272591) (lf 1103464382010146836) (lf 6510272591) (lf 6510272591)) (node (lf 3522861) (lf 5534689831825006821388) (lf 3522861) (lf 3522861))) (node (node (lf 10404368996933625331722) (lf 1026906485403975708) (lf 7453376422963449479230) (lf 10404368996933625331722)) (node (lf 6644359235) (lf 105561572720704) (lf 6644359235) (lf 6644359235)) (node (lf 1892553) (lf 138000118136864) (lf 1892553) (lf 1892553)) (node (lf 3473755) (lf 909828289194442764) (lf 3473755) (lf 3473755))) (node (node (lf 56628540153895) (lf 136347495776296) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039095304) (lf 9150593983432754987092) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1859763) (lf 1130507971886301232) (lf 1859763) (lf 1859763)) (node (lf 774704906874748956) (lf 82468741054486) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 13490069641) (lf 109959619084299) (lf 111056043720736) (lf 13490069641)) (node (lf 450611) (lf 8265042165009354391606) (lf 450611) (lf 450611)) (node (lf 9003002018649834291348) (lf 1103473177297993736) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 882780298318970888) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 819740900128636956) (lf 7453340383171314171946) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1008908577555529786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843416) (lf 1103490770289606676) (lf 1843416) (lf 1843416)) (node (lf 3522871) (lf 7305586270103599759372) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 100061329932328) (lf 909835981749305414) (lf 18143888187405)) (node (lf 46734143692867) (lf 8412670170690432434248) (lf 46734143692867) (lf 46734143692867)) (node (lf 109412288176132714901618730) (lf 137999850700838) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424615) (lf 738672812193136660) (lf 3424615) (lf 3424615))) (node (node (lf 32438613270563) (lf 864785692227010604) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979639883) (lf 136347495645270) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986667575) (lf 111063023444042) (lf 7986667575) (lf 7986667575)) (node (lf 94560953106443) (lf 882787995705966614) (lf 94560953106443) (lf 94560953106443)))))) (node (node (node (node (node (lf 90117) (lf 123154362794024) (lf 972859988790345750) (lf 90117)) (node (lf 10994736881380117200906) (lf 9150449846254446313516) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113263322349706) (lf 1117015860944044118) (lf 113263322349706) (lf 113263322349706)) (node (lf 2039929) (lf 138004682702958) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 1026937272333533268) (lf 882796797436133414) (lf 352267)) (node (lf 12282388643) (lf 900819989488533558) (lf 12282388643) (lf 12282388643)) (node (lf 5839151175) (lf 1130500272620437512) (lf 5839151175) (lf 5839151175)) (node (lf 3195157) (lf 792723703497883656) (lf 3195157) (lf 3195157))) (node (node (lf 7748434236364146507923) (lf 819740902544556060) (lf 909820588586516522) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 1026922976333479994) (lf 12685107357) (lf 12685107357)) (node (lf 7181492323) (lf 1103500665894404116) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 6272586616372495335436) (lf 3522875) (lf 3522875))) (node (node (lf 121506572230805) (lf 100064014286888) (lf 1071967769371213898) (lf 121506572230805)) (node (lf 6778691653) (lf 1008916274136924232) (lf 6778691653) (lf 6778691653)) (node (lf 893029) (lf 16443179172) (lf 893029) (lf 893029)) (node (lf 3457387) (lf 7231817312605183361044) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597573) (lf 1008906381149601846) (lf 909828290133966874) (lf 1597573)) (node (lf 1351139265060642828) (lf 94565114232876) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 663631) (lf 123153758814298) (lf 663631) (lf 663631)) (node (lf 2056429) (lf 1130514570432561222) (lf 2056429) (lf 2056429))) (node (node (lf 139275) (lf 125351037190155) (lf 12349374544) (lf 139275)) (node (lf 11437260579116744491030) (lf 1035927976699183158) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769429) (lf 666609718919331852) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 7231916385199915925512) (lf 3490077) (lf 3490077))) (node (node (lf 1252047979033059334) (lf 954848888681562140) (lf 7969903263730184568880) (lf 1252047979033059334)) (node (lf 106115691372719) (lf 1116994970625966138) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789605) (lf 1130511268676403222) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 765702106002046988) (lf 3260743) (lf 3260743))) (node (node (lf 1297089471455658000) (lf 1117002666804314152) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 56630687899719) (lf 1008916276150272072) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958065) (lf 1130500274633703462) (lf 1958065) (lf 1958065)) (node (lf 3408249) (lf 828753600833699860) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 102263037575179) (lf 101166210138144) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 1035922480751755308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502259728) (lf 9150621011627589025888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3187075) (lf 5682227753418909384712) (lf 3187075) (lf 3187075))) (node (node (lf 1695919) (lf 123154363039840) (lf 1071975469576732760) (lf 1695919)) (node (lf 135802505322647) (lf 100064014712886) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107586587) (lf 1103489670241091596) (lf 6107586587) (lf 6107586587)) (node (lf 3457321) (lf 882780299124572168) (lf 3457321) (lf 3457321))) (node (node (lf 101165137297544) (lf 1035913683048022044) (lf 1071965575314260038) (lf 101165137297544)) (node (lf 106115557171377) (lf 105559156768832) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 1130507970409906202) (lf 16040911047) (lf 16040911047)) (node (lf 3342673) (lf 7010528436916257636364) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 125351037190184) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1117009263874195540) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007267) (lf 138001058709546) (lf 2007267) (lf 2007267)) (node (lf 3383707) (lf 8781532965983954173972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 109960223178824) (lf 891817184522125344) (lf 1122439)) (node (lf 1369121227708629008) (lf 864791189785149494) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1531270608053633044) (lf 1130480481410842632) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 7231799291609604079624) (lf 3227913) (lf 3227913))) (node (node (lf 96766755176584) (lf 7379472334386467536924) (lf 7453376409769309945894) (lf 96766755176584)) (node (lf 32439015923739) (lf 8412616119798322495546) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576329145255411790) (lf 134701181468692) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 3309873) (lf 6272559594774731063308) (lf 3309873) (lf 3309873))) (node (node (lf 102814874558611) (lf 1116978477951549468) (lf 972881979022901310) (lf 102814874558611)) (node (lf 13624713411) (lf 1026926275271098432) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084363) (lf 134703328296992) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 7305793435686459179020) (lf 3440993) (lf 3440993))) (node (node (lf 127005875298467) (lf 819749697295401004) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125705) (lf 1026937271729553492) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007253) (lf 1130514568956166192) (lf 2007253) (lf 2007253)) (node (lf 85771235835932) (lf 828753600967917590) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 286727) (lf 900814492534374444) (lf 891797393312579610) (lf 286727)) (node (lf 6862972516324592599178) (lf 8265042159511796252716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315480645) (lf 1117018059967332438) (lf 7315480645) (lf 7315480645)) (node (lf 25233924184) (lf 1130514569895690302) (lf 25233924184) (lf 25233924184))) (node (node (lf 1400971) (lf 1117009263874179083) (lf 972868789983707174) (lf 1400971)) (node (lf 2523186) (lf 8486457137089800208438) (lf 2523186) (lf 2523186)) (node (lf 5839052823) (lf 1103489669972656136) (lf 5839052823) (lf 5839052823)) (node (lf 3227927) (lf 90169080938504) (lf 3227927) (lf 3227927))) (node (node (lf 10182981046450943836164) (lf 837755299711893532) (lf 891813893100847152) (lf 10182981046450943836164)) (node (lf 1564735) (lf 102263037837370) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 134700240994326) (lf 7181459491) (lf 7181459491)) (node (lf 3277119) (lf 7305604284502109274124) (lf 3277119) (lf 3277119))) (node (node (lf 121506572181645) (lf 1008908577555300392) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404162) (lf 1117002666804428872) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941677) (lf 134703329083460) (lf 1941677) (lf 1941677)) (node (lf 3285391) (lf 7969687075554907602964) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 900822189115768890) (lf 7453367395972985421850) (lf 1204363)) (node (lf 95119232770189) (lf 1035922479141044268) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 125352782102618) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 1130534361642156102) (lf 2007261) (lf 2007261))) (node (node (lf 1187975) (lf 7114276875) (lf 972881984123240510) (lf 1187975)) (node (lf 11437512784544503480342) (lf 8412724203990356328502) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691900407449987498056) (lf 1130488178260787212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244321) (lf 882806691161735176) (lf 3244321) (lf 3244321))) (node (node (lf 12282224791) (lf 8486457122796149047324) (lf 891817192172601406) (lf 12282224791)) (node (lf 7084410014100092207262) (lf 8265042170506912530496) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 134700241387542) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 891802895568650252) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 1008922871206674472) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1026930674659786824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974947) (lf 1130507971215212582) (lf 974947) (lf 974947)) (node (lf 3506553) (lf 7453250299084138692628) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 105559156588555) (lf 972868784883023904) (lf 10000375941)) (node (lf 16040468655) (lf 7379535399074901999670) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1117015861346893920) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 7305541231908302716936) (lf 3252619) (lf 3252619))) (node (node (lf 2214731789) (lf 125352782102539) (lf 7969786164642314584102) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 864793388808405050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1130512367516958732) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 891787498379329544) (lf 3244331) (lf 3244331))) (node (node (lf 118759605043336) (lf 8412724189696705167388) (lf 118759604551760) (lf 118759605043336)) (node (lf 106115624272048) (lf 1116998268757917760) (lf 106115624272048) (lf 106115624272048)) (node (lf 15503777959) (lf 1130514567479771162) (lf 15503777959) (lf 15503777959)) (node (lf 3473749) (lf 828759097855049740) (lf 3473749) (lf 3473749))) (node (node (lf 1026915284114751620) (lf 1026943867054456872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1035944469373599828) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 909820591472197674) (lf 2023651) (lf 2023651)) (node (lf 85770966892555) (lf 909808493958610964) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1122313) (lf 1026930675263766600) (lf 891820483057057824) (lf 1122313)) (node (lf 12953460911) (lf 8486367065097252634678) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237829) (lf 1130485978969063432) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 7969669054559328321544) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 7969903258232626429990) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 900822188511789114) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288929) (lf 1130496974890811412) (lf 6510288929) (lf 6510288929)) (node (lf 3473717) (lf 7231790286609372577804) (lf 3473717) (lf 3473717))) (node (node (lf 837756402579759242) (lf 1008900880973791272) (lf 7969885260326791331908) (lf 837756402579759242)) (node (lf 14161600707) (lf 1035933475868033088) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801067) (lf 138002265882656) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 7453376395475658784780) (lf 3391845) (lf 3391845))) (node (node (lf 1035927981531652230) (lf 837764094731173932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 1117009263874359380) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 1130522265537675312) (lf 8121147479) (lf 8121147479)) (node (lf 85769020735499) (lf 7305703369191469744150) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 286739) (lf 94567328989228) (lf 909817295017689114) (lf 286739)) (node (lf 837765199679471754) (lf 900814491930394668) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436383245) (lf 126452293746774) (lf 5436383245) (lf 5436383245)) (node (lf 2056315) (lf 1130534361105285182) (lf 2056315) (lf 2056315))) (node (node (lf 80999653353768227677749252) (lf 123154362794070) (lf 101166882258992) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 1008906378532274230) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1130514566271811592) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 7305658325498614562824) (lf 3162395) (lf 3162395))) (node (node (lf 10537312389) (lf 864776897476165660) (lf 7453340386469849055280) (lf 10537312389)) (node (lf 69823216705591) (lf 1008908579568877626) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1103473178237517846) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 8781343810401557757964) (lf 3408193) (lf 3408193))) (node (node (lf 990895282651873420) (lf 954868679756480552) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276495052932) (lf 1035937872303833160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076833871) (lf 134703731736650) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359091) (lf 909808493555613716) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 102263910252602) (lf 909811792493494298) (lf 1597603)) (node (lf 103915728511117) (lf 8412724198492798189612) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 136347495776346) (lf 13893198023) (lf 13893198023)) (node (lf 1810621) (lf 1130522267282505802) (lf 1810621) (lf 1810621))) (node (node (lf 1302667) (lf 1026943867054456839) (lf 909835987386449990) (lf 1302667)) (node (lf 105015777091735) (lf 1008906380545622070) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026697) (lf 137999716286476) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 972878683709308936) (lf 3162407) (lf 3162407))) (node (node (lf 14563860629) (lf 1008892084881113116) (lf 891820490707484740) (lf 14563860629)) (node (lf 864796144030826654) (lf 900825487046672448) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 1130534358420930582) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391821) (lf 1071946880663797772) (lf 3391821) (lf 3391821))) (node (node (lf 11476967587) (lf 1117009263874179112) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 1117002666804592712) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007699) (lf 1103492970520854566) (lf 1007699) (lf 1007699)) (node (lf 3375485) (lf 909828289731313684) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 1035933476472012864) (lf 891809487940616224) (lf 13221666949)) (node (lf 12819226791) (lf 8264979114614571089974) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1117018059967381604) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 5682263782215928414216) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 9060728938) (lf 909828290939273254) (lf 3288473609)) (node (lf 136902151184567) (lf 8486367067296275890234) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510305367) (lf 137998105182220) (lf 6510305367) (lf 6510305367)) (node (lf 3375405) (lf 8781559980984648679432) (lf 3375405) (lf 3375405))) (node (node (lf 50031738724379) (lf 8486529180390187106332) (lf 7453367415764194721854) (lf 50031738724379)) (node (lf 5033730115) (lf 1035933474257322048) (lf 5033730115) (lf 5033730115)) (node (lf 16711999717) (lf 16443015200) (lf 16711999717) (lf 16711999717)) (node (lf 3277145) (lf 7969786150348663422988) (lf 3277145) (lf 3277145))) (node (node (lf 1368103) (lf 1117018059967332392) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 8412724220483030745172) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056403) (lf 1130522265135022122) (lf 2056403) (lf 2056403)) (node (lf 116557292929035) (lf 101165136347158) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 79791760605864921497911300) (lf 109960491778120) (lf 909835981346619424) (lf 79791760605864921497911300)) (node (lf 12953460881) (lf 7822320307239519846454) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 137997836353544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 7453178234893030866952) (lf 3293453) (lf 3293453))) (node (node (lf 5570256915) (lf 7379517370382741323804) (lf 882806693443436586) (lf 5570256915)) (node (lf 105015911276699) (lf 9150539925943575281722) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101296856) (lf 1130507970007253012) (lf 15101296856) (lf 15101296856)) (node (lf 3408183) (lf 7969660049559096819724) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236565) (lf 1116987273641295912) (lf 972885277557784644) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 954873077937373256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261609002) (lf 138003205521440) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 7969903243938975268876) (lf 3539301) (lf 3539301))) (node (node (lf 162730472685576) (lf 9150422824656682041388) (lf 162730472685576) (lf 162730472685576)) (node (lf 7181262915) (lf 125351037190230) (lf 7181262915) (lf 7181262915)) (node (lf 8523800631) (lf 134703463465030) (lf 8523800631) (lf 8523800631)) (node (lf 85770362912779) (lf 101165136740374) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 1106053) (lf 837769590141796363) (lf 7453250302382673575962) (lf 1106053)) (node (lf 59926403964941) (lf 9150539918246993887276) (lf 59926403964941) (lf 59926403964941)) (node (lf 1495254455284170764) (lf 1026943867054456922) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1007675) (lf 134703328395332) (lf 1007675) (lf 1007675))) (node (node (lf 702640716170477700) (lf 8456421383) (lf 972874287541846064) (lf 702640716170477700)) (node (lf 34638307581975) (lf 1116992771199778870) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1130522262853320712) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293467) (lf 7231889363602151653384) (lf 3293467) (lf 3293467))) (node (node (lf 1237015) (lf 8486403079600620503068) (lf 7969876242132420296752) (lf 1237015)) (node (lf 1432213954964701238) (lf 9150620990736868098106) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 195719848542276) (lf 134702523662358) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457347) (lf 909804095509102604) (lf 3457347) (lf 3457347))) (node (node (lf 12819095703) (lf 109956934729768) (lf 12819095703) (lf 12819095703)) (node (lf 47833655337027) (lf 8412724213885960978504) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648386740300103758) (lf 16845668432) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3506547) (lf 891802896105521172) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 1026922976333217803) (lf 108862657576992) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 1026915280154820652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 1026943867457142880) (lf 5436465225) (lf 5436465225)) (node (lf 8523800639) (lf 138004682096720) (lf 8523800639) (lf 8523800639))) (node (node (lf 1433735) (lf 123152416636939) (lf 111061680914506) (lf 1433735)) (node (lf 135802102669463) (lf 1035927976967716918) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950553) (lf 1130500272888872972) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 7453340364479616499720) (lf 3309863) (lf 3309863))) (node (node (lf 12416360585) (lf 1116978477548617756) (lf 1071964475802632260) (lf 12416360585)) (node (lf 175926223028272) (lf 8486457142587358347328) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911075) (lf 1130494776270176282) (lf 16040911075) (lf 16040911075)) (node (lf 3211601) (lf 7453232280287582666764) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 7114244136) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 1008922871206690900) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 679987) (lf 1103500667102363686) (lf 679987) (lf 679987)) (node (lf 3473789) (lf 7305793440084505690132) (lf 3473789) (lf 3473789)))) (node (node (node (lf 73735) (lf 1116998269764829248) (lf 107764488110112) (lf 73735)) (node (lf 35737416605737) (lf 9150422830154240180278) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 1117019159881777254) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 7453151213295266594824) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 85767678656540) (lf 7969849215037097885734) (lf 5436219409)) (node (lf 1531963) (lf 7822320309438543102010) (lf 1531963) (lf 1531963)) (node (lf 8523620439) (lf 1130485979774369812) (lf 8523620439) (lf 8523620439)) (node (lf 3178801) (lf 5682263784414951669772) (lf 3178801) (lf 3178801))) (node (node (lf 10404369013426366930954) (lf 1035913683316555804) (lf 891817185193279550) (lf 10404369013426366930954)) (node (lf 5570650179) (lf 8412724209487914467392) (lf 5570650179) (lf 5570650179)) (node (lf 2040037) (lf 138000520839200) (lf 2040037) (lf 2040037)) (node (lf 3490139) (lf 101164465651724) (lf 3490139) (lf 3490139))) (node (node (lf 10846928731713944436742) (lf 8456585256) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119310502125765) (lf 1008922873220038740) (lf 119310502125765) (lf 119310502125765)) (node (lf 1728691) (lf 1103490772168654896) (lf 1728691) (lf 1728691)) (node (lf 900805696441352220) (lf 972859988789952534) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 900799099506311300) (lf 116557292945492) (lf 972888576092618784) (lf 900799099506311300)) (node (lf 483379) (lf 8412616117599299239990) (lf 483379) (lf 483379)) (node (lf 48934106587159) (lf 1130494775062216712) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260687) (lf 891787497707929608) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 8412535038512355262492) (lf 7453367404769078444074) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 102261695627322) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101296856) (lf 1130512368053829652) (lf 15101296856) (lf 15101296856)) (node (lf 3359035) (lf 7453160222693544607756) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305635340) (lf 100061598367784) (lf 972886377069412422) (lf 1279039888305635340)) (node (lf 5704818755) (lf 954873079279550536) (lf 5704818755) (lf 5704818755)) (node (lf 1941613) (lf 134701584252970) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 7453160227091591118868) (lf 3457383) (lf 3457383))) (node (node (lf 58827831877675) (lf 864785692495446060) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 8456454230) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 138002266783818) (lf 16712130791) (lf 16712130791)) (node (lf 102258474024971) (lf 891795194960723990) (lf 102258474024971) (lf 102258474024971)))))) (node (node (node (node (node (lf 155653) (lf 125351036780555) (lf 765696601867157530) (lf 155653)) (node (lf 102816082665643) (lf 864785694911365164) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436432453) (lf 123153758814294) (lf 5436432453) (lf 5436432453)) (node (lf 206716307161176) (lf 1130511271360757822) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 614411) (lf 1035944471588290644) (lf 891803996690890790) (lf 614411)) (node (lf 12282388627) (lf 954863182332723254) (lf 12282388627) (lf 12282388627)) (node (lf 5839151127) (lf 134702523547656) (lf 5839151127) (lf 5839151127)) (node (lf 3227925) (lf 101166076723208) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 7379535384781250838556) (lf 7969903260431649685546) (lf 1220629)) (node (lf 12953559213) (lf 1035930175722438714) (lf 12953559213) (lf 12953559213)) (node (lf 6913024067) (lf 1130522263658627092) (lf 6913024067) (lf 6913024067)) (node (lf 3162431) (lf 828747003226963980) (lf 3162431) (lf 3162431))) (node (node (lf 103914386186381) (lf 900822184887795752) (lf 8781623067663315697738) (lf 103914386186381)) (node (lf 125908377182403) (lf 1026930672914841672) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315693613) (lf 16845832356) (lf 7315693613) (lf 7315693613)) (node (lf 3506539) (lf 7305604288900155785236) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1204359) (lf 100064618692662) (lf 101165405175834) (lf 1204359)) (node (lf 97318390292645) (lf 94566456410156) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1035953265466703962) (lf 7449747535) (lf 7449747535)) (node (lf 2056413) (lf 134703462613062) (lf 2056413) (lf 2056413))) (node (node (lf 647179) (lf 126452897726554) (lf 118759605174360) (lf 647179)) (node (lf 11437512784544503578662) (lf 100062672404534) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1130484879725854732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 7305703361494888349704) (lf 3522845) (lf 3522845))) (node (node (lf 10256777044238822162438) (lf 954848888949997596) (lf 8781560002974881234992) (lf 10256777044238822162438)) (node (lf 106115691372703) (lf 7822320312737077985344) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676901) (lf 1103490770423824406) (lf 15906676901) (lf 15906676901)) (node (lf 3293511) (lf 792723703766319116) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516209168) (lf 109959619084328) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 47834057990211) (lf 8486529204579442917448) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941681) (lf 134702523793446) (lf 1941681) (lf 1941681)) (node (lf 3424633) (lf 7305658332095684329492) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 900825487650652224) (lf 891803990382395424) (lf 10000343173)) (node (lf 11879702699) (lf 1116987273641803820) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1035951068054077536) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 630578716770140168) (lf 3195139) (lf 3195139))) (node (node (lf 7600842271574581133446) (lf 123153758814219) (lf 7453250308979743342630) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 1116992771602710582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107521051) (lf 1130511268005314572) (lf 6107521051) (lf 6107521051)) (node (lf 3522857) (lf 7969876220142187741192) (lf 3522857) (lf 3522857))) (node (node (lf 118757323341960) (lf 85769021243420) (lf 111063023091786) (lf 118757323341960)) (node (lf 869299194305118384) (lf 1008911876090413120) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 1130511268944838682) (lf 16040911015) (lf 16040911015)) (node (lf 3375445) (lf 7305676342096147333132) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565637) (lf 7114276904) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 116556688965716) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 1130507971483648042) (lf 2007251) (lf 2007251)) (node (lf 3408255) (lf 7453376399873705295892) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1237127) (lf 109960223211592) (lf 909831583300042784) (lf 1237127)) (node (lf 1369129474381414416) (lf 864791190053584950) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1531272257522401300) (lf 1103463281693196296) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260681) (lf 7305586267904576503816) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 891803991053746214) (lf 1204243)) (node (lf 11585104751532957909034) (lf 8486403096093294919738) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1576329144852725838) (lf 137999716352020) (lf 1576329144852725838) (lf 1576329144852725838)) (node (lf 3375413) (lf 6493920523659648335884) (lf 3375413) (lf 3375413))) (node (node (lf 102815008776339) (lf 954857684640038952) (lf 8781623061066245931070) (lf 102815008776339)) (node (lf 14161584323) (lf 9150611986836148224064) (lf 14161584323) (lf 14161584323)) (node (lf 61030211084331) (lf 138001863180320) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 7453367388276404027404) (lf 3490145) (lf 3490145))) (node (node (lf 819750800901554310) (lf 819749698637578284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512009) (lf 1035944469642133588) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 134701986218032) (lf 2023543) (lf 2023543)) (node (lf 1008892084880637959) (lf 7305658333195195957270) (lf 1008892084880637959) (lf 1008892084880637959))))) (node (node (node (node (lf 155659) (lf 900814492802809900) (lf 909811792090497050) (lf 155659)) (node (lf 783720904639398026) (lf 8412616112101741101100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5033730061) (lf 125352782102614) (lf 5033730061) (lf 5033730061)) (node (lf 16712130777) (lf 138001460625470) (lf 16712130777) (lf 16712130777))) (node (node (lf 1663115) (lf 116556688949259) (lf 101166479605802) (lf 1663115)) (node (lf 20669939732) (lf 954863183674900534) (lf 20669939732) (lf 20669939732)) (node (lf 7986667543) (lf 1130511267736879112) (lf 7986667543) (lf 7986667543)) (node (lf 3277079) (lf 972867688593031176) (lf 3277079) (lf 3277079))) (node (node (lf 10537312403) (lf 837755301054070812) (lf 909828291610361904) (lf 10537312403)) (node (lf 35738356244535) (lf 8412724206189379584058) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 137998775877654) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7453178237092054122508) (lf 3309887) (lf 3309887))) (node (node (lf 846763051944411276) (lf 102261695397928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 954873085387358340) (lf 109959619199048) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676909) (lf 138001863966788) (lf 15906676909) (lf 15906676909)) (node (lf 3309935) (lf 101165002129428) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 900822189384204346) (lf 882790194729222170) (lf 1335435)) (node (lf 103915728511141) (lf 94565114265644) (lf 103915728511141) (lf 103915728511141)) (node (lf 647239) (lf 126450951569498) (lf 647239) (lf 647239)) (node (lf 2007229) (lf 134703731048522) (lf 2007229) (lf 2007229))) (node (node (lf 1302673) (lf 136347495645195) (lf 891820489365307460) (lf 1302673)) (node (lf 101717107957927) (lf 8486511180285328752694) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493385) (lf 134699569905676) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277089) (lf 891813890416492552) (lf 3277089) (lf 3277089))) (node (node (lf 819742003734659206) (lf 954848890023739420) (lf 909831590682116158) (lf 819742003734659206)) (node (lf 864796144299327662) (lf 8412616123096857378880) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 56631493189671) (lf 137998776270870) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 909817294078165004) (lf 3195211) (lf 3195211))) (node (node (lf 3422904355) (lf 1026937269984591912) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 1035937872572366920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974931) (lf 1130511269750145062) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 7305703368091958116372) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 1008911876090232843) (lf 891806189405683744) (lf 11074117765)) (node (lf 11745452199) (lf 7822257256844736544822) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1035953265735155812) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 7453115184498247565320) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 126450951569419) (lf 855785095410728998) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 864793389076840506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 909804098797781004) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 7969885227341442498568) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 8486511165991677591580) (lf 130854232637520) (lf 1269787)) (node (lf 106115490054320) (lf 105561572687936) (lf 106115490054320) (lf 106115490054320)) (node (lf 131407143297191) (lf 137999044706330) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 7305703363693911605260) (lf 3490133) (lf 3490133))) (node (node (lf 125355399856260) (lf 123152416636968) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 116555346821204) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023635) (lf 1130514568553513002) (lf 2023635) (lf 2023635)) (node (lf 9060024331) (lf 7969903248337021779988) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 40134926016521) (lf 1035937874518523976) (lf 909834881834975264) (lf 40134926016521)) (node (lf 106114751766673) (lf 864791191127326774) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 1103466580228128776) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 693629111553441800) (lf 3195149) (lf 3195149))) (node (node (lf 3422740499) (lf 774704904928591900) (lf 972868784883367974) (lf 3422740499)) (node (lf 105016045559979) (lf 954865381355978810) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510223393) (lf 1130500273425743892) (lf 6510223393) (lf 6510223393)) (node (lf 3506485) (lf 7305577262904345001996) (lf 3506485) (lf 3506485))) (node (node (lf 837755303000948874) (lf 1026915279751708712) (lf 8781541999571487998020) (lf 837755303000948874)) (node (lf 15235342531) (lf 1116998268758081600) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 16442327072) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 891789697402585100) (lf 3424613) (lf 3424613))) (node (node (lf 8486322024707295297670) (lf 8264979109117012951084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270217) (lf 116556689129556) (lf 14564270217) (lf 14564270217)) (node (lf 8121147447) (lf 1130534360165761072) (lf 8121147447) (lf 8121147447)) (node (lf 85771235967004) (lf 7453277321781414592534) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 548883) (lf 1116987274648551468) (lf 972867689800990746) (lf 548883)) (node (lf 1417261) (lf 954857684774584364) (lf 1417261) (lf 1417261)) (node (lf 7315431437) (lf 136347495776342) (lf 7315431437) (lf 7315431437)) (node (lf 1040507) (lf 1103490773510832196) (lf 1040507) (lf 1040507))) (node (node (lf 95118293082253) (lf 123151745466379) (lf 891809494249029680) (lf 95118293082253)) (node (lf 34638307680295) (lf 1026920777310191670) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 134699301863432) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 7453232278088559411208) (lf 3195163) (lf 3195163))) (node (node (lf 14295474325) (lf 7822320292945868685340) (lf 7305793455477668479024) (lf 14295474325)) (node (lf 1432179870104240182) (lf 1026922976736215098) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 59930162520133) (lf 1130494776001740822) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440961) (lf 101164465258508) (lf 3440961) (lf 3440961))) (node (node (lf 990895282651824268) (lf 105559156588584) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026937276696404100) (lf 109958277054536) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 69826438324303) (lf 111061681266762) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391859) (lf 81369229426708) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 1008908577555300359) (lf 7969903251635556663322) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 1008900881645305900) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 8456585306) (lf 16040714443) (lf 16040714443)) (node (lf 1126034063100707004) (lf 1130534361910591562) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1433739) (lf 1026943869403299936) (lf 108862657658950) (lf 1433739)) (node (lf 135802505339063) (lf 8486529194683838267446) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368585) (lf 1103473177566429196) (lf 14564368585) (lf 14564368585)) (node (lf 3211559) (lf 1071957875511640072) (lf 3211559) (lf 3211559))) (node (node (lf 12416376969) (lf 1026906483659030556) (lf 909834889216999492) (lf 12416376969)) (node (lf 860289795624386718) (lf 954868680159297600) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012121219110) (lf 137999044313114) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457357) (lf 6272640659568023879692) (lf 3457357) (lf 3457357))) (node (node (lf 12013838499) (lf 116556688949288) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 109959619362888) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007667) (lf 909818392448942118) (lf 1007667) (lf 1007667)) (node (lf 3391869) (lf 101165002522644) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 105560230330375) (lf 909823886718533664) (lf 13221798021)) (node (lf 16040452263) (lf 8412553067204515938358) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 125352782151780) (lf 14295916691) (lf 14295916691)) (node (lf 3416479) (lf 666607513789169672) (lf 3416479) (lf 3416479))) (node (node (lf 5435957257) (lf 8456585227) (lf 101166210482214) (lf 5435957257)) (node (lf 16711622839) (lf 864793390150582330) (lf 16711622839) (lf 16711622839)) (node (lf 6510305359) (lf 1103500665357533196) (lf 6510305359) (lf 6510305359)) (node (lf 3457325) (lf 972852292208951304) (lf 3457325) (lf 3457325))) (node (node (lf 50031738707987) (lf 1026906484061798428) (lf 882809985938522174) (lf 50031738707987)) (node (lf 5033746499) (lf 105560230543424) (lf 5033746499) (lf 5033746499)) (node (lf 15504023753) (lf 16845668384) (lf 15504023753) (lf 15504023753)) (node (lf 3359067) (lf 882806691430170636) (lf 3359067) (lf 3359067))) (node (node (lf 30239321546787) (lf 125352782102568) (lf 30239321546787) (lf 30239321546787)) (node (lf 12101460473106039095364) (lf 8486511196778003169364) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2056371) (lf 1130534359763107882) (lf 2056371) (lf 2056371)) (node (lf 123154362793995) (lf 891795194289324054) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 9740205152083120300038) (lf 1117002667811340360) (lf 108857020432416) (lf 9740205152083120300038)) (node (lf 864788446912544912) (lf 900819986804178998) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 134701181370376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 693629114774667272) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 7822239228152575868956) (lf 891813892698193962) (lf 10134659219)) (node (lf 105015911211163) (lf 954865384040333370) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101296856) (lf 1103489670777962516) (lf 15101296856) (lf 15101296856)) (node (lf 3424567) (lf 8781316788803793485836) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236557) (lf 94566456066088) (lf 1071964470836330564) (lf 18143888236557)) (node (lf 1613893) (lf 954873078205808712) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261412394) (lf 138004682096672) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359079) (lf 8781559983183671934988) (lf 3359079) (lf 3359079))) (node (node (lf 162730942472200) (lf 837764097147093036) (lf 162730942472200) (lf 162730942472200)) (node (lf 7181393995) (lf 126450683035734) (lf 7181393995) (lf 7181393995)) (node (lf 7986798679) (lf 138001998348358) (lf 7986798679) (lf 7986798679)) (node (lf 85771236130844) (lf 7453340372176197894166) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 1138821) (lf 864791188308672523) (lf 765696604417376282) (lf 1138821)) (node (lf 59926672416781) (lf 94564040491052) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 1035951066443415642) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 107760394567748) (lf 2056379) (lf 2056379))) (node (node (lf 774698310208405636) (lf 9060728918) (lf 107764488896580) (lf 774698310208405636)) (node (lf 65425170161703) (lf 100064014549046) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769431) (lf 1103512759717183496) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326235) (lf 7305676339897124077576) (lf 3326235) (lf 3326235))) (node (node (lf 1252030384766599174) (lf 900805694495195164) (lf 7453376415266868084784) (lf 1252030384766599174)) (node (lf 106115691405495) (lf 1035930177333149754) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603340847750594628) (lf 138001058545686) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3162439) (lf 76971182915596) (lf 3162439) (lf 3162439))) (node (node (lf 104464276209814) (lf 109957203165224) (lf 104464276209814) (lf 104464276209814)) (node (lf 56629748359235) (lf 8486511190180933402696) (lf 56629748359235) (lf 56629748359235)) (node (lf 1648386740300070990) (lf 134704671260760) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3539315) (lf 909817294615035924) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630585349) (lf 102261695397899) (lf 111061680865312) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1026915281496997932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223439) (lf 9150612004428334268512) (lf 6510223439) (lf 6510223439)) (node (lf 8523735103) (lf 1103512765085892696) (lf 8523735103) (lf 8523735103))) (node (node (lf 1695879) (lf 1117015860944044039) (lf 972888581193007178) (lf 1695879)) (node (lf 105015642841255) (lf 9150620988537844842550) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 134702523580428) (lf 16711885001) (lf 16711885001)) (node (lf 3326247) (lf 855758701360300040) (lf 3326247) (lf 3326247))) (node (node (lf 14563844233) (lf 85770363387932) (lf 909835988728627270) (lf 14563844233)) (node (lf 175926223028256) (lf 954868681233039424) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007367) (lf 1130496975293464602) (lf 15504007367) (lf 15504007367)) (node (lf 3244369) (lf 747674509326467084) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 136347495612456) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 1026937269984608340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13651140118577370775602) (lf 1130534359494672422) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3506557) (lf 7453367392674450538516) (lf 3506557) (lf 3506557)))) (node (node (node (lf 188423) (lf 105562176995392) (lf 108863999754272) (lf 188423)) (node (lf 26941055115281) (lf 837769594705231926) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972254741) (lf 136347898544234) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 666607517010395144) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 1026906483658653724) (lf 7305793449980110340134) (lf 9731940489)) (node (lf 34638576115755) (lf 900822185827434554) (lf 34638576115755) (lf 34638576115755)) (node (lf 6107619407) (lf 1130488178797658132) (lf 6107619407) (lf 6107619407)) (node (lf 3211569) (lf 666609712812425228) (lf 3211569) (lf 3211569))) (node (node (lf 10404369013426299748362) (lf 1035913684658733084) (lf 7969885257028256448574) (lf 10404369013426299748362)) (node (lf 6644392003) (lf 8486511185782886891584) (lf 6644392003) (lf 6644392003)) (node (lf 1876169) (lf 16443179040) (lf 1876169) (lf 1876169)) (node (lf 3277151) (lf 972878683977744396) (lf 3277151) (lf 3277151))) (node (node (lf 10847144904496058220550) (lf 136347898544168) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512069) (lf 8486529211176512684116) (lf 13490512069) (lf 13490512069)) (node (lf 9224480056518695862450) (lf 1130512369932877872) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 900805696709787676) (lf 747687708163620886) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1138699) (lf 116554004594699) (lf 1071967769371164704) (lf 1138699)) (node (lf 3959873587) (lf 8486403093894271664182) (lf 3959873587) (lf 3959873587)) (node (lf 5973401671) (lf 1103475376321282056) (lf 5973401671) (lf 5973401671)) (node (lf 3293455) (lf 909801896485847048) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 8486322014807327686684) (lf 882798990822244394) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 1116994970223034426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 1130514567077117972) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 675616915288408076) (lf 3391803) (lf 3391803))) (node (node (lf 1279038238836817932) (lf 1008906378532012072) (lf 1071965570347958342) (lf 1279038238836817932)) (node (lf 5704851525) (lf 9150539933640156676168) (lf 5704851525) (lf 5704851525)) (node (lf 7315742821) (lf 138000119136298) (lf 7315742821) (lf 7315742821)) (node (lf 3359083) (lf 675621313334919188) (lf 3359083) (lf 3359083))) (node (node (lf 10994520700901422022666) (lf 8265006130714777223212) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99740291233317385788735498) (lf 1026943867054456918) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 16443179088) (lf 16712130743) (lf 16712130743)) (node (lf 109960223064104) (lf 7969885235038023893014) (lf 109960223064104) (lf 109960223064104)))))) (node (node (node (node (node (lf 286725) (lf 126450682626059) (lf 101165404782618) (lf 286725)) (node (lf 102815948431523) (lf 7822320301741961707564) (lf 102815948431523) (lf 102815948431523)) (node (lf 7315529803) (lf 1035953265466703958) (lf 7315529803) (lf 7315529803)) (node (lf 25233924214) (lf 1130512370872401982) (lf 25233924214) (lf 25233924214))) (node (node (lf 1155211) (lf 116555346771979) (lf 909818395200405542) (lf 1155211)) (node (lf 12550824099) (lf 954863182601158710) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 138001058430984) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 891802895300214792) (lf 3162391) (lf 3162391))) (node (node (lf 5704425491) (lf 837755298369716252) (lf 855785096081817648) (lf 5704425491)) (node (lf 12953559197) (lf 102261695660090) (lf 12953559197) (lf 12953559197)) (node (lf 6913024035) (lf 1130534358286712852) (lf 6913024035) (lf 6913024035)) (node (lf 3211583) (lf 7010456379322219577356) (lf 3211583) (lf 3211583))) (node (node (lf 121506572230797) (lf 954865381221548072) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377215173) (lf 1035937872303800392) (lf 125908377215173) (lf 125908377215173)) (node (lf 892973) (lf 134702926430270) (lf 892973) (lf 892973)) (node (lf 3539307) (lf 7453178241490100633620) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335431) (lf 100064014286859) (lf 7453340374375221149722) (lf 1335431)) (node (lf 97318390292621) (lf 1008900880974168108) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 125351439925338) (lf 5302214727) (lf 5302214727)) (node (lf 2056381) (lf 138001997496390) (lf 2056381) (lf 2056381))) (node (node (lf 1216014781417340934) (lf 126450683035659) (lf 891817190830424126) (lf 1216014781417340934)) (node (lf 11437512784544503578646) (lf 1116992771199811638) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 1103464381473275916) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178785) (lf 7453277314084833198088) (lf 3178785) (lf 3178785))) (node (node (lf 10671546515) (lf 8265096193911231774748) (lf 972874282441506864) (lf 10671546515)) (node (lf 105015911309487) (lf 900825484362317888) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369543845) (lf 1130512368188047382) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 101166076755980) (lf 3342663) (lf 3342663))) (node (node (lf 1297089473536073744) (lf 116554004594728) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 56630151012419) (lf 1026930673317609544) (lf 56630151012419) (lf 56630151012419)) (node (lf 15973843120) (lf 101166210834470) (lf 15973843120) (lf 15973843120)) (node (lf 3449251) (lf 7453232284685629177876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 954868679756480519) (lf 909818389160312864) (lf 11074084997)) (node (lf 11879702695) (lf 94566456573996) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1117015860944126048) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 738667313829609480) (lf 3219847) (lf 3219847))) (node (node (lf 1187857) (lf 125351439925259) (lf 828759099599880230) (lf 1187857)) (node (lf 9076653869361651925158) (lf 7379562422871689527354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 1103490769752735756) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 8781532959386884407304) (lf 3162411) (lf 3162411))) (node (node (lf 118759605059732) (lf 1116978477548650524) (lf 972888582535184458) (lf 118759605059732)) (node (lf 106115624304824) (lf 1026926274868330560) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 1130512368456482842) (lf 16577781959) (lf 16577781959)) (node (lf 3391829) (lf 7453250294686092181516) (lf 3391829) (lf 3391829))) (node (node (lf 94569074278532) (lf 136347495645224) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 1008922871206723668) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007219) (lf 1130511270018580522) (lf 2007219) (lf 2007219)) (node (lf 3441023) (lf 891794095449096212) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1368199) (lf 109960491647048) (lf 104458973855776) (lf 1368199)) (node (lf 1369129474381381648) (lf 8265006136212335362102) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 119311307530437) (lf 1130484879457419272) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 7453160220494521352200) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 774704903586414620) (lf 7969885243834116915238) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 900822187169611834) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 1103473178103300116) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 828743704692031500) (lf 3391797) (lf 3391797))) (node (node (lf 6862900449933387776138) (lf 94563771711528) (lf 7453376426261984362564) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 1026926276613275712) (lf 15235326147) (lf 15235326147)) (node (lf 59930564976683) (lf 138001997414432) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 882782498147827724) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583015338118) (lf 7084387488397454164012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 9150621005030519259220) (lf 14564270277) (lf 14564270277)) (node (lf 8523817079) (lf 138000521101360) (lf 8523817079) (lf 8523817079)) (node (lf 1008892087498440732) (lf 7453232285785140805654) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 286731) (lf 1008900880973791243) (lf 84667764310042) (lf 286731)) (node (lf 837765199746654346) (lf 900814490588217388) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7315480589) (lf 126450951569494) (lf 7315480589) (lf 7315480589)) (node (lf 16711884985) (lf 1103500668712976446) (lf 16711884985) (lf 16711884985))) (node (node (lf 1155085) (lf 9060434006) (lf 909820594223661098) (lf 1155085)) (node (lf 20669939732) (lf 9150539923744552026166) (lf 20669939732) (lf 20669939732)) (node (lf 65426780905495) (lf 1103490769484300296) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293463) (lf 828753600028393480) (lf 3293463) (lf 3293463))) (node (node (lf 14295408787) (lf 864776896402423836) (lf 101166881570864) (lf 14295408787)) (node (lf 69823350956091) (lf 8486511182484352008250) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 134701181485078) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 693631313797922828) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 1116994970222805032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 1008916274136957000) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 134703463301190) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 882786895388737556) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335443) (lf 102260353220619) (lf 7453376403172240179226) (lf 1335443)) (node (lf 97318390243469) (lf 1116987273641672748) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1117019159478976602) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 111058929451082) (lf 1941725) (lf 1941725))) (node (node (lf 1433745) (lf 9060728922) (lf 107763146031172) (lf 1433745)) (node (lf 101717107957911) (lf 1008906379203444790) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930389) (lf 137998104789004) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293473) (lf 909828288926007304) (lf 3293473) (lf 3293473))) (node (node (lf 10134659209) (lf 9150539909450900865052) (lf 104465953325118) (lf 10134659209)) (node (lf 864796144299327646) (lf 900825485704495168) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029808136231) (lf 1103500666028621846) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293515) (lf 90169349373964) (lf 3293515) (lf 3293515))) (node (node (lf 6644129827) (lf 1035944469373550632) (lf 6644129827) (lf 6644129827)) (node (lf 98531217821735768226848774) (lf 9150620998433449492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974899) (lf 1103490771497566246) (lf 974899) (lf 974899)) (node (lf 3187075) (lf 7453277320681902964756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 1026926277217255488) (lf 909820588183601184) (lf 13221601413)) (node (lf 12819226795) (lf 837769592020877366) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 9150621013826612281444) (lf 5839151171) (lf 5839151171)) (node (lf 3285391) (lf 630578719991365640) (lf 3285391) (lf 3285391))) (node (node (lf 5435957261) (lf 126452293746699) (lf 882806693175001126) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 8265006138411358617658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1130514566540247052) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 909801896888844296) (lf 3309867) (lf 3309867))) (node (node (lf 32437539397651) (lf 9150593952646429409308) (lf 1071975470918910040) (lf 32437539397651)) (node (lf 1597507) (lf 1008911876090445888) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1130522264061280282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 7453277316283856453644) (lf 3539285) (lf 3539285))) (node (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1117009263874228308) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 138000118448170) (lf 2023603) (lf 2023603)) (node (lf 105562176487435) (lf 972858889278717972) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 9740061023700435124228) (lf 109960223342664) (lf 107757508788256) (lf 9740061023700435124228)) (node (lf 12953460909) (lf 9150449851752004452406) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1130488177992351752) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 7231817306008113594376) (lf 3244301) (lf 3244301))) (node (node (lf 5570224147) (lf 9150359765465805717532) (lf 7453277332776530870314) (lf 5570224147)) (node (lf 103916399583387) (lf 8265096210403906191418) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287299617) (lf 134702523645972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 7453151215494289850380) (lf 3522869) (lf 3522869))) (node (node (lf 837756402512576650) (lf 1035922479140667432) (lf 909834882237677636) (lf 837756402512576650)) (node (lf 14161633475) (lf 105561572851776) (lf 14161633475) (lf 14161633475)) (node (lf 58830516477995) (lf 16844980256) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 7969885229540465754124) (lf 3457381) (lf 3457381))) (node (node (lf 26940786663433) (lf 8486340038001930223660) (lf 26940786663433) (lf 26940786663433)) (node (lf 972888033719779464) (lf 1117009264277127252) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523800679) (lf 138001461477438) (lf 8523800679) (lf 8523800679)) (node (lf 1116978478555529244) (lf 7969786155846221561878) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 548899) (lf 1116987273641295883) (lf 828753601236353050) (lf 548899)) (node (lf 26941055131661) (lf 954857685043019820) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495254455284219972) (lf 8456585302) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1007723) (lf 1130512371275055172) (lf 1007723) (lf 1007723))) (node (node (lf 95118293049477) (lf 126450683002891) (lf 909823892758544432) (lf 95118293049477)) (node (lf 34638307680279) (lf 1035927976699150390) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603593) (lf 137997836746760) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 747672310303211528) (lf 3244315) (lf 3244315))) (node (node (lf 14295408773) (lf 900805693153017884) (lf 7453367408067613327408) (lf 14295408773)) (node (lf 1432213955031851066) (lf 1026922978078392378) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1603340847750594628) (lf 1130496975025029142) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3522881) (lf 882782497342226444) (lf 3522881) (lf 3522881))) (node (node (lf 10671579287) (lf 1026926274868150312) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1117002666804461640) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 138002266619978) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424627) (lf 972858889278324756) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1089541) (lf 1008908577555300363) (lf 8781559990880253329434) (lf 1089541)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 136347898544218) (lf 16040714439) (lf 16040714439)) (node (lf 8523800687) (lf 134704670638160) (lf 8523800687) (lf 8523800687))) (node (node (lf 1695883) (lf 1026943867054456843) (lf 972886382169751622) (lf 1695883)) (node (lf 101717107859607) (lf 1026920777712959542) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 1130494775330652172) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 7231979435594699227144) (lf 3227943) (lf 3227943))) (node (node (lf 14563860617) (lf 1035913683047989276) (lf 107764488208452) (lf 14563860617)) (node (lf 1581121) (lf 8265096213702441074752) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 134701181517850) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490125) (lf 828753600296828940) (lf 3490125) (lf 3490125))) (node (node (lf 15235063971) (lf 123151745466408) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1117002667207360584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 1130514568285077542) (lf 811091) (lf 811091)) (node (lf 3416479) (lf 7231979442191768993812) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 105560230330379) (lf 96762392346656) (lf 7231862348606289805445)) (node (lf 16040583343) (lf 8486340043499488362550) (lf 16040583343) (lf 16040583343)) (node (lf 116562394103954) (lf 1117018060370149476) (lf 116562394103954) (lf 116562394103954)) (node (lf 3449251) (lf 7231790284410349322248) (lf 3449251) (lf 3449251))) (node (node (lf 3288604689) (lf 136347898544139) (lf 972878685722574886) (lf 3288604689)) (node (lf 16711688377) (lf 9150449853951027707962) (lf 16711688377) (lf 16711688377)) (node (lf 8523620443) (lf 1130534357749841932) (lf 8523620443) (lf 8523620443)) (node (lf 3506477) (lf 1071931485487497224) (lf 3506477) (lf 3506477))) (node (node (lf 10404224881745549475850) (lf 9150611967044938924060) (lf 7969876249829001691198) (lf 10404224881745549475850)) (node (lf 5570617411) (lf 1116998268757950528) (lf 5570617411) (lf 5570617411)) (node (lf 2040039) (lf 137999849668640) (lf 2040039) (lf 2040039)) (node (lf 3391835) (lf 891813890684928012) (lf 3391835) (lf 3391835))) (node (node (lf 56627600613411) (lf 126452293746728) (lf 56627600613411) (lf 56627600613411)) (node (lf 12101460469257547055112) (lf 1008922871877861460) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1859795) (lf 138001058758704) (lf 1859795) (lf 1859795)) (node (lf 85770966990876) (lf 909809593067241494) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 13490004101) (lf 109960223506504) (lf 972886377069330464) (lf 13490004101)) (node (lf 1466419) (lf 900819987072614454) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 137999716253704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 101164196823048) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 819740899860201500) (lf 909828291207708714) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 102260621885498) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843420) (lf 1130511268542185492) (lf 1843420) (lf 1843420)) (node (lf 3473719) (lf 6272568601973985820684) (lf 3473719) (lf 3473719))) (node (node (lf 15944730714125) (lf 900819985864507432) (lf 8781623064364780814404) (lf 15944730714125)) (node (lf 4899512387) (lf 8265096218100487585864) (lf 4899512387) (lf 4899512387)) (node (lf 109412288167125515646877738) (lf 134701315817510) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408231) (lf 972854491232206860) (lf 3408231) (lf 3408231))) (node (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 58829174300739) (lf 7114276950) (lf 58829174300739) (lf 58829174300739)) (node (lf 7986798647) (lf 134703731900490) (lf 7986798647) (lf 7986798647)) (node (lf 94560953106439) (lf 7305793441184017317910) (lf 94560953106439) (lf 94560953106439))))) (node (node (node (node (lf 1204357) (lf 900819990092513334) (lf 7453277323980437848090) (lf 1204357)) (node (lf 1351139265060642858) (lf 1008900880974135340) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 5436465227) (lf 123152416637018) (lf 5436465227) (lf 5436465227)) (node (lf 1007725) (lf 1103500669115629636) (lf 1007725) (lf 1007725))) (node (node (lf 774704907479523466) (lf 8456421387) (lf 108864000524358) (lf 774704907479523466)) (node (lf 65425170161687) (lf 1008906378532306998) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426882121) (lf 1130534357481406472) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375389) (lf 7453250292487068925960) (lf 3375389) (lf 3375389))) (node (node (lf 1252047976952643590) (lf 9150485866255372320796) (lf 891809488611885104) (lf 1252047976952643590)) (node (lf 106115691405487) (lf 1116994970223198266) (lf 106115691405487) (lf 106115691405487)) (node (lf 195720318328900) (lf 1130507970141470742) (lf 195720318328900) (lf 195720318328900)) (node (lf 3211591) (lf 972854491231813644) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 1026930672914726952) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 1008916274808094792) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407076245678) (lf 138004682539118) (lf 131407076245678) (lf 131407076245678)) (node (lf 3252619) (lf 90169886244884) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 102263910383674) (lf 11006509088) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 1035922479409578028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 1026943868799320160) (lf 53331750412361) (lf 53331750412361)) (node (lf 14093884496544902529086) (lf 1130534362850115672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433759) (lf 1117015861950873696) (lf 1071967772995338314) (lf 1433759)) (node (lf 105015642841239) (lf 1035927978309894198) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454554312) (lf 138001058463756) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3408169) (lf 7969849198544423469064) (lf 3408169) (lf 3408169))) (node (node (lf 14564139157) (lf 1008892084881145884) (lf 108863999836230) (lf 14564139157)) (node (lf 175926222913568) (lf 9150539929242110165056) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007335) (lf 1130500273828397082) (lf 15504007335) (lf 15504007335)) (node (lf 3260753) (lf 7969741114352389636108) (lf 3260753) (lf 3260753))) (node (node (lf 12013887651) (lf 8456421416) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1035944469373567060) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 1130500274902138922) (lf 2023669) (lf 2023669)) (node (lf 3539325) (lf 882786896194338836) (lf 3539325) (lf 3539325)))) (node (node (node (lf 319495) (lf 105561572507659) (lf 111063023042592) (lf 319495)) (node (lf 35737416572945) (lf 7379562420672666271798) (lf 35737416572945) (lf 35737416572945)) (node (lf 1531272257522516036) (lf 16442679328) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178761) (lf 7969660047360073564168) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 1116978477548240924) (lf 7453367402570055188518) (lf 11879456909)) (node (lf 34638576115739) (lf 900822186095870010) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523571287) (lf 134700106776596) (lf 8523571287) (lf 8523571287)) (node (lf 3244337) (lf 738671712144621580) (lf 3244337) (lf 3244337))) (node (node (lf 87421711769747) (lf 1116978477548781596) (lf 909831583702794302) (lf 87421711769747)) (node (lf 97322144410151951708749891) (lf 9150593972437638709312) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2040009) (lf 16845832224) (lf 2040009) (lf 2040009)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912192706764806) (lf 819749696221659180) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 110514274869385) (lf 1026937270387376212) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040053) (lf 1103492971191943216) (lf 2040053) (lf 2040053)) (node (lf 85770967367708) (lf 792723704437407766) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 106507) (lf 116554273030155) (lf 118753162035232) (lf 106507)) (node (lf 3691405347) (lf 900819988146356278) (lf 3691405347) (lf 3691405347)) (node (lf 5973401623) (lf 1130496974085505032) (lf 5973401623) (lf 5973401623)) (node (lf 3326223) (lf 74772159660040) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 819740901202378780) (lf 7453376411968333201450) (lf 14161207443)) (node (lf 12953559227) (lf 102263037804602) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 134700107169812) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 7969669056758351577100) (lf 3440955) (lf 3440955))) (node (node (lf 86322065875085) (lf 1026920777309929512) (lf 8781623065464292442182) (lf 86322065875085)) (node (lf 6778593349) (lf 954873080621727816) (lf 6778593349) (lf 6778593349)) (node (lf 893035) (lf 134701986906160) (lf 893035) (lf 893035)) (node (lf 3391851) (lf 7969669061156398088212) (lf 3391851) (lf 3391851))) (node (node (lf 10994736873683535806474) (lf 8412580083304722071596) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13826089098) (lf 1035951066443415638) (lf 13826089098) (lf 13826089098)) (node (lf 16577781943) (lf 16845832272) (lf 16577781943) (lf 16577781943)) (node (lf 116557292929064) (lf 909809593470238742) (lf 116557292929064) (lf 116557292929064)))))))
set_option maxRecDepth 524288 in
private def p40156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c045824f24fd09b619786270c46187405480ad015e0cc4136923d047e4a06121927f8366084a91ec32f0c3a02b4057833104da37b419b9235016202a410a862701ba0ffc71d834d193e38d4158805b010a36f40f7923c8e3b1ebc38e527d8f6219da197c32f1c0549ee32192798d4e068a936c0eb00ba49b293bc61d0662031419b841d24eb0684053923f0d4d49ce30e925d811205aa91dd23b02ea021c66b48198baa1724032806705962062197c61d24ba0cbc6f68341066249ae0568274865f49246ea832f1b3e085c66b804d010e497430e8d7524d2327c9358171013202b491a816b05260acc1588d511a6636f4075926183564982935c05b01ae020c935819b033234cc6a8927192e649be07580a724db19d433b86790c86191c32586a70d2a1a2c0d1815909a6047a935c61d066a0cc4158833724ca36f2934c04d010e189c31280dd038e0264017813b0322499e0cc9220a4bb0cbc9248dd50c4e189430e80af016a02fc12982491b7a37b410b8d9f19ae013404c817124ba0cb419b8d7524ca327c0e3813b005e48840c8526583de035c0d086ad0c9e1b84133525d815e02d49248dd5065e09246f68d9f042e335c026809904a636f40d580bf05260acc92e8d32a4c7017c0ed86b30c86197c0699261000a01ba92ec04d038e00bc9108d5101d64974930813b193d498602f81ef023a076c92fc68d0f161ae292ec6270c4a064292dc11d00de496634392578f5e197a341c7b10d050cbe19781c91b3d49563e18792a4a70d0470152498c3a022c924525181b238ea914c0e501d648a2927c6510d754936262924c8eff1edc3bf524d87fe38d2925c6bb014e194433e52458c3a4912924c24f041d07260e4802103a1491e0449244a43306ac0ed4555a43234ca197c55510320cba922c0fb02dd490e1309241814e1b6c91fc7af0ce948f606d82610db6190c33a80a7083e1084474523b82e205cc0ba8d0719ae48e6025809892e710b421488e99c56474471a48198c3a02e405d8334865f0cbc2aa92350c260c2c4748253049236f46f6881912e6465c4ba481983de327c40c855d00f523a62aa861d065a0cd40cc88e9193e48dc70183411bda07bc6de88151b3d48de4ba896909be259a474ce031aea35443138625028204ec71f84f51a0e0644275817311d148d630e9233815a02bc19a522b80ce094c40ac1b103c90cbe2aa832e8caf018c91945558cae15543078e028cbb019c12981b103cd195e2ae865d149229142aa86130616284440a8c9f0aa2290428185ef24561de432b87c70c7d48ae9158532902b205440c92338c4e1874919465d8aaa124c309830b241219742f58a24a46701ec0a080ad015e0384918c34d0661206631185d10b82011c02485288cbb0c2c3098555092648242ae8a13148e206431186050f4219743ba85511486140c299922b193e38ec1e085a71c420384024807aa4570f2471d52098bce482431f45558aaa156c9158a44a45f01a41b083b8a45b008c01981c6a45715542ae8e3f142229242a88a410bde140c91587c70cae1de429983c71c7548ae5248613061618fa914d2211aa1489e2f792258c7e1f0432e92238f6618822aad2190aa9488630e921f811205ba2aac30b1a6638fc3099197148e487c50985551486140c2f486070f4219743ba85330902289290fce3f243b127c51251978bce465a90dc2b11c0548661598e02865f187419682d71c050cb619780bf065947de30e82570b3e1be606083308cb7196c37c41bda3ee1bea0ddc1bb037a177232cc6590f55482690487c0a42f17a43025215820a05128f7d1ef0df5484e3d192118f6e1b9a907c7a30c11483632b87a50c09482e3d286570e2a0cea904c65d0f421822903c37d08bd48162fe85df05a61842388c65d0e21480e3a48460a4031c44378c7c30de147fe08a8190a3fb1ba419e91fb8cae1c528fcc7c123ef1f0c37251f5851a46e631091b90dd11e5e24d83a322fd1d563cb85bc8e931e9c3a4469f8eaa1f0c34f51f38682169c317860f09f51d163a291f18f861d528f7c7c30f411d463e18750a3db187417c82fb050e08328f5c7a70dd147a6139826b018916862d08634a3cf0c1c31a51e5849e082a8f1c24d041947863d287a70ec5477e2f983110549477624b91db888e117a8ecc01f00620e328ebc1b50366472a8eac2f92396022c0d9824f0419474e0d9822904154746046843306d2100a8e7c263239b1acc3d786da85fb187418082fca397187417e47058f5e1c128e4c3050c69471e03483b480030024002800108420f1c24083ab023e471639191c38f161a328e0c3b70a7b14f42a385dca37f02dc05e8034a37b147c8ddc6210eda46e63d387b8836f06d40db85dca36f01a421983b481f303e422b51b58c3a2c828d9c06301c201ea8d8c06307d601ea8d7c71d235b1ebc39c51ab898a324a8d4c62106761ed43db87128cab1ee432b86e90f6a19543d1918ca34f1f0c3d951a58372082a8d1c6190afe0fd42ba51a18c0e14648cfc7a30ed71edc3b5519d8c32161c10f919b8c421b543c887baa33318641fa84c8a32f181c31f87a1232b1f0c3e05193894e182a8c8c5ed0c11463e22984550069463630485af0515462e30d827d061a0b921eac49b08820f528c4d18914ea129c5495189893a127c53c518783b207c21eac3a307a9) (ReplayFast.packedGroup 6 0x23c6478919711dd341630e82d705aa0cb24b7c55504ae187432582570c4a03040cd859f246e07bc6398c6b0a86324464b84f7091613b450f47f7a55e167a325c33505a20cc2323c27b260d15564b781ef04da492497c855518fe192c3234555a5f21fdc97a826d1a0a017c924813b24ae35f46888ce5010606ac07385552651495e9249257010601fc9348cb8a4af4be43fb826d1a0a017c92492571a2e4adc08e868d0f1619ec053842b085e4c5292bc0470282170431285d3027611cc92b92f90fee4bd41368d0500be189c30e81ab24d207440e38195005a00bc0b693290f161a349968d3119b6149c691845d195205e4472532d823a03ac0738cdca653017c33d86b9014e165c0f0525792de4be40f787f704da341402f92490c4e189430e8d0d1ab231cc92b8d55010604ec67080e7023a1a1c93481c70f5e32bc0ca802d005e19ac01f816d012605dc69a52f981b625d606b8d6e92df4bd413681d300be17442e4896f12e21fe42a7859523a2490497c80d726511fde97a826d03a617442e4861d05260cb419b897512de25c43fc87f70a9e4be406b91d1265315b46b549758c3a0a4c196833700be49240f781d526524cb463f8d7d24d232e44ba8dcea65f07fc053927d0d914cb6041805f254209942ca86db03fe4cae3d786c6a653033497f80d7195e49a46aa52f584da0c2c30e89f525ea2794196827d05ae292497ec5ed25f94bd6523861d13ea184c16a8a4904f60a2c37786e50e321f0c3b987ad0df6181c17285ab0bd2159452185190aa228f24bac07f12e9192e215842f25e9191e02f826d0106029c33c864b0d6e19dc32386c9035618740ff856d25ea14bc0f0829325424c9e19b832ca62b37348e88dc88c87017c05386790c961adc33a86430db64c52197c08b049e18741078213042a06a419753158c3a4c5490c5325835614bc0f052a5a54a4862991c79f0d6d4c8608e8d16a63f07bc63b5257808e3552682c61d03360acc1968335066e093c682813525fd3416922929b24ae35649228d3d026a04c409c8c7f19d63414962931b8d564c663cf8662a4af491498d8135026231bc98c8cdd24ae4b1298ec17303414c6e09a813102724c64321865f0d4e341463992c519c134160d081a702e613ac682531980be19d435980a7085610bc97a81ef2596164c2cb89daa5eb324c8e88c90a58b017c0f792f480fb187403e8081010634ec6d0819925894c5e10981b31af14c56149832d26270cdc13353118c964ae2987c42b085e4c366db91d11b614c2e02e80a7254e0492984c0db014d4c1e14581bd05cd4c163e186faa607030419a5301811a0ffa97fc0d701a631ca97ec28b25f7484c30352f9a492031c06980cd18fe32e402192f7810e0272956c6c9255a098a97ac03b00dd4bce373828aa5e336dc2978e228cdb1ec43365241a482098a977c29324314bb669d8d4b0a5e47446a351a78b7a18848d38792a5d719d405352558a3216f492a8768a5d3013404c52e78106017c0d592cb0d6b07fc35a92e58f621b22952d2a50d6d4b8e02f92caa39f36dc64992cb01a6473a970c6750f5e19aa96fc04f01394b76043804301314b6e0978190a53f10ac2178e228e4b1c9c329c0a70ca619fa328c6b30d76190c328865f0e4a4a7a96cc64b25af19e405352d5814e19d433c86430c96197c390929fa53e01ca969c79f0e414b4635992caa59f017c0308db0a59b06a410952cb83560772964c6270c3a17542e482cb069a0cb2963c35509160ec2962d221049e4b0e0178212a583093c10952bf885610bc95ecde323a2377295dc56d06aa13141fe52458112491295cc68b02394ade07280eb24ce34f295acd4723a2352a959c0eb25454ac60378005023925d606d842525411fde4b889750fee165492152af883a4a82956c7b10db94aae95380a6a5474a8c05352a98f3e1a2a953c68b254b1e7c33c52a38aaa19ea950c0a70cfa0994371c6510dc54a7e00483aca53b15b4694529b8102020c69e5299809a071a94bc7af0d0d4a562ac807aa4df0174937529380de4a46053923fa47e197a947c48b02494a26129806705620792929c78b0d31486e31185a69b1b363463b83c51b2125be4b889750b2225ba71fc3370341193e30e834105620cb2136c26d1b3d1556327868d02390cbe02f861d014e490c33c83370c960cb435b829303b509b6929832f042a1874115822f1baa37b4041826d033606646998d511aea25cc02e80d7014e19e432586b71c7e36f42aa92432432380e19b82930659155606b81ef193e380c90d926c84db494c2aa8171009a09b4931c087013548a692b86b2a43704ec6ba81731a0d38fe03382530362486c0f245559aea494c197822f1bda035c94482531b7a017c2aa8c9f24c60a4c70182b3028234cc71f9229023a1a1c321928d8d4e499627581a2a4c74a241298dbd00be494c197822f1bda035c1158dd501061874196833703421a9c321867512e6029a2aad253065e4a241298dbd045e37b430e8555065a0cdc9324555a4a60cbc1178ded03de08ac6ea81ab0526498c2aa426184c247340ed528b8f5e1aca944d253065e08bc943c6270c3a0cd4198927185a20d32929ccd71aea032c03f9253033606646998d5102ea01749385253865e48f4124861d24a60cc2942c7b10d294a0e2628158a47b189c311861d047e)) (q (ReplayFast.packedGroup 6 0x9041228212904b1ba40af85c100d64e4c16a82d10c2618745b68b1f061e191a37dc61d10491ba630e8b2104f60a2c9c186132686057c2e0806b2726187459082d116de0b5462e864704f6491431386230dde1b9437487190f861e9c3d686fb0e2a0bac19f81f704b2096c305933f092608fc91b8144a707184c9a1815f0b8201ac9c9861d16420b445b78647248a17542e49395059e074c13d833927054e56309830b0c8d4e4e92285d50b92050c47882c8a7231f149aec7b70df94d3602d80d10342047499ed2a90d554cee3c586cc8e23066412983308b83170466e8711267631ba388d34302be170466e87111a6a34fc0f78d411a760b4409f8131056234246a1933d06722d2299dc13b1a811c462e08cdd0e2204f40978d4f1a6a342499cc62526b91c46637871126721c440af85d50b924cec9a6538f84de071a99dc7110b824d9c66e47118e22170466e813f1a811c466a7933b0e220f4c6a6538d86c20ed299dcd4f0c4a18741248d350662066c9ae8d088e23353c2e08cdd02be17542e48711058e04c499d53758d9e1d7c339471180b6091c9ba871100e2198c3cf873d0b4635346a88425088613bc69a5375807232ac9b6cd3926a7037c1178274a67b11fc6a752e9823a004c0ff471181aa35322e0c5c11a7e189c3128105032235040af82d10e2225bc8da8d388e23184c30e891312c2242c13d830f0e2117063138625020a064469a815f1a820b44309861d0b82244c48583390c8d170669a86270c4a04140c8815f1a820b442e085d312de021c99e847325d20ce46a182b3028a010c06e809aa67b04144b78d3501ae057c6a08293268604e40a08d0918de017499681ef0d0e34e469d87af009a0ac40d886db1a86071c19c9335842a0992974c109167946d604380df045e4ba257dc7a50e29194e3298742904b06e4126821282bf189c312935302be064457d91b5104a0c4c4b08c3519ba17042e9810917da11cc2588c4909a64db2412c6270c4a4d4c0af819119ba46d499a933d06160d1c2e085d311fe04245468473027205049ba8c6e82bf4d0c8da8afb26a620940af8aa51586137c9b653858c7a34ca0afd245270a4e3405683130112189c99a933d06160d24312861d02be05b40ca8d110112189c99a933d06160d24026822f0139057e056924519b6022400f815f1a2225840bc8ca9045e02629c6d245270a189c99a933d06160d249af8d10a717091c0f253898c0e4e1e31087a30f6e1ed29c2c29b04fa189c99a933d06160d2412c938385164e06375937f8f221b0c0f8537d8dd64dde3c886c2904b46d457d8825266a4cf4185862726ee0d2469a92451a1a0a6c6ab88151aa948fe053923f00e14dde9a991b5266a4cf41858627068e34d4922937526ee31ca9bdc01f00864de60ca816ca6ef18942e085d305ae050456084731ae62a3425184fb155d4dd631391b5266a4cf4185834715f62b0c9a9806b05ae0514560849326e709ec2f393718c124dbe3d192f38f6e4bca9a9d1b526a62bea9b6ca990626305a9a9c627266a4cf418583470c4a04fc27a93530626234e61a8c1709a63122412c8d306262092983c27b260e0a329b5d2fb05194da6313813b068d4d9e3138131068d4d9616b8346a60f1bbc38c87ad26c1196632c874c902b091c40a51b5a60e2bee30e8b0715f646d29adc6270c4a02fc056935b04e94d8e30e834106592bee26f8afaa6c3179c303535f811218740b7816b0c4e1894017801f01ee4d6c0e3535d89d611fc27a8c00a6b708bc0ca47578f6e1d5a9accc2709be3022983c61326a609f498353578dca0a2a9aacc5d1866137c60a535395864d4655284df15314d3e95486caa69b0b4416447a58f4e1e929a5c67d014d4d266a192451a3d4d1e1688346a68b49146a05343938a276c26f89ba8e8f1edc3a3534184f60a3299bc2131b894cd619b861d266e4cd48da533d8c3a4cf299fc61d13e2291c1878a008d6b06ac35a9218a67b4cdc56a533b9a76350c2ea85c90c3a3424167829b266e296299cc3411a814cde99b830d06262dba99bcac3061e29b2388c2e706761c4437d533586222962999d2190622099a998c27b05154be6044861d25f14c360cc8334a5f30844107802f017e488297ad32d1a11195632a8620a48b065c92252378112187491b52c98112187401c803b198233cc91bc0f702fe05b2918c27d06260b9a4fccd3d0ada352a2aac55504b2486a2aac55504b2189c30e825713f248c28d5d1ab18dd27e612b855524920964313861d018206640cd859f25360d34964854d065a0a4c4fc8df5246e10b412f8d1d1a824ade24580eb261527e650289fb09be27e2947c05d1b924adc94752af885a10a498652698c3a066c15983349a0b037496e48f181ee499a2aac2590aaa486c12b830b0c4e1894682864b018206642cf88f10322044c12c921b04ae192c060859f24d235e42a881d0a4d3095c32580c124af15142cf48f18b1e184c47880ad0166495c91c9269255e05d42a28d56a55f151469d52698a8a32da91cc0ad016648e292bc09f12df25bc92b8ca502e632aa92bc17902ea33724b7cce11a6a05dc65745558616189c31285550b1e095c4b7813b1a0a192c0cc819124d2495a325c61d0c9549a62c7830b0c2618749578a2f24d227ca957c6130c3a465c4fa8a3124d3054c32352578c26) (q (ReplayFast.packedGroup 6 0x1e7c33c805b01064fd69f280a6a7e7034c9f8c33904cd363606080b300b601ac6cb91d1080636441a78363091636341d553cfa79e4fae9cf829307e6066406080bf017202cc02d861d03ca07ac017803302da100c0b88d6b1c1637340688083014e19d43d786a70a9606847118311061a122c57f53cfa73e0a4c1f9814d02d602fc05c805b279e15b40f5852b0a964b1c6e453cf85260fcc05f80b900b607ac29592c70632152c71553c7878a0eb271fc52b03cd2076276844287e749140e98d15273e345c0a6816b018202cc18c8d330ada0ffc6944319818202fc92b41d3829a05ac0cc9245018202fc059805b0baa172430e81d3059e4f1c18c8d0d1a3e03449e6881d279e38fc0538ca90cea19dc33c80390f5e1ec43cf866b0c8a1adc68893931a2e06ac1f981e102da14ac0b8859f012634cc0fd93db8c7a297240ed24503320c6468f8d0d01a24f1c2ea85c903a60b3c02d8627069234640f78339103a4f6a18cc06b06324fac9f7c0d125fe356a9f5c319278e49140cc85d50b92074c167814d02d6030405f805b27d607bc6ec8d5b1b024f043c5868d0d5a4f549f693caa7d74f1c92d53df817e02cc30e921903b64b369668d58a4b7016c958875f0d76076c009800724b54ac602d86670d1e4ac2538c43112e50c660a6816b03324f7c18c80bf27ca4f1c92281990baa17240e982cf029a05ac060805b14e24f043c593ed27d64f549f053ed8c3a2aa41878a50a7d7016c9f2814d02d602fc06093c7248a06642ea85c903a60b3c53893c10f1606ac041856d278e49140cc85d50b92074c167805b086218f40538aa90cf21e7c35b81e10a5e4f549f4cd6b23a2359a9eac6ad0d1a02cc02d861d023a048c07284d302da4ed60b881a294e318949f393eb0c4a168c6cf93e91b350c669f793e5278e49140cc85d50b92074c1678a7127aa0c649f393ed27694fbe9f293c7248a06642ea85c903a60b3c19b93d506324f9c9f68d7d04de4be29f6c62527d74e4c2d18dd51b9e4fa627b863d09da2aca9f3cd59272635529f2c0d127c703546b74319a78e05340b580c1017e016c9e0878b0d1a1ab43858319279618f49f0c5a31ae94f2e059805b0c3a4f2a9ead3c7029a05ac0cc80c1017e02cc02d861d1ac2362406893931b8a4f043c5868d0d5a4f2e08e81a101ca4f2a9e3c14d02d606649ea829b278e07bc6ec93df9b124f769c98dc5018202cc2d18e130ada4f129eac199248a016c313861d1a1a347c06893d506924d6c0f7833927b620a4189885ea7b7491468681991a3e0ce49e693d9814e4f5e33a87af0db6099a9ead2451c7e32a401c93cd1a1a034402d80bf279e029c33b87b10c8a19d43d786a70cbe19ac0a6816b015a02cc30e806f03aa0fcc0b681710342024c9e9c33727a3085413a43f3a48a0304059803101ca100c00c83f31a5138fe92293cd1a1a034402d80bf279e029c33a87af0d4e48dc6888e3f23694f3e041807f1a2e4eb465453cd885210b469491d11a4d4f1e0cc805b05364b246b080d100de197c3d786750d0e4f1a9e5c17102d94f1e0cc8d6101a2016c9e38cf301ce047c2458e0723a2382c04293c98852029a9e3c1991ac2034406080b300b648dc660807f014e10a49e2c3ff1c154d6e6ec829b1a3138fe0b892451a22343471f935aa78702b405f86270c4609046aa8e3f04e94f060d580830cf61ae405381e10a56164c2cf8972a77f1874124930ca77b03ac04182e10536055c9a193bba5521a5a9dcc351084249f600c80a724fa191293fc75f0d9d360630e8d811b7e022c93f53b785664d8a9d9d3b31aa14e4e0d99392a76b18f42d18d9ea7670b846ea53b18806378a9d7c1b3047d1c9e3878726a75b021c30e8227041d4b8697080a6a757013411581b3038d4ea63d893a78cee029a8d6c0a7088646b433a53a581a2355a9d1c0e901ce34ec9228d14a65b1874996811d011203940b653a19b7e0b846ec539f81161bea9ccc0df04e94e5e0b88175236a32fa9c9c61d01160894108537fa6360682944c1b125114d7e02d80c926bd339601c803b19ca32948da8ceca6bf024c038934fa63219ba9a1c0eb0239209617081fc8dd31874373c19904920cc2361c08303f918269bf936082d7170430491fb02be4e5c0e692450baa17240b580b9017e0664167855103cd05ae2e0860902be01ac9c992450baa17249af816b059e192c12b921a82d74e64304934302be17043748627011218740b58625244203dc0ca822b01ca01ac9c982d1104a4d843d187b70dce4e7c3d487910d860854922829300b6074c15881f101a64e846868d591ac2020c187811d269e08029d0c61306724d246e29197023a020c21892aaa73f18749988ad48c13170492293990dd202240af934300d6189c2ea85c90c4620949c985e7273e0b3c0e986fb048208ec91b8259028a124c304937fa6fe1ea29cfc6270c460664325824f049208ea9ccc6e90b82057c9a1806b273220949c982d1273e0ac40cc864b1af209240f78d80a73f4be46be92450baa172430e82cf1b124cfc9ce8d8104b64d8456a87a305ba4bca9cec0890c4e189430e824704ea02b406f816b2737488407b8194a73317040af91fb038e4e5e92285d50b9200bc0d89267059d47ee04486270c4a187400f8051009a4de2360d1fb0d814e56187833aa707189c311861d0486) (ReplayFast.packedGroup 6 0x167c29582670dbe1e7c35b81dd25964b329f6c2131ab14f766ad8431065e190c6ac52b381da34d4040805b03de357c6ad92b326c54f2e03e80ed1a6a02049f6833719d201f402d861d279607bc9ee832d1ab64ace14993e527c210c495953dd815a02fc02d93371bb2362413a939326a6168c9ee82151b8a330470980c908624cba9e5d3ed066e33a49fc933701d6020406080bf0172016c70680d50846029c33a86770cf21ebc3d8879f0cbe191434a86b703ba14ac2cf8e130a5e381c8e88e0b098a05640b893cb069e00241db83bf00e54f2e05680b300b64f2c00c53fd8f6e4fee3ca85bca7f333a403e861d065a0a4c02d93df0d761d7c3479342a7db0cdc674807d01da34d49e1c081053602b405f805b26861a343c586b90d9a4f7c0f78d5b27ce09d49d8c1ab05c208540fe526d89ce110a6bec79f0d164d0a674c07d1aad32fe30e93ed061a0c4458546e18c3a29945ac83131599074e26f8aca80fb074c9e186e1197e01f414993631b5101f60e993c30dc24abc03e80ed1a76034402d92b2997f4f0c0e986e1018202fc90d8cbf0b3d33761b0846d071932fe31285430ab236e427b8db109da122c1e48b828dc3034407680c10166016c65f8ce919ba1aac356879f0f161924331868b0d6e19ec3708d7d00de07bc0ea8d3f010203ac053801908520d3c9d84d7d81a2030402d8003000a047c6be81ef014e10a49808de29afb034406080bf0172016c03a83bf1afa3604965848b0a560eec6ee4d7d81a2099a66ecce901a2016c0d381a102e2337434387af0cbe1b6c6be806f006e00e413380ad0166026c65d4d7d83de13b46f34cdd81a206840d3861d197e0a4c196862719d20d340768cdd03de34fc0b984eb19da04fc6f54cdd81a2069c30e8cbf05260cb43138ce9069a03b402d926d09d635f46a7811f01ce04fc66e526d81d6047c6bec4d309b62722674ccbf05264d8c6c280ed1a82020406880c10166016c9cb926d014e10a41ff8dfa997f034407680c1017e016c6d68cbf02d634fc69c93931a7a4f043c586ad1a8206841a081711af932fe6d680d100b602040759343269a1a340b881750f1635f433d86b919d20d0465f91b51b094fbe1378348a7d70b8418a53d5818202fc2ab859ea79f4c6436f41d38c3a0cdc0e98293065a4f0a9e5c0370072026c6605337817e02cc30e81a903564cda9e1c11b01da06729d2c17302ea33cc66093a38096026a0e9c33701a203b402d81d31afa34ec04093430d1a1e2c33d92c7a55e029a95cc039258d35f607680c1016636b46be8d3f02d634e49c985a31aa20ffc4fc4d7d9b5a034402d808126861a343c5867b0d7235f46744dad81a207bc92d4d7d80b64d0c346878b0d0e1ebc3358d7d1b5a4ae29b6c52b0b3d4ae606880ad017e016c13a82152572020405f80b30c3a06a4003821319724b1e0ba8092a57319ec04080a70d72030405f861d03c214ac2cf92830b264ca461a8b2102a62582941cdd52726367a6d6c05b26861a343c586cd0102034406080ad017e06ac13a8215278207fa6bec0d1015a02fc02d92b901024d0c346878b0cf61ae43668dad03de33a49d6827526a608546be81ab0b4607fc05381e10b26367a674c0c1017e36040d580a703c24afc295859f1bd9074e19b80ed0c4e18940c981d325720204313862501da064c02d92b926861a2c3cf869701d605c49418ce8a573034492d80ed017e07bc9b68d3e99d3189c31280ed0326030405983ff017e365c6d681ef19d136b6068925a99d34d4c6f143f3818202cc1ff41d381da05c406080b300b634ec04080eb26861a2c3cf869702b213141ff8db681db030405f80b30baa172430e92450332074c1f992c701da0b3c9d28dab1aae4fdc6d68da125f2084c10a802f006605b420181711b6e0214674833927da368c9ea93ad0f1632dc338809299d34fdc9d281a1269a1ab49d1878b19d219c491b8093196d03b61f980c1017e02cc9cf91fb27d603b28fdc625010602146ac9315091613dc6e784ed112903b69cf92c707e6016c8fd8d5901a2029c33c80ed0f3e001495c40ed87e64e7c6ac80d10332371496380ad017e02cc02d861d0cea19e43d7879f0cd61a9c345811d2796039419b833902da36fc0b8827501da085404951fba7ca4b1c1f9805b23f6001495151fba7ca4b1c1f980b300b618748fd816d01ca4a8a909c67b014d47ee03591fb27de06648fd8171258e0fcc0a6816b00b6029c33a86790cf603b43d7879f0f164f3c353868b0e16085c0fd81231ab637640d184db063547ee0b8805b23f64f9405380eda58e0fcc0cc924500b617542e486750cf219ec3d7879f0f16197c353868b00e2047409180e701da4f0c9ea81a309b62aa416482d5186e0a349099192a78732bc91b8ce0a3f705c49cf805b011e03249e78215014e19d43d786a7278606c48fd81c6a79f032402d92e101254c5e2a6859ea58f074c05f80b30c3a4f3c6d693171b4136b60e992af07e64e940a6816b018202fc02d8083014e19e43cf87211b5a36dc2b68dbd0b3e14ac96385431b614fde01c803b196e48dc6744dad83a64abc1f980c10166016c8e884031b620d3c1b1848b07560f146d653cf818202fc05993cf27d710a4218842d12e6167c2a683ff1c454f3e9e787210f3e19e49cf805b27ee356406893eb010a029a9fbd3cf0e42)))) (q (q (ReplayFast.packedGroup 6 0x34b409980e91a0133de03e939f018202cc26283ff1b993316076807d273e4a6c216805b014e19dc3d886c90d2a0fcc05680bf017202cc0b88d65198a25bc6aa82e12812057400980e903fa33dc10a804f013135566ac817319d533166b2817101da01f49cf929b085a016c05386770f621b2434a83f3015a02cc9d182e1281e05746aa8015002633140fe82150132502c1e48cd2a74705c403e939f015a02cc6ac8175274632e26b2c62509ee3592a09c05b023d35560ba8d549acb0c640a981711aca05cc0ba9413198a5042a09c61d1a02341c276863d1625504606080ad01660ffc04d84c5199d331603e939f085a0fcc076929b015a02fc05c8053009632e4a048cc49acb01f49cf8319061610b41f980ed2536030405680bf017202cc6ba8d5928124f2c6b283630805503e0b8807d01da02fc05c81b1236a079c4b78051281b15440e6540b81da01f49cf929b085a016c053867b0f161c2c33c879f0e420fcc05680bf01720eb429581eb04ea0a4c19b8314a813016c053867b0f161c2c33c879f0e4219dc3d886c9078a0d441d6852b03ce07ac0d4829303fa4f4c18a5407866e09d2a02c61d16162bfc2629403891634a2a00c07d273e03b49ffc16b27f327e46a853ed8ada0ff29f4c0ad0166026a9f3c6790f3e1c841a7803300b60f1471f83aca7c70a4c0f2467f8cfe029a8d6c4ed23594f7e3278d1ca7af4c6439e41ad835e06b496ac587234d0fee1708015002e05741fd8202a59b4c0471152b980b64b52957c219234d4a7e245930a92e74a7c71584271c690fce90d8319863201f607680bf0166016c31386250c3a0fcc0cd807d1a76355c6d592af010203444b983491b460ce49508215041e368427b8db905c213b456749738b4625ca03ec0c1017e25cc2cf852b01da02cc02d861d257201f469a80d125664ad410980330352100c99480851a954ad694d8d3d03564ca2959c429085a4ad203ed2b9018202fc4b9859f0a56016c040807d25664f8c9948429085a4fa2959c0bf016618740d481ab27d901f60688081257201f44b9805b0b464b3495980a706724f5a966c0c1017e167c059861d085210b49e38339259a06a40d5821326294f1e2a18ddca57325cc2c781ef2572168c06892b30846379a959c0ed12e64cdc040858f2572016c32992b2a66f168c69f52b9a7c2356a959c0c1017e25cc2cf85a30a8637746f384ed0792110a659c2e1160101f606080bf12e6167c29583f3033601f402d93491ac24cdc04080d1249a4ca40f78cb2a49b10a42168e0b23a2381a659c5a31bb125ce9f283f3033602fc059861d196636f46ba8e1312e6375410981b31b3d25ce0768d510102016c4b980a70cee1ec43648695018202b405982e1035607f410a923b249a056a659d3e507e6066c02d8627086232cc1a492b32572020405386790f3e1c849ef93c71aae36ac6db8da30c7a4f9a9e3c0bf27f24f1c0f78d80a7f3189c0cd8349017e02cc30e81a9266e084c6c0863d1ab237349f3c339098a2d629e3c43100b6020405386790f3e1adc313819b06924ca40ed852f05264fe431e93c727ce35ac2628cbea7f314ac06080bf017202cc30e8e071b8a084c01983bca78f18f49f38339278e32fa9f3c08108622d649fc93c7898a378a95cc62707e6066c1a4843101da34ec6a18d351a7e18f40f7833910be4fe2959c3f3033632cc21880ed01064acc69d8d431a6a34fc0f7833927f132ce21893e501da0304059805b196605ac95c929b1a7a27e4053856d23a2100c33c92ed1a8e0d3c1b1879f1a8a1c849e352b981da4e4c69c4cb3a5664f9c21893e500b6020405386790f3e1c8495993df0cf61e2c3ae86750f5e19ac1f9819b017e02cc30e93ff0c7a32cc2628dcd041e4eb410a92b9199d4ffe04080bf016618746e2820f275a085495c8cc09967138c2768dcf01da02fc3138625275a4e4c0c9894902ea32ca9efc0c1017e02cc02d861d07e2100c019834f06c6084c6e38da127be4c52959c43127ca016c04080a70cf61e2c38586770f621cb436483f30336030405983ff25654f7e29793c6a567020421886130c3a4f346d593371c1613142b68b0703fe30d41fe82e30c6e4aca9e6c6130c3a18f41708b0b06362c8426284c30ad615946db829d853a0a548d353cb8c3a35846b582e1278715b42628b0687e701f405f80b30c3a0fcc68b821303663442994d24b03b90fce03e93cd1a2a33a40768d090102030405f805b07e634cc2cf852b2652077435d875f0cfa029c06a8d2ca65307bc2d18d1887e701f468a93cd19d203b4684808100b6184c30e83f31a5213142b68c35160e18dc1718d0d01a2029c33b87b10d921cb40ff83fd2567161c1ad835d234d33a605f80b30c3a06a40d582131a2d01f605f805b0baa172408d807d19d24f2c959830b05360b3c99493ff280203249e193df195e1adc9d6879f1ab21c249f5540185364ca492d53c3a7fe0c2c31383492785077e8e681dea7ff03b469a532981da34d40f7829b018202fc02d861d0102356c9f293e703560b8452e83150e121c2c3cf878b0d6e4ca40f0936d1ae94ace03e92b31ac14fe602d80d327b14b3606080bf0b3e14ac0ee91cda39a099a959c07d279633a40768d3525664b349fc53dd84de4922966c0ed1a6a020406080bf0166016c30e8d5f0682356c06993dd1aea) (q (ReplayFast.packedGroup 6 0x9142d3429d898a38c406a81551c6a130c538808100fa016c30e93cb1b9a029c33b86790cf61ec43cf878b0d921a2c35b870b053a505c70583350526367aa0bce3505c2503e31e94079c62189430e84f71ad650162768b12853b01f430e8db7053a382c19a833105264f1214ecdb70356020430982e10c7a07f4101831b0b0215ac14e53cb8c3a4f2a9e2c05b243207bc6fd83411bc547360f791cca5bf107c02d835525bd4e9602d92df87920eb28e6d1cd2431367e1609343247120e610a92de82ab20e412b80c3016a13149e2883904aa092c06180b5098613140aa8081274a0ffc6cf4317862e029a95cc3c5257150060d58e3f83de4ca26cfc05b0c2638c46f18db701aa108c0d581ef014e4ca433a86770cf21ebc3d8879f0db61b2435b82630406076c2c08503053920e6a029301280a167c0aa8e3f1b3e131403e86250c3a382ca008e31066248e40759261280e13dc6b584ed1071498603e861d066a0a4c6f1854524c236daa03d1e906822062a02c1551c7e1314312861d086e10d471194012472501424584d709ee2be26cfc4c50102367c980807d0c3a382c7188dcd06620354211808b0df6083c6db826f1bc607bc1974d9f8c3a02dc21a8d9f1b9938fe91d93a5281e13140aa808100b648e471880eb01aa108c05386750cee19e43d787b10f3e1ce434a86c90e421adc0ab8e3f0b3e14aca0a8e23262e36dc14d81ab03c138fe7188423016e02f405884371c460f2471f940703f9503e0aa93a524761314040805b1c62035421180a70cea19e43d7879f0e721c84a07859f0a5650542a18e22a82b108c06a805b0792110c26983aea81f02042628e3101aa016c21180a70cf21e7c39086770f621b2434a86750f5e197c03280b7016210dc71183c91c7e07f4a038157281700140384e3f80b606a400b81ab075a38fc6db540782e2085404f8091199d4f2e0458d9e82ab48ec9e584c5280e05540a9807d0c3a48e47058257066a0cc41498337269a35aaa03c4c5279648eca00ce0b04ae49a46fd53e78c3a4f7e0458251042600cc21a8402a7970b849d2c4c524764b5630e8dcd011609446cf523b811a10d41ff4d9f842606cc6cb43178cf24c64039414fa62e389a076c48b1a6501f69f2807d01da030405f814f062e351c8e8931728010fce31b92d503fd0c660048070862f0c6403e83f3029e367c18b80ed273e4a6c02d80a72476193c13693cb274a4744076807d273e4a6c02d80a70cee1ec439686750f5e197c18b93df27da37ea9efc0c10172016c1a78009076a0efc03853cb829e37d29d2c07d273e370a91dc67b0f161d7433b87b10e5a1b2434a929b033a48ec0ad8159002a4aec1708e071c2647449f68e0aa57719ec3c5875d1b8a35646ea863d09c613b46e7523b815a02cc0b892bb24764d9c9d28d60a6cf1874170863d161548ee6ba8e1324760b8410a815d002607f295dcdc51ab235546ea863d09c6067c9b38b58835b184c30e856d098e2c8410082030c7206b291cc4c51a51359626288e899ef34cc2158d28862f33dc03e939f029e03b418b8d9f253613146b291d11ad649bc6944d65829e03b403e939f2536359c9378d2699ef054c0b880ed00fa4e7c94d83f3029e367c02d8151062e33dc05386790f3e1c8433b87b10d92131495d91d11ad634a40b9817519fa333c8da9239042a359295dc4c501824b3267bc3f300fa03b40ce864f029e030405f93171be90c5e03e814f1b3e4e7c0a880ed2536016c0cd8cc505c2029c67b86770f621a54364831902ae004c0fe821501da01f49cf929b00b6029c33d878b0e16053c1f980ad017e1314474863d280e0c5a6cfc0c1017e29c498b84231c4d33de03e939f029e05440cd80ed2536016c053867b0f161c2c18c8cc505c21314474863d062e33dc6b391d1279533de312861d02e6067c58984f5027204cc6784cc59c0e47442628e0a82a3131498a414f81da01f49cf929b00b610b40a78cf7014d053e0a7861d02a22c1c58592bb085a0c64076807d273e4a6c02d819d04da029c2c88cc5160a367c2ac80eb15be0f246964151885a03b403e939f2536016c05393e702a2367a0a7c14f085a03b403e939f2536016ca0580a7198b4aec66283f301da01f49cf929b0cee1ec434a815901d64f7c68f540b829e10b4076807d273e4a6c02d80a727cf19e43cf868b0cea1ebc35392bb07e601f4076805b0c3a06743278d5f27ce06847019342a7cf4aec216807d018202fc05c80b3098a34a420193e706c6348a95dccc5085a0c64076807d273e4a6c02d819b1b8a384c05386770f621cb4a0592bb1c15502e076807d273e4a6c216805b198a029c06080bf017202cc9d1c40327ce0d8c702414f829e367e6cf819b07e601f4327842d01da4e7c94d805b014e19e43cf868b1a3a4e1624594129b3f05c466283f31ac205d466091b51b11331621680ed00fa4e7c94d805b014e331467b4d8da53618746c68b0b02ba03ac9c24d8da7660b8468b863d091613926b2c0ed00fa4e7c94d82011b3e15b46c64cf7885a0c6403e80ed018202fc05c80b32802100c9f383631a893316076807d273e4a6c216805b0632029c33d878b0eba33146ea8dcf1ab233dc31e84ed09c5331666280ed00fa4e7c94d842d00b6029c33b87b10d921a541708157002a004c07581fd042a502c1e583c91c72) (ReplayFast.packedGroup 6 0x10741d98e0723a210dc7058e13014e19dc3d886950d921cb4a218015002e0d6c1ae815d1c2e3714171856d07e630d2a21d3ed1b8a385e204831b198136468e88e0b069e0d4c7028d8907ba149c02a838e8767107467281550102016c70b80a70cf61e2c3ae8d91076650649d8c63d0882138a1d9c1552762506431e8c3517320ecc61885f50a0615742af857f1856468461b54198cee1ec434a80b1016e055404088e925060b84202840902b6388466b8171009e026a9d8c67b0f161d740aa861d27624a0c1708af6a76310740aa84e58c7a13926c8c1550c3a38ac31e8b0b05c237249c98d909c2f10740408435086e388c6d880a70cee1ec436480b1016e020420284091c2e332c18d804f1b924ec404e4ce582aa020402d85d10b920e5c21083c919ca168c2a794191b56384c29780a7186219d433c87af0f3e1ce4390844309b63632a0cc4210102016ca0c80a6a85b368418d8cb6a833168c33c879f0e4219d43d787390cbe32cc1e48421063250b49d24cb38c4a13dc0aa861d1aea4a0c2768cb29b1b0e5c1d583af069e0d54a1d92f11c6933961e48421072e0554040805b0ba217246728dab0b46384c2a7852f014e30c433a86790f5e1e7c39c87210886136c1d74d1199820c6c6e24ce5879210841cb82590102016c2d18439014e19d433b87af0f62197c34a94191a2202f40aa814d00fa016c31386250baa1724a21812d058e04c4038819119c93446040805b014e19ec3c5875d0cee1ec434a8155029a36349c9848b1a21506633c879f0e4202dc1e4842100b65062a24c05b0cee19e43d8879f0d2a1c84a2083aaa88f102465b5445817a17542e49443025a04e41635443818602dc040861d005e039407a821302ba05641708d54a8830554040801506aa057417092d4a50f384c12b807d250d50fe05392a7023d077e03e805b0c3a095c19883350b3e0cdc149852b0a864f1c6d881ef03bd46be12a91aea87b0b0419a51af8842167c29591aea877023420151af875e46bc2215439853650de2b68a58a86b334c18d8dce835b1b240d6531784aa4c5aa17c0752636069aa15c05b0a564ca40f793c68633016c18c41ad85c202040d65425809a028292bc25524ad5086003806ea83f0a6c92d541ba836388ca0ec41f1c4d506e21384211c61505612894058a86167a9d6c05b0c3a36c46e48ddd0116094410981ef0352077295cc52f16310c6e12293ac853b080c009815682ab4f940aa921b02aa29c404092b9053a507418d805b014e19e43cf87210cea1ebc39c8247282a506c8e886250c3a50bca0292d9811a016c96c470b811a1c2aa0ac08102a65054a0dce0d0c9e37faa0ac24700b6029c33a87af0d4e474403e942500b6029c33a87af0e7219e43cf8721011a4b661e4844309a6506218dc08105c20c6c123921a86370c6c06a8e3b0c7a508430e8b1d132201b42ac8aea8e174b649d2431b94e2016c053867d0ebe1e3433d878b0e16019ca0a863d06360a4ca0f859ca82b29c402d80a70cf61e2c38586790f3e1c8403391d11c5638eca0d831b05265054a0fc52b03d5505602d80a70cf21e7c39086750f5e1ce4a0a541d853a50a49f281552436055453880812572507c709805b014e19e43cf86b70e4219d43d787390b920a748e885d10a9e189430e942b285e507458e9435280b359c27b9404a86b0f24a16c52f103a355aa0ec08100b6029c0a9941d285950be8e8807d0c3a506c7038331068237d2a15d42b1c4d507633a87af0d4e01f4a0e9425a84a13b46b3542d80fa18746d5942d0661507633e875f0f1a5072a15c07d00b618746dc8e0d035614bc19a829303c1509630e8e0706620cdc0d28d66a83f05542e4829d23a217442a792b901021874170942f0c7a2c74a0f80d52855507e31e8a7100b6029c33a867b0f5e1e2c39c870b063618f430e85c923a217442a78b1d14e2507c29794251b71507e30e941f1b61509630e83c9284a110aa17d42f2867035471d542f9b7a17248e885d10a9e29c402d80a70cf219ec3cf878b0e421c2ca17543186c61002a17d1d11c5629c4a178e3b2837016c1e4941aa85f187458e831b283f07644c8541b811a137ca0cc3ab25b30d3c20052b982aa29c4040807d0c3a506c95c939f02a237141298335283e0a4c16092b71a2d4ae60aa941b1c260a740468a7101024b64a0c80c3049e09142018cc51b5637641b1852f01a607bc95c8e04a8334b64a0c829ca85b0d046d45419811a1874a0c542b9b7214bc7134e1384da384a96cd41b053a47440aa8a710102016c6e2942d283e4b64a15542d853a50a60469428a8571a2c03e861d066a0a4c9478d1724d2370aa0dc29d011a506ca14c0c307fd509e06980d51bcd50962698afea8370a740aa941f2846506a9e6c61d15d615649e65423a73e29c4040805b014e19f43af878d1baa18f42ce94218a564f36033808d279a079aa0fc0d3019203546e78de7275a334aa0dc155053a023430e941b283218f40aa8a710102016c053867d0ebe1e340a88da1283b14bc2ce541b811a18746ea941984264f360198400a7971d7c3c6859c9b3f38d42e885c90c3a4f2a14ec155098a29c4040805b1c62035414e80a70cf61e2c3858d9f1b9a4f347058253049236dc6f1864383de190a9e6c623279a091c2d353cd898a4f3471a53cb8a9e4bc458e4d9f8c46))) (q (ReplayFast.packedGroup 6 0x1cb41708b071616057400980f301e220e458285030bde14cc474d3fd0eed20e62a1942b1b611cb60a7808100b604941d980a70cf21e7c35b87f71072372439680690a860efc1e783b706c2371a41cc251282a167c29593ac8fef0554040805b0c3a02dc06184371b62381c0f780a70cea19e43d7879f0db61adc9208267042a32fc1078293243237221d9c58f029e0554040805b0c2618746ee91d1086e50546f193171b7e4e846d181ab160e2c2ca1580a70ade2c1433b85ef0f6214cc34a877702ba1edc07980f127f504960a786230b4e04941e481550c26163c1d9830b04ae167c2ac85571732465c5cb43b3824a495c1e4808100b60ecc05386750cee1ebc3d8865f0d2a1fdc41c82e11b5607bc03a483982aa020402d940a8fef020402d814f014e19dc3d886950cea1ebc32f81f702aa4e84a0543b3876604941e4808100b6029c39693e704a24db4a20472d8102016c05386790f3e1adc33b87b10d2a19d43d786db0cbe05546d08dc503de01cc002800702ba076c18682668767053c6ec8dbf27ce20e2092c14f0c46169c21a83b3273e030c1e4807d00b618743fb8331066a0cdc14982c111d20f240a7808100b6029c33c879f0e421a2c0928d810e5a500a6c0c48b1a3123a61cb8dcd1a2e0d54947848b0d221c9c1d547f7886a0f24040805b11d2029c33a87af0e721fdc2214d1d82e2026a3fbc6790f3e1c841e4815500b613a4a258e111c160d5420283ab0fee3812474c43507664e7c1e481550102016c6e28dcd014e19d4a2487af08fa1ce46e984050886371c3fbc4db07ce2e621d9c14f0c46169c474807d018618741d9833505260cc419b84350792053c040805b014e19e43cf87210d6e347439693c51b6d1cb6040805b014e19e43cf87210cee1ec439686750f5e1ce41e4815506aa4b7c1fe852b0fee07ec22184e715ed3476061805b1bc60d541d58dd7091649a468c48e98766053c04080c3016e187403e8331066e23a41078215086a016c05386790f3e1c8468e87f7248614ac0f792df1b6d34760618d8091d3016c6df8da103de4f621ffc2e113110ece21a80c3016e0f2430e83ff0766084c0d98d891073163c1e481550102016c30992d5014e0d5433a8677288251243d787b1091211f439c872d07fa140c2bf84430ae6136c3be8b990f86157c3d08605186d0ffe21a80b1016e0f240a7808100b6029c33a87af0e72110ca258dab1c163764204840503de490466088391c090ece21a8155010201f402d8dc5014e19dca2487b1091611f434a8d17288a374a0a7c3b3048e0ffc20e863711d2053c53848e98c6e107421393011c6118de20e8421084a107c474931725990ffe1ff83b3048e020403e805b0c3a18dc19a82930582029c33c879f0d16016c9a18d2c9967373c45493671c1922a671d864f886e389a31bc3ff1c1a0ffc2d181550c3a18dc1708b0b0c7a38ea31bc3ff076615a69cf8dce880f15a42b191a687ff22a4040805b07660ffc05386770f621cb49cf81550c2618742d1864f080d0ffe31b83b3048e4e7c03381550102016c1ff80a70cee1ec4396864f1b8a384ca218e0b011a4e8a327c67b0f161d741d9939f02aa1874a048cb287ff0f24040805b07fe46b46b043ff8766091c31b859f0a564e7c1e481550102016c30e91ad1ab2029c170944110660ffa31bc3b3048e01f430e8637066a193c14982c10102016c05386790f3e1a2c9a18d1c9beb10dc6fa544386aa4fb2092c3ab002a0d540928d28a86330d4a11cc1f09b62fda57bc61d16162c0426d8af6a833122c08f4e2184de027231bce2107664e7c2d181550102016c309861d014e19dc3d8872d2832101e6e28e071c264744705856d28862c1c61a835b06ba0b8c31b8407234d50661d985a30102016c053867b0f161d74710815528324e7c30e94098c7a2c2c27182e109da3562710c3c90b460ecc0aa808100fa016c05386790f3e1c847108e13281251346f754099a3e122c5fb83af0b222fea710c081072e10e405880b70766091c03381550c3a508c1708b0b281218f4a188e20a8470ecc1239422a89b019c15b938b005e04b2941c2e1160e2c2c05385670ade18ec33b87b10d2a4a0c0ae544b82aa1874a2482e109b62c2aa20c6790f3e1c8433b87b10d2a4b7c9d294411c150ecea2683b291534e5c03e82490c3a0cc419b88a8a72f01f4124861d06620d046af48a98102016c05386750f5e1a9c27681a6876701f41d982490c3a0cc41a083370102016c05386750f5e357c6c286a7272e0682452ce131b5617442e4861d072e14bc2a788a5115230b458280c5048a371413481fb14550ece1d9944b1c1951362d18a70a8970ecc0aa861d0b4638ec31e8b0b05c2373c9c98d9aa76314bc31e8c30a50703cc07891a69b231ce42214d8d811609140624ce580b60f246c643b382aa020402d8ce508460ecc70391d11c16168c70980a70cee1ec43968d9128850ece1d98ce502aa01f42d1944b0102016c05381550c3a513494182e1161618f465952838cf61e2c3ae815527624a0aa26c6770f621a5433a87af0cbe0554040805b289a0b84a05d40b02b95136034867b0f161d740aa807d250618f42718b9909d2385c98a8dd307b610146e3544b8c3a38ac31e8b0b115e0b846e48e17848a1874045820f07e709c406243b399ca0554040805b0c26) (q (ReplayFast.packedGroup 6 0x1b6c35b826304ce076c0fd831107ea2c2a272c0f102d6167c2ac8d4d07920fd44ce41fd81da01f402d861d016e02f4061841d086e4f94272924502de00bc07280f703fa37747118d2719f6021405386750cf21ebc3cf865f0d164b1408e93e31b6107f630e80c3016e01f4272816f005e02f40fe86fb8a8a079a0fec0ed27ca187406180b700fa13940b7802f04264914072872d010617542e482cf0c4e1bec0fe44e581e24f9421b841d00b6352c6a68d47010a0f241aa80a70cea19e43d7879f0e721c8422183ab09d2122c6a78d0902723502076c0f102d601f402d861d0b4603b46a18e13011205bc964803109ca020c2b68e0b23a2100c703841d27ca38341e4923e89cb03b43fb82451b8903b62d1807d09ca03b49cf824710724c0445440ed89ca03c403e861d01da262404691d10806351c018816e931303b42d184e500fa17542e48989248a20e416782450c3a4914078816b13f2330498a8db71a5218f414d8a5d03f609a44f24cc18c3a022403e816f01ca4914078816b00b60214215856d1b42345c14d811d0d1a1e2c33d80a701a235624fcc61d011201f40b780e5248a016c6ea89f9010629c4346878b0cf650cc053498981e201f46a388a900d2385a467c56d1b9d03b62e485a30ba20e5c2a784e501e201f402d80ed07e202342018031069e0d8c9108d451aa24bb41e2842f0c7a0eb446787210f3e19e49fa40ed8b92168c2e883970a9e1394078816b00fa17544b98cc11b36491441c82cf048a15ac04180ed0ada4bc4694863d131103b630e808900fa05bc07292451a6603b46de829b28664c2a660c5a3072e25cc07884e502d601f402d85d50b92187406a8cc1011249140b78839059e0394122856b0106029c33c879f0e421a2c67289f909164a72660c0d5072e25cc0788d511a76352c29781549073189c312861d107122a607893fe89cb03c40b584e519824e7c6fa88a91b9e15b46e38e309beb02f49cf8d9b248a187405b807d02de00bc072841d27160a4c9f28d2d1b9e122c041930a9baf345c9a68d589b3703c46a64cc181e2139406180b70b4601f430e8d9b1a9a49140b7802f01ca084c6608dc7a3a2389a660d3e51981366e2e485a30ba20e5c2a784e501e238ec6a68db90a5e491431e8d2d1313122c609456b8b9217441cb854f0e1615aa272c41d018602f405b85a300fa016c30e80d509ca366c9cf8989248a05bc01780e503ce371c1f891d1262a349c04180a7271619e414993109b8f152c21c4d9b89ca168c06a841d018602dc03e805b0c3a2624922816f005e03941098cc107e2474498a8db11a4e020c14d92a299831074078816b00b61cb404180a70cf21e7c34589f90ada36dc5828d2893f3016c6998b051b791cb620e80c3016e016c3968da11a2e021414d80a7254e4c824c4c0f102d6351c6a891d113f2352c18d8409195513962d1898909c932fe2b68d16960b0a6c08e4989872e187405b807d02de00c420084388e1737542978da08ad737546d08d170c7a0a6c55f44e58792035420e80c301e205ac02d86131aa21c2c9cf929b1a7a27e42b58565014e18f433a86790cf61ebc3cf878b0e721c843ae92d9279a139416e84898912120c8d3470b81e2354469d852f072e17242e8854f01aa107402d84390c7a233c05386790f3e1c843854839811249cc0b7802501ee20e406246fb81e210d420e80b700fa187437d8d4b1b6e49140b78d2901ca0a6c94f483981be0652419c71d0cbd1fde078807d0c3a350c6e2872581121c92396c0f100fa18746a58dcd0e4b4b0c0b746fb81e20fd40b5415580b6021439292de81e303c406880d31ab6055407880d1272d1b866d58e130ba217242a78e070a5e30b20aac0f101aa032406981550c3a379c706943505c2262407881550c4a18740368adf15ee193e25c84f28ad310a46f140f386722b32078c0f301e215a471391d1085238c22b4c42d01e50ffe65f86e08767189c7098dd501161bec6de83491aea07bc19c899484c34afc6f6414f883a4f9ca0a941a81e7053c90d80f301e201f430e8257066a098414980811b720b0492b8d2d256e193a130c3b304c201f4079861d04ae0cd41498331066e016c8e6426181e6095c1d980f100fa187419a829306620cdc02d8dcf01161bec92482131b7208540d481ef04c103ce07983fe83fb32fc1a486e081e703c4040805b076603cc05386770f621b2434a85691c1a03c40aa80810c3a0b84419815d02b6004c074817103fa085410b8d0119a6366c92b805101620262079c0f307ff053c90d412580b6029c33c879f0d6e19d43d786db03de4cca079c0f3076603c40aa861d1b72049470640f3876603c430e8db91b9e383404582510426083c0d4821501e50ece078814f1bcd03c621180f0824b07bc1ff40f1829e188c07885a681e7020402d80a70cf21e7c35b815503de490c0ed8293197d03c6092807d0c3a03c412b833501e6495c1588df481e7053c07981df00fa187412b83350526020402d84371b6207bc19780a7254a3722079cddd086e4c5c0ef40f1824a0554040805b0c261874078939f24ae10d421b8e231c0e4a0c6e440f1824a0ecc3fb814f0102016c0788e071b5650540f78dc5035650ac2cf80b5015e490410a821719823624026809c81e304942c7814f02aa020402d86130c3a029c33b87b10d2a) (ReplayFast.packedGroup 6 0x13dc19741ada75206b2197c4c519660b046b08e1309da15b460f42c18c3a0b849b38b0109da35d2130c07d0c3a32246498c9f05c215b48d58b0683fb38c406c8d6a83bf383406c8d6082d701f463980d9192d03c66e685a31baa10ac6d0805f00fa31fc0708d3d2536189c3128d5901e2029c0658cb9010e010c092d2db013503c66ea842b098a4aea076c3f507fd01f60b5826127ca03c4160807d01da4f940ef80f182d6023403e861d01e205bc0188403018610742b440f182d604948e880ed01e2016c2e885c91a76351c69f81ef03fa09b42a7842f0a5e4ad4403832e82d74f94076816b00fa1874129833505620cc43138593069a0b0630e808900fa05bc072802f24e605c40768253066a0b041498331066e4e7c033805b1072375c058841d010649dc05383b51a19164e076816b00fa077e30e8253066a0ac40788d4082d703b42ea85c902d6077c922942707671ba49df83410595077e06880f11a6905ae076807d0c3a0ecc044816f005e4b04321812501da03c40b5805b00d618740ef826d052a10bc215930f0b26165498a81ef132207ec8e741df8c86107430e83b3011201f40b780e524e605c40769245024a095c2cf8331066a0cdc1498dd703be109c9308d288c870ecc0768569049e190c04180851b99190e078816b024a03b41d98569049e095c14a826d00b6029c33a87af0cbe1fdc2b686431b6d15a630e808900fa05bc072802f24e605c492280ed00b60cc419a8213066e0a4c6eb8083014e19d433c87af0f3e1a9c34581a1023a34321d9c12501da0c2c0788d3f1a9634ec1d9842b250d0ece0f780f11a960214076807d00b61874053832f0cf222a469e879f04ae1adc9778334824b03b4078807d0baa172430e824906620cd41a09345059503b6078807d0c3a04946a1808902de00c407684011c1503b607881252692350c30e808900fa05bc0728025005e03b4a13816b010a0ecc6d5939f1b8a15b4709825509ca016c1da80a689cb107421393171c0d0ed602d86790f3e1a2c9f1811c876703b40928dd901e2350c30e808900fa05bc07b8cf3284e4b1432f87af0cea021402d93c8824b03b40928261a476486a0fed1d101e201f402d843527ce50ec01883632442351469f8d471a764a6c01e83c501a607bc039865f0f5e19d405384211a9904960928261273e22a430e808900fa05bc07b80e5006200bc0769427248a07f402d83b31c4634a467e8dcd0076020c1da8a71014d0ed6033805b0cea19e43d7879f0cbe1a2c038811d077e0a4c1da43b3824a09849cf88a90c3a022403e816f01ee0394018802f01da509c92281fd00b602149e480f102d64e7c033805b0cea19e43d7879f0cbe1a2c1d9856d1b9233ac990803b052601c41df83b583ca030c1da43b38cea1ebc32f806700b6341c715803b00e20efc2a583b884c303b409281fd09ca509c922826119da4af2130c12501da07f427280f102d6225c0fb856904c210ac1fc83b28ad34be410a80850c3a022403e816f01ca49cc0b89427248a016c05386750cf21ebc3cf866b0d1626242b493f7012632dc1158d788ad302142b4498980b634645828da2912f33044fc44e581e235444548d3f1a96351c69d80850856034c02d80a70cea1ebc32f86db03de034c045861d09ca00bc1088263842a098a272c069011603c402d806f1a7200dc01e81b3006a0d846a241fd824a03b40fe939f284e1392396c33903411396454861d011201f40b780e5248a0e5c4b980f102d6016c2728085014e19e43cf868b270a15ae65f8d3289cb016c6e68d290106122ca1f42959bc636fc2b68dec83fb049407681fd01124914a13861d00fa05bc072839712e6016c2b580a70cf21e7c3458cdb024a03b40fe92450ad61874044807d02de03942ea85c9059e509c1cb8973052a139497c8569842a15a22b5c5c9072e17442a780851c6a34a4978848b112d15a60f7805b248113966f1935b1a323604042930a852b07f49229427072e25cc02d89890ad627e46f1808303564bc471f41fd872e17242e8854f01e2354469d852f01e234fc0f7863d13ad04960fe925701da07f42728125011201f430e816f004a00c414a8db10a860ef214ac0ed03fa13940928089248a01f4a13861d02de0094396825100620a540f7856919f60ef4672941f1a5133eea0f8d2699cb06ac041842928550a560768de31bba021414a83bc8e5b167c2a193c71b6233946934569a83e345a14acdbf0ad206aca15412581e2352c69d80f11a8e505469e81ab02d6159c2b780851a7e07bc069805b0c2618749599329014e049433c879f0d6e490490c81fb0bee0a5458584c18982469a272c1fd24ae07f4272924501da509c2ea85c9059e1cb412889891bc633b66db8d2919cb07bca0f498986aa109c042861d011201f40b780e5248a016c05386750cee19e43d787b10f3e197c322868b0d6e1fdc4c48cdba83234524c4c61d011201f40b780f701ca491402d81ab003200ec6768cdb03de0a6c90c47f78c3a022403e816f01ee36fc67592c51b411cb630e808900fa05bc012802f248a167c06282130a56031c3968de31b6e34a40f7848b053625e2396c05b010a109c0aa8dcf1b7250046f344e583fa03c46a5925701da03c469f80f11a7607bc27282511a7a06ac213808501a605ac02d861d014e19d433c87af0f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x189c1a487f7273e4a6c033862324ae02dc058863b02a216544038043098219dc33c87b10f3e1a54364872107f615a40f381b10dc115a69cf80f30b2a019c2958569077e01ea2b4c569075a389c6b380db23591fde9cf807d0c3a31fc64187f718e51f069288d7482d71ec433b816b014d1ece3218d6f019e32ba321c0d90196334a2b4c4272839101e078939f2536101c7058dc5098a190c214807d191235840798e0d03be381c2768061014e19ec3c5875d09c2122c23e8d1f026e3842203c0f1273e101c6e682e11ad6189430e84f71c62501c2768b0109be2be2203c0f10b464e7c20385691b9d101e31284f7098a15a46ea84071ab1165631284f70c3a01846e48e271ace0b84276883481e710dc98b40f181e203cc6a18627069234fc69a83391a6a352c2e086251a9a13dc27683f5169d03ce07980f11c16486c2ca8daa8dfb09442cf46bb80c6011c03d45959ac202046ec80d700be10a4053867b0f161d74262858f0c4a184c30e8e0d09ee164c2768b01184613842f8863f0f821f143e187b70f661bf42ca827b05c916562b3862081e7189c078834901e616546db8de31ad6017c19c80d71ad638d4040861d14e218f40538b5915b219d40a987af0d4e06820e9c2e103a5165607886bb0c4e03c41a480f30b2a01f464f8c7323560ce431e8b588d77189c1a4807d0d76320a0a7c08b0c4e188c30e9281041d03ce079861d04a2022c10981b31b2e03c4079808b04a218741078213036608540a7862706920204403859500fa31ec63992ff263e017c19c9242900f189430e8d5b098a13dc6f384ed169e2c041878c2281e703c40798dcd05c2378c31383491ad60ce40e9c61d159a074c56c47f785c20ce456a83f515991b8611d809c81e7189c07883490d7603ca2cac4c50c4e0d242ea85c90b291aee2ea85c9098a16562ca83ff026a0b3a31dc6270c4a188c11f81930c760b8435d84c50c3a2b344f58339042e32ba35dc61d1ab632ec0ba84c5121118ee6df8cb91ab205d419c84c5121d03ce03e861d18fe320c63991ab05c203ca31cc41f2611165631385d50b920b1c1a283fe89830ed46f38d6f01ae4f221dac41f014e036c06c8d5a82a3189427b8dbf1ab2373c19c84c509da2d3a078c0f11a960544201831b035b32ac2048d4c82a3096499b40f181e202fc059807d0c3a06b40a88c89076a18e46e243b582a2168c7098e0b0c7606b2160c04327d105460d680f1017e02cc03e85d50b9218742d18151192636dc16082cf1a520a6c1da86391b990ed66db805f1c6a020430e82e10356297452c85950b22078435d875f03fa4d2a160c15100fa0ed46494151835a03c405f80b30c4e18942ea85c90c3a054416782c10636084c0c988a900fa31ec6358c7318c60a6c0ba88ff07ea23e2160c0f10baa17240a882cf0b460b040d6432f80be4ef2160c32f015a02e416080431149054607885a3035a0e5c05f80b30c3a130409581510c7322a410941518ad20542260c62509ee01f464f91ab192e31cc203c63d09da308a160c2c105c2101c260829b100d054631284f70c3a373c6ac815109da2a7c61183131601101e30e87f68583373c2048cb8835b06b41608e0a85bf04ec0c842c19b56168c7098e070a5e17242e8854f0c4e18946b084c50dc215b46e28d11063605d40c98942835b17242d185d10a9e06b471a92f11c6218946b584f709da18f462241ad8b4617242e8854f12e64b3c04085d50c3a0b7c1678639011e0c6c41c82c1080e50b46dc8d5705c215b406c81ad160d101e14d840705c2345a160c61d05820b84a1b432f80fa31fc170832e907318746de8d3327660a6c3fbca5907ea294231cc5c90ba2153c31c87f7100f511c6dc47f7912e20e440346399c76102466b42df8b46189c2ea85c90c7204d41638347098a0ffa078c0f105be4e4c6c442df8c3a03c4045824504260c6c3fb82df115303840138021114b0f9403d489785361302403c807154520e62978e270812332a403c3f515751fde30e80f10116091410980270b4618e4070870b8872031231cc5c90ba2153c03e8c7b193e32448d593b0898334b42048ca885bf01f4649807d192e102463140f181e2168c20182df098218e47058e130c7715b41cb8cc50b2518e62ea85c9059e187417086391b6e34a471a829b27b518e617085d50b920b3c30e8639098a2c1c2b5856d053636f231cc2e10c3a131452844c185be168c20184c11c16384c2b684c50dc113062e485a30ba2153c16f84030baa03c4167861d05c213046db8d291c6a4bc414d8a5689830b7c2d185690805101e30e829b1a4e34cc2b592b8865f01f430e8c7b18d650e464f42df8b46100c2ea85c901e20b3c6e28dcd1b42345c6ea829b05820e5c0a882dd8c7a2aa2160cdd50ba21724309861d1b92153c3858a5715462afc55d82df098e18e420342618c760b7426040f181e2168c201832f04c20e5c1608e0b198a190e709856d0b27358431284f71c1a13b460f42c188060b84160940f05c218749e142c1872e359431282c084c317242e8854f04c2038431386250c3a164c7058dab1c0e384c452852f0ada2c640a992db12b5164e17085691c6a18f46cf456985c218742b4856d0c7a2c822b4c625098a0b0627b82c11c75100e9fc85c0876b04d46fd432f8b4603c421c8397065e505c705432f8c4a) (q (ReplayFast.packedGroup 6 0x24fa0afc07d03f903c6076861d04920d0419880c1015a4edc16e8259010a0c2c3098d151a1234346749239085209d410a815f1a2e03c45aa81ff186a2c1c36586cf05c60cec3cf875f0e261adc39787b703c20ff43ca85ef06b60d742de415f81da4edc1a08d092472343412c830b0c4e1894309831b032632a40ba890f02a3103c8d440f1810a15ac2cf8d2d0a56036492581e081db05bc6fd80f102a205bc0a685d50b924914164815f0c4e0d140768dee82df0544078814d00fa05bc9a48c891c1635846ec805d0b2505be3138151069203c4922807d0c4a05bc6498de31ad634a419c81411c6613d423f84eb168905be0a88489273e189c1a480f104c204ec0a081df00ba05bc05f8429052a33846b980e708fe15ba14ac62509ea0ed406b833900ba0214044861d052a05b40b89274876b18746f5847f09d62d1457c830f18090a5602e8067005e03940f28293076a04720b7c0f102a2189c1a4939f04c2077c02e80890c4a1874939816f032a039406e83fb052a0ffc2b7c11f076b1a343c5867b07690ffe23f8d7287f7019c20e80c504aa0fea14ac0f124e605c40ef805d010a0a5406b833924e90a56078861d011205bc072802f010a05449cf92451bd60ffc14a933887ff019c12a80f303ca37741498d811bce036498541df810a0544313834901e249146868d1906720ffc0ef842719ee03cc69343ffa73e018442a8d2701e615aa130c085248a01f464192ff18d631cc02e833904c2319c0738429014e19d433c87af0f3e1a9c34581a7023a047c14984d307fd098603e8c7f1906189c30986230c3a48dc631823f042e4cfc4fd8a0513ce159c2b78260891305440789245029a01f416e8489269232247058d611bb2164e09d808501ae33cc07381411c22493423f943e89cb035c042863909de49ec33a448981e2491416e815100fa12246498db71bc635ac694813b0536035c19c8cfd03a205043438e330f5e1a9c0d384ef1c6112260788151248a17542e482cf0c4e0d241ff814d07ea057a1dac085076a029c4ba8de683bf49146868d1901ae0ce405386750f5e1a9c0d384eb1a610746073811c82a3054407881d11c1637bc0a6934900fa322431d806701c204ec67980e70282384403d83bf1ac201749cf8dc51c1a077c20f84ef0912057c9c5856d005e384c91080f30182381c24591ae89130174149811d0d0e1ebc6c841d182a24e7c03380f1248a053431385d50b92188c0e8834705924e740af8815271609042448021246e037c03d8147077e0f8c6fd814d02be0ffc04283f909ca01746af8dff01b246b2272d2451a5a343469380d9103a018432941d181e2054403381d1271600bc9109245029a057c2448021015a050430e808902da189427b84e51ad634a471984eb08fe2a4c57c831318091396033807b077e05c49cf92450b4615ac02e867c891305449cf807d192607f663f85a30ada327a0e8c15101e2491414984e5027607446948cfd00ba039c08e868d0f1619ec9228d2900ba4e7c6e6808303fa38c431b80a683a302140a8824709ca0384078863b00ce0b449ce82150276050403d83bf05264e7c92280890c4e188c2d183fb252a15741f581e703a212240d48241013601742c981710ebe1b3c3c6867d03fe375431e859a8cfb19f46ac856d27c119f61fd80850cfa1f0406c88ce8cfb029c33a87af0d4e1ce40d1881d09d638e22cac031072513961498151273e03c4922807d192631ac63f808500ba168c64f842b0ada18f4168939d042a166c3c4878f0f3e1c3c34586d125d1101e03e8c8682a303c40a88e0b00fa322404486270c4a1874203831b048a084c017816d032a04ec6f74407810a05349a48dab248a0b742ea85c9059e057c6e285670ade38340ef841f014e19e43cf868b1bde01f46448613027605046798e1101ce047408f8299054211ec8d3415181e249142ea85c9059e05440a6815f0112189c312861d080e0c6c12284e4880f03c492285d50b920b3c2d186270b2a0d1c203463b808a18ea203c14d080e057a31dc0890c4e189430e937a83a3022431386250c3a07340e8802f045e4de22cac151027603840318595008601ec20180e1008602247104595829a057c92280890c4e189430e87b3032a05b407285951b6e35ac71a8d2919fa333c14d863d02f2240a2cac2dd010a15ac1fd80a70cf21e7c345811d053636842b68dbc8b2719f434780a7023a039c67080d91a011396109802f02da06549b4813b080d122669684051a45101e0768dfa8807157c16c42dd80ba017c68a4151829a057c922807d18f6324c635829b0b46327c1fa82dc81e303c49cf81511a96100c0798d47084e0d54203939f2536350c69a80f31a8e018469f80d7014e19e43cf868b0e4219d43d786a70672095403e8c6f00ce17542e48d39036212240f281e7059214ac0d38137075a0ec424d8d4e891303cc6a3806104aa01f463780670362079409d813505264bd2203c15101e24e7c2d1840283a706c412a80670df505460a88e0b01e24e7c94d8407243613946b08dd901ae4e7c0798e0700c2029c33d878b0eba371431286130c3a383427b84c509da164c58084e10ace15bc171848882a3189c203834901e24e7c0a88de31ad6373419c81d28ad306c40e644c18252040a1fdc41f085638ea0a8c407243603c40798255080e) (ReplayFast.packedGroup 6 0x63c319818c8b8304d487b45938b2605d40b98eee8b273c6c0bb8f92891312242b7c135204512260d5848904c203a42b5c135025e3eca244c135025e0ffe82f81731f65098604182e104c2055a14ec13521a506b604186ad0d521e2c3d886cd0d2a0a720afc15f035a4364889902721f23fd404081ab20ca035c1ff8f61042e05d40ff86cf0ebe19cc049803f1f7204ec89643ffa25a010c06e9027035603ac040805f00c6097c0ff86cb0f3e1a2c03d814107ca047c8b0848122b1097e02180dd013906b60d6901f219243bc1ff8fec835b06b412f848920363fa47a380cd209e0ce40ba84c3852e4cf40d04489810606ac2448fd11df60b84066821704061b3c3af86730d363f5c0ba8093000a055a244c1ab01060ffc786900d019a085c19c81ff0d921ec436e826487ff06ac1fdc08305c2080c1dec6cb05831e7c345829684bf431480c8fe71e76020c17080eb042e0804367875f0d360ecc0ab41ad835a097c80d8fe901ba0a5c34387af0d4e1b6c82780d7067206840b8933525b9097e12f8fd10582035c80642c1853606ac8068339077a1e7c1609022877b020c06e86ab0d9606840ff8171042a4b72160c05f0d16074414fc13b1f0d097e0d5808300be0b8410186cb0d921e7c3d8868b0d6e1aa4383829f01ae3f5c14d921904be4faa14fc2971fe23f5c19c81a102e604ec7bd429780be0a6c9a141ada03206b406b9046835b431402180dd010e34747f380eb05c2020c0ab86950f621aa4396904682bf057c0d690d92226409c87c8ebb1fea0a5c06981ab010207bc160829f1f72012c06981ef00be05c483282dd00de01d4854803d077e454c8af83c922b20d761b0835b8a4e0e3a16ec0eb01a6197c33187af0f3e1a1c355941309a6068a04ec087042a027214fc0eb01a606ac04081ef00be00ec962865f0f5e190435992eb0032077420e834f074e4564034829e852f034c0d5808103de419414b817105830b040438215284a42a214fc05f053e0ef432f852b0f5e4b4214fc06f00ea00f41df938d22a50a5e075808100be056434b86950f3e1ec433186770d5201d405381a3087e457a136c08104d906b60af81ad2192431474a90191fce020c170805b01a603ac16e829f052e0d6c0ae80eb010636d426182df040608040d792ae85bf1b2c364879f0f621a2c33b82df023d0d6e17080830d321e2c3668203040206a410a9299210d0b76069805b05c2020c9a186870d1a1a2c3d7878b0f3e197c16e86cd0e12080412d93ea85bb016c04192b10ebe1b3ca108202835b06b414d8fd11fda399c7f4808103de034c17081ab04061b243d886dd27e23f5a14ac0e91ef506b614a8e73203e06b47e8429580be020414a82e10356080c36586c90f3e1ec434586b70e0e48649f5835d26863fb214ac35b21dd057e16e829502be43248628e9520323cec04182e101a600e410b82010d9e1d7c3398093076705d4823415f8536057c7e84295852a0b7404083b32192431474a8fe71e760b8402d8217040235f436543b38102017c1d98ea721de3fb47a782e1035603ac064803904061b2c364879f0f62192435b867700320784053834f074e14ac20e911d076b01a41de43b380be02041ad82e10356080c36586c90f3e1ec435b870724324fac1aec1ef067239f21adcfe91d3e06b60f781ac86374aa438442df89ba029a16ed0d92226409c87c8ebb1ec202040d581ef01a6085c160d2ad03fd0a5680c8e73203e3c3480d805f03de01fc10b86b484db0574130c16b040506b6069925a82d74cec34c415f81020a6c7f68e671fd23bec0f780d305c206ac10b92ad040505463af870c824b44340f78eae813703b42ea85c9013649141d9409b81da187404d832d27ba026c09280ed26c605442034125824a170431386250326057c2628c35128a25bc09e84f52845057e03e91ab02bd054602180ed0492187419a80b3065a48d4710412581da026c9b18d410136189407684c526c618741968dc309ee09bc57b81fb1462289c078c4db1439026e07682490baa172430e809b0596066c19893dd01e217242ea809b059604940b585c10c4e18940c9812f02a104962e485d50596038404380430c4e1894092416b835a189c312819301e217242ea809b059605ac26287e3025e25ba0b5c16b04c107f6387873082d703b42e485d501360b2c0cd8249103203c407080c5010a370c2b6826d086e1ecc967812f12de49da078c40701370a4c313862501e2170404d93930636064c0ef813b02a325bc262894481370a4c078861d01da09241a08331015a02cc313862502d60544021813b0322026a0a8c61d01da09241a08331015a09d42e082590616189c31286130c46064c1208047027625bc489894502a250420b5c29301e203b430e824906820cc405693b705ba021403e8c7b18fe10a40d58275042a07fc0b586c882bf01f463985c10c4e18940c98c6302ea2512078c0f101da4edc16e86270c4a057c9c9831b0326077c09d932d12de1a2c3cf8697035a021407583f502b1077e03e8c7682df1ebc349415f8c3a03b4124834106624edc0af80f1010a05bc0fe81df04c335bc2048cae83fb1874076824906820cc4313862505be0b020efc0c105ba189c31281930c8604ec996868d0f1619ec9e092c682df189c3128d3d1ab213140a0813b09ea374c0c88d5509d6))) (q (ReplayFast.packedGroup 6 0x197c33292970d5a20640d0833705b10806074804d112e4cac0ff81a9119e0efc1e88200919f00ec07480710cc21a0c0e6810b0a4e117486f48978076197c34086a700e2042c25081a28f6f0134869805b1b6e36d46d98083061605c40b98fa702623f9c075813f21d606bc32f8897000e00f40ff90df0d964b9429392a9274e0734a09841d005e00cc0da84810232438c23483dd0f6d225e03883d321d106be94b81af0e112096049800703fd16f6075866f0cd619c4954816f0d5a04740ab81a105260b6c19b832a8017035c79d821702ea020c7d380e9007e024c335867102de4cac356815903fe068c00584d50e3111ee82380d7014e209474a847b1e76085c0ba8039012619bc98c806e88f7434c06b830b112e3e9c02581311fce04fc875847b042a421c2de806f007a437c40ac527039116f610a87bb05b911ee6da8815210e06bc32f806f00ea00f41df82018796437c1ae90e2835f03ac94b932b282608040ff85f908f60b8c0d782a50cb616f2454c46d0a4e22961b0839085bb03ac32f816f05ba056244bc05b01ae020c0b980e9007601bc42ac65f0cca05bc38c86ad1073056426a81a2906b024c9ba81fe904b411c40ed0d301ae020c09a813b02823f9c7d390eb00ba05cc40e87190d4e068c27790e8903b108c874481985260acc3848fe686cf188438b833c86cb0d9c1b285dc902b4ac4384927f238607fc332800700dd201e37886e48fef4ab40ff47e382ee1ae23e1c1351fd11f0622492068f7f0f841dd47bd82e2026235cc0e904c10b3638686b923861c22162c2c50b9e0b323ddc171014118e602d86388f73017c99447b780d247020aac42702a9194603086508f6b020c41247b3884620723d8c08527d91ebe03093248f4f01fc9af479f8c2a465a3cec61d23a91e6e03192948f3301a4452479388424e92323c61b0c8d1e4630d92308f1f01f48d5478d80a2071a3c5c615241101ce02d807280df016c037407180b601c203ac05b00e915e630b85788aeb185c2ba45778c2e15da2b9c6170ae515c630b857082af02040ab41db80be076a0ffc08303fd0566040815882bb02040ae43ad80c20eb2049c07f01250eae03083aa876301841d843af80c20eba0adc08102b5078602f81e083bb017c0ee411f80ba047a090c05d0241048e02e81228407020c10143fd810a0ff2172c61b05c9132630c84c885d7186c17542e98c360ba2173c61b05cd18fe30a863e8403020c10047558f4e1d523bcc7a70ef11bd63d386f48edb1e9c3b647678f6e1e4a399c7b70e651a863db86a08c931e7c32446858f3e1a1238cc7af25d519063d786408e2f1c6438b47038e321c0a377c7190ddd1b6638c86d88d8b1c6436246a58e321a923b2c7670ec91d6e3b3875a8e9b1d9c3a647378ece1cda395c7670e551a8e3b386a286bf1e441af47838f221e0a3bdc7910ef51cd63c887348e531e44394476f8f221dba326c7c30c991df63e1877c8eeb1f0c3ba470f8e1e1e3a3b0c70f0ec11d0e38787428ebf1d7c3c6475d8f161d723a9c78b0ea51ab63c586ac8c8b1ec432246218f7e18823cac7bd0c411e4e3da86208e631eec310472f8f7218822dec79d0b791c863cd85bc8e371e642de464d8f2616f21afc71b06bd006632680188c93192400c46458c8a0062320c6410031190e068805b0c851c3602f92188e1303ac08ec05d02391c1e26791fe8df7019c9c546e18116478a36dc08b23c91b5604591d28d9f01548d840a1810e02820f2c06703c91006046840083db019c0f641e980ce07a20f3c06703cd07ae03381ea8427022c109420b8116082a106c08b0419083e045820e8d93022c8d242118116084217cc61d05f111ce2f18472876f01a41db412d80ca04b204cc0870131027e043809e8a53178429444798bc611e223ac5e308e911c62f1847088ef178c23b407b80c601ea308c5df0c210bee30e82fa85ef187417b4169811205a20b3c08902cd05b6044816c877301a41dc43bb80d20eea04dc3f101351b1e1b491b68d6f011c8d946b580fa327a359c07d19351a6e03e8c968d3301f4649469580fa3242349c07d19191a3603e8c828d1701f463f468780fa31ea33ec07d18e519ee03e8c6a8cf301f4633467780fa318a33ac07d18dd057e03e8c88814f057c05390d92226419481390f91c12198c75d84511f7204c4896445183de035c0d5808100be03a40b9803b258a197c3d786410d261acc3638019031e0564965921903fe141422882e30bee4aba331c1352259194e28783728c874dfc037463b842a071a053c15f014e407c86490ef01020b840d582030d9e1d7c34d910d20aa063c0988fae831f0204074817302ad029e0c7815f014e406c8628e9f209e0ce431b8fab026243da31cc4ef07a650ba31bc0d302e64dfc96246238dd604963c886d4814f063c0af8639014e39cc80686371f0e04c481140a78356020c03282e1014e080c36487b10dba188c098905f1d5e04949f946399d2a406482380d305c20ce42e08fa70262434a31bc1ef01a64b141cec6630f3e1b7c9f840a7810606ac17082030d921ec433b86cb0f3e1adc331864900be03a413081731cfa034c0f7803b014e4b2c00c8073083a14ac1a7839d077e0edc83946239cb63e4c06981ef27e117060b981ad0341122606992c4853b0c1411d418f82be0a7424485c0831b) (q (ReplayFast.packedGroup 6 0x14c66e400ba032002c86241b784be1a6416690c9203e43bc7539055036e44823fbd1c722391efe35381a10f3b0a2c9088713067506de068879d1fda04c47d7803b02e6425c02681b700e2199409c86ad22461ef627781a28f3b02040d5805f01d6425c02681b70f3a00f488b85270392073410a803303fe4b949d3841d084244743ddc3dd238d1e76038865f0e32190420e8421084a0d3c88e91250a8f150c1da41b79bbe0efc1e783c907a6445c88e91230a4e183c2b082010a8e119c0db81cc86f3047c8e1801885bb108c38c42cd84be0b348628e9f00be07bc06982dd1f56440c80d804b0102108c38c865f211e01bc03a803d077e0f241e990fb21fe22a488242dd81a6406c040805f01d2413c0b98855091108de11b82350c690b364fc81ab00be097c05387bd015e02c406382cd03de3a247398ecf1cfa1e7472d81311cce03ac026808306f207fc101821505b61eec16e4379a5ca0de49d3479d82e603a40b582db05bb020c16e81ff04b60684353871906f310842128ec9280a3b4a16ec6cb144e4aa414982b3023a399a166c7bd018e27e40d5825f014e0c2c1668d491ce60b747c3804b0fee404c10a878d036a02840c4879d0c8e263216ec1ab0616122432f928b2656076c0ff8203043209f4173930524450b363de8379018e02b405789f904be029c16687bf026204fc0d7821505ba240c0378075007a0f4c8b8881521790b760d78215009642ec7ff81c90a4e02848b78171007a0b7403747bf9312031c05680af15ee1efc08d8b010c7318e41e98337121201d23dfc7bf0289262605680af0c6e122419b89099312197a3dfc0c70162017c04189090cbe4a2c38c92e3084214ac3df8fc49213031c058807512120efc1e48fc516330d848e34b0585260b6256cc3610719279e019838e9207197c4f386668f7b27e40d5805f0106097c48181ef1d1239cc767804d112e036c21187bd0e324d2c76886a724fe04fc0ff8e5b04b64c72481c9f90356097c053830b06f2035c4818e7320662b647c3804b027e40d41e984ef0fee01d410a866501321ab49da490386f227e416688cf009601344814b019f9a04e47bd4af79c5e11447e5437986f2403256cc1ab0912197c99586470405240e48181731f392aee2ef8634943b13ac23f81a3267a047a4fcc00b2031097e12f90c9203e448402f8081084604ec0a090551f5e448c06c89f8940b122c090425f84be431480d910300be020406d8423027605048278fab220a27e60b984ef12eb1c6493c425f808603740418975203240cc02f81ab01b601ec12f81ff25ca4e9c21083e5205d25d6041804301ba002c44b805f0356035c09d8a051285233e04e81af81ae06ba166c89701ae002c05389750096233c05780ad01ba0b340d782151d120cd419982ff23ae071a3dec083084613bc9a5871924fe1a9c0ff81a3042a1ef2467c0a70016225c4ba80d70096233a4bac1ab143a037472d817301d225d44fc4a1d81ae06ac02f8083143a396c0b980e91d12013441c894294e3047c9dd815890731b3497292530d5a20e49d34a278d9a1ab499381a0943b06ac021894301ae017c0418a058d9a4b9492986ad274e28140b980e9107128162118fca93f302b405780d7059a0cac19b89f903410b3614982b3059a399a4fcc0ad015e1abc35389e78dc64c4c4c44897801606ac1bc81ef112e3c6c73e905f042e03340ff927f0ce604ec11e499186c20ed244bc1ef0356017c0418e7d207a417c06e804300f604ec36783e51f2641e4836907301d2036c02093b88b83009c0e34379801606ac1bc80d3112e170478d498983564a2c99581db04060a4c16d832a92df14ac1da8f6a919f02740d7489786f2002c05388cf20be40f402680d30356017c04181311fae0b34149813f20f6262410a907907a6225c03a865f265625bc101489781d60f4c03a865f252e05bc38c8897023d26260d5805f01064b9c0ff852b0d964b9498c93a700ea10741df83cb077641ca4bac2db02d7055c0b5820292e7013493148cf86f240f40268d69001606ac02f8083014e3e4c07484890076197c330928b2656190434181db25c607fc1018505052617dc10a82e3119e25be16d817124660262467c8cf0215250e04e81fe9213034c244806f007a3ef2481c1ab00be020c7ce8d9501d2122401d865f0cc24a2c99586410d06076c97182030a0a042c2fb82e3119f4cc4225881d8c9a1b921bcc37901b641e223dc04324c50de600581ab06f23c6c73e821703fe49fc339847b047b3c6c2c9823d1f25206638b86208b83085c3fb423d807e024a11cc23d0c6208e223dc13b20bd0de600581ab1cfa0374021809d0fed08061b083dd072107e68dd851c835f06ac3fb400b814e411c23d881d1d2a434c06b8db5061607e479d800b042e05d401c813101263f9c33581af119d07e640e8e95210e035c6db8db3009a080410a825b03f23e9c0e48525014206240c5863483f3016c041817301d200ec2e081a103f21aac353864126321a141a7807102160efc1bc845921be1ede29383908403434c843830b0f6e08047d381311fce2064467c13f21d520666da81af2519080684387b721a6016c04180e9040243ac09c860f1fce206494b816f0e32504c44bc4dd02b120668698819077e00ec07486810d4e042c0d1845909ce12fa40cc03b00e2) (ReplayFast.packedGroup 6 0x1c6420e87ed0189112e09a82de847b06ac02f823d05be3fc407590a10d6e417c2258a1d228d112e04183e3227a10b493743bda52e49e216fc17520bd08f6047824901060d0409d82750b2608540ff86cd25ca49fc35693a70ce608f404981a3007e10f47e541ad83560b7c0d6812f0b263bbc074816b05b63d641d3c19b04920d04159832a835b066c03182490356020c02f8087026a031420e905f035a4d2c909817124fe1ab40d093d303fd0b7e0d5805f074e3bec7ac824901060d0413a821503fe04ec2c982de874f0e9c1de8ff1008606ac041805f05be250a1dec3a703560ecc10a81ff0d964aa47f880eb023e417c23f8173228e04f47d943a7849206ac041805f068209d40a0821503fe1b3423d86ad02e20b7c7eb926520010b7e366925301d60b7c0ac437b86620ccc18187c286bf08540ff41ad80c6020c0438d05018a085420e932e82b706bc0d5808300be002c0ad80e101be39cc75d8e7d1c9a3b3c1708175035a080c0d192e5087a4e9a0adc1af0016056c8138e730ad615bc786900d1a9206ac041805f05360ef47c3803f02f2074407386890d1e470c00c866d0d064b949279213104a042c0f0821b06f6112c28283a706be1cc22b7d01300861c6a2b5c56f1fa10ef609d902282b706bc0d5808300be002c1de84d502b609642b590a90d6e198c0d58ff501d605ac1718ff501d6419489681410f7e458494b811f090245641ef915f0826454a2b5c1ab0fc60cbc2b544d5811e06ac0ba85931cfa419417082030d964aa414b812f1fad0ef60d781ab0106017c1de8af702b73aec73e82e1035a080c0d186cd25ca494c9d384d502b52bde0d781ab15ee06bc58081ab225a4194021814122c2250c36686ad034613bc8af4b018356098419780e90ad715ac7bd813b1fe12bde7b08261065e03a477d812f1ddd289e89681ab04c203a47d943bd835e06ac041805f077a3aec170820313f34b949d384231d9d0ef60d583bd02e211ea1decf610b260b840978203077a3bea1d9c1711a0a026473e804b02e6396a0d7d019035e3a544fc8f3b208e0ecc064803900b6020484390e9144e01c432f86650e321ab421e81a2944f0efc1e783c921be438c1aec05506b927e600580df10aa421a484c01b24c5240e2128718919f012c931489781be2156026871a8c730b840ab41afa03206bc823863921a51fde19987c38502472a31ccf3b019605d409d8141026a3e9c8758fe701d228720d7c00b2032431482390d3035e18e486c471b845e4bda367c351075518e61a0824926a6421a0d7c2e1008604ec7d380e902e605ac0d49087045e071a005c1af0016443226ec0f50259114629583b6836f19b4354400b835e002c87b40a785860afc2ee409d86be1c6a005c1af2046002c0d5809d042e07fc93f86cd0d5a0334041805f035e225c0ba81a3269610f48a2409d835e408c0d78f59112e002c0d780a7013a06dc757429fa636068a0dbc1b7009607bc06b90a1053e02bc05691450c72451c228806f00ea00f41e49135227a149c236820088a3035c481429f836e012c0f788ce836f37e42288fb2813b010c06e81af013a06dc03d812f1fe204f41f29147228a000489e41b7808603740d781b7008201ec1f59134813b06bc26e83a50086037444b800b035e027414f44dd8086037444b80d7001606ac041805f035e06dc074807b21421b3c1f29145226a4ee489e43a5825e3fc214fc05f01ae020c0d581ff25ca4e9c20e86cb255203ac08f8649074a0d3c89e83e5238d06de7d981af814e0c2c0db81af2192407c8778de11e9e06ac82a81750196425c14f8ea70072087410a821b0f863ebc0e48527027e445c89183d109ba01c23e1c1ab02ea087410d80390196020402f8de1061603a40b582e30f7e190438c834f083a137403883bf07321fda26ec0cb0cca1ab4166d1a903410a7e09d8f4f203e41540ba80cb1f5e43240d580e902d60b8c040805f06161efc94b816f0e32056426e811f026a3fb210ec039019220d20d7c1b7014e002c16680d7035e406c78681ab042e07fc3659319043a39cc0f7803900dd087680d8f0d03560a7c06b8179007e21520d7c7c3035e3d1c01c81751b9607bc06b830b0c8601bc32f866102de19b4049821d0c421c0c4848fab02623fa40758dad2316055a484c18f115309ec17241af835606bc01c88a8835f07bc04080d7199a114477781311df603ac7968909007a3d9429381c9042a06ba4b7c735083124260d5805f00de197c94b928b0e321904a0992e3083a0d3c1d4896e8f87242474f87c301d624247a381751d3e035c02f830b220604ec0a08fab220a13bc0d186ab0d524aa494281d102ae09e499881bd05c926262118974921306ac04080d700be289c48489f91312085c0ba803f03fe1b3497286ad274e068c21e813b1f95242602f81ab144e001406b890915ee085c0ba81ff02d61b2c36682db25521ab43848e0303412bde796813b1ee23bbc0208f650d9e0fac05881411ee6000458c8f6a944f035c4548e4d1e5a26247b8808101d6289c35d80b102823dcc2778af70276164c0d14af78d561a9c95486490e32047c1a783a5238e3daa513c3eb07ca3d949dc8f6a93f33934733803f0262396a4c4c1351df52426075808101ae393410b8175107207fa454c0d702ea215610b8834859b403444b904e84bf)))) (q (q (ReplayFast.packedGroup 6 0x3ec0b343fb897213e20dbc093036e068a1d2c0e106db01248d8435f8672190a1aec29b02390d3e0f781ab0912197c945932b0e1a080c14d8646858306ac41a4297808e0fb403d4295809e4bda11ec423085a45e210fc2330c69086e2678634835f0db41b585dc82b748a40ee400b8016056c82780d9220506b692f811c8017056c00580d501a241e2005c15b0016403406c90328017056c0d7800b035a087c10d813b0479087e10f8295019603647b842959e36033c83c421f843e3abc124834126a63a2210fc21f047b417c06c9144843f010c12481ab018e0d0409a8275028208540ff86cb2552087c06c8fff230203ac08f84810f3245e210fd2a91f263f5c074811f08fe41ea0d6c21f035a06bc11e8eaf02620b0211ec13b225a0cbc1d2421f835e056c0d6821f1d5e13540b8812f0479087e09d821b9cfa036476741ad835e06ac0ad81ad0436289c09a821f20ca03648af421f83560cbc14a826084373aec35c8e5a835b06ac0d682e104061b2c95482970436087c09a83fe847b06ac11e82c183563aec1fd8e66847b3d64682821503fe1b2c89682c11fe1087e72d81731cf9086e7eb81731ef506b67dc817320c9056e0d7800b02b606b410d90f70492406c1a0908f26a63d1c8818039043e3eac028823d082643ec29381c9039a085401987a7077e0f4c1c8846d2209087e847834104924d4c7a39103203605dc20990fb0a4e020402f834f042a072210dc15b21ee056c80d90f9035e06b4040805f0016423c44b8f470436087c14b81311fd1087e01c91c30cca484c10f8070847b05d4827421ba11e225c7a3901b00be3eac074817704360a5c11e8fe8869f00e43d3809308764b8211ed01b211e225c7a38fab02ee0204827823d069e068c88184ef027244121a7c17701d200e404086ab0d521a9c98c8685250a1c64038810b02ae10ec998858706fa105c39b86ec847b00e43d380930cd61c6410fc43b2205086e01c8689238619b434186650126042c038821506fa072429390fa835b056c80d8e9f21ee04ec7d5904f02e604d47f480eb02822874882416ba662188c10f415b835e017c005808302b606b40b5821b1e1a00e4809903306ba01c432f85a3120640da10dc16b204609241a09353202505ae0d5808300be08f40b58f59214200e410d80b120be45140ba8413043a44d410a80550a4e072c019834f25ae4c6403883bf071d0d3e2128421229244f42a183dd076d086e124808304364d2c909927f0d5a07fc10a8275066e417c0ba81a08437168c8a28425229105ae185825906be02b4228834f087a00e40ba816b043a01c410d865f0cca4cac35682030342186c8d4445186820924041934b24fe080c16d833082d70efc1af80b1015a0d041248259069e10f40ba821d042a10ec228850501d23ffc0b582db074d141618580eb02d60b6c171832b0f7e0a4c94b81d088a342ec7e585a30f1a460c01981c9085e15441db9178887b41e421285a320f90d7e1a08249010609d410a81ff0d964b9498c93a7069e00e410e8071087605d483c434f8b463dc42128f74847b037c124823d06822154850423d81be06ac041805f26a609d410a85a303fe42ec1af90be835b056c0d6800b035e08f41a7902686bb40cc1df83c9079e40bc1ae902a869f403478680390356020c02f834f00e2197c332932b0e321ab40ff8091034610f4819434fa046404c1a781ab02623f4414d845103fe08540e48527205604fc1e8903488a30efc0d5808300be1b2c97292a926464e9c09181e1083a0e7c29583bb205d0d3e80690231e1a00e4041805f1f0e05e41a78fd108a2068c81984ef027240d2228c6a70e3210ec819434f877e06ac041805f0536039c08e86890d1e470c322924f24260d3c1cc81e1083a1144817423d81be08f2225c3430c6908f642a9012835b056c0d7800b035a037c11e8f6120ca457c0ba841322a606ac10e8215102a42a216fc3d300e20b363348743088506b60ad81af0356002c0d682df21523d8401c906502ea087410a821b0392149c8a982cd0d564c6403883cf22bd0b36704825905990ece2d2863485bf002c0d7815b035a08f60d5808300be0b8410186cb0d9a4b9498c92a924a61ab49d38297047a0ecc16f8639000a01c4098905f034611048a242df82620b7c7ac43b39df63f5c01c8175034601c421f8ffe847b164c31c800501d201c47c981a308823f2a0d6c1ad0356020c02f82e104061b2c36692e52632494c35693a7047a18e400280e900e20ecc025871b207a068c21f90ba87673e4c0d1843f1f9508f60b891b5207a05cc4678f9c835b2154854418f80964bda0adc1af0016056c0c78e7301c209240d5808300be06b413a821503fe4b949d38423206506b61a09022831f06ac0c780ad01c2037c7268e7d02ea06b47338eaf02620e9c72d82db01d205aa0d6c249035603ac0b582db06620d04757418f835606b411e8e67031e3aba1afd2e5084a4e9a0c7c131074e396c16d82030d9a494c0c78e7c847b3abc07582490356020c02f834106be393473e817504790d7e1a080eb049206ac041805f1cfa0d7c11ec83904790d7e0d5808300be0ecc10a89f903fd08f61af8274835b09240d6808f047a066c09a844b025e063403181ab0106017c82f85050d4e068419b8275042a07fc3f692e5018a10749d345058106) (q (ReplayFast.packedGroup 6 0x17841c8500b877e3ffa69ac0bd00ce018c014943b0137026c34c48839a6a0dfc4415001a0d60f248374fff8052006c1c64ff58b5e0a327f8c29b22b53fb67dc8fe89da701a403390e71da643927f4d0b707a642d27f3c1ef10050d66258838c86af14bc96b92d3076200541ac835726160a8414c86050c9a1e8272fce5f078e39727ebc72325a6470c96b800d023d3f46375937703e509860d582609f9b14042be85189f8b1cac3d54fb98a4e190a7d9c03925253ebe89f8fab878a44da3dbc02900361eda7d3c10b08b212fa785c5271ce5242605589089cdb39b480581771e3139b60bc81731e15394e2f08cb6846708cc13a4e45853633f2721ce431caa39040ba8e529c87390c72281771cd9390e0bc81731c853e4e2c2851e9f1b0efc307806900c600a400d84b71126155c2ad88b907220e8c31ccf4f1d59005e00b80070c713e1e182826f06993e0643081090fb53dee032806302853d960348f651ef30f241e78fba9ecb01a40318e579cb20f0472b4f4f87920f3c8994f1f8b1a18d23cec2790f3911461a884509e1f01a403390849da701a40338063078e0f4c7494ed180ce422275dcebb10d2125c4494ebb892a12844314eb59b8e0a2a757c30b059d208e41188b903b2200a090c1e124be04823e4c33b0e2e1f22753c6351d3f133c1c64e959b364d0273ec1ef212539ce00d80270399399e2ad81cc9cb702f4014943a8ad718b42b54e4d8cca1c8c1e483190755194632881dc9c7f084c10682811c770c0417c4e3986a20f0c1d54e35886e0eda719c54b1ab538c6129943c9c5f02c4057859e9c570d8ca1d415d898a0572713c08301023a8417a8e749c4701749a54e2186e21772538c0eb02e629c235ec0dd00f50976030852f010a15b40d5825d03ba388435e425d84ba07fc3688e218e1e166212ec25d1b87370c2cc4e178e621e0c2b84e118efa1b92674c2ff19d1383603280630289382e7cd8fa109023de20bdc69f02f5382630e82ff0c6937e62c18df89c0f371c1464e058b720a3a701c3810a3937fe2d685af1b4137ee26684f69bf30dfc28b4df58b5e181a0c7c6310c5e064c0c781909bdf13fc2c18517082e37b639b87709bd71cc439a841a8b2b007c2ca4de786220cf26f1c04f0141378689d8eb5078a450a6efc4b70c21377604380890319056e0ad80729bb3129c4194dd7880a433a6eac4bb0c21240e2f589028e431c846e9c74d08bd36c63778db09b9f3e347c081751dcd204e2bf88129b9b021c045823f0472163400e4dcb895a11c26e4c5191b8f1dbc3754d97860a021c045826f1b2d371613c828c9b871d7c9a54dbf8b0e20ca6ded1b9266136e63028db78f4636d690893309b67140428c4db18b0e18826d5c44908c1368e1fa85769b4311846cfc28d1b371bbc3a7453b8a7617722b5c56b0481365e2c5823e9b2b1e0c3804d918482007600e802d0399233646685729b13186c3b34d818c3635826bed35d0de5196e32d87ac9af305e40b98f0e9aeb128c22492030e5d35ce64b845e9adf05dc78f4d6b849a06e40f34d69848e356a6b3d2110521359630a85810b22489a6b0c58103f6488c98282e4838306fc0e085dc9abf020c9a54d5b8362079a6acc0eb1a31355e06680d71c89355606980d52131353e06f822725ed35360cc82f502cd35262f7863e9a8b44e41e7914a9a8710dc1dd4d41848a083269fc245044a06cc1054d39a33e181a28ec5010a3934d61c1837d10d534ce20484051dd510f69c39190855710f41d542a3854616bc1554d318356024c9ba86c29a5b03ac0ab4d29842e12249a780929a4f022c12780c49a47094c0f24d1f81ce03ac76d4d1d8202487a68cc05d287d345610b8d1183561b0a686c0550a4e0732684c5ff0bb9341e06180b103ce008403d4d01832e03ec0964cbf886632fa67ed2ab024533ee0cc82f5049e0caa67bc2f50db533ce2b9830b03ee0bda676c0df25ed33ae8f5871499d30c7414082f699cb132c27a4ce183b2433266ec4ff0a31336e223849508c1335e3ba876899a713fc92a4ccf8976333626684f49997132c31a4cc5899611c2660c24f066532fe1b483b699771db43c04cb78b1218d2659c5df195f0c242c58634872b1854398438b8716008c1ca4cab80aa0e52654c5d10c69327e02783630719326e13c86ef0515325e3a68794992704242324c918afa20d2646c7470ed6145c2db845e99130e0c20c4c87861e0ba2641c58118ff488c3be857498f709e418882a698ef1cc43c185768da71df43694c73893231be633846098d7020404182ea98cf1d343d5860498c7179c3024b01849e0cc21f9c26907e52bde1808634944f1e948c849f9896213ca4a1c493022a11ca351c6a302fb04240be4903893220ca466c7830e61229e453857f1199229e466861701020214041879524461d6c3be85770b6e132445348e9827e064242ac6210b52181241cc26f0b4d0bae13d82ea906b021404187ec90674e1c3024825810201fc40ac19f02f51fb628085768fc7112426447c3849e0bd4986471ba5ae003c0ee46cd803e071a35cc36107b6471a339c8e90a69198e02792628c8701440e64639875a20cc0394623807e0174065859303a24a5c335459382f2024a2b7c339062915ae2f081cc8a0b0ce49a5815106291356266819488a300f41e283ad087b20cc03843ff832e) (ReplayFast.packedGroup 6 0x1a4031869500ca00a400d8d251fee0a8674f83b28533034401d8069269a068414d86ab22a21a14853810b08b21eda0b7c259013a10fc237806900ce019402c913f21ca3fec073816f05320cdc1a08ff126990a6603482a1206202e40128299243d0a8603280691ff634b416d82ee846f096404e843f08de0344082806900ce0194031805902860a8411b90e51ff640c40b78d2d05b60bbc19b83410986456a177c03b00ca01a47fd806721ca034405d80b9015642d413a822f1a7e08547b6910101260cbc2de915a82df039c068869702de4aa41ae81d104f21efa11bc7cb087e034402c823685431f2c21f846f01a201641508237846e139c4c442a1804a02e40b3829985b601a403390e501a200ec00d8027216a071c10a822f044a3db469891008467039c06880590cbe199494b87190d5a504c26c81a2813b10fc23780d1015601a400d817102f205cc04e8f6d2062026410a8233236a42d2119c0250172059c16d806500d23fec03390e5223e12240f7941f0cbe456c9958d4d1a22440204ec46f02f205c403480ab00ca006c04e92631df102760b8846f02f201a40558067003602749318f38813b11bc0738171004a10fc1e7823307a605cc0bc822d01a200ec03480630d2a0efc02c890919923d8c6638f6f1d760ecc7a6848903de36b4a0f865f0cc20a8414c8f5f252e3534a098f4501060d3c3e98719089e0fdc284809c846705c403480ab0036498c736422d8c6613dc21f846f007604143ec82ef0466023c0bc818d1da61104033806921ca1f5c69481ef0b8208b488f42338fb20bbc237810500d208cc0c68e6d1eda08de22087e6846718cc3168631087e01a40318695046e34a422088031ce2112c1194d2980d242d2177c43f00d2019c78782ef1eda3ce42208d291fce3d32694c0690c6618b431880630d2a02ec055844b04ea08b479547d988de04147bd42ef88de05e4318843f007602e403480251da61104694816706020bbc3ec8e9d220134a6033806921ca02ec055802706060c24183820b220234a413a911e9a5305e4068803b1a513b4e06880bb015606dc3f38ed3042a0c1c13a85c11ce13c3e05c80ab004a006c0c2901f01313a7610b8e9c960b2c143114e9d8c6618b403480630d2a17042469094846702ec05582329ce33c3c03490948b83006c2e0448d817602ac2258274887f018c03480651cca11bc2468e7b01ce047c95486ab1d96036422081a302e205e4725806300d202ac00d8099042a10fc81a8e9c887f0364031806900ca3994073811f25521aac34492e500ce3a4c05c8025010606ac68c86c3087e0b6c0d1816702e639c281ac06900c63a1c441c0ab003608ac04c47d3810606ac322448d80c601a41df848d1d961f4c76683cd1d8213ec3ffc0290036132c1c647d388de1234258806300d21f4c73d42378036009c11b81c68fa7018c0348ecb01b2019473280e700ce3a4c1df802900360e3476088830aa2016421d837d0fa622143ff81d925453f1603281449047175c23b448d80c601a475680651cca11fc766860f00c601a4765846f00ca399423f8e7b09da108c24680d901ce019c74988bf1f8a1f5402c837f116a1544411829325453f163028fc507ad40ae03480631cf339e473f83c11cf53d961e08e969cab393c1e08e489ca33a8c1e08ea888df3954728806900c611bc7568eab07823ac2237c46f1ca2395409f8f649fdb01940318e631cd30f047344883877e220a7b2c0631eca39727d7c0bd017201940318029004a19eca1d922109161e3c4474f9b804a006c25881189da70a7c0374e559f360f3c7698e551fda01a47e34e559f360f3c72a4f9b9da639442378069226604fc7dd4ed388de39441e283c91f7e04fc1e48e559ca201a47d74e5188de0efc014801b071a11b41c78ed300ca018c29384b11f36394472a90371cb93e6e1e48f9e843f02ec055844b043e09d2769ced300d20efc014801b071e149c7cd4ed39da63fb609f846e9fd302e4012921f060605a2769c3bf0052006c769838c9f731bbc1484ed388de11b47bd4ebb8052006c235c46b071939ae2f586049cbf0df432cc65908bd34d60cf84f088df34d403480271cbe13e473590351fda0efc03480651d760f441e991691ff611bc23f887a9cd713e41df80631cd63aec1e583c708fa0f0c43d846f1d8539ae0138e6b078a0f248b98fb9218134d669a8e5f1da63fa481584f31cd540ae7f48063078e11f427990649fd301a403180651d963b3473284e908fe13cc4494ed380d201948158ed320e60f4c7fd911f08fe3fa2839c069004e3fb68bd83cf1fda45aa815c06700ca0f2c1e490ed200640ac893506d81a607bc38c8d190cbe0014037502b89163fa60f788009a6b34d472fc0691cbe3fa47e483d31f8d3fa61e583c91f9d397e03480631cbe396269ac063004e34d4279902b1fd240d4735847d078e419644984eb1cfd3fa67f483cb079243027f4c0691fd141561e4914aa0330f4c89f4d35877e01a469a900d2032411c1e483c5079645ca823ce25079e385269acd35076539ae03280631d023b54735903789da122c449503580d201940318e7b1d9a13ac732847f112540ce0d587b8a05f371c28f502b845a1e32787c1ef1e1d407e1808166a0374c8c0ee501980d2018c64c8c8f0786322a809d2fb1b894036014801b0bc6))) (q (ReplayFast.packedGroup 6 0x172c2e185d10bae06ec197c24703cd02660278098862b160c28b42ef85de220424e887a85df128c24c889285db09e48d340bd8b06468204ec52f03b9016602c809d017a0dd41e28fec817b01940318059013a02f4731806300b201947858e60817b01941e480bd1e163f82131c1ef2525087e32f806e817b01947f683c507923fe2049c44908bd01661318093077e00a400d835900b101f6905860a80b311bc04e87d904c601f40498e5b00b20efc014801b0882224c1d188b90aa20e3a02cc3bf00c60164014801b017a01fc01f8ecf1cfe109c0bc80cb071a12c425b8314817b0efc0318e7f1c9e0bb47548ebb017a403410f42ed80c63b3c213808501ce122c0ea422985da1b520eac0d71a31042e0e38528817b02ec05c864b01d9024e03e809d00c6042c049807f010239547878e75078239ba049c10b013a01f40498063017a394481580d708de039c02c81d506ae3b0c114835100821f4a114c0631d423a2c11485c08217027403e809300c602f472887d92056035c23780e700b20d5c76183510082042c19782ef03aa06843e9817102f23a8472a88831d150cbe031808301021f3c7508e7505a21f0c1a4410b81ae02ec031802706723af408580831c4e084c750410b80c63b0c02083510126039c02c81d50d061f4c750832f06fa042a0eac68903aa4e9a1abc09d00fa024c03180bd1ca240ac06b846f01ce02ac00d83c108820d6c19b83391d6e0d5c0d1817102f2498c72a435b81ae018c02c8027034e1aac35782ef25521b8c041808106ba099474d8e6f1d6e085467b435781ce018c02c86ab05de4aa4041808103a23a6c737834f852633ea197c063004a05c40b98d4d1ce90c5607387190d023e9a177c6ab0d4e4aa438c81d5873e047a05ec09d00c601f423787d90b4602f421780932056039c00d81d51d860364177808300fe3a6c6a78e4885df02ec05c806300b24a8c149829b1d6e08ce1a0833283ab0274031807d08de168c05e842f012614bc0738351091608b48e283b0817b3b5c1e08ec68127019c0318f651d2101f604e83c9078a11bc13187d900ce02f4177809300fa43847858ed080fb0efc1e283c9065e016411981d500fa087c84c423381a2039c24481ef0cbe4c6494b928b28260e8c1cf871a83ab03441df83c507920cbc03e80e700b23c2c10f9119091207bc32f93190f9a4b5c94b839f2825024e1e283c9062a024c7858f6681270f241e2806701263c2c870409382f201fc068803b00b2006c013823300de0754344866d0c76024a0eac0d10076039c0e8941303aa0e6c1cf927c862b0c541e48f2e8687197c94b822c862b0f24768860f077e0f141e4832f00fa08cc2449099076616941a1848d042a2c12119c17900fe08ca177c3c5079201a48008f0b207d02f6237809d0fb2098c05e83c5077e01a4014801b05de11ac80042ef84c60efc75d82630fb2183c1df82ef099e12fa177c2630fb202741e283c90c1e387403390e101a2124c23780ab00b2006c9318f6700fe05e43f7842d091641b41ab91190b4645d205ec3c9078a0efc05e80b90052009417787ff099a05a4a1d906f205a45bc24584c514e10bbe25883bf078a0f24197807d05de0c541a7900b06b639cc857435b817602ac1d9855104ea0c241ad81090fbe0e8c3f4435b90f60e8c4424315865e01f418a834fa2321edc84c432fa01a386a18ac34307650bbe25883c9078a0efc177806703de3b443db90e085df034c01d806f0cbe01643e68801073e1c62150c4570bb90a660bc81731e21098e23781051c1908de3598634845b122c08f416f8702125c8b5409d887e11bc034809d20ba05bc829822d046e08bc81d42378156006c97b421f8b4a087a116c06900763c64064822d046e19bc04982150b8240ea11bc22d00d201947ea80e700760efc342810b207611643db906b079e41d2116c0691e3201947ea80e700ce411401d80bb017202ac01281711cda059c16d823720c60a6c1ae868f02a240ec18a833704ea0854112822d209908de01280b902ce0b6c05d80ab00d20d046a6904d27a208b60338069208a06ac03f83bf00b200a400d86c30d96192481d837706b641aa0b7c46f00d2019404e8fd501ce019c822843f01720094244865f26564a5c1ae906302de05c41168f191cda35340b3904d05b63452116c46f087e0274034816f02e2019c82284890cce1b8c0f780d30156006c131809882df01a40328fd501ce019c82284890cc21a0c01d83bf021611647ff837d20d5027604e816f087e11bc034806700ca08b48728ffb223e12240f787cd046508b621f846f01a200ec1df806900ce01941e7844103461aac98c868500de39c411b84891fca08b486e423780d2019488a8feb045b1edc0738459021505be3ec816f088210fc1e983cf046e0274116846f01a200ec1df806900b200a400d82ef01ce0a641a081a30d561a14954810b03a21164149838d05b245ac25d8f8c853308b411b843f02de0f3c150846f077e0bbc073809d0076041405d806905320cdc1978459099e042c0ca868126a64a5c1ae90a6865f0efc237843f013a05bc1e7822d046e0a8417780e705320cdc068806900c61a5405d80ab00b200a400d82750b16168c1c6904722a245b431a829b084a133495184410fa90a8603480630d2a0efc0338029003636bc15090dc85df) (q (ReplayFast.packedGroup 6 0x50ea839c49909462ff2816c033004640b2837c0c3016240da2b8c5030b2215c2832c57f20c70e0c827c5010c2e07e264dcc9b0c4141361c191bca08b3714561503f85fe0a0418e82f8a07b160c2c38a3aa06f09d469e50358b0e204a816c37106c6042a815c5290aba0e3280fc10910f1404602c881e9bff09e41454367833e0d9a18ac383062921e66ff8878a01b128c805c57f0ca93ffe31e833a9c9b179c7264ff186c646fca1d4fed8c2a3fae2f38fe78b064e223f7c4410fdd3f9608490129fc30c747eac2d106893ebe37686ef0e9a18842d984629c63185c7184dcb8afe372a718c57f1c613a7e74f8c3c9f4f302463989549f3b15fc4194f8d8706476a7b7c3830b0635ca7b2c6171ebf15fc3b347f782d21fda79cc5e115ed3cce02c88689e5f0b640a14f2b8c2e3ca6280857d1e4b46ec28c4f2384f24dba790c2570b4d385e30b85010afa385a788cc1f1e1f12745fb4f0b9ace1812780c08d231e11c42398363022200d257bc61d15ed3be606083329daf136c5f94ed38dfe179c9064ed18f021db428e4ecf894e127c600487780b221da763c05910e9211602c88448fff17ac3ff40a5805e00c405282129ce702fc0608e729d77093c0cc83309d4312745de47ed8afa1fb274fc49518153a7641a8c569d3720d46144e8b8b760a2a454c5f3062218fa0dec1bd115132be30b85030bde32ba744c30f26c247bc4544e758e9a1dc23ecd22314e247c43ec4e738f9e084a738c499094a2e22737c4a3094a2e7a730c279103a371272ac30b062238fc5604e518592393e0cb80fb02d13936251883290f318143d192110e8e21e2724cd9b08c1391e9b7860a9c6b185463f4e3194e21cbc2db92029a9b353462e4e278f46182a70ec7670e5e1e8c8f58ff50c0d383626f8c00992f325c2314e038bbe18742ee8e3b0bfa0cca6f7c4d709b62ee26e5c50314e136b624e84a716e5359e6b387a28e8b11243f1874508bd2f9e08489448f2f2df45f3879717852ffe26f8bfe9adf30dc6abc4d31831354664687a29a9b135c6194d4b867e2bec3034c73888e31ca6a2cd451d65351e01181cc9a7b10d42d344dd89ba0522175c2eb1a7706f49984caf995e15e2698c3a30a6515e628185910af134b60d985289a530e048ee4d1589261842639c10918e5319e633845e98e717ac6394d118e9e1bbc6e24cfd838a14a2664d1eb051932be3aa878098ff1d9c63bc7a326c12c1602e8cfc94e3185c63b4647861e191a4c4c4a109462eca484c5e7234123ae08488ea8fb701643ed48eb88ca366c148489380b22182442c1b9049a084a441c4a1094612545c547978b221e5a440d3910c7d20162748804906b185c2be883490f31184438c5bb051920d62808c768d5f1e0c35748138c2a179c41948118bd620ca402c4ed1ae1200e30b8c7e90030b6470047ff893a20ca0dbc0cb036d11be06a846e8ad718a42b547f981aa39323f7c37f1bdd1fa606881a282ab03540aa44d98afa13623e9c05f0fa51f9e2be8e028b2700fc2c947b381b21eca3efc0d727e11ec621587b08f4f00e43d347d58996372a0e5c05503951f2e2be851c8f7f066c71847b781a6355a0e8c05d03a11e6e07087988dc302040428d4b23a2351c0418d3d273e34ec9f38d510ba217243db416d8c3a05b4018925d018250ec0cc80ec8daf018c0348faf0d290d5e29f83568453093c11446c98b0e204a35ec0430d790d7e12686c8802f0d7c00b807f010a162c2c481c91e59005e2c5835f00fe020c2c4801701621f54a1d803300461b5a00bc01706be01fc041858b0b12072479146d7839e3c8a00bc58b002e0084011820d014b030ca1d40178dae005c2bd8617010a020c3cd87bf114d005e2c5801700661b84a1d80c3041d005e2c583f70b120d7c05180a500fe08340e780c304a20914a1d83691e5e3cac7998e471e423c941e4852f03de005a370c58b07ee0d7c040807f006606cca1d843508663cbc7958f331c8e3c0479083c905ea14bc79488a70c7a156443c46978a5e005a1afc6e106be18bc27b80df0dae162c2bd808500fe020c2c487cb2206413c276880f0d2e22da3e5c0af0dae0fdc10681b30f951f662db84c886bf162c97b804d010a020c84792f7009601340218021013e0fdc106824f048a05c404290971d123e7484390a903de0d7c81e46e18dc21f5e05893008dc3162c3ec92f68daf15ec042807f01061b842c488c704421b5c39b841907060dfc44388710fae1b2e36588ba8fb3008c20047d78c5e12b23eac0af016208343e7c03328751f2e042807f1e5a16242bd80dd010a01fc04190870f86201434b87f88f873a240f790968f7f140c63b47b78a5e153c453471b822a11da370c58b10211b5630a861911611b2e44c84d311551abe30d8730895b12b4279469784421b4c41a468f85020b1a344c58519b91a1612381ea8d071dac35f4681805e007c0e64667836207a2328c5db0595192692c807086bf00ec1af44dd89ba052a00bc0170ca118ee0d581e08b7b014408c44d987061472261c587142d0a6614c8d6f202112362658472891317d42f585f118b511ee2ff83b888df0f4c277844288d7037423d444f91d60e0c47241cb844a149c0d981ca88970cd419982ff239510fe2a18e3487ef06e437043b3a10a07bc84a439b899a32ba1adc19b06650d66183834686af) (ReplayFast.packedGroup 6 0x185c2af90ed089215e461c8ba506fa12846b948038b124194304d00d187d08760e785890b1615ec10e86090c2a372c26b904d187508760e7857b0b161624881821c86f707942a7421da602030c2008033041a087430b8fb719d241945138c56843b35d488941cf9c064524701821d06f6200c8e889451f4e43a46fd93010802255421a8d3d0066008c1b183830df6073c2ab90ad2162420c297895a928b380c10e85df06f6200c57b84cd128a18647264e03843a156c1bd821d07e2155c2af8a3b1c063d9e6138c1f185a1fbc5ca4a3b98aa312462c87ef1769087610e914910060dec10e8a3b0c2a37ec726c9550b06413251dcdfb12c108761bd821d14763932696c5111a5939363048dcb1c07135c7064dcb8c2a28b46138c33183e16147264755986a291c62e8c490c32161425186548c1340f461a8c5518ba312430c844909461d5210ec37b100608546e59301080234f41b883630aa209642ae85290d6e196411782251c0630cc60f89c5185a2e54304837d0882075c76190fd043a3d9a6e5c37b1b96309c62a8e5f89ae30ea701c44909ae311c5cf8e6f1cbe4d8232ccc3518ba31645da84491cde19626e5cdcb1c063dbc7f68c469edf135c6e54e039fda30ca6e5cc3518ba312430c844909463dba3aac3831ae50dee7018803011a0fc41bd8a3b0eaa3e9c17f8dfb260210042bf80c3018210d401980310aae08340b491ed239647cc2e786110926372c85784492241372e4ac89410af2254a3aac3f126021004061843520de00cc1b1855721d208340f38f2b0abe0bfc2bf8dcb21da15e426b8c388af3112430b85030b2217bc2b885790f021f143aa90eb0c7d372e61f8bab13aa314455c837d08820764870437b9c06177c40183f106022bdc98084010186030421a80310ab620e42ab837b099a1fdc0fb88351b96254a1bdc30107e24c0420080c3018210d401883631072155c2af837b20ca185c2bf90ed09ae41ec61c50ed98362e4489e8c2486f70dec87d4e039c0643b48a4ca3b21f317841808af7099a4c0420080c3018210d469e803106e20d8c41c87f7044a14a2876ce03100643e48a48dfb21d945262bf84f90926204a890d065128143e66fd8f2b12b12d9624984f886f715fc30b8b650f2a07dc3ad87f70fc605341bd82fa8af3140c22486170eae1dfc9fe87e321f215e2860c14d03ee472a83ec5e91065380e701861707e2448483e91490afe154491190c1188545269808401086a0d8c2a8855d09ae30bc5cb913d8b220df42209174a0fb41f42ae857f218a204a890ce030c2e15748908bb7186e312c2bf837d094244962248d72a243157430b9121174615fc2528654a243128c88ec617201519661be8659242d32361c18c8ca22f137c5fe4a27987e289c55c50af870642bc3a5845ea207418c71a91029f6f4c04061840100660834060857f0c2e02341f890fb244647c488987e31f6e0534181837b23d9444e8328c56a1f7419461550899a7a4c02701d0891c0543ae185827705ed4226850857f2112418c61e50898afe418c87d507d894615fc4094e038c2e380c8448c569c0741f461f8c230892380c85dc499180941f6806857d0946411630b8654a01b30ac7f5c4d318193ede30b900d12a1380e1c1845f21d61d2a401ce03100628ee81684009007380c4018a3b1f6d3f0e61a8c55148e411430c90ba947704241f891130c2a4c04200903d1476030c019872f041a47ac6748dc520fa2ada7dbce031f4f41bc9804e0382e20c0498084010186030421a803106e20d8c41c87f71c0614a472ac2251a79380e0b88301080200c498080c3018210d441c87f71006008c08c816906c60dc41b78033222604247d38d3d04b2395470182f126b20e0c7e1863d1f6d395630a8c5316da160c72a91a89f4f200c0b891130c2a3fac7d35113986a315430c84490212160c1c18c96a1f307dc87c4d758212185c6ba85811f7135d630b8a3d146228e42be8d74a20b28bc26b8a36a20730f487dc4d71851200e084861702e24c0420080c3018200cc0188169100608342bf872f23d641bc17f91cb1c6309dc147480388020d8c1b88031260210d406080c3021205c41f8830110721fdc0fb883521f634f412c82250a52200c2ab855f1b9638c4603849717492d9641a8dcb18a1200e41a86170afe3a745b288030c7a46a287dc3f102e24c0421a8839080200c406080c306021fdc0fb836306e2042430b8d3d044a14a487d90ff8afe31fa87dc83510f2372c2528c510ab22eaa87cc14d04ee472a3fbc1690fee0bea876d06512ad1fb60fb87eca0fb042483e4a3b821228ea875c76f09b143a61408ce9063a17f416983f7058d437e1d1849f21bd392624b84471c91437e30287a90ef614ca86cc4ff0bd24682864c2790bee1932698c5030b2234c2750cea117a534466888cdaa18b12642528b82a1831df42b84f239e46464285fc27926e142ee2c291b8944f1cbc2518a269b9337246ff50b784f242d685a86eb051542d6280876f0a3141e68169078a0fb024483e50af8ede1472854c5e90c0d028602680a0a14f185c9c450a18afe185c63f50979e562f8a847c45d0f9542262bf872f0eda136283ec3831f5e106414787350b6a1cc2710c36f1c4128ee81e8a3b148e0e0c30a87950e9a118c2238a229f733ee4310507b8e621e0c2b85079a0de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5e5ec8bdb17ae38d2261c37d0fdd082626182088a1b457c6109199188d082665b8dcb1e160a041818de70a1a45fc8328021006608241c685891a5945fe89087950eb61d340a691b1172e0df48ee8bf88a1b3c2c89087950eb60a0430e91cb05ee053418591b1172e45fc1be84a10a1a11146b951b189ae1f8c1fa8c5c9bcf3c2c89092230efa308462383f50aa2379a8d7c4d717dd46ae01080330719469630c8617183d440e2d68d728a1b17842864d099026129c26b8b748a1b14346844e0d8c2e383232ccba31846464425287ee8987130c2a8865890ab21543779103051519668cb8ff50cb2185c6fac6210ece1bbc3d18df4a32f38d451a8eb589ae34e62bf8eb4946b15fc2c38a34898732dc2a88d391c6a130c26b8bd78afe2f5a69ccd3917d927ee26b89faa3230df45d14df59bea0a2a633c5bb0b5e319a8c5c6190c2e2f328c1c5ed0bd22a2a8c0cbdb094e2dfa8bfcc37186628bc6b28c2ea2eb09e42f682a4a18b431459b516f84b60cea8afcc2108922f628a9c46317b143162538b249b5b2e846258c471806310c1d1859122fd1e5e25f8bd917de1e5c5f54883a18a220c6d69152a2b30a1c17b50c5a2be43148ac515f97762f6424f8b76a2b32e8424b8c02a2a72f0c24d8b7ca293179c2f685e9157d042e01980230a1e042a89ec2f905f6022c14351258112022c17d506789d613a48335069a0d213b48b14287850e0a2401a51218c32185c61951138c32185c55248558f5a2152881c5b50b5e20ca87ed22323e246627fac57f0b0e291a72ac4cf1ca93f0e24e84a717193d9e40984a7170133ce281859119e63522785c57f0b0e291265bc4cf0606178430e8cb6896b133c08a84b508f13c0608a81949d6b161c5164e9b89b62d0a3e4c7c90c7d396e30a907a8d1f0c2c2fe828106061a3a72ac4b721f5383630a861918691fbe30c9124867f1d9c389833e8d1f0bdc1fb868e8bcb0d8c20045798bce17b4561437ba3421e8c2dc92f286e316bc75a436f839e27e474d83f106f61fbc1bd8e9b0af23a6c1b78c351fda309a1b7ce9b08020dc41b781cf0bc6187430c84d718aa160c9c485e50bda17741408ac29993160c5b14579983e30ec30c85832712179c624437b86f6073c98084351ba610041b1858b06e214a40188e550602162c06080c30bc6187410d87f686f7100474d83f10af20dec3f7cc2d1a9a155c2af8f6709a6302460787ef171130b660f8e0d18910dee74d84010af200cc98080c3041a0dc40188435018247440e78f0b05fe33a47fa8cc902d20dec72d8c35184e30b42f384ff0179396e26984d7182d332620080332602030c1068ce90af240f41b1836f0046396c2678f0108ee124c0828fc30c2a33227fad03d183e2abc7dbc61919353c2e74d84010af2073c7db903d08020d8c1b780230066396c2678f0108ee124c0828ff50b523c2a87dc11508f143e62c58af6a16307140e18034a10712742538b88a09b16144094e9b839e3a6c82684cb095e13ca826ce9b0ab63cac304c6091d3a2ff426f8c1a9d3b135c76b468f85aa1a3a74dc1cf1d3627e626589f89d3710041b1836f039e41bc980843521f2374c180840100620304061904d07e21fdc0fb9083106a3a6c8588e9ca1074c0421a90f91ba60304200803101860c043fb858b06c60dc48414e05a3d6381287cd04d080215e479590eaa1db2a9c5ab8311186d43ae6148c572163135c61e50af81be169a856c4df09ae300a84bc57f2711420e2949079844a169a837c4cf0e350dee83285cf0a9e0dec1fb825305f541968e582f9049e0832826c1cf209a1004019836306de008c72d9065099e3c0423b8493020a15fc30b8cc8a0cb393498084351ba6100401980c3041a0dc401880c105fe47440b4903f2396173c1bd857f0c2e3cac39787a526c2181c2f48c50a09b073c826840106c60dbc26786170afe3fd2826c40100624c0406080c30c2e0fc47db83010fee07dc2bf8a710b564e2281bc57d0a022422816c5e90bd6304a7fac72f23d611c423b8493020a3fd44194d4b833e352a7dbc40100664c04061820d0062030405887f70c6240da664c8330e5e16bc6644a0b9416127c50f4de7989615c4621495b896a11ca41cc19f1bcd15e62c4902c839f073c4ad85791432161c5e6840106e20dbc30c883917d6397c64d8a8c9073256c0e785791432161c5e686191f6d15e60e7895b179a10041b8836f260210d430c858b107241345ef8bed0af2135c5eb504d8b1620e459e85831f6e2fac72f85a717da2a3412c831123513ede39787a526c22fb27d3c25b2351256e4ad81cf0aae156c2bf83f10c2e425c83d8f2b17b93dbe8f58dfe9cbf177c30e82810bfa1772696cd2d041939362c49301080210d441c902c9c0715fc8534dd38b1620e26bad20b0c0d256e4ad81cf0b12100481685510aba43e46ba8dcb979e2fbc26b8bd89aeb185c87f8d398c2e2f6c5f48b7f0afe17a46ec495b9e56073c4ad479d86221e7251dc57d1a721472513c44d1785256e5f190a117c115e62c490f90af125162c287668fcf0e043f38dd30ee1200e2238bf88af3162483c421d825a05220e7c1cf0c5e13dc0e785890af60fc410e85570af2200c4a286152099251672f8c269007157c51d4579839e10049808435043a155c2c580c3006608342c483630c6215ec1f8880320ca) (q (ReplayFast.packedGroup 6 0x43ae13481e7013618d2862c4db17f12eee6f78bba915f452c8a390d722823acc8a7852f02a91ba618485890bc243ac11d88af099e045431a80ed0dd20642457c3090b1243ac11d8269009e22bc35e85e1071a00cc0f3809b1caa18d40c5804f071a0d8401480950d7a021c21c80c5097e4312590c57f164143ae113804f115e3a9e2c485a69bd72c7c2c88b1a918715fc2208dea882f15fc20b48af8612162445785a3047522be2c485e104a21bf410980c1086a00cc58080ed1d4d227646188af09a62272874c18d028a065c094921e8223133c8c78035022211ca831c4a115d11d3e3a7874d0dde1eac8c64bc7a0c62f1c8c050bd9c8e42f26b7cd6f189543160a590c385b204ac0a250c1a1822bca6a4cd49185e135c62150c186fa2ba285ecbb706fa2fba85ac13d031922069988af485d30c3c44082e8a11f2b7c26f8adc949f0c3c1888a4e96bf423c5988b3f09422d7a847d0c5094a128c5955063976e2fbc2508c4a978f12942518ba297772eec26f8bc6968b23045a2504d95920c4c530503d86220c3c52d502d96ae135c5af4feb8dea1f1a0ded331061e06f252ecdff14b936de6db936092df25bc4544f6783b2477a788ce471895396e26b8d57979e396c5cb49c19aae27025a2cb4f09be2d1272dc4411cb53b464e781d918853a7603280b906620b1274dc60726c240b2738c5e91825398e187879e9cb70df425091729cab133431a4dd98336353625f8144942b006c014806300d20e4c1f74a13a43a284a503ca07094a12645044a07942a127c5034cf39ce22dec24f8bc0948f291c25284991701291e5dc849f16e9289e1c0904e94333fe473183c91fed202e02c880a928702bc05683329023424485e856d21851b666cd80928d1f1b64111443d8892289a00cc43d00321a3c60d874ba22e30fa347c43d0d1e00643a58c53102212746044811803210f43a58c0900321a3c21e874b18a617ac3ca903d10651d2e21e80190e9616040788a3c8e9733cc30b843d00321ffc5f984d7181910f6347843d04ee0a04408874b188e4bf45574811887a176c50c84cf1286204250cc74b087a0a046a68a47094628645468bed1b97185464d4a47887a0a046a6874b1b9628b426b8a469b9738342c28c9b209a2b0a616d1e906991d2e21e8277096b15f485a443d896a10f4616437186e2146221ec43d206e1d2a6abc4df136d1d2e25a83031b9510f625a868f087a308225ac4b509ae1d2c6798811093a305a3a5c4b509ae15f44088493096a1d2c2678619060604543838473029a111487e48119aae12d467980190c323764511903d1021355e679857d10a91f2e2be8812896b33cc6ab85e7096a28b42be8501234112d62c28e551aae1854679872f0eda204c24e8f111ece12d43e54e5599e6355c2f386151cb63954516857d1065395672a8e5b893a128c5dc4e558b0a20ca6abcd3919e638343ff8bfa99e733cc26b8cf30d1e355a679c68f17f2136c3478c368eab15f467944b586ea12d23a5cd4d0d1e0c0c7068e5b09461d542be86210e621bbc3b7874b1caa28c272dcf2b17d935366a6868f003243aa6a6c68f1a9a396c6234d4d8d1e35343478e5b9d36418c72d4e9b8b0a15f45224e6f85ea0b3a72dc68f1e562faa72ac5850522423c42a4dd98b0a21526d9ced1117928662c2857d143133ce302919f1b652e562f985f9180920763b986c5230d1a3e00c8b95103a30ec51986170b021a3c8748c9b15551a3e5ca8019103a30ec51985810c2e2d6c67989cb04b61a3c8d44cf3903a2e5400c8a33187616045558fb7183520765ca8c2d172a0c0c40e82811b9615f430b92230e6246543be876f19e6376426f87cb06fe157c5c14dd98aae30726e5c57d0c2e308c602844d24460fd48f88dca903b2e542be881d1bb2185c64d8de789be2a4a6ecc57d0c2e342240ec81d1845372e26490c1106920762808617156620746024d0999362a7a40ec279089a17e440e8dfe8e571cac3b84cc1892a3e3265bc25b23392e5600c8b95173a3a747f54b9d9d3a30aa5cacb9509ae2e7261ac4d314492e7679584d3182d2e5600c8e0d172a1cdc398876f09b62fdc26c87cb17720dd472a4b959e5630d2078c4d701e125be8fc8dfe9183135c74d48bd8a0215ca36cc6d90ee51fb630c861714591a0e34181f48f2b186430b8c268eb7076429a451d88c639d428e47598c322e523a5c3f50706024c3a2874b029a1e0c3f691ca8e6f15fc81e4659835e0ed22d6c96f0eb114368e58cc105f1142e2f78b868a1300bc01984568033156c00c44c386fa477221ed0ad189508260d98d40803315741048018882f11241fa84a106fa110422f84170e6a1d2a0abc5ad1065041e2f69388803332dc68480191c1a041c78586210dde055c6ff8aa682af055c25084c282af135c5db41078946041c7fa85e7217e161c2bf89e2820f128c706843d020e204c5544107894610f43f7837d09ae2a0a00cccb71a1205c451a8e0d05b61e5439b874d0eb619645588ba11896230445e915f1842311c286827906fa17cc8d383f50832454c2858509007e041c0ab92530031196670686591b9612947378b8f07ea396c2a88b9c9b971e543a6843d14f21f0454f4d099c1a2f5c6968d0917a22dd45e785e71bb1342669691af1b96129c6848b7e9b97383421e84d7152134b62c3857f1431) (ReplayFast.packedGroup 6 0x393434680ed0d324a241a9868703224bfc933826501ca1f4c36e471b860e064410ec033005e487c93380c1287603b204bd0ad1aae308204ac04d11d1002e10e800b012a133c2f085890c3a0c0c72a8ad5012e021c4f781c30e36463c02c88651e65002e00580950e0f133c27b400b812a087400589ef0e0e176c83749ef899e16242f08ca90a511c1e04a84cf043a021c02689ef03861c1c0bf847708aa463c05c921e93df013404a821d038e00bc0d88707099e1af40bf921f08ee11e40cc81970b9a27bc0a14707812a1c1c005c095099e08742a88589030a0624184847708f217342eb85db08a61154005852884bb42b45fc84db1841002e02683b9231a002c8d7825c94bb09ec6b0425d809a071c0d893ab0d7a27bc0a182c7025a02fc06093532876097487690ad04322edc8798e99078a43d212ed10722624334878912b225a10c412e400b809a46bc249860b0f46484402681c703624eac1dc86bd13de050c163812d018250ec005933114b9002e5a28acf001527be4f782d89643096c4e3422b96560df459b4095812a18742c485e106063954441822a947347f4145422b812a087456a861d0b1217841818e550aa208ac29485d90a1e144425f80970d7a021c51c8ec7006a058c17e82271ad62c846a28d6513452c860868c349473025c35e8a390296062c57b4a398d7a021c16c8a39020a043401a8879112528e651c814500ca00d2115c095043a2b5430e85890bc20c0c72a8551097e08aa159c60b0f464844147422b84560c0c35e8b210566052a590c22f04561af40bf8b2105fa182c14082d90cce3acc6a2911121ae07bc4d14b218f464844115810502fe38c417e42b385b2051414082b305ed2b5630e85890bc20c0c72a8018812b37ec04a4a2b945a16445154acf8c7a0c3c6f0908e94870b1c4f7c139059d263612981e68ac7095c2cf421994862922005c79f0432002c40985810aca3a244f7421990264d843d6871706761e8c908879f0ac62b3c8b782191d122632567d33113dd2b262f98c7a93f7122c6ac49f596460c3456248e9a5ee22be06f8cec812b22bc04a88c2821727ec4fe4095843a154404a810b115e27d42c4821d0aa2025447488ae93eb096406f85a304ea092444180c3076e12fc4fa8dad09ae43124fad3610f5a2eec38b8fff22ca2c848bb48e98b4e163c4418e0d11d23c2c91191951a920c3c8d848e98f1612fc5dd8b2120e20ce488d48af812a1544401cbc71c1a27d47fa8655196d1e5e187833c8dd345bc67593308217025410e8589021509867549119078a447a074c0e904c106f66118bdb2322024a04ac21d0aa216242f0830911d202542668e550ba214a4200822f20fa169a04ac883037a148c47481bd0802144404a83090aa21af404385890bc21ba411d82690b4643ac1ab818b097e0ee421c8fc5018a430c45746e9844e10f610982510b4d06f64418589043a14a40e188e90aa2178456783b9045e023c374843d088a06f45648e3e887b023c37486bd097e1acc20080970612021c2ee860115923b1c01a8ad520fa1e5c21e8e3f037910f621e880295ab062c51c4ac998ce391a374c6e915923c42567c8e90aa20ee413b808f037a391c21e8803179d23a6184821d0aa21af42c485e10a1e14a456a8acf1caa101c266803105b213ec2e488e90272499c91082cf017e356a567c883159d201e6ff880718f52b3e2c4821d0aa2143c294822f159d3c4688b8c3717de312c20b8c5c9cfb14bc2284acf811e42245678373088a06f46338d6f1c7f09ec8d84c6795922eec6338b211bd71e7c2c785a696430df473e4ac98b5e3834419827b164106f625f8e0d0dd2230c723828b0dda1bbc3a686211592163c6f58dad037a136c2b28c1495932b246a7c45f17752b562c4850f043a14a411785512112176c1b98acf9a86169a564d0c126620c3c37291951a91230e81693610f4648449988ac9158e2b3c566841715a91ba678890bd1c8e230a10ec5890bc21ba430e830304360872432c86309a6219210ec5510dd218742c485e10606395410e801886b7187416c8281097e0d9415d8144843b1ba42c485e10a4e08720cec2c3028505860b083290256067210ec04f071a00cc64f83030d7a08742d382691a9e43ac0c5818705fa0bec140835b1e5d1c2e16c82b51c7e0584385421d809e0e348ec8c9f0c3a0c0c72a86bd0b4641f411d81870dfa030425f821d1c760d9428682b51106429210ec28105b20872374c5510dd140f681e90fca36f15fc5f651b5861e292a8d8cb1109b62bf28a7c03b00e142062c382229cfb453c187908e9acb3a1473e9080996f290c5b889dd196e30da4c4c4a1131235945d7506396be0c3c8d89063162146ce2538adaa3632cfc1878af2a35f4bdc8d4c0af015a0cc2676ce2f0b4d290e62e81fb16451ba602786e919da290a8cfc4bf029546068a48832a2a70a0c8c04e9d80ce02ec74e507da2a618d2521c589233e169a508ca11146e128450d49ef93de16444f84a13942629224fac9f51492290c7fa861b20f9467e374804f231b38bc97b4c3585b228e60948144946328e461a8a308dd3149c3745181850a00d27cecc191f3a305a8bfc25503cd454e8fb80eca29f23045955117976a44745db506d80be41b2461cc5d176e448446146e98bca1ba287ecad7062629ba278c44109e1))) (q (ReplayFast.packedGroup 6 0x4d4737818c8cef1b74713447b8cee042c184800b0b1211ec019852704c911ee33b810b0612002c23d4677a3b20c7c08585890bc20d6c33b4489891239c21adc2d905021334312830900460d9415a82f903060d6c03d827119d919de1c684010042006c0e285210433115c10c447b8b120e3401081c504cb0904121826904250866085800b0b120c2412182710482081418f82d90502263c31285e10bba168c23d870a83231e8c3a3845f03032cdc26b8b34821715440854111861e23a2085c1110216064424984f4822300640858111142627ac7e18c45103205ae2f492fa8223006418f810b0926064408890fb02d5044600c831f021608640b58389070a042c0058111022a0632088c49301123fa40c0802f022106062498181243e02b40cb807b0289086600c831f021606440058f0102d71aa45af410b8aa20c7c2f08589021627cc1328ff50dd219545b88a4913ba2c8c10c825b02d5099618f810b0bc216244f986771e160994478486583f64cc4708857284cb099430a8b6d16d22b5c5ab81fb0b220fd46414677863e042c2f0858913e6002c81a8c630f464d7433b8865214227c233bd0a11401155634685550ced1e3613d878c90cb4c1c13d88650f1927ce30e83031ca927b61d18c188217042c00c86e91fea27b46de8b2293db00647fa86e90ca927ae59185871187186c6de4819a6622c4a374c6190c362c2a085c5510032185418f810b11e227ac78582658c2a206430a8b1f16120fd4374410b80320c7c81a82650215206640c830f22de09ec461426584ca0c3c3c58a2b09ae06924f5cad7140636c4998498f8112022c8e546e98dd21604911872f0efa47ac2b8933116351ba64ec8b1f061e1ba2478c9f314062904522830f0bde1644474c63f1b6a1f12461c98f13b20c3c6c046d98b121b62432c14d020a0632401d1290c7a44ea3f7c08d10c91f0684d8f31042e42423c6c30f05cd099613289ec8d67461431e91608c6f18d49cd81928ba7030c2e9420b848a082a0c8c4cf0c6e0c7c26685511006230c0c886a98d66418c1878e350f8228d20c8c191061e465c7858af321821fbc584467b817e49aa31bc4cd0031174e0588274863f002c2c485e1060e0c7c2668e55032606542e988f127dd0c7e183800b0b12178418f84cf0c6a18dc2c484cf0ba515569248555042e1a2a2e9c5e1060e18d42e88e0911d2174c294463784de48f41a445d3860e064c0ca821d0f190c7e2e9800b063e18dc183858904de08fc0e1867a8c6f220c31b46798332487a31bc31f060e154431b834706161aa231bc2d10c6e19e419046cd805e1b3218fc3070016162400c826f1f0e08fc1a482f5031a041409f8883063a0c7c1908551229218143d18747056616ec230827915210c7e00583070b1209bc11f831d061607dc2e989eb0aa2149c72d8c47156209e418f49ef97f20fd460a49eb8bce318c3d187a10e8e465431f8551056616ec13c846115161644546498997320df45e848e98dae064c0ca8089043a03dc478805301da21961b18034902334e471a47d38f822b842528aee8f83128c8d9478f8802143c1b185288ba716240058307012a15442e98347061600643548bc70d671f4c3e08a1109ae26245e746a98f1e06463548a351026311c5888191146d1aa670686b30d5244122e9c8830ba51f4e51a8e351422311c5888191a2be310c61081fb04f606423e0c4a31a5a38d22e9c00b0ba6162418380950f1f38347fa865506432fbc1908c4a8ba70b442e9471b8ac6095c98146d9804200cc81545d38b12002c18380950ba618de31b81a50db118de31b86b39d6a204a31bc615220a18dc354c4d716122974619463789ae2c241898aa68ba716240058307012a006220bc11f001a1c62074c0e7023d025613782428017002c04a80e91f0e2b5211ec42904790c8662e8bb7082e30da18fd15f188630840c8c3f5195d03a60058307012a17842c48e09030e03a40c8861d1caa15440c584cf0d7a12fc81f8341063e07ac19b88831f423a3484d908b208218dc80a41918b120be41a485d904de037c14a852881d3025400585890bc238240c3903f0316133c183861d1caa1af49d591cb05f60c846a682890259025600583070d7a16242f08095099e18d40ef800b0bc216241838095099e18d48ff85d3099e05fc2938476812b002c183858902e202542a88191099a062c0c380e9009e0e3401986a90b1222bc14a40e98b12154435e85290a1e144435480e9233d1aa6137867d847619ee1a4844b849e084a074c4010d7a08440748341042217642d3856304ae0304168844a81d30d242d1835701d2353233ccff51c1a4602132c4d713d5069651a881281d304e44419091211620447d0901501d242aa0c8c589060e0cdc35e81710bc218d42e884070a52327c07683410d1a19f497f8265032219d4098867b01d619e427381a50d524a143c7815884cb327c07691d924cd025600583070d7a16242f08095099a3954293840704ca04fc27d409580160c1c35e85890bc202540c58635080e19e609f88830d6502562a8800b060e1af404a826f069219e47c382d11bb20cd236ed2110e8e4cc457a8b0b0f822baa36ccbd917423084588837d0db24cc233cc2571ba502562c4809484cb4eac0268307066e16242f086350d26101c345867900821c6c0e3821504de) (q (ReplayFast.packedGroup 6 0xbf24e0d2111bfd02de73689c0816b02d405b859e978705d40d1428f9fa20a3a5ddcd6726c12e862be90b6871316341c48cfc96e3037c9314b6d8792363a5b5c3c91c512da697985b90a352d7e06a80d31bc92d169e782669657177c2f1888294d717b452ed2fb1bfd106e595841b14d62cdc52e441b820a2cac22e862b0bc218b42ef8195011e2d142518c0b0b06106c8de84ef18bd2d165a28493159d106e2c1841b1bda147a5a2c5e10bbe2ff46018b378b060dc259ac5b905152cae2f085df0bc62f0c5de83710afa2f02591c5e1008e07340d981c90c5a18a435e86b7047d2c7e316862907ca1e6c35e823e963716141b84957892620142758d6c925317842ef892912ad2c4e1ee8c8a95af13fc0fc4ad581aa064a52ec5e114b92b4e2be904e959f18ac27a4a6b8bbe178c5e18109127522962f085e3114924a62f085e31252128c4a54a5d821224d2524c38b19151d6e2fb875a8437178c184821a93cf00844f3465b862617b42c9865b26c1164e0ec85929483016c5204a4581a6035c06d8e7e948301740308e64946f03540689056945700cc016802700420c0c8ac46438362190a509c4cd02d1025e0218096931f0c4c13e82e49313284c4c4898e942705e44c74a1196d62b4c1898a6a8d2f10bc34b4a0384a2084a1b5c5f703b20daa3ecc6170fb127d64fa817702e63c5a4facf0902f240224e0c9c11dd927ce011807a93d73bcc7c581751f2d27767c181751f1d27067c881751f09263e78a81731e0926260bb9006823f03ac08f495b81ca05a2478c1c10db514fe29f85dc82db05b433a4039807201c2474c5ed0bd629d245fc01f117d0b9e13e82e69183020c0408f02917f00c41c747bd81b21ef245ed06720d106e60dc824d03c922e661c8bdd0946313a45ac43306d20ed244ec3571ad214a2447cbed0962312214ec58b05390dee12a81ea86e30dec2d5837086f70dec30344ad899612b2444c30527dd21a62c58e08900f17cc4034823898a405a40cc58318a50c5e02d83168ff3152c4c847d3885a38e23dbc421090238e2385c42706aa0eaa29cc4eb0fd10aa629c870b05511d3e9a08d9b19b5074606881d100761922385c4870c991ba621082188dbb019403181488db3041480946a980b2218a33cc1091b8919de267811512b5164e13e82a489ab02f444e84db09ae223a260c481211512364548feb23bd11ee033806508af17642e582ca887b186c13d864c817b02f445f80590abe21a21b5c27d061a0a921adc57d0ed6337205ec05910d2157445a835b117213fc2f480bc86b701642ac88688643208c29442ef85de222424a88be863f15f445e42f98196164a159c6150dd1087630e821c855717f416a8dd4846f017c722421980ba4a8a0e7c05d1fad064e1e7803d00e106463fc83c92386504c00a80050555060e4f9801882c347a461686310b4d044e3d690a8821b12c4246410b84923c8207cc1290595025e06e92f68053115490f400b8016042c1848029099e3c02014c55102160c240058589012e08fc12181b30226162401485e113e60974190409782160c2400585890bc2064404b80f902c2043435b810b061216240c140f98b12178457b80f8812f13340148321032212fc04b41918a4e042c184800b0b1217840c98af70321064e0c985890216002c18485210db209920dec9f516e1064e08581cf0b12002c1848241040e13348ec80291d8e0c7c2f08521097e220c852835b0431060e2f084bf110608da014c10b0612002c2c485e10052060c0de810d9caa13540c98637021a19e4060822ba60203b20dec00b02160c2401481830322070c2c485e1097e220c089823f0d6e08da089cd3f0225064607c85890482022c2f085210db24e0c31a41838052042c0b0c5891e7100a60858309042a002c2c48171099a00a40b084bf11063d7485281c302261adc75987a70a4e35120b1c5110db1058601484cd001605840e784bf11063d748a3840d2271058601484cd097e220c29390a480531334014816126c21e8c908816326621f4a0b1c31f099a00a4005810b061211ec07c81610b124d843d1874703860b6425f81130d6e2eec874810508c216ec1594161978e19da089c43d047d03e62c48241048614a41348511042500a623d84cd001638340148bc7097e12247ce874f10660dbc0de80f909a6262207ccf69081e45c2014c10b06120c7c16c8281131e11ec266800b0b1217840c880f90052143c29484bf11063a6c1b781610f461b743a384450b9a0dac089823f02c604142308bba82c7133474d87a30e8e353c6b5836f02c6060c0c68281099a0bd416781350f6e08ac19c89c1209607bc740422b8f163afc86d915d086239f20c1cbbb09ae136c1be8b8082c7446c7a9840d2245044e2d1843907e503e60c885e702160c7c16c828108f61334312800b0b12178408984bf0306148c2ee845701f2058c0c6418385020c2415d82b505f2060c0b1814500c61aa2089c281061209041218529022635ac12c85cb00ca3abc6ba419182160c7c16c847b099a0c2400585890bc22d7c4228c6309821aa4287852906de1b742228191118208aa36ec625050217741b982b5077610dc83c82f68d530c24140898f2162044a260c163021a0632089c3090502263c1208529040e35ac2eb85cb022600d40b1810d0981044e140811300ae) (ReplayFast.packedGroup 6 0x9c4137800105260b64641804b008a01ec08c813d077e05c44008dfd01b213bc3de86b10e86253c2218df3083e040a025c26f0bbe000414982d919de08540258cbd024e320c6fe82f90ce21ab40bc803f0bbe0b642f181b70f7a139c40084bf07d21e9a025c26f0bbe000414982d90f5d00060938215010e19b464a8c6901b20004632862301ce31841138c7d084615aa000c087024e19b46348c95004a012c000858b0c5a090403b85590c85012e06c85e3009605fc0b88c6d0e124aa435584ed034519b603b83ed0c8718ac2ef85e301ef13dc25f408780ee049c09b82c080ef18ac27d8643010e00047008b2b00ee03dc6c14087810e0522321c001024e17842ef826f05b20adc33681450c8631d2336c13b0bbe09bc00082d9056e08543368c35045e3672336c13b04de177c16c82b70c56177c2f184fb110601dc07b83e51a7103de2f085688003049c10a800118f203dc6dd8da5027604d46738d130836188c2408cb51b5e0f9435e40f782823692000c127000203dc04382c182723212043c06504de049c641812b010e10742ef85e3042a32645678883077e325406c84ef0886321439d81310cda319417c8c61045e31d207bc001025e04d4677800104de04bc09b8acf026a049c1348e010c5618b412c82151b064d4c1128195197a3704065817905f200fc16089290cde4c8c38686831f99000610a869d1626000407b81411a36188c09e814119dd03de0a08cbc80032c4c493869d004a09bc10a8b1f00022db407b8cc71a4a188c67c40f781b2253c39e873b255219b407b81238902048a000c5e30276011408c8171197a346c6f98dfd09de00040db4b1f8b7e171c4008c3502760b2a589c9270d3a049c2df85c704de08546418c69191e318416580cb0c46319409f8c990902048c3488743192a253e21084ef078e110a493c69d024e18ac2ef85e3042a2c7c4938c6918c2188c632813f193213ec64a84131626220a493c69d163e04ec0a08215186a18ac31681950bbe178c27d8b6d09de317c6538cd902f2106c4938499129d317e62f8ca1074a104c67a4c5f84e208543118cb107ca1aea61accd51a5e188c6814b6d99a233fc3118d2a963f049c2df85c704e209bc10a82cb190632f468d862319de011403d83df1bfa1e9e2098df08d3b08bc11381270b461a743d787a718e91ebe1178d828f4f0e943d38043163d1e9e2f085c30b7e177c2a785610f4e2db41f68d390f5d2db66348c7d192a319404180d9084a2dae07382188f5f017c6e88e291c6e020c3d7842101b2492a3d3c13b027e0fba34ec5a3045e089c0938c9d00861af458f83ed1c7a360c09d8d388ad7020c10c43f396d638da1c9c4352875056621184e905bd012e0258118824f09a4137812701a203246a993531959049e0938159077e0e4c1178d8b1b3222945b64393877e31ec70d83c918cd056609385e10bc609a413781591b32386c9a9822500aa15ac1c94159824e00942f1821502b20fcc34e8d6319861e9c0b881790b7a33d234ec2250ad617842f1846f80aa0e4a1f9c5e31aa6362c65887a702e205e4671834380a604620acc1270bc2178c1178d8b009e05641b1839282b3049c1178d8b009e354c01285e10bc6364c1a18071000a00ec671811902fe05c469b838b07e61a74262815887e7107c3a1846f07ce36721a1c41f0bc2178c334874308de36741f3838a824f09a4137803d024e0d0c1178d99079e01c4334822f07e636621a1c26f04d2049c01e834319a20f3c03885958cd20fce3a187b28687009410a8343079e0f1471291d1081a38b21a1c343082636621a1c5e30f4e05c40bc85bd082633fa093cd531ada4d4c2098cac81ef336417c8ca6810f178431682710b160fcc6c680871b2100962f085df04de1a04645802501ea03dc09382d90526343c69b8709238619946cc85e10bc6165462f41278bc21a046c14103a3a237da012c5df186a18ac2f184f7097e09a401780250b8e17140938103033216fc13785df191601ac0a182d9059e15640f34025986a178434080250272360a012c0e50bc21a046458c35004a00ac1f98cfd0062007c6cc8ce31a1e00ec69f83bf07c201c41a18d8e9a7f10742f085df0bc60e446c583cf032619a43a1926d097d33f606a80d11ad930d661a85e10d023672400c5df100130d6645826f18690b7e06a82de986b01ac24985e10d02177c61a8d8299171784340801f004a00ac017827104d209bc645807b0b461e6c2ac83ed03ce33f41f9841d1b06178434080e50bbe0b6409d8135052634e471b8e291a5e38f46dd8d710a5e036445382189a7334e468784811b1d34e620d8ce299fb178434085bf0b8e177c2e281271b060b6409d82cf0332040a65bcd251c5233e4657c47f083532a621b83b4993f12645c24c8b8bc21a0463a4c838bbe0b6464242419ad635a4120456b8066008c2b548a5809e229263dc5e10bc60e2a633ccc31c2a47442048e1898bf03540c98d8a98bb34640e78c53802a0eaa627c2fd03320bda080c10102cd312e18891b498872a4457a830d16812bfe57f8a9d061a2d32285c5f10a1530b616a82c4983303845fcc04900f52fbe010803307212f66266864e93d7111c24c8460907f04248fa408983f60234043808b011202447a38f0307ea054c41f4299853227aa19fc19f067d2f1e04580890502)))) (q (q (ReplayFast.packedGroup 6 0x120c2b391a698f310742978926959f31e4017836f04250eb620e83ad0f260f1c5678e4098f303ec76d8081083a32bc770805f2426494c072802f1dde331c0ae47b581f63b6c07e80e5005e0c2c3da8cdf24a633dc21a8c7899ef1ed407f80fd194a328429d8cf699f7109c67cd43b1ddd33de2cf87b498f33bbc0ae82e118f1339e6548eec99bf03ec76d8081195e3b8402f8cd9163a484a3dac7b519b332747784c7999b23b8a215c42f085631e23dacef501f63b6c1858caf1dc2017c07e802f19b23b8c0d58cdf0f6a08543668ede99bf02049728671274d33661098e3b041932be4c48cae998f0b6c1094caf805e0792568c3c915a2390264ac05b0846327496b931903251e6e01988b507723bbc1ee8d3283c706a4010852b192a0a4c0f18ee10f360784720928b0cbe3bc464e81931dd63b7c29383dd13cd32560178123025919c62128ef0802b017464e8c95195e197c98c871d252e0474006801516563bd40798eed08421e4c5b6852b0ce132be64e8ca51942064c775836500e20efc1e48eed0a960ee264ac05d193a000c0048005023a3b7c34892a91ad21c9c29587931dda153477a8b2b884a4b5a4adceed077e0fb47798c950f6519261df87b289cb14ac66c43b188fe017c0428423193a048c2728d591a3205c44ad8eda86d303440384319885e020c1b483190a5e3b846b48ede8633020c2178061193a19fc39387190cbe0f2418c436980c2327433f87270e32197c1e4852b06330c643c941cf839e0eaa0cdc36906c232ba091c1231c82066c1df8ef1015a3b9c0a08ef317f20f34775412383363bc40918eed01820f4c1e78cc71de50d761f186c683373bc40cd81231655066e7788c9d03360d7472086491dba0ec4770805f18cd19267788c9d02463bb41d88ee1018202140408eef1db60da40cb81991db23ba463e847f238e0f8c779435d9de232741d88ee119be0204001800d1db6065c0cc8ed91dd219241ae4cdf9de232740918eed07623b8402f80c125ae4c640c98eeb0f770d843dd4c9d81b23b720cdc52b02463bb40cd8e41193a0f7c77581231dda336645a8076993b048c77680c107751a0e6998eee833714ac0918eed0182066c4c88eea83373bc41d88ee100be00f40c986830cbe076494b87190102003476d811d032e3b62091cef107623b8402f81231db2065c76d8edd010203640cd8e410792319a0cdc1231db2066c09b8c9c996b0f043674c9d9de23b742768ef309f20f1c23e8b8283373bc40918ed9032e3b6c04083b11dc2017c76e80d9077e319a091c48b1de23b7421080d9032239043868edd1de2036464e83b11dc2048c0cd8cb499ab15047204429885a10a47764cd182823bca214c43108523bd47778369087d331e35c8eea8d070ec4770805f2526020476d819703321a0a0e0c1c10425330e32f80748d071a0c7744cb585363ba262fc0d71db9066e0cd81991db2347c11647b78a96079a1d8c3b11db2150465a43b18f6e0ec465a47b7817e07ac2a580bf03d6151477680bf03ca00840568cb500f606e477180831dea10bc1df8edd07da3bcc778848101b231721d8c7b70a8a152c77a8eed05263b7477880d907611ede05680bf03ce07ac0108033052601ec1f6836d18be3bcc7758eed1de2048c8e287b6997b356c76f4cb59dba32d476f43b1885e122c0e78b050106004477183b10a5635aa65ace4101a202fc0d88e331ab63bb429585451dea10bc2288d0d1dd532be7758eef080a3bc2656c29303c9087e3dc8719000e087a653c19b025932764a787430d213256210873d25a611f471c4c8b8a56093477182551dea01746af875f190718f42ce4c7d80ba0a6c09092d726164c8c00981e082430034007812082a30ce438c86a72696054414982b70ade4fac76c82db1db6086409380e5186931e677788b51dd931b62458a5698cf108c8d64c6185ea221220bc73d0e724aa420b4c5f87ca152c68383b6989f018c07080c485bf2c7402d80c71de61c6400182de986b05c40b34b6d81064b5a595c41f084a3bb47778ef50a8622d258fc1391dcd2c762118ef0962f168c77a4b138e721eca568c3c70e192b3e09b8ef294af04b476c4a11a38e02c403d478981b6110a337c3af1dc2036c3c492d30ebe10bc030866f0a5635ac6af8ee293130adc773466f879219bc3c94929848a09d41128ede85630ac4773435386aa0d4c7768eeb07be2fe2493c0832065200614987af9dc61e9e67d8eda8e773bc41d7c52f085e036c34b8e411dce05047798edd129e0f1c39e92d308fa0eba386cef30db70504773469781b607bc1e486968453017c3dc9241035206ac76f82151dc608a467b86db05e241920adc003001e056a34ec6c71ddd1a0ea0f8ed88cdf004406d842100c219fc3a1866e8ce335ac771466f8f663b72336c135027239041e58ef28a8304d4773453b8a8214ea321c6431d8a0f248b9464387820f1476a46239312373a2b5ca11163a0c3455f424195722d9c1868b16844f089c534831315a1089e188830f14a906f65088311061e295a0dbd03d037906866cc8d8b082632c2093c0d10341040e1808c4e810f34cc7df407780ee3f2c2068ef080ef104c012c4051ddd0006093800118e200940008077028204d466f8d71195e342a03bc0011ab9012e69c8d9c804b000409d8d5c8003049c01285df0bc6) (q (ReplayFast.packedGroup 6 0x574770824701ff152c07f415d9de23b940aa8069024608a40ae8425083e3bd4777824b011a03120aecee5162e3b940ae81bb1dc63bc464e81271c82016c04192d7264618ec149822902aa01a404e812304063bbc04680c5049207f477442039dca05740dd8ee31de232740938e4100b6080a114c1bb1dc6049c7208ef1193a3b940aa815d00b6107421984371dde3bd4101c56d0106370a0ddcedf1de23b940aa8069024636340e584330d0505560dd8eef1dda3bc40ae812702aa39020fec29b14ad076e5b693230c7506ee0dd8123011a3bb476f81db04de17048f441db8b463bd4778812703b639020ddceed024e39040dd85a31dea3bc40edc31912523b8a0ddc26f02ba168c77a8ef10ba6049c72083c9083a3b9c1a08edd1dd21ecc31e93cb0e81057677885a31dea0574770852f1dda14ac0dd8cbf1dde10149178eea83770f742728eea83370f747758127192a39020aecef10a5635ac77185a31dea05747768127063239020aec24701fe3bc20a8c1bb03cd049e0938ef502a23bb41f2819b087d05462a08ed91de23274386812188420f1c240812100223172093cef1193a3b742a08ed900ba10940938eed0db63bcc4a78481082d04861e38120824f3b9c0a88ee107ca1a740938ee51de2150476c8edd076233420a8c3e50a96341c1dd41279dce049c1d28eeb1de23b741f2895a824f0e9477585411db20504779847f1de23bcc1e68edd09de13e45c141218902073a039ceed1dc23b7c0308c9d083a02c404e8123075e3bd421a8eef010a0d54568934b0e324b5c927865f25a60eac636847d05263bcc03982971c8103fe3cd87b681f7327412682551dc63bd40418b2a802b3b9c07d8ee5002a3bc207dc08301a20a4c02d81231dce3b7c0a881b101f6048407f807082431074033809d006e00f477587ef0ff23bbc2138eec81f70ce432f80fb0e0a0b6c2b740ff877e10a207dc09d0246197c33287050d5a4fac0938c351db50396773801585260adc15c82ad002a3b62051c1ef18be4c6403a409d80620574776809d083a33ea04ec02f01463b8407d8253195a028c77080fb013a3b640ae8eed0916076c76d80e519b24c2c0418c611dc503ee66c8ee902ba3bb4072809d1db203ec245930b04523bd431e889e81f7028c77080fb1dca317c149809d1db200bc0f48c8b03c9028e1018ee502ba3bb41198ef50a5e03fc04e8ed90916076c76d812303fa020c05181211dc631f41498ee91dce0d0417a832a81ff0574776809d1db2039412282491dc63ba414d80ff140907f666c81fc8467027476c815d1dda122c0728cd91a3208a6018808507263bba101c09d1db20574776848b01ca317c76e82291dea346401780831dc6080c501422982ba1cec776420383b63b6c0ae8eed013a3b6407282db05ea3ba414d8a05063615ba0fec09d1db20574776848b01ca34620edc09d1db202040ae8eed19b23bc421089fa82bb027476c815d05c23b84773829b1dd2080c72081fd03b614ac149812305fa08a41198ee48453317c0fe81db0a56080c72081ef124e3b8c04e8ed902ba0a6c774829304520d4c04083370f4d0d4e62f822904ce003c80d86de85fb09241278ee51dc6317c0f7892685c3152c0ed420387ca00c400f8a1083fb076c77884250a863bd20edc031076a027476c80e5083a10cc7778ef1010a327468c8ef1193a027476c805d083a10cc77780850e32197c018847f07723bcc1ed83e31dd6064c720415d82ba027476c841d1de2327407284331dde021410c415d8062471c0ae86910e863b743248ef080e701cc00381da82bb027476c80e5023903fe92f863a81f7091c0178cac813b00c404e8ef501f6339c0ae809d1dea092c77282551dc203fc12b8ee918be3b9c09a8e410cda01d41ce8edc81ff07bc66a40fb813a3bd407f80fd194a328429d409d82ba03ec76d808101fe03f46528ca1013a3b9412381fd04060b8429e8eec85c33b8402f842f19b24e9a101c1fd02ba027477282471dc2017c07d8edb010210ac9d385411c82034476e41fd81f63b6c0ae809d1dca092477482451dc60b841238ee10356030c01892e5040615b467c409d813a3b8401780fd01fe32946508ee7056e07a42a4853e813b0574057801f013a07bc39d8e410f323bb204ec67100be317c0ae80fb1db6020407f80fd00624d2c371924f013a3ba43ef8edc813b030c1278ee3035602747768ca519420bf20aec0ff01fa00c46528ca102ba07f477682fd8a7a0ed2136ceef0a5622d20fec02b024605746578ee1006207f477a852f0e763b946278e411de2055467c41fd82ba03fc07e8ca5194214ec2cf415d8f6a3ba46578ee100be03ec76d808101fa039465180b1083a33645678ee304da3bb417e8ef5086a3bc477784c515a20d5490992d70cfe494c96981fd02ba0eb438583fd05c614b4298856685fb1cec7728ee7074e0d0417e827484db1ee46578ee119b22b3c77181ab083a02c43da8ee900be03ec76d808101ca10cc21b8eef1dea13142b6867f04da07f416d87b106a639040f78ee7074e3b923dcccd9159e3b8c07d8edb0f723bb421984371dde3bd4262856d13891ee67788caf1dc233645678ee30356107402f80fb1db602040728ca318f23bd421a8eef098a2b441aa921325ae19fc3dc925325a607f4296853102ba1c2c1fe82e30acf) (ReplayFast.packedGroup 6 0x14ca2aac30f0a910cc62bf892c811f023c40a410b82160cc22a5c2570661152619e8afb26c108e60f38d6b048e08e22a0c583046514fe01880230231047e08f86aa8a7b180c16c453b921a042457a420180aa149c100411fa552047a29cd1d9068514c618682e68a5b1764131451d8aca07fa039c38100e51416769878c89cb242c0848af0848305cc3cb4227844e090220ac40b082210547b841c18b9e171c2ea85db038103f607e8ca6822f2a9c6198ba11851043e0878117006912be2c18c8c83b700f40ed412181b20482244c0d9129d0b7e26582de873b170c1ce4465884232d221fd23d0aa910d60698a36885f032401c429d84de0a72215c47d0fa5105e3018416812b162c04a442980fe23020cbc197248d09962c58264884f17ac86f442581ae141220fc5850441105e2f38488812b0c1404a43fd8afa36ca1f1cb811732136c5c743db81962f0a1d8c04f06c60e3a1d7c1991a4d0eb62e6865080eb01d432183cb078e0f0c761407580ea0eb41e883cd1d950eb68b483d31d8101d603a916a874f18e489f439d8b9617642e8818e84a7094c0f5437b87060dea1c9c37507a90dee6a8860a86a71cac1ea434f8b16086a195c6f505490c6e2fc83a309fe076429b43198bee164a18bc30b11110bf616b8f86843f162c137821f01290b9627f8df885c30c1c9a342df895e11ca16ec5e11e3d0ae627f8583237637e215bc5e319950ac63bb876b1bf101d603a917a81170c1404542af80fe016c0648fb2855b02448cd8222852f161c3b3426d8dde21c2131c2c90596094c0a84255a4020a92126c6bf03e5092e30d827d27f909163bc875a84671cc4310876f0dde2cd428c4229893a39aa0c6cbb7174612745c64029899e06540c683030051087e0e481cd0b164eba10bc2d10669080e22385eb18dd0646210819083fb15f451341e58a8a0dea0f1c2172119077618683131665076e1e8853926360da20e5c05b04c506ee1c1851c835f15cc6ca82e483371bf42b182f68327160c2bf8c54831f06bc1dc415d949e298a0adc5870b0628a20aac587145d03ee07d8290824f162c0c741238d1e146208ec61b106503fe2d891a081f7371c28d40e597ea136c60e40e385fe0d1a04ec5cd0bb60b22045c26f068901d632183cf1d9901ce0848e9508c900de23f82a6804b07ec4c74015862245ba009c307069100260cc818c800f036416e4005963a004c0028ee1056248ac76f4005800a005406380091dca009419b8b45000a005406381271c8201bc0018006804b00140098037000f00247728005004a3b6400a80c70162049c720805b0e324b5c949906d0cbe4c8c003807503ba0efc1d1852b07763bb201bc0251db2005406381271c82020c0408ee31db60d3c92d4009800a004c0128ed9002a031c0938e4124b63b9c14983410012020c04087ae8013005477880c70162049c720805b0e324a4c32f803d00ea00dc0458eea800b004c0128ed9002a031c05881271c82016c0f78ee51dbe3b9c1a08ef100e61c6496b865f25a6064c04e8eeb0012001410c81d90f261eec7764073810602044008072813b005406380b1024e39040c980711dd60f4c045c3c91de61ae47764013804a3b6400a80c70162049c720805b1dd2022c7728ef101c63b8414d80131dbd022e04581271c8203940f7809d1dbe06c477040e5802a031c0938e41004a3b6477480e3283e3b82071c08b1dbe06c400a80a9815e079204ec015015e049c72081ef03ca3b82045c08b1dc23bc4093801501c6049c0728e4081170a4c0128ed91dd2005406380b1024e390402d941f03de3b7c7728ef1002701cc38c92d70432197c99180050026064c03881e11dd60f2429589911dd901ce00a8ef1004a3b6406381271c82020c0068ee3023a072c8e18eeb0cca064a01bc3d300e9009601280371dda0274091812d163a0a4c0398ee1011614bc58b408b802a031c0938e411dbe016c2288eeb0396076c7714073813a048c4c4812c806f2c7c7788037004b00947724037824e390477983d3013a048c0968015018e02c405580a9194a328476e814b09de0aec15782df0cb206bc32f81e3006a00dc0384025824e005412c80e2802b3bc458e80251dda055400a8ee1024e39040f78c5f00e63bac01e83cf062e056c042826c80e72c740128eed02aa005477081271c8207bc62f805b06c201cc96b80851dde022c295815b01470efc363408b804a3bb40428eef08662642039c0251dda022c8e3808b004a3bb42198eef010a0ee429580728117049c7208155002a3b841df80a280e72c740aa80151dc2049c72081ef18be016c10f40259de20e5c0aa80151dc2049c72081ef18be048c34b80730792108477a80fb1dc6022c12880c50f9a009207dc0151dc2020c21081271c820f240aa81ef18be009602d8719198500560aa81271c8203fc12a82531dea3ba47788425002a3bb4337815d0a56320a00ac0151de203fc06187f90a963bac65f8024802b03fc1268ee31de2020c0cd8eed03763bac0938e4101fe093477182531dd23b7c778835101f6005433340fb824e390402d852b0f264b4c07d41bb9dbe06c4686415d82ba199c76f415d824e390407f824d1dc6094c7748015802a3b7207fcef102aa049c72080ff1dda108465e852b0a8a3bd476f8ee70cde4a242ce863d1dd1055677281551de2))) (q (ReplayFast.packedGroup 6 0x137c5e645ab8b160ada02cc65500b2462a114c229093e12945e245178e5e4e243b685ab0bd617b428b8a9481eb052407a8ca68f6323d424c88f68ef318543bc40f5829603d40a447afa0c23c54209905a8e7736ac4f58bfa8e0b1cec25190ba8ad715fc61d4515860a162c382829c82cb0c04018801f0cb214541028165018906f60de856a8f4f41cc75040e581ca135c5ff479b8e0a08ea36dc5870afe283a1acc3590db5055e2d981568f331b9437891de8b6716cc22f479794f6129454447938c36185c4f845d39ad6174a028c04d00a206523c8c5870afe28023bec4cd23cd1de630b89da8ba7079c123823a895b174c256410d89aa006c08647598eb2117a3b0c57f179904ae168832502560b123acc5bb0892111c2b489308e832bb424e8aee8e772f6c24e8bc48e632fb4395d01f12c11c860cf84f08a9706642a5470592e608fa36ec4d318891b462bf83f520f505461838f00813b02740a844e18182167a21fd083173d087e182821e8137026c21f44ad934e12744d54327864e0ca406242ad85020c74728903e850b161c15640e3863a038a07cc28501f10bbe9988ceb2729063619280c4823b111c0848da0806f1b74013c73b023a00dc6db802715c100de4fc8036823b4dcc57187cb15cd00de39d82ef031a04742b287050e5609f418985ed095a1cc4379803716e512b663b92110cf107fe2c18620823b1cec177818d0e821d6408e86970bda1c8208ecc630f464d744c7879102a609f43d086f10bda0c4c152878b0862139c3bc85ed00ca2dd408e8945095a15f40ff84e10ec21b423bcd2110cf22de23acc18d05de1cec3a08c630f46484433c8ada8e8317b448a847b12311cee1778bab0bda01947f347318b063622395cc9f16f108a61148b7e8e43160c08e470595c640dc57346979736136c5c242ef950636dc525418d8d2e0bbc0c687050e1b0f8c26b84df17051c1638382ee831b1c1c0c68f2285df1c146db869715c62b6c2c182ef0bda0194419470597562dfc2c1870517191a5e5418a7b0d2e1c1c2c18a7314ea1c1603289028d2f29e426d8a748acb1a5c48a41dd8aca297c2b281dd158d15962b2830d18962a0a374ce4f059d1b8e5d08bac8dbf113423046dd9752160c57480651b7913062c184c08db7161c506417b82f6132218fc7690efa0c7a354c6a90daf1b5c20484051ea91b5e89a84131eb11aa67ad9145081a44da29ec53d05951a76505849d14111a5e48f8499122d1a3e2f593888ce3037c04f410f8d12096c40e401b8036043a1d7c01b075d196600d915882c3006c0b0453d8036454a143c01b050d145600d913c818b006c0624035803600d226ac01b231d13062bf8ba6895f42bc04f44ad8bd6111c41986050f461d1c125851523b5055e0ab8d7288f712bc907446189fe09e486493568807128c42a43598b0a15f450742ef89322b72146c305069908a624c8b8c817b2df41c18ba881730c5473a8f8c80cb185c3ac4027893a2b7200dc01b004e0b5c01380b909a9018e1e290e080b316a42d98c6e804f009c76380630806009c23d801b00b2218c73587a32422019436e8f7b1f3604141ac934110560c741468279103d019673587a32422016400d82d11bfe207a031c403004e019403180bd095a0bbc25f822911261e8c2238747242a1182256c0270d51100e4fc84d487570424688421ba07213b485141c7878a41d205dc4470e4102e625d86dc815710841d540698b1a086a033c5830a31006e00d802789aa12b4338401b8172019c16a80590036009c2a8886b1e5621ba013c58b00b23b1c36b886d0ac242a43d1921105224cc4415830100163e0415b84d4803702e402c806705aa3b1c32c880b163621ac05580bb04ea009c00d81c70ffa096c0328fdf00c63a0c03490950fa20a4c2a8886d21521e8c90882912132355407386e880cf100c02c853d10ea207c02c801b004e218c73380b90c1e01643fe806900ce01942ab886d03b242142608fdc8d0713fc07d46718972157450a4403880602e229ec53d017302e436e84b909a902e67bd810501723b1c03280630ce2224c0a4849310f119c632c8671017a3dec02c806900ca04543ed8863033e3f4c245905c8ce3019403184b1029119be2588cc488f711ec252849f10f511ee431849910c102e6033806501720eb423d8e5f1d3902e632c80bb0172157c199866f0aae19c418888768ce30164033886d19c21ff2337c55f202117ee2fd86108cdb0c44670465990ba19643d1876b108a135425c884500d2018c1f7855d0ab20dd4427851b10a51966422855f26c2216a127c5e90bda26020e0c24f038119467d7828d0b6a16ec64b4649808a01ea0bbc64902ee05d47ca4649800a05cc78e4643927e24cc26f8950819b03347ad80db1e95033606680cf221d15a664981091b3d073e023856900f602bc6ad81b12819004662e8011039d18ee03f80851e1918e618082f68bb7020c03f80851e8d15a62ae85688ba7126425189b68b9f011c0e64569808e15a22e0c2d50bfa377a0ffc1ab03fd04060cc82f30201146e27f851a8b63135c2698b8c8b3b0bfc17b40a9815201ea2c9c08300fe3d122b9c0d101923c622b7d37d03e9048e2c2825b024515b61848531928e24ec26f896284ab095419e436b8a6235f41b54567828a01ec07091268acb312c57545638b72) (q (ReplayFast.packedGroup 6 0x58c0f48e350aa22fa45f681d917a239341fa9086812315440a282972306181c3d086f103fa02442bf831681230a5c0a28d2d072615448c18223012224b449588f703b2140c37593770ef615740f9853707962452111c63b136102462ae8145052e0e4c6968551028a058c0f481fd0c0616c45038dff01221bac0928a471c9a088c1fa82590f850c5e2bc831722e90e4e2a88145052e460c85f43498afe29fa14bc3490932129414b855d14e90d2614b85510692157443c810906fa23ca1a4c3490f4618142d785e90ad223f21a4d2110e8e3a2c22f42a78afe23b2114ce3504510a5e0a28f230c06129414b855d0ac90a5e2f68fe4849f042470e41458aba0a5c0fe830513f2025413786bd049e0d241859189092617b413c86070f421bc4153811b0db20512127c1fd052e093c137830513f2182c3d18349072613c47b2851689e33d9455743938c161e84378830b22ea07642a880e4849f0e4c127897b09a625e2127c551049e29721c9c9f912fa17b430387a31eca273214bc9f9052e15441c984a70db6240a1c9c551052e27e451a8902852f242c14b860b0f463d944f1429792160a5c3f68106852f242c1c9829713f228d436d85510d0a17b430287a324223714338844109e215fc51f88ed03b205e479e490b8b0e21521c9c551049e18143d183931eca25c21c9c9f90b0e1de4485429793f2154414b890307251f0e79690871a0a1f0a481c69d0b5217a4481469d8c0e1e8c908828b0b6a4e221c9c855052f27e414b85870d3a27e42538a34852f1b6c2c3857f13c6182c14b87a90e5207f42c389170afe1e8437885510bda404c0828a3f03b245d4185834914460e4c190491793f228d214bc551049e0a5c3bc9388852f154412786070f460a5c2bf8970852f187c14b490b8caa041c4be84a712ed240e0838aad094e29f20eec62307fe050a0dec15d03ba0e8c0de48ff80ca195247bcdff11e916ce2d987668dd31ba471d48f1874a33b45fc409f813e38bc25748e99066161c69680930afe28b2473c6db094a34b2472c5e70c2a1cdc9c448e38b06161c4b6487790ee224a466cb21145d21de79588769183239447384c311c50c7e18f8fcc8207040c0b4449596222bcc24a8afc903315fc40c487b90f6248c226892491273a7c5f0487b8892111c4984877982a311c24a8bea90eb12b44e789bd092a26ca427c96b12d2134c4b3481582a60daa130c261109e2052436c9ed176d0dce1dd8372817b21b405e436593ea277400242a186ca0a82439c58310e51d0627f853489471d0424c84a315f121ce2c38a3c90df39e40e3d001079e071a106c0bf041a21ba438cbb307ea2e5a437c2f70332472a0f6c0c303d9218e24b892e8c7f030c77c45f389fe14cc66b851886e717342e5837282bb057457f432b8be618fc19587c682bb05741898a4f15950396072886290db0dfc1be8be090d7310c826830f06222932433c6c9106503960728c3109a6304a431c0e51889097612e8d6e90c31624294485d9fe644bc14d90d490b70244840480190022762406c85b101a0f141e7915a90b7455475b83c922a1211605b8e43078a27d4002884502ea3e0a429cf791f7e0f147e3484f879e0f2488a40879cae397203bc077010e3ef2422cf8f078a3e4241fc031072120b698f8686905716242888528901b3ae41e08ebc9017202c40647dd8fba3a3a34dca190d3620aa32ec65d1ad20d12415ce691cc9207e26591c8903b008c1dc480da282415475947dda1a20f2486a46fb8df6348c1a4470da1163a340f7909a811321cc416880d0fba0224433426787a20f2c899406f81a607bc13393cf00dd16c66798c1517d6125c5d9406380c616c207ac0f5068d082611282088b63207474b43e38e1a0f8c2d88ba2903b3a441e08e9280c7018c1e783c921b9018e03190e4902b3a8c1e08ea4834f03440d3469b879e0f147fd46958d361a4c1e086948f63302c61484df18ad0e9e1d387b11f563ac2405c80b1d620f1c756480b87964062400c3f5138d1fe62f88d308f633d3c1e08eaa8f1b030c9814579951a26c40ec8be483fb1ec42bc857b14d607f453687f911fe2b0c9b087a324224d743d687170482296430e87fd0b0e278c18082b7151a407c252855d14fd09063c6824126811ff653581fd0ffa2ada28bc517153113c625384f123c2464a3fec5830af307f4535857922264e223fcc1fd14d61ec45618a990e0e2a3424c8c630f461d1c2618bd914fd1ec60fe8a6b15322abc28bc4d3154907f60fe86170afe145a3cbc7fd0f41145e9c48551229107f653587f90a2e15fc30b81fd208a4e242f585af0f6220fc54241fd97b215fc30b93890caa1e5c2f588e903fa2a1228bc7f9096215fc26586171c3a041428b84788ffb140c21e451786ea145a3fcca6b0afe185c39787a50c0e19548a485592311118e2db84628fdf180c31247df893211ea3edc5810ca91f4e28185910eb51f465ec800a8f9b2f8c24c8c0c864318cc318832082cb185c0b2463b8bda429a312c55d0015055e2c3837d02ad05962c08766805700ac0b240278c06009a07fc5a901fd0646068819085e3020431d41c185e2070207ec2bf01f9010e3138625008601140ca47cb8c2e23323ddc05b252506ee2c181ba8397034c0e540ff8c3e03fa3dcc0d70e311ede92488f08cb3449432c47b59782) (ReplayFast.packedGroup 6 0x5360a68b1484832cdc044805716c505363d187ad24224d7438b8240811f067c2aa8b150502067c18085e726c215246a587a3061609643508e3b04860534047429782120a42136c08903f9099670e85a90b6a4daa131c6170da1093e06c8c66840709bc28a41bb894a407a044c08904c6015c0dd819306e106ee3ca8c3f03260992044cb370111027e4da89db021213640dd826d0ee50226131808900ae275410187070112098c02b89d50406064c5f1809f17b22eaa101c0570326256412785e3099621a4101424f8f2a093c5f142658ffe3032131c08904de162c444830b1bd5080e182858b04de0a7404a82b7110a11ac416868c81ff0c1413792708113015c04480ff10e60dc207fcfed011303fc02b820310e6098c132885509260222132cbe305a236146c18265080630fa132c30724e216943be426380ae080c4398263187e215424e8c0c84c7015c10189f912b22f8c3e6901e820f371c7c940ff8406098c02b8b1b01fe21cc08389e484c7080c02b8a6b1571080e02b88e482c30e0c28f409f894a0df410140578aa2157404f80568123186430b8f0f234901662bf805880af099402b855d082e058430a909700b33b3c21f40578aba015c20b86050f561d94048805904c638349c4857f08222dbc4b08d351891098e20b86050f561d9413187a90e52380c62c8bb507aa312202cc09100b20a5c159865509ce11642bf888f19c90a5e04880590996178487c8ff5082e1a72048c26500ae105c302855d10261eac3b2857f012250c426f893917121c84600426593f20162048c09109be2d52131cc05169a2e34390893c8447185430b8c168407080c3d186050b52440a101c7470b65055e2bf8bc080b30164301855d04c615fc2d840918afe2d2202cc157082e163402b8091060201641018761044609940a983308407016430287a30e8e0a9c10183750a5213f430287a1203e21ec21e422384460a5c1328505236d080e14c82030afe1392132c57f15e1024620b86050f42055c0b1858d0ba6383402c82c30aba14a427e839d062e02443b082bf15ea2f14226843c8123015c0b1858d0a5213f402c82970c0a1eb438b87a30e8e1e8415380910e7614ec22d843c81230994235858d0a52172c2ec855d01220c8412c807d272a0c2c14c8a4309be01d456f43218b1a1e3c048823b1406112c521840b0d650c5e0ab858d058614a42e585d909fa157402b8091082e18143d1877f00b20a5c0b185d30dd20c2c03e82590476169c0fb858f0f160c5c3b091a317d90c5e18b901f12ba109c4904317a03e24f2161c4170c0a1e8c02c8e0d0e8e0dd41538761236e0afe26f8bbf17721b445e042a78126476c80f89308533407c48342978afe244c80f8b3c82af1574301815711ce16c430b93890bd617a45c384a5177d055e0ab805980b2195430c861717ce462a0abcd2d0db6182c80f87a3054e1d1c0ab42639c1a4e242f385e912ba093c5f442239066204c30b872b231507ce06186f883bb0ecc743419d8bae1744296414599d240fc6b5814482cf1644281886480af157402b40a785a2022a02bc0a704de015a095d22f0bca10e202bc05702ce27e402b88e70452015a044c2d1022a022404b814a814f02440538057025627e40b3c16102a238d20b0cfc303e62e8a0a8ca35094e1b6a095c60300ae220c0488057092649c431984f480af015c04fc60300150226267815080af1544044826f0122022402b82d10b12059c159809f0a520d5c2d1812b073a105c726843910ce058204fc2d102ce09cc3388bf9056648bc04f846d0caa07742c382a6813f45047599055013d059e18e8ce9207e0fdc0a2ce4f0589015e044826f033a0acc02b81450446022433880910bc2180c2c4816304d614a40f385d10bb2172c22b818f07fe105c25f8167053204bc03a86db1065059e30287a30e8e0acc6df88c080af0514111819d011219c4048858902c609ac29481e70bb2172c287812b01f20b2c1dc816709f204cc09b80568447051429c8375033a0224338827317f20acc14b841703ba18144ae887b121a1e5c4b0419d811202446748d41235620aa044c5510111029e168828c811302240488589028a0d341118627033a0d2c13188f1014d098e31385e110c20c842eb85d90266098a053c5e108da119c0a18521014d067604480910b12051411185cb10c211b4478819d0695088e0a290a4813f1b6c47f40898c06002c04880890b1a0c1411d82d102c6022c18e844a8113180c0488145057e058c1088589011212fc20b809f0c0a1f043d187471182088c3e085e110c2175c2e885d90b96098c1ff884f06961efc386812f0531088e3018091028a0afc0b18211011212fc6f187c10f260dd420b82230c090afe17f831d06890a8618e88888113180c3e88589054202442948511057e0224182867c8113178404882a10a5217642e585d10bae05141318129054214a42e885cb0bc2175c04885d9028a098c7278511057e143c1a683b90c66027c0448057026613d2044c13709f5015e02b803501121b2440988450fe90afe17f8fe08543180c3e885390b1202446768bf903be0b448ec85e10696050c15f82c30a420a8214bc5e718c6088e3d1874711d107ce24f8c04828b0b44048c7ef028a154414b91830122380c546409181220a5c0a28223012207f414b8551028a))))) (q (q (q (ReplayFast.packedGroup 6 0x435426c80071b5206240bf818b024e2aea03cc11500f212fa0a2c2790f32371208ad0d700f2220c30190d700a6433c003904309d605142ab90d107720eec3088023018217f403d84dc80a7001c029811521a212a486b847d08b112a603c84bf08d3156c1c5445982460f2c255411580f2014c56c40798a2a04540a48079000e192208ac51521ae435408a83d3025e3a3a08ac51521ae435403c845921a213a408a86c721a62e3c727882288b3145486b90d5078e01e423e812280f3145486b90d508d2433c25490d107de01e422c44a9880a112222cc51508d2433c1df90d721aa116425490d107ca3a3c28b8ad4895311a486783bf0a2a435c86a845908ca12a43914469877e145486b90d508b2001c23483eb07ba3a3c86885191e6e19dc467451988fa10bc28bc66509531d4c25484ef2085145623690cf21aa001c08a8511919e1362255c07b1d1d01e6240812f1fc500e620990ce800f001c86a84ed2085001e00390d10fae434c042904300c24354255824e800f435421180391e6e037406f90c700f23a3c82190d50956031c001c05b0e7a1ce498c8007000601c203cc4ab0f12435201cd04300fe435401c800700f2142e20490d280f3016c74780790d8d00e625590d5018e197c2098409219e434c36383df00723a3a255d0d501620efc25590d7079a0f1c8678b1921a112ae25580b10a161ae486743bd82f20ef4074450ba1aa0f3c74780dd09b3104c79b44aba1aa1f7486883c1219e03742558f36898f04dc7f144aba1aa02c42048e2b21a5118e21e81331fc5103620690d288934744869409b81da026c9448406885711240848e6087e330bc62d84df18210816102823e843f1d342314051899a0c1c04a8051043d0c86068897485c717dc2f78ac4845715742a884e504071b6c9c341df8a4e0e2a0afc90102122a3a0a9cbcf06fa2e5a0a2c47d078610ac3918753095500de18e82d10289009e01180330c3a05b4013803701da0cb491a844b03be0a64916855b0016080a01bc023006200cc8e88ff10d29009e013802302da184c30e80310066054c01b855703d21a1c115815f14f629fc5418a7d0afa16442f786b527aa280c910868b0cea0b8c6698e17098e29da0afc02302da00cc0f4868702be1b8c5d2415f8c3a08ac0ec89a1134a16441898e130e36057a115ca4b130a0764572416d8c3a01ec05892330455054e30e855b172e002c48f832102d9009e30e80230c06009c005816d0c3a054c1f88aea82a7180c30e8027001613640a988f311b2248432d85511235136630e802714ee2e644ce865b0aa22e4a0b6c5d102da136403d85058aa238ba1f8d3611b6e1e8c4e08a4a863f137c09140e385a6038a14bc1d91bfe096c9c041d7a4220a5a0d7c313063105ae18981ae82472e240918b8502d62e1c032855b171617a484b412382462b740b58b8709fe4cc4375876f00cd048e16d816b171a142c5c384ff171216442be899b0a320c7c70b85f30ed21dcc0fb870b0eea1b1438f87270fa614d4972866914ea075c67486c3164e096c091842f03e905ae2a88b85171214042be8b8d1212155c5c5410d8afe15c2046c55b0aba15441f8808d00ae2edc5d7836f15d22ecc2bf86af0ae102361b7855d00ca156c0058551011a05ac4828ae515d217a485493890f46161c90889e9052207140e1810915b60434282416b8aba15440b5855d0ab6230c2bf8bb282d736dc5d8816b0a1f4cc45754505a4224cc457084fd95be135c57544e58c0e4d8427244f196622e5c5db891f15d2054c32344e58bd22ec2177cbb716620bbc57444e189c213c42ad84e51c9a0b62272c4e5011607f2272c7d709c913c6916840089cb13842ae86bb0a4e154465f855b1c9a0b641d38a81176e268c598866d175d13862c4878e806b07140e1803489b315742c484d90a520e942d344d98d6e169a107c019041d12c66178aa703b2271a11ac30114b60c1416c856d061208d436383bb245e0ee405880c1154e008c92e815324c61b5c812423595362af454083a3060a0b642b0909f046a149c7ab9133082644fa233c32d01d9116e27f853688af08940e4443f8a86350a179c2f31a3910f694b871d091610b4205cc530459100e01e807115aa034482443ff803e20fa106c20d02d241921fbc4d508e90f567218177079202da1d9c3b922810a1612d828487270e1415f87d482ef05dc80781771af23e220f3c58d1ad6079c44e80af0f350e2626b826c870b163428881c30a510afe2eb838909a9043626584b1021a13541c28470855b011c09b853c836306c415f4145828a17fc15643159436042447742a78b0a0a9a162c3151cea330204ec5fd0bbe0274162408790a6021a1b8ce2108010c961838325068d0d4e1bf835305c90d5e2c28f248663111c24b87e6864f12dc902402b864e00aa190c15315d10c5e4368c5a854f185415342c3840e28aa15fd17f1ad2169a15bc0bf09c10ace0248390854f1cbc7028f24853300cc6a3426d89b624c2120c03102d1064e19b81fc811f0904047868f0325090659b80570f29064e0478e35166e015c606408f84da161c2bf80570482064c02b8089166e2d8c2bd829912aa023c2b54299966e015c51984db144109062bf82410c3a15ec59b805718121cdc4aa8c7306020adc5ef424180ae064c2f3857f04822cdc02b860712aa) (q (ReplayFast.packedGroup 6 0x74c0b1917e81a3149c8d5917f03b902de07580a10b4602342c4908909ce3b248bc813322ce149c85940a18b1213dc2d380a1016e034429385e52165034627380d120ea045483540d181a2016c27380d3026645e43c784012602082444b803101823db42c98a1312ea05d481840d389ce459c3c784012602082444b803101823d8c2c98a1312ea05d481440b7814216242d380eb1d923b2c3c785e5112e09fc76040a18b12169c6fd80eb01423b2c20484051c963b0406f8662814315441fd855b00fa21c405b83f109ce028205bd17d079e42e4293916c8143156c400887100da016c4f780852696484c3af875d014230cc2c884e28143137c1fa859a811b023473d80d71d49023606980d120a501f6046827d00b6015c293858909ce37ec03e823d0b4e10d40e980b722ce445486e808503de0abc9208f63042a028205bc435047a00f405b8133223e45e40f780850f7504ce56a83cf059902de871840521c901f602b852704fa023410488970ae608f42ed85511ad2016c075807d0e32018c86e865f080501f6046823d04fa015c44b85730412176c02d852709ce1c6439c807d038e110c83a407d84fa015c44b857300b6023410485db047a1c6435384e7034e0cdc13e805b09ce023402b88970412176c2d1823d0ae61c6435381a704b213e424984f71bf6149c07580b700fa19ec1858e0d04561aa409f818924ba04ca05bc05b0bb608f438c934b24fe197c10a8e0d0caa02dc56a9167081e3d8a05bd17d220206ac28e408d84fa016c02b852713f21624273908908024c0427b8dfb0412225c01880c1083a164c509853f016e023419081c684fb015c29380eb0b123b0413e90891d96225c13fc4131c9509f60758ec900ae149c76084051d95097e1be8122845b2e5c18f8bb683f7257c1fa894681ab0d940bb8e4315aa035494840eb87f6162435e80eb0a4e1adc27c908902821aa2075c5510ab6015c1f883fb0d7a13dc4fc84f91bf604f40a081fb06da476491780ad1426188c075909e83f713e40a085890f1e0fec35e86a883b733cc5bd901f123906de14086e883231b1c35441898c660bdc17d82891425026e726809a82ff130c440416b8bde1f22095c78f087204ac1ce852882b313c427287a32422143c26f8b291cc62b7a099c3d505e225d2093c2ff2465047e0ec800280ab01541c784b308dd03ae49d83a3123d0116084894a803f157c03d801f008a033e65381468157033c0558bd2819f033c2af8bd6819f2f5c5bb855717aa2f6c30a82b88157156c5eb40698a06164403440a399ba1dcc377828b0b6a08ca03cc3dd245d01a62c081fb04fa05aa029c5e905c500e60db9058800f0bd42254003a086014c7d1800721aa00e406c84ed1e6e01e4867866302e2068c35592a90006434405181328007435401c8f3700f2433c0038663009e4bdc18480690006434c6d48361023e0e3c26782dc8147435486880a30fba0f1c06740a38006434c1aa931925a6435406c80531f4602ac093914f1d1d01a686a800321a6375c07590d1077e00e479b90d509da014c7d1800707be3a3c03480a281d70efc01c8f3721aa000c869800706aa01e486783e721ae11f405587230d5a01a43de4079800601e486940cf826e435a051c03b06d24c6c3f4406982e2198a01cc05300723e8a001c0531f46410c00180391e6d000e8218069219e435406c93010866434405183c109da068c0b8846b0005028e03490cf01461aac98c8ad51d1e033c1ae90d0819f01a486786ab26322b5474792d3024e119204bc46b0736025a064c3c1084208b424586910e4e1b3a034c0531f4601a40678f3680d3028c1f3804f000e498c14a83631b520e3403483b08147435486b84e90192410c06c81a30d621d0c05187b2819303ac79b80c902e211aa075c0531f46033e821803982f200e2064d0d700a63e8c747803b02b24352051c3c70146434201cd0d50072435428580cf014605fc86b90d5208613bc0648e8f07be1b1a067c17f21ae43548689043019e13bc24480eb0e7d05fe86a803902fe001c1f48bf882ff4354747817f085e19a43a187b3208505fe86a87dd0146142a0a4c0d70e5904ce7f180e70459049e23e848b098e435a08fc409071a013c79b4115879e2b5406a82cc80f3101486a4071823e0f6a029d0d500e2434402990d7022a001c21083c7024e1cf439c9319119e3cdc2178e8f025e3f8c2408078824f01c4868805321ae12248214071a1aa049c79b84090891014e03880530266097c8674133824e3cdc206807100a61b1a093c007022a233a038c053022a01c4867846d0a7101c6821813d1d1e034486883c5007a01c4231865e80a712e402941159bf6014a064c0c9053e10ba075c6ad034501e638e92970815014e82190d5022a01e4867805301d63f8c1df814907be434421e8b1281d7435402983bf025e000e74787b301b2000a03cc11521ae435482180791fc604bc747812703b501e606c8079202e03ac0938a1c80f301e40bf84d8822b014c08a83e121a1049e0b88078822b014c1f381331fc6410c86a813d1d1e108406c80071b4e433c01e8ad506a2114432f866126324a5c2098f37022a405c0bf88ce822b0644243848f00b6036404080eb0e12191413f8507165619ca03cc0070a21014e03c800700a6233c86784d921a901e603c8053219e) (ReplayFast.packedGroup 6 0x481404b8a97157e136c556409789f2007c2fd80971b8a1bac3b78fcd1882025c00f8dc50dd61dbc7e685fb18b2025c00f8dc50dd61dbc7e684db0bf6303a04bc4f90bf630e460384db18a1007e04b801f0bf6028407a80d2814313e404b80a1003e17ec07a84db019d034e4ae810917d1033e069894c8143007c08285fb019e02845df40cf8bf6007c08480f5126d025e08280a080d30e941a6401f820a028406780970bf6481400f821f1369007e034834700d20414902801f029501a604b80cf240a17ec0d2800303b20bfc182898712ca01a44d8422984a61a141a240cf8212033c04b822301ea2382111c5fb240a087e0ec8003034b094c342834a819f13e408480cf0abe048c0d284a101ea24ca0d2c0970bf648140c980f511b5064e0ec80030cce429207ad20501e9033e0848097088e48142ad84db019e03d6183936501ea007e1a680e1003d033e30a84611295025e08280970143156c30885cd0abe11d445f84730c66033a04bc55b240a0284544855f14e617ec5458a85020a18442e485df07160dfc1a980ab199a23d40c98d010296025c4fa40a18ab6157c902838b0142048c0fc8a948143156c2af80a10bf648140d28a7d03f22ad20d2c109034a23cc0ab8ccd09fe0b1453c41a58212069447d8ccd03af136c55541a5892e0e0489c40a18c2204142e685fb240a2a7455f855f0ab62a0c55c81a501422a420d2c2df06a607d20c9c105028d033e90280cf068d016602c89f903ad053602c814d044601f40d2414d829a3834347414d893e17ac303857f03ae01640a68859165e1e440c98cc8829b01640eb84cb0bc6160c03e870718aa255439b90f90299075e0eb84992316087c2c1868e843f075c24c918b043e2f7c2bf868e83af180c10f8059045216c460b8bc126c21e8c5ec81d7127108a685087cd178a15f4569845d04c9087e03e80588123185c2bf8df480b301641148091043e37d202cc0911bea157402c4229894e1274091855d093a02440d2c1a51be9087e2c1856a834b15fc2c18c0881e3087c63187a301e2069210fce0d14621f6c469416589a62522078c4db09ae03c40b28bf6840b1b048c341f583ea29e40fcc37f0b06147c3b986ef051616e42da81f883f7162c0e441f583ea157c55841f58aba2cdc55541dd89fe0d5a0edc4ff1b91071e1698406837704240d5c29101f6087c37641a78ed62da20cec6190855064e1c3839282ef172c0bb41898bc6207a0bfc19905e505de2e1819c82eb269418f899c82c72edc26f8b9682af2a0c012855b150201941a48c7e804b055c03280250dde0d643104025804a37fc53d402582c62cb40ab83590049058e5d5869702c629ec5d5815700ca0d643b387a326c20aac5d4416382ae0d645d5831102ae28340328fa7133d00960128ae3175601940718c7f1751055e0ab8b2d02c60bf45d4415782ea055c0c98ba882af2e9c5d58b9104c6055a0bac02515c60a041808bab02ea2e942f784c1174e1644281817706160bdc0fb87ca82ef2eac032922482eb155c5d48163974e42845d541578aae2e92012c02502ae2eac6678696804b055c0b1802514f5058e5d582ab0d2d00960128b2d1232055c4cf8557174a20545c8402582ae4cc43728bab004a058c53d86f10626155c5d28319133d058e169811d9f0e0722012c15726621b94982827b004a4814249832712322de408e8122804b2eac53d898f03ee0a740128a0c82af2eac6db8ba8804b2e9c5d580251ede1bfa0a9ced1156104ce2938663012904ae0dd80aa822b022c1298002821b15fc6d140eb860209a410240d58ade4cc2069c109015502de05b80d30aba2c32069c0b70abe2cdc58840d19f6a183c7e740b795c2262c06a8b1101a603ac05b8b0f0bd218143d4937701a207d403687a10ea21e8c908828b052216e42dd85e9052620dc57c83a3021a109a068c0d516222b844c580d3016e2c3c2f486050f521dec3d19211051616e42da80d101aa2c4457080d3016e2c3c2f486050f521ca457c865507460f6420883d681a307bc0688536821b12442188b6a816f154405b40eb81aa2c440698f2314a503562ad80b681a702dc069855b1621034e570849f15f103461d18af8816f02dc5888ae1161a0dfc2c180d10a3e1dc43a685c115f2477405540d195c22c34529837f0b0640bc6ff40b7966e2c32050cd291cea0b92049c1b9245608ea03ec3fb13f201f4046809319e6182c0ed87a324221d1c14585bb0e62481c3da409380fa447403e89f907f615fc114408d8ab6189203ec9f90aa2156c1fd83f10126189403e895f123e24bc4a381fb06fa04343c08749011901f61fd855b0aa227e403e809307e202845d983a3182902862bf83f104c6054c5e781090ca1024e2ad807d0aa20fec18b408d96ca024a03ec55107f601f405084f9077227e46fd8589011a0eec095803300464e3c061853f0ab608245b8841d018200c4917849309ee18cc65f80eb04b205a470687f7016e182c3d192110e8e034c068900b03b5034e17880d3127a226c06a40d39026055c20a875881a305fc26f881309861d8205bc2ef0a6205dc1b283cf1c850286753808d87f610fa03ec07d083a4c0411e407d8ab6154403e83f113f203ac1fd80a10b46023427c80b7010a21c440080d104c2034c1d38063027204fc0f781d91cca2dac72c40d38aa2))) (q (ReplayFast.packedGroup 6 0x2fea052c1e3212502160c985ce810330e44e581d9155501fe03e8818801f1854142400d87420ea40914007800e00340bd87a30e66003c0bf8886801f001c2c1808500fe1ccc00783750831003e3ab80810cde003a040c00d0102021422284c91155003e365800d814a001e003800d001e23549b087a30d42231c03e88bb104a02343f5400f800e003c3c080838f4a03b2007c007001e229c30b855121fe232a007c0850106140c2bf8576801b003c003800d014a4d8446a400f800e00349b088cb001a001c2a890a9114d0036006800f021905fe042807f0b063222086c7a30eae1dfc0038b370102020c45188c7233216dc086400f801e05fc3d18757242202040428dff10423a2c264417f800e015c0bec31d19d20bfc1048fd4801f05f403e80b7001e210a0bec7a326ba31aa0bdc00701db016430540a59f9a32ec648400d800e0034426807d166e2142006c007001a1e8c052849d109102963058006801b3d9442b4007800e0204042807f014a22c43f9800d02fa2232006c00d014a27e446240a5801a02940eb88a0814b02040428083014a01f40768085010620d445140a59156137c44c400d800e00343f984d70fc100360c48081010a01fc00688b110be067c0bd844d113d003636a800d104a1a9426b82130c4100360c4817e800f001c0408085010623442bf87d91159001e0c48ccf000e00640064017a25a417c19c910c801b02940c2800d030e0b5404080850106408c87b8ebb225a0c3c00b4187830a17f40068007010a020c404818706160b5487b835f20be0b1c19c81bf041644320c3c081010a061c16a9022830f021404181870dce3aec877825b0ff5061e04282d52259061600680070102021403f81b5065a065c0d6884310360c448138f61030a061c04280831ca620ec39b883d0a0229c20d6c00d032e0cb40da8081010a01fc0d68827061a0b9c8138f610e0206140c387831ca6232c64888d4835b00340cb832d036a0204042807f061e409c7b08185030e02040418c870e06186c310857b1575065e10e885e82ff136c42440a583ea20a2007c4d7106100360068557114d0036003800d001e005c040808309b617bc41782e91091005e040808305d6210a006c0a5002e14ac45a817f03da00320bfc07f0106164c2978f3502fe1c447a1417f844605fa052c0a5002d05fe31e885f10860c344134017800e005c107821101861f3a00bc0830102001c03f8017109a231405b880f1176321c2c08701024a088200bc081010640742769004801f02040428083109a231405b880f1176321c2c08d950ae900362ef8185030e005c31a40078456001c0bf82f100fe02140418f47043e00347b091a9075d0036042817f00fe001c0068f75043e08a2006c00700fe02140bf821f05e2152c7b081971df606e4245847f1ed63dcc00684bd1a85003603f8085001e0034295854d1e760a6c0d681e08457087c003817f05e2021403f80831e8e030c060872482ff087c003822b02fe10a403f80830a963d0c041807f0852065c77b91d10b26122c0dc417f800e10a403f80831972087c2ef823b065a05fc2fe8370847701fc00380831e92087c1148f428457087c9ef822b1602029410f8007010201fc78982291e0d08ae10f8e72845318f40dc88c509a622c210fc36f010a01fc003821f1e35088e03f808305aa3d0210fc081010a01fc0418f7109da228407688ba843b212c26b884c8373212444f830f105d001e00386e1069e06e42ad821d0afe160c463421d843a0204042807f043e228405587e3070616b210fc08500fe135c43f838308321cd41ca421d916e135c45141b98daa020404288b1111a1f8c8f881b92445084e2bf88aa81db15fc3ec4007830e001c65940a59ce6029490f40078dc2087430e81ed000e084ca1480ec83db1b84922808323f6345a0c4c1ed031207ee25d801e831307b4111801711a207b464887870f0a1c0c10f881718d607ec420888b0c3a06220bec7e30d3e05f20fdc1fb0fe2020403f86a2844701f4464421f80fe020c64886d3083d07ee6fd81ec83eb34ec63541ed83da07d446b81ed03ea135c45641f583ea224426d88b083eb007c25b84bd0926020404284d310fa097c3a241ed914223140ebc4df112906e62bf88d4831b0c8c0c641b58c3a119a0d2c65904820bea0c9d3af048500e6196803882db0b6435441659332237c0cf89ce8297442c895833920b9049e2f486070f461ea4908877b0ac60a2a08fc2c3003104566778cf10c69040e0da81b30206475a083c64309b6059207dc1b90d0a08ea07ac1071bfd034e1c081ba814314940fd401f85ae007a04bc687008605b2034c229023d007e2ad84f9003e01a44ea89b909b6272a034c55b003e13e404b9205044603d200fc4f90abe025c00f85fb240a034c03480a1137e0d4c4e840a180d248142fd801f012e157c27c80d309fe02844db89cd05621fe2050c2a71f0e136c4b34069a40a17ec00f80970abe13e403480d3014207d479583531531028613c81d90326000c14780a104cd034e0ba80d314fe2ed40ec82a7022a283a069c57d1f9a1dcc3b786ef1b8a0e545414069a40a01a42af855b01a600942fd922f101503d654a81d71571034e04b84ff06ea007c07d40cf860e4d92034c3a500d20db4093834a81430ee41dd803303d9025e2ad84f90bf6) (q (ReplayFast.packedGroup 6 0xb8437d404b806a177c2f18629114a387c2578dfb097d00d601a805905a200040604035806a016c2ac81ea806b178400081c91b06156402c80350c56193c0258001077e0d0409c85e1039202946bb8d870536343a025c5e1000207242ef85e3009602d40628d991aee354c59b84ef02a500d600080c10c56193c1f2803480970b446c1403580b20d042e38135074a0fb409d806b006a012c05c859c80d734bc6b88e371b76383c7148d03053603642108220806b01ac12c85df0bc6171443a803501aa1252062c7a71125016e135805980b2091c1df85e10002016a02cc00100b20efc2f0805b839209d40708c7500b6354c10c8d9880b318ac2f085bf0b8e177c2f18249000207240628a430c9e367402c8876814b17840e480c118ea354c09f8139014903162ef82d9018317840e48d828173178422b40b58bc207246ce40a59a1e07446714069827a1af431140658a5601a2012c0a5004a01942a040b38bde015c0ec8279062225bc403879d044609542cb80ef03a902962ad80a4814f13fc2f781d9035e1bcc37b824b0ef6120c29b40a5845a0294032820301d90296052800d0049029611680ed0f46144c03284c10ecd02562ad8bbc811b04ac4a5408b894a08a2043c4ff05d9020e1f884ff0171015e230861f03b500e60528f26806b124c12c806b027611d425680d5094500c61178088805715fc55b401584b6081400a401b820e190c1c4893c802f0504156400d811a018c006807d0ab615742a8825d029a105c08680831b721d8c05b805709a62b2a006c00d04e2021a006c5510036149c0e1808d0602079c2ae855b00c625cc00680b301824c040b68329005606dc1b98034801b163400d808d12e603ac2ae86bb0aa2149c0e1830103ce156c03181c500fa003416c81fd0666000c0d284e1002e089473b905103de00e2006c58d003602344b980eb001a0c042ae855100c62f1c062836f010e08943fb843900620ee2043c58d0b4e00362a8808d0602187403e85e11c5e168400684d080af13f42538721120e136c4864017802e059200dc0570ab606d200bc3f102a60764537819f12010036031855b011a168c2a8858d0aba01f415b800d03fa0b640f283f10006006c3cd825103e212c4199803903b229bc56083f5002d00e64cc8801002d006e1f88301046a00e40ec8164801b16342d1807d011a156c844800d011e0972006c55d087e154405a808d0b4607140e186bb0a4e135411d8035003604a423b81430c6601f42ad855d0a4e1aec006843f097e01d41f1400d80c6156c2ae86bb0a4e148c2a88dcd0526070c03e85e1057e10fc00682db0c3a0a042ee819b05760ad420e8a4107c621bc13081f5101900362c78293011601d4130813f02722914072825d010e1a6c09380e7001a083a045c1590245018e6cb8063011602540c680a6812b163413785050b4d022e2c6826f0b4e018c150808d060a02c43cd8a030042498c0c940639ba6018c2938095011a15442c688af0265018e2ae8f870b1a09bc0c08251011a0c146cb807d0bc20e14031814102761af404a814f038a18d41fb84d080c71574045858d04de06042a881f11ad6350c1378337042a018c130805f148a08f40df409b8d7a0252045c58f030215446b5855b0aba144c0ba81570136022c001830b03b20fc43cf8bb0813722242ad85510c0215740c08251011a0c146cb85e10dfa38bc15b81c10f1a192c1038163038a148c35d85dd057e026a0b1c12300ae058a0f8c2511a7a167a0c0c26f060a163414e823f0aa202344578972813701f426892630136394a036c06d07e203b43d18f65181d01b6036855b180d01b60368181055603920c0c58317ea3edc54b417f8b0e326a036c3f101da1e8c3b58fcd181d019e5a0818100da2cfc07687a30ed601f459c8243167613fc033406d80da157c592406d80fa2ce44c98243049a0aac59d8a6103b2085427f884702fe27045a0806d0d7e1ddc0f8875b0b2e06fa126c07d167227dc1268b3f04862cec34487730dde37fc1558a60849b2ce44fb85850486436459d4243967a2d042bf8551167214042ab8909167d07860a486ad03c109060ec85f504f237fc37586e50ef61bc4154423b88a6194a11bd3310dde1eb4076422b81da1e8c3b38e350c32002a114c4a70155088e403848508c1001e00383788443001c5b5421f800e25d20e5c0070395087600387b88433001c12741d5800e0752109c007046d08460038e22841f001c10c420b800e2c12104c0071a3107d6003842483db001c32041e3800e19fa0f0c0072425075e0039240837f001c95041b9a26e149c85141b580fa09720d6c55107e103ee33380fa832f12dc00f418989ae379a0c3c5851b91061633c81091c9105f66148c3322423ca20bdcc21067e2d5a086c6070f4648449988f65160d002e0868c370016157c5cc410d966e30ac005855d1731002e0bd8c3700162cdc615400b82f630dc086860b0f4648446ff817b186e015c0bd8c37021a182c3d1921126622c2c55487ab0eca0efc0be8b59001601f44a48721184505ee2ab8c310ab630ac0bd8aa90556308c1a98bfa82f727242ad8c2b186227043bb817a82ff07644e0824c82f70c6c5fd410d821a30dc24f8bfa821b27240868aa902f630ac5fd855718620c6c4e0877682f72fec24d807d184504361558c230936) (ReplayFast.packedGroup 6 0xe040dd84db127d016e5dc80d31261013e0058615009e1bbc0ff404f8b06013c6ff88f8809f012c027800b0c2a188439787170eda342400588390aae3374551404f8096156c01b890f169e2d44005861516aa15f43978749009e019c0848cdb1685013e01b804b0ab62d44005861516aa15f431086ef0b8237fc532404b806e012c5ab803701222d52025c04b1842024460f404b8096016c4a38037224230cc0068a2f0b020192025c05b128e00dc8908c29186615f40bd804f161223344a3857d06ce0c2c31086ef0a02012c0fb87cb0c7a002a032cb2102f5016e02d800d1022002a02dce0d01da1e8c3b3800b1dae15f4a18404f846e230c2bf8c32809718e413b828a806f019402d804b006e03b43d192110016179c047828b021a09dc17f8ce903661b34106404b8106065c2af802500b6007c24980e300e6002c6f7805b01c6007c24981970abe0094025800b010601cc1c081bb04d9012e02d80e3003e124c04181970abe0094039806b0096022c3a78109009d022e2ad8b0280e724fc05580b70ab601cc60d40838556016a01bc03700cb03fc02d403780b600dc58481551185016e032805b166e29ac550405b80ca016c08b406580ca016c553806302aa448464d40658016018c535807d153e277c81a84a70aba009202dc01f0976156c02d806500d62fcc55083ab128101ae0cb855b179101960cb82d700d62a1c00586150aae2f2c0ee8a17060a01944d4406b80b6002c2af8025003e124c1c088eb04d9016e0cb855f004a24fc54f80ab030a2fc202cc55b1541013e2ad89408097156c5f9401b8e1e1d7c0f1821100be0a8a008c0d703ad000600880010c52169a008c01100b2013c09a814102760f941f58cb70036012c6978e371c3e039c064401b80b200440a0813b026a013c1f28cb70c5613d400d85df12ae11f4601404b80220504025404f809e2c8c008404f80221af4008805902760504012801b0c5618b42ef85e3032a338c6a98cb11b3a05e4431841a80370164008804f0036050402d404b8276340a00dc01b002218ac3168105032a1af402c80110282006c0828171009e178c00085e1009601ac6f48d711c6e036c21188050156068c35383831166087200dc0590022050402c80830036013c2f1858f0002012c02d806b1bd235c471b80db0846201405581090fca25440f0878a80d7178c22e89570155016e04185e31a062eec382404b8bc6016c4ab80ab00d6012c67a408382760042035c3eb0021016e00883eb1c3d006e02785e300b21784012808b00d638dc02d88051c3e02ac1ff83431a06042400d406b8282004202dc5e30116178471b880501560e040464059809e016400883eb1be20fb470083e51be637f4315862d0bc618a46ae84ef0156117408a812f0242346a02cc059087e37ca02ccdfd004a31ec1e08df0809f18ac27b4013879a0092008c0130022013c1df805900b634ac69783e71a422b5433487430f66342a02dc059009e0efc02d83e7027237c46fe8d5d0b2a2b5202dc00100b22d7c02783bf002238dc700842302622014681844327ae453a02cc013002231a41608c98809f004400086290b4e18ac2ef85e3087e013c07b8c98809f009431585df0bc603dc1f940358a861582009c011000218a42d3858f006a074c02780130bbe17846058c1513de385a009c11b0b1e00042f085bf0b8e178c02c8bbd181a407c3c5893506160b3c00981fc80b3178c02c85e70eaa11ec5e040598b06178c1bd8bc4809f000431485a70bc200d414c8059039208540e9805d0916013a02cc4370a8d013e0008e251bb6323c6d78059084607bc0eb40358022000431485a7009e016c01a80f30916363a02dc5e10bbe178c02d856100d6026404189b28133000431485a70b1e016c2ef85e10ac201ac2f184170c0a1ea43bd8099135e13fc24585328133178402d84170bbe15843ef806b8bc2177c2f189d3135a275480f84db11ba2f644e5405b8bc2177c2f18559004a016c4e989ad13aa136c80f89cb1bf6237202dc5df0bc62cdc4d9833113b1013e00086290b4e17842ef85e3009e15642a28025006a26e44de89a7137626fc1c085e71475013e2ef80110bc2178c02789b9137a269c20b847a809f00042ef85e10ac2017400886290b4e00d46b580f31b3a0f9c63a8d991af6363c6c58b5f08462db496984648023000431485a70c56177c2f1849309e6013c44183bf10ea016c6bf803508fe03cc6cc842301b600446c7405b8926013c2f1862b09e6177c00088830ab2178406286290b4e0a6465483ef08fe0dd4036841b0d050166000805a809f000402c804f00b72d7c06d8c8080b318ac24984f3000218a42d385e10bbe178c695805919fe106c23e88831c4a156421b83b50532366202cc1311bf9013e315849309e613a4027873d0e7e4c64356805907a600942ac83d30bc602ac2f085df15aa453c14881ab0dde30f408988b880b3178c27480ab18d232140988c7118ca04243de404f89d2108c2f085e308860efc1e983cd1491012e24c841a806b00d463a81ef1aed00d66bf80018096178400081c918ea17840e4803518321af40d0404b806a17842f180010392012c1c581a0809700d42f085df0b4615846cc80df006a00942f085c30b7e18b42f183c9079e0f4c02590470a9e0264027824707224e640198df30682)))) (q (q (ReplayFast.packedGroup 6 0x48bc89b4059896e00c201bc9bf006e02ec4e840378ef2041c4ea8583006e2f6408389d50b0600dc02c870713690166018810713aa029c4ed85010556260c13c89bf0bf201f2022c4bb006100de470809f006217044c189bf001600dc2ab89d6807700c42ad8c3f014e00c401d8c050ab630fc2e0855713a22acc62281a7172a026c0ec877708b500ee018855b187e02ac03980510ee21dcc3a686ef1bfe0a2c55985bb0bfa0b5468a845e806f1864043400d806200dc01d8a91001a156c2ab8be317d2015c226800a8077040c0064037806200dc15580aa806f00c400685570062156c26d8be317d2007e2c180a2801b003404a8030801b2f145e086151e51000601882d70001002608389b8800300c42ad8031006e157c08a8001003e124c093811d001a0dd491783ff213e0d0c7cc80090136254c4758bdc801b00c408e855f0002007c00c813d1f32086c00640198032427201bc0310abe04540008127066e00dc02281c90d0232ac182808504de16f47d88eab0cba442401d806f00050116018855f006e049c1c5909c806f016401840199d0a034c851400d801a049c02280aa8013049c04440019f0e00c40fd801900620c1c1a685a5019e156c00f860d024e044c1c58557001200dc1928abb025204c407c921f0256010c00080fd025d04c615e8d070002010a097c0f9243e04ac0a1804303160642095c6bd216904a60188307069a09cc06781130aae007c1dd818d008604f46ee400980620c1c1a680cf0492156c09381130716155c00f83350f1a0eec02186bd027a0022093c1970061048e89d914d01de450a090c3b90085046e2348030821b00c42ab83ba81ff00c42af80ff0016132c086803081ff132c00580310aae156c06d874b0c3203fa08bc619014a2d6c53386df16b904362ab855b09ae043208ac5570061044e2af8030821b186406d84d301fe3032083c55b006103fe2c180fe8207137c00540ff814e2b5a07bc59f0b4d03d630a84470be2193206dc06d09be1b7206ac0c51d5902f689b8eb101ca44fa05dc4d3001501f606080ba801b0fec006402783da19aa006c07d03f6009c0e48dfb13f2036c006838b017a427407a82d101a900961cf802481e70e6401240f186ee0092077c3c1004903b621d802481d70f1c01240e5878a0092071c3c90049037e1e5802481a70f3c01240cb87a20092064c3c3004903161e9802481370e8c012409389360092047c4a1004901fe06583bc806b156c01a400780ba001a031c4ff030d014e012815d037a21ac0b78226809b41743079076806b157c4f340318192002c03e800d0c3201fc11940279112018c0298027017a00d4018858b060a09bc2d38257012602b4146808f053a08fc02681cd0d02040c10b408f84de162c2d3858f00c6023c006409384de162c2d3858f00c6014c01380bd006a00c400683050f36023e0fb83fd018900d6137858b00a6018c013838b010a12fc01a4085860a018c2c58085013500d62d3803500e9009e07f83050192132c2d5808f018a014c444802700160c1413783370b16085491e878d01261af4a1d868d0d0e1a6402f83f925fe06fa029c0c51ba615641fd826f051a0b44031800d0b1e034c1ad877700a61d0406f84e70191003600687b080ff003403f40df801a054a06dc00d06290356006815e81a700341f840bd801a02f2064c00d04b903160069354802f073c00b408381ae020a045c0d703c1021635e86b70109022649a810917790036044800d0456022c2ae815101e1022e03e808981122cdc850935881132cdc07687a30f2a3d7c62a40518b060582018c4cd060e333c4fc8bd900c6014405e87fd01120b449388325006208c4045405180c62f644fc838b0132014435e86928183125c01240b98882009205ac1f9004902ce89a84c52041021e22685f5010d029e1bf802480eb01d41f78024814b2d240528f2b168d01661bf8058814b156c5a580ed0f463d945a440018002063a04cc0010735024600087b6811f0004434408b800218da041c431043d01ae55584d70015010e1d38024806f0b4c00f8307038e010c32b8346801700dc005804b8c2a150201bc04b0ab600dc5ce8c1a806f012c667803680b709e41888a3880b3157c012404b80160164850804a80b3016401b8625184d01667f6804b809605f2027c5830c2a46f2025c00d000200dc2c48183035a28bc58481550016059c61940378016012c03e805b009e30a415584bb0aae270c01b8ce5011d013e0058615009e08ca01bc04f00b6012c01b8b570556299403e855716a2076c5a9404f809e056c027855b00b6012c517858500d5013e02d804b011600040258059009e15ec57b84cb0556156c00580830aae160c047c94115422f246128109011b07640a2404f80b600dc5ab8583009d016602d803700b22d5c566804f006e012c02d8b57055629940058557132a2d4c0538b4280b3016c02c804b0117160c03540598ab601642ab85831849016600580590107160c4e1405980960aac30f808300b2250405988f88107187c52880b31605016602582ab0106160c02c40838bde0c3c13d836b03b205140b9825480e70e04012405b8016016c59b90a1184d01ae03e8c2880cb000487c405b80fa012a027c55b16a1012e025855b0c12012c0058615009e17042af8025046615f402d8bcd0016) (q (ReplayFast.packedGroup 6 0x6608989f901be002a00bc01712dd004608a8011000e0064626857f1b95006600885831b95005e188800704f237fc372805b0f3a10c437880d7003612d42cc4011800e012c004c1151569001e2c88001000a4d42000c5970bde185413c800709fe00240008311002e017c0ec80108003001c02b8001000e09e4222802100ce03fc2398471020a0dd4703851a8023007456480190e264ff424280108043111c01e400980c6001e13c8591001200840038f668043041c053400982060022008c03d0f3a165c01e8063002e017c0ec801100b5007637a871500330cf4008833a802f09e418885ef054a001e4e086f28003021c000400581760002001c05b100e25bc3ce805d010500060028045022a00140218059023600140218001002e0062000c00500b20004054813702ee000c14080bd05960b24284898c80070004002813700861af400b80a90006033c1648d071ad6175414183bb013a0cbc11c80af00722fe40138007017201da001c01d019a0014021810b004e1af45fc807b00422634001805f0776039405f819900d21ebc06c80f70b46048c21884ed043d007600b800500861af40008137019a2fe403d8021020e02a44c682cb075a008c085813d00b218bc31881950202162c2d2943b00d2002c05980910072113a00bc107000a000414c80a9003a005c0218024800f052c077802c8003045400280430002041c0038299000a041c012c0550241001e083800500820064000c00500b2001c021810707160094055802f015e038406581eb000602040058383005a0002017c00500b2001c02181070716009405586bb00f600840f4800301020e0c84e40258172009a009c03d011a01b2003c045000b04540138113000e001401980e1183203ac009807b103a44ca002c4f9000a009c012802f001500960758013010a02a4899810d01fa0092017c005005e009c075808501520454083836d00f2032c0a584e9000100be08a8030800b04540838113006600bc21f80272282001c077913906da012400281cd214900ce0898027000e038460c807b2272008c07783b28063001c013402f8b4e0284852402da252442419c905a800f00b4003807901aa4502016c02d00260314755402da272034c759402581d644cc21b880309d200ea003c0eb01c63aca002c033005e00b401080af015a02c4063807501c203740838115076e045c06581eb00a604ec09a80350566013408e8287007e00140038031004900d603a8053027603fc01a847880a7041c04285cd00a603fc4f3847080a701d408a80b1005e02b408b812d028e032c01983b7020e0acc029802f015a00cc010802d050e00fc08c80cb023d00c600980eb09de00c201fc4fb0c66284c0614031861600bc01080930156047c08c803100c200fc0378fba80c302ac018803f1f5a3e9419c829b00e100fe03f810901d23d3499e8148806346ac7fb4025804a3dfc77f8ffd02523fba012c05d004a432c7d48f3f024e439a012c29b004a3f240768220804b0a6c07784210256084c11081df1c15001e00380311f2e3f6c825842101ce0a6c1074007802603ac83581df2075001603a80dd018e06a4002802520fe3f6478e90750126039c01f820901e6001a012c07501ba03840128f3d1eee3d4477e829b0672019c0478070804b001401081790192024c8bd8567004a018404540938182024c05540c9807e05e403a80e1035246ac06480e901ce001c95480f10d56052488c40c9a0063fec0648ff880a7014c08e404d823a0344026812b018203e2095d1731f8245ac88d90711ed204a60308127884205e4045411d823a45748b180ef22ad047608e915b0192455208ec01301d6454203ac0b1006604541db8075020e279a08bc0a90176021206fc4d309be00ea026c0d100e6037a000c001022d00c60268030806b00d401840538002014a085c00103e5015602a8030813b027401840fd800218fa07cc00102b90396000810a81bf000411340d1800221aa067cc2d0061033600091a8819700044a140c38002143205ece5f006102ee16a8030815317f401840a780022d8a052c001132d019e000806681470004488409f80020cb204dc00116b502560008b608113000453440878c1e00c2042c611006101f600089fe80ef00044fe40718002299a023c00116cd010e25e80308053303426b8bfc800b00c4013860f01a2010c0238fc701be397435e836d026a3e5400280ad1efa120403b80ff08e600a422a81691f1213ac03840778086077c7cf406f80620db40578049015207ac2a98bee808f010c08a922e808700c47df80d10196397435e80c91f8e155c65f8076808301641c5403d80020292013c0310abe009c020913e804f0004018806f0d8e01f400190a3096e009c06180b1083a1aec7588201226e00f40e5910f26a61aa2020c0312146009c05886bb1d6201bc25b839701ca02f40dc8caa804f00c42ad803100fa000c02f90a300de12dc6558299039244dc8e38215227e010c1a88137027a1af40238ff31f6a3d6c83081cd01ce010417c81a9004d01f601890a30aae02840d8406f8062155c8a5807d010a01bc758408580fa04341dc80b113e501f68a5913f01be3ac435e80310002452c06f8eb1019244dc1d280cd0ab6184445f836d0bfa02bc056894303d604b47f9885d085a11fc105406f8196) (ReplayFast.packedGroup 4 0x72001c107000a003400f800709ce00546fd800311f50056003800d003e37ec4ac4007800a006400f801b000e0054035401b803e30fc00f900c801b0004006801f020e006c0028ab90bee002c0ce850318a9006e000800d003e185400d92110ece19e400281070055006e0038107003e1f14454800502062a5200cc01f006e041c00c800512fd006608380a5000e25ba007c001003e006c007800d006e041c30a88dd0212238c7dc400f803e041c0078a3d00fa006400289e0801f007c00d8107000a008c012800f1571009612d81071bfe1e743758959024a216a011c005003e041c0238089007a185400382410043140c053400f801e23ea00dc005003600dc00f8107147a011c14b8ab88037007c003801b020e0294002896f12fd006e08380210036001c2f7801f000a2784088825b14aa05ac181830b00460a2c13b82f7001607dc8ce40238c2a36c200ec10700390086083801f0036007600280888037001c30a801f04f20764246810702fe01f200cc007002b076418888a906561f1c2dc82448003044c07f8107000201944fc800b022a001406f80db007a00a400c84d7031226dc00a8a1e803300f40028037153a043c5124001800a0164000809f117a002c00084d301f1000608a801900da27e401e80b7152630145ca80010221))) (q (ReplayFast.packedGroup 2 0x45ee400b80022fa2004c0030011001e08980b50006045404a4003800a003c00380190006007c083808903b214ac009800b17b2003402340138612162c005804701f6025c04c800d89ae026a003c1070002001c00c800300ce007c05181090cf21b94000827900ce14ac0238013004203d2003c003003e) (q (ReplayFast.packedGroup 1 0x1c0018009001a002c00280170001002600180050012314455f8dff0dd61dbc0284009800a001c008800f12de0022007c073009d00060008a8a801b) (ReplayFast.packedGroup 0 0x898107022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40156 : (runProg 6 (evenMask 217) (s40156,get4 s40156 0) p40156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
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
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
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
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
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
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h15 h18 h23 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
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
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4154 u84 84) u107 107),Z7279,(R u1 Z3 1)⟩,⟨(R Z1047 u23 23),(R Z5243 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5798 u107 107) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6554 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4562,(R (R Z7491 u18 18) u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),Z5452,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z5986,Z2198,Z2198⟩,⟨Z3412,(R Z6789 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z430 65),Z4964,(R Z7668 u104 104),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),(R Z5559 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),(R Z6152 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z6918 u18 18),Z3594,Z3594⟩⟩,⟨⟨Z684,(R Z5097 u84 84),(R Z7833 u104 104),Z684⟩,⟨Z1726,(R (R Z5672 u107 107) u109 109),Z1726,Z1726⟩,⟨(R u62 Z2781 62),(R Z6360 u18 18),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3805,(R Z7058 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4339 u109 109),(R Z7354 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5279 u107 107),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u7 Z1984 7),(R Z5821 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6628,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4623 u109 109),(R (R Z7525 u18 18) u28 28),(R Z298 u102 102)⟩,⟨Z1361,(R Z5482 u109 109),Z1361,Z1361⟩,⟨Z2253,Z6030,Z2253,Z2253⟩,⟨Z3452,(R Z6824 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z517 u12 12),(R Z5001 u127 127),(R Z7718 u104 104),(R Z517 u12 12)⟩,⟨Z1582,(R (R Z5583 u117 117) u127 127),Z1582,Z1582⟩,⟨(R u116 Z2589 116),Z6202,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,(R Z6946 u18 18),Z3645,Z3645⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z5134 u84 84) u117 117),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1771,Z5691,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6404,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3858,(R Z7091 u18 18),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4415,(R (R Z7407 u18 18) u80 80),(R u1 Z44 1)⟩,⟨Z1127,Z5305,Z1127,Z1127⟩,⟨(R u38 Z2041 38),(R Z5843 u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3317,Z6713,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z331 71),Z4667,(R (R Z7557 u18 18) u104 104),(R u71 Z331 71)⟩,⟨Z1384,(R Z5504 u117 117),Z1384,Z1384⟩,⟨(R u47 Z2306 47),Z6068,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3510,Z6856,Z3510,Z3510⟩⟩,⟨⟨(R u76 Z592 76),(R Z5030 u109 109),(R Z7750 u28 28),(R u76 Z592 76)⟩,⟨Z1637,(R Z5616 u127 127),Z1637,Z1637⟩,⟨(R u116 Z2644 116),(R Z6256 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3694,(R Z6972 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5165 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R Z5757 u107 107) u117 117),Z1819,Z1819⟩,⟨(R u121 Z2950 121),(R Z6454 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3880,Z7148,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4474,(R (R (R Z7448 u28 28) u80 80) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1203 u23 23),Z5433,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5954,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3352,(R Z6750 u18 18),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4920 u84 84) u127 127),(R Z7607 u104 104),(R u71 Z366 71)⟩,⟨Z1461,Z5525,Z1461,Z1461⟩,⟨(R u47 (R Z2423 u15 15) 47),(R Z6112 u80 80),(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,⟨Z3548,Z6888,Z3548,Z3548⟩⟩,⟨⟨Z628,(R (R Z5053 u117 117) u127 127),Z7783,Z628⟩,⟨(R u65 Z1689 65),Z5638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6316 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3757,Z7003,Z3757,Z3757⟩⟩,⟨⟨(R Z943 u23 23),Z5216,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u116 Z1852 116),Z5777,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6511,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4091 u109 109),(R (R Z7210 u18 18) u104 104),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4199,(R Z7299 u80 80),(R u1 Z7 1)⟩,⟨Z1060,(R Z5249 u107 107),Z1060,Z1060⟩,⟨(R u38 Z1928 38),(R (R Z5803 u107 107) u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6579,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4582,(R (R Z7496 u18 18) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),Z5467,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2206 47),Z5996,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3424,(R Z6800 u18 18),Z3424,Z3424⟩⟩,⟨⟨(R u26 Z459 26),(R Z4971 u109 109),(R Z7689 u28 28),(R u26 Z459 26)⟩,⟨(R u126 Z1546 126),(R Z5564 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2524 57),Z6172,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,Z6924,Z3609,Z3609⟩⟩,⟨⟨Z695,(R (R Z5107 u84 84) u109 109),Z695,Z695⟩,⟨Z1758,(R (R Z5676 u107 107) u117 117),Z1758,Z1758⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6368 u18 18),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3821,(R Z7063 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4371,Z7370,(R u65 Z27 65)⟩,⟨Z1107,(R Z5286 u109 109),Z1107,Z1107⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z5826 u109 109),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u126 Z3204 126),Z6638,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4632 u109 109),(R Z7533 u18 18),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R (R Z5487 u109 109) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u12 12),Z6036,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3470,(R Z6834 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z522 76),Z5015,(R Z7733 u28 28),(R u76 Z522 76)⟩,⟨Z1591,(R Z5590 u109 109),Z1591,Z1591⟩,⟨Z2611,Z6212,Z2611,Z2611⟩,⟨Z3656,(R Z6950 u18 18),Z3656,Z3656⟩⟩,⟨⟨Z811,(R (R Z5149 u84 84) u109 109),Z811,Z811⟩,⟨Z1782,Z5696,Z1782,Z1782⟩,⟨(R u57 Z2938 57),(R Z6412 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3862,Z7103,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4435 u107 107),(R (R Z7418 u80 80) u104 104),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),(R Z5312 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z6723,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z335 7),Z4687,Z7582,(R u7 Z335 7)⟩,⟨Z1390,Z5511,Z1390,Z1390⟩,⟨(R Z2320 u46 46),Z6075,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3519,Z6863,Z3519,Z3519⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5035 u109 109) u127 127),(R Z7758 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5621 u107 107) u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2648 116),Z6271,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3710,Z6981,Z3710,Z3710⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,(R Z5762 u109 109),Z1825,Z1825⟩,⟨(R u121 Z2954 121),Z6468,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3886,Z7154,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4486,(R Z7457 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1212 120),Z5437,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2171,Z5962,Z2171,Z2171⟩,⟨Z3359,(R Z6759 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),Z4930,(R Z7618 u104 104),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),Z5530,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u47 Z2459 47),Z6120,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3566,Z6892,Z3566,Z3566⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5065 u84 84) u109 109),(R Z7798 u104 104),(R Z647 u109 109)⟩,⟨(R u65 Z1698 65),Z5645,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2731,(R Z6327 u80 80),Z2731,Z2731⟩,⟨Z3775,Z7012,Z3775,Z3775⟩⟩,⟨⟨(R Z967 u84 84),Z5223,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1859,(R Z5782 u127 127),Z1859,Z1859⟩,⟨(R u57 Z3020 57),Z6518,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4102,Z7232,Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4239 u117 117),(R Z7303 u80 80),(R u1 Z14 1)⟩,⟨(R Z1074 u117 117),Z5256,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u38 Z1936 38),(R Z5809 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z3120 u128 128),Z6588,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4591 u107 107) u109 109),(R Z7508 u18 18),(R u38 Z267 38)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5472 u127 127),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6004,Z2213,Z2213⟩,⟨Z3430,Z6810,Z3430,Z3430⟩⟩,⟨⟨Z473,Z4985,(R Z7693 u28 28),Z473⟩,⟨Z1560,Z5570,Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R Z6180 u18 18),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z6928,Z3614,Z3614⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5114 u84 84) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1762,(R Z5681 u109 109),Z1762,Z1762⟩,⟨Z2836,(R Z6376 u18 18),Z2836,Z2836⟩,⟨Z3830,(R Z7075 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4391 u109 109),(R Z7378 u104 104),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z5291 u109 109) u127 127),Z1115,Z1115⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R Z5831 u109 109) u127 127),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 Z3208 126),(R Z6656 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4647 u109 109) u127 127),(R Z7545 u18 18),(R u71 Z322 71)⟩,⟨Z1372,Z5492,Z1372,Z1372⟩,⟨(R u76 Z2281 76),(R Z6046 u18 18),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3475,(R (R Z6843 u28 28) u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5021 u107 107) u109 109),(R Z7740 u28 28),(R u76 Z575 76)⟩,⟨(R Z1603 u127 127),Z5596,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2633,Z6220,Z2633,Z2633⟩,⟨Z3670,(R Z6955 u18 18),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5153 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z5701 u127 127),Z1791,Z1791⟩,⟨(R u57 Z2942 57),Z6424,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3868,(R Z7129 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4447,(R (R Z7434 u28 28) u80 80),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),(R Z5423 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R Z5856 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z6731,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R Z4715 u117 117),(R Z7590 u28 28),(R u7 Z339 7)⟩,⟨(R u76 Z1426 76),Z5515,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z6082 u104 104),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3525,Z6870,Z3525,Z3525⟩⟩,⟨⟨Z606,(R Z5041 u127 127),Z7769,Z606⟩,⟨(R u1 Z1663 1),(R Z5626 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6292,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3716,(R Z6987 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5177 u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R (R Z5767 u109 109) u127 127),Z1833,Z1833⟩,⟨(R u121 Z2958 121),Z6478,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3927,Z7182,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4499 u117 117),(R Z7464 u80 80),(R Z163 u12 12)⟩,⟨(R u120 Z1224 120),(R Z5442 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,(R Z5970 u80 80),Z2183,Z2183⟩,⟨Z3376,Z6772,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z404 1),(R Z4936 u127 127),(R Z7643 u28 28),(R u1 Z404 1)⟩,⟨Z1484,(R Z5547 u117 117),Z1484,Z1484⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6132 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3572,(R Z6896 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z652,(R (R Z5069 u84 84) u117 117),Z7804,Z652⟩,⟨(R u65 Z1704 65),(R Z5652 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2740,(R Z6334 u80 80),Z2740,Z2740⟩,⟨Z3782,(R Z7022 u104 104),Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5231 u117 117),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1871,(R (R Z5789 u107 107) u109 109),Z1871,Z1871⟩,⟨(R u57 Z3030 57),(R Z6538 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4115,(R Z7251 u28 28),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4250 u127 127),Z7326,(R u1 Z18 1)⟩,⟨Z1080,(R Z5273 u117 117),Z1080,Z1080⟩,⟨(R (R u38 Z1949 38) u46 46),(R (R Z5816 u107 107) u127 127),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6606,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4607 u107 107) u117 117),(R (R Z7517 u18 18) u104 104),Z294⟩,⟨Z1355,(R (R Z5477 u107 107) u117 117),Z1355,Z1355⟩,⟨Z2245,Z6014,Z2245,Z2245⟩,⟨Z3446,(R Z6819 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z491 u90 90),Z4996,(R Z7707 u104 104),(R Z491 u90 90)⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z5577 u117 117),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u58 58),Z6192,(R (R (R Z2582 u18 18) u52 52) u58 58),(R (R (R Z2582 u18 18) u52 52) u58 58)⟩,⟨Z3620,(R Z6939 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),(R Z5125 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1766,(R (R Z5686 u109 109) u127 127),Z1766,Z1766⟩,⟨(R (R Z2848 u23 23) u56 56),(R (R Z6382 u18 18) u104 104),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3839,(R (R Z7085 u18 18) u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4396,(R (R (R Z7401 u18 18) u28 28) u80 80),(R u1 Z36 1)⟩,⟨Z1123,(R Z5297 u127 127),Z1123,Z1123⟩,⟨(R (R Z2024 u104 104) u111 111),Z5838,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3229,(R Z6676 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z327 71),Z4654,(R Z7551 u18 18),(R u71 Z327 71)⟩,⟨Z1376,(R Z5498 u127 127),Z1376,Z1376⟩,⟨(R u76 Z2286 76),Z6056,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3503,Z6849,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5025 u107 107) u117 117),(R Z7744 u28 28),(R u76 Z582 76)⟩,⟨Z1614,Z5611,Z1614,Z1614⟩,⟨Z2639,(R Z6240 u18 18),Z2639,Z2639⟩,⟨Z3689,Z6964,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5159 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R (R Z5753 u107 107) u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2946 57),(R Z6432 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3876,Z7139,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z88,(R Z4456 u117 117),(R (R Z7444 u28 28) u80 80),Z88⟩,⟨Z1182,(R Z5427 u117 117),Z1182,Z1182⟩,⟨Z2136,(R (R Z5865 u117 117) u127 127),Z2136,Z2136⟩,⟨Z3337,Z6741,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z343 7),(R Z4909 u84 84),Z7599,(R u7 Z343 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5520 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u47 Z2406 47),Z6102,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3534,Z6884,Z3534,Z3534⟩⟩,⟨⟨(R Z621 u15 15),(R Z5046 u127 127),Z7776,(R Z621 u15 15)⟩,⟨(R u1 Z1675 1),(R (R Z5631 u109 109) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6304 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3738,(R Z6995 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z926,(R (R Z5188 u84 84) u117 117),Z926,Z926⟩,⟨(R Z1843 u52 52),Z5772,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2962 121),Z6500,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4054,(R (R Z7197 u80 80) u104 104),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4511 u127 127),(R (R Z7474 u80 80) u104 104),(R u76 Z185 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5447,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2188,Z5978,Z2188,Z2188⟩,⟨Z3385,(R Z6785 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R Z4958 u109 109),Z7654,(R u65 Z422 65)⟩,⟨Z1496,(R Z5552 u107 107),Z1496,Z1496⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),Z6142,(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3579,Z6910,Z3579,Z3579⟩⟩,⟨⟨Z663,(R (R Z5093 u84 84) u107 107),(R Z7818 u104 104),Z663⟩,⟨Z1714,Z5666,Z1714,Z1714⟩,⟨Z2745,(R Z6352 u18 18),Z2745,Z2745⟩,⟨Z3787,(R Z7039 u18 18),Z3787,Z3787⟩⟩,⟨⟨Z1028,(R Z5238 u107 107),Z1028,Z1028⟩,⟨Z1885,(R (R Z5794 u107 107) u109 109),Z1885,Z1885⟩,⟨(R u57 Z3034 57),(R Z6547 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4123 u84 84),(R Z7267 u104 104),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4162 u84 84),(R Z7283 u104 104),(R u1 Z4 1)⟩,⟨(R Z1049 u23 23),Z5245,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5800 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3071,(R Z6568 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4566,(R Z7493 u18 18),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5453 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2200 47),Z5988,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3413,(R Z6795 u18 18),Z3413,Z3413⟩⟩,⟨⟨Z436,(R Z4965 u127 127),(R Z7673 u104 104),Z436⟩,⟨(R u126 Z1536 126),(R Z5560 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2518 57),Z6154,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z6920,Z3596,Z3596⟩⟩,⟨⟨Z685,(R (R Z5101 u84 84) u127 127),(R Z7836 u104 104),Z685⟩,⟨(R u38 Z1729 38),(R Z5673 u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z6362 u18 18) u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3806,Z7060,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4342,(R Z7356 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R Z5281 u107 107) u117 117),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u47 (R u7 Z1986 7) 47),(R (R Z5822 u109 109) u127 127),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u126 Z3197 126),Z6632,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4627 u109 109),(R (R (R Z7526 u18 18) u28 28) u104 104),(R u7 Z302 7)⟩,⟨(R Z1362 u28 28),(R Z5483 u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2254,Z6031,Z2254,Z2254⟩,⟨Z3456,Z6831,Z3456,Z3456⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5012 u107 107),Z7719,(R (R Z518 u12 12) u15 15)⟩,⟨Z1584,(R Z5586 u127 127),Z1584,Z1584⟩,⟨(R u116 Z2590 116),Z6204,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3647,(R Z6947 u18 18),Z3647,Z3647⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5136 u84 84),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1773,(R Z5692 u127 127),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6408,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3859,(R Z7097 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4419 u127 127),(R (R Z7413 u28 28) u80 80),(R u65 Z62 65)⟩,⟨Z1128,(R Z5306 u127 127),Z1128,Z1128⟩,⟨(R Z2055 u56 56),Z5845,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3318,Z6715,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z332 71),(R Z4670 u127 127),(R Z7563 u18 18),(R u71 Z332 71)⟩,⟨Z1386,(R (R Z5505 u117 117) u127 127),Z1386,Z1386⟩,⟨(R u47 Z2308 47),Z6070,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3512,(R Z6858 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5031 u109 109),(R Z7753 u28 28),(R (R u76 Z593 76) u80 80)⟩,⟨Z1643,(R (R Z5617 u107 107) u109 109),Z1643,Z1643⟩,⟨(R u116 Z2645 116),Z6260,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3696,Z6973,Z3696,Z3696⟩⟩,⟨⟨Z897,(R (R Z5166 u84 84) u109 109),Z897,Z897⟩,⟨Z1820,(R Z5759 u107 107),Z1820,Z1820⟩,⟨(R u121 Z2951 121),(R Z6456 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3881,Z7151,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4478 u107 107),(R Z7454 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5434 u107 107),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5956,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,Z6756,Z3353,Z3353⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4925,Z7612,(R (R Z386 u80 80) u104 104)⟩,⟨Z1464,Z5526,Z1464,Z1464⟩,⟨(R u47 (R Z2425 u15 15) 47),(R Z6114 u18 18),(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨Z3550,Z6889,Z3550,Z3550⟩⟩,⟨⟨Z631,(R Z5056 u127 127),(R Z7787 u104 104),Z631⟩,⟨(R u65 Z1692 65),(R Z5639 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2722,(R Z6318 u80 80),Z2722,Z2722⟩,⟨Z3760,Z7009,Z3760,Z3760⟩⟩,⟨⟨Z958,(R Z5218 u117 117),Z958,Z958⟩,⟨Z1853,(R Z5778 u127 127),Z1853,Z1853⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6512,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4092 u109 109),(R Z7217 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4206,(R Z7300 u80 80),(R u1 Z10 1)⟩,⟨Z1070,Z5251,Z1070,Z1070⟩,⟨(R u38 Z1930 38),(R Z5805 u107 107),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6580,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4583,(R Z7497 u18 18),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z5468,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u47 Z2207 47),Z5998,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3425,(R (R Z6801 u18 18) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R Z462 u12 12),(R Z4975 u117 117),(R Z7690 u28 28),(R Z462 u12 12)⟩,⟨Z1553,(R (R Z5565 u109 109) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2525 57),(R Z6174 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3610,Z6925,Z3610,Z3610⟩⟩,⟨⟨Z696,(R Z5108 u84 84),Z696,Z696⟩,⟨(R Z1759 u102 102),(R Z5678 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6370 u18 18),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3823,Z7064,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4374,Z7371,(R u65 Z28 65)⟩,⟨Z1108,(R Z5287 u109 109),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R (R Z5827 u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),Z6652,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4635 u109 109) u117 117),(R Z7535 u18 18),(R u71 Z319 71)⟩,⟨(R Z1366 u28 28),Z5488,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2267 u12 12),Z6040,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3471,(R Z6840 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z525 76),Z5016,(R Z7734 u28 28),(R u76 Z525 76)⟩,⟨Z1600,Z5591,Z1600,Z1600⟩,⟨Z2613,(R Z6214 u104 104),Z2613,Z2613⟩,⟨Z3658,(R Z6952 u18 18),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),(R Z5150 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5697 u127 127),Z1787,Z1787⟩,⟨(R u57 Z2939 57),Z6416,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3863,Z7112,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4439 u109 109),(R Z7419 u80 80),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),Z5419,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R Z5852 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,Z6724,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z336 7),(R Z4691 u127 127),Z7584,(R u7 Z336 7)⟩,⟨Z1391,(R Z5512 u107 107),Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z6076,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R Z6864 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5036,(R (R Z7759 u28 28) u104 104),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5623 u107 107),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2649 116),Z6272,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3712,(R Z6982 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z913 u84 84),(R Z5172 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R Z5763 u109 109),Z1827,Z1827⟩,⟨(R u121 Z2955 121),Z6471,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3899,(R Z7158 u104 104),Z3899,Z3899⟩⟩⟩,⟨⟨⟨Z141,Z4490,(R Z7461 u80 80),Z141⟩,⟨(R u120 Z1217 120),Z5438,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2173,Z5964,Z2173,Z2173⟩,⟨Z3372,Z6760,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),Z4931,Z7619,(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R Z5531 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 Z2461 47),Z6124,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3568,Z6893,Z3568,Z3568⟩⟩,⟨⟨(R Z649 u109 109),(R Z5066 u84 84),Z7799,(R Z649 u109 109)⟩,⟨(R u65 Z1700 65),(R Z5646 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2732,(R Z6328 u80 80),Z2732,Z2732⟩,⟨Z3776,Z7016,Z3776,Z3776⟩⟩,⟨⟨(R Z968 u84 84),(R Z5227 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1860 116),(R Z5784 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3021 57),Z6520,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4107 u117 117),Z7241,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4240 u117 117),(R Z7314 u18 18),(R u1 Z15 1)⟩,⟨(R Z1075 u117 117),(R Z5257 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z1937 38),(R (R Z5810 u107 107) u127 127),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3124,Z6600,Z3124,Z3124⟩⟩,⟨⟨Z268,(R Z4594 u107 107),(R (R Z7512 u18 18) u28 28),Z268⟩,⟨Z1341,(R Z5474 u107 107),Z1341,Z1341⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨Z3441,Z6811,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z477 76),(R Z4987 u117 117),Z7699,(R u76 Z477 76)⟩,⟨Z1566,(R Z5571 u127 127),Z1566,Z1566⟩,⟨Z2560,Z6182,Z2560,Z2560⟩,⟨Z3615,Z6931,Z3615,Z3615⟩⟩,⟨⟨(R Z702 u80 80),(R Z5117 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5682 u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2837,(R Z6378 u18 18),Z2837,Z2837⟩,⟨Z3833,(R Z7076 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4392 u109 109),(R Z7383 u104 104),(R u65 Z33 65)⟩,⟨Z1116,Z5292,Z1116,Z1116⟩,⟨(R u71 Z2016 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3209 126),Z6660,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4649,(R Z7546 u18 18),(R u71 Z324 71)⟩,⟨Z1373,(R Z5493 u127 127),Z1373,Z1373⟩,⟨Z2282,(R Z6048 u18 18),Z2282,Z2282⟩,⟨Z3498,(R Z6844 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z576 76),(R Z5022 u107 107),(R Z7741 u28 28),(R u76 Z576 76)⟩,⟨(R Z1604 u127 127),(R Z5597 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2634 u52 52),Z6232,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3672,(R Z6958 u18 18),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z843 65),(R Z5155 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R Z5703 u117 117),Z1797,Z1797⟩,⟨(R u57 Z2943 57),Z6426,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3873,(R Z7131 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4450,(R Z7437 u80 80),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),Z5424,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z5858 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z6732,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4718 u117 117) u127 127),(R Z7591 u28 28),(R u7 Z340 7)⟩,⟨Z1427,Z5516,Z1427,Z1427⟩,⟨(R u47 Z2402 47),(R Z6084 u104 104),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3527,Z6873,Z3527,Z3527⟩⟩,⟨⟨Z609,Z5042,Z7770,Z609⟩,⟨(R u1 Z1666 1),(R Z5627 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2694 116),(R (R Z6294 u18 18) u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3729,Z6988,Z3729,Z3729⟩⟩,⟨⟨Z917,(R Z5181 u84 84),Z917,Z917⟩,⟨Z1836,Z5768,Z1836,Z1836⟩,⟨(R u121 Z2959 121),Z6480,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3935,(R (R Z7192 u28 28) u80 80),Z3935,Z3935⟩⟩⟩,⟨⟨⟨Z164,(R Z4500 u117 117),(R Z7468 u80 80),Z164⟩,⟨(R u120 Z1228 120),Z5444,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2185,(R Z5972 u80 80),Z2185,Z2185⟩,⟨Z3378,Z6773,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z405 1),Z4954,(R Z7644 u28 28),(R u1 Z405 1)⟩,⟨Z1485,Z5549,Z1485,Z1485⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6136,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3574,Z6897,Z3574,Z3574⟩⟩,⟨⟨Z653,(R Z5071 u84 84),(R Z7808 u104 104),Z653⟩,⟨Z1706,(R Z5663 u107 107),Z1706,Z1706⟩,⟨Z2741,(R Z6336 u80 80),Z2741,Z2741⟩,⟨Z3783,Z7023,Z3783,Z3783⟩⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5233,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z1877 38),(R (R Z5790 u107 107) u109 109),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u57 Z3031 57),(R Z6542 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4119 u127 127),(R (R Z7252 u28 28) u104 104),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4315,Z7337,(R u65 Z19 65)⟩,⟨Z1086,Z5275,Z1086,Z1086⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5817 u109 109),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6610 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4617 u107 107) u127 127),(R Z7518 u18 18),(R Z295 u102 102)⟩,⟨Z1358,(R Z5479 u107 107),Z1358,Z1358⟩,⟨Z2247,Z6016,Z2247,Z2247⟩,⟨Z3447,Z6821,Z3447,Z3447⟩⟩,⟨⟨Z493,Z4997,Z7708,Z493⟩,⟨(R (R Z1579 u15 15) u23 23),Z5579,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R Z6194 u28 28),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,⟨Z3627,(R Z6940 u80 80),Z3627,Z3627⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5129 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1767,Z5687,Z1767,Z1767⟩,⟨(R (R Z2849 u23 23) u56 56),(R (R Z6384 u18 18) u104 104),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3840,(R Z7088 u18 18),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4399,(R (R Z7404 u18 18) u80 80),(R u1 Z37 1)⟩,⟨Z1124,(R Z5299 u117 117),Z1124,Z1124⟩,⟨(R u38 Z2031 38),(R Z5839 u117 117),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u47 Z3230 47),(R Z6688 u104 104),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4659 u117 117),(R (R Z7552 u18 18) u104 104),(R u71 Z328 71)⟩,⟨Z1377,(R Z5499 u117 117),Z1377,Z1377⟩,⟨(R u76 Z2287 76),Z6060,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3505,Z6850,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z586 76),(R Z5027 u107 107),(R Z7747 u28 28),(R u76 Z586 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5612,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),Z6244,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3690,Z6965,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),(R Z5754 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2947 57),Z6434,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3877,Z7145,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4462,(R (R Z7445 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,Z5429,Z1193,Z1193⟩,⟨Z2145,(R Z5868 u127 127),Z2145,Z2145⟩,⟨Z3339,Z6742,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4912 u84 84) u107 107),Z7601,(R u7 Z344 7)⟩,⟨Z1447,Z5522,Z1447,Z1447⟩,⟨(R u47 Z2407 47),Z6104,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3545,Z6885,Z3545,Z3545⟩⟩,⟨⟨(R Z623 u15 15),(R Z5047 u117 117),(R Z7777 u104 104),(R Z623 u15 15)⟩,⟨(R u1 Z1677 1),Z5632,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6308 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3739,(R (R Z6996 u28 28) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R Z938 u23 23),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1846,(R Z5773 u127 127),Z1846,Z1846⟩,⟨(R u121 Z2963 121),Z6506,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4074,(R Z7198 u80 80),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4554 u107 107),(R Z7475 u80 80),(R Z190 u84 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5448,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2193,Z5980,Z2193,Z2193⟩,⟨Z3386,(R Z6786 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),Z4960,Z7661,(R u65 Z424 65)⟩,⟨Z1497,(R (R Z5555 u107 107) u117 117),Z1497,Z1497⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6144,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3589,Z6911,Z3589,Z3589⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5094 u84 84) u109 109),(R Z7823 u104 104),(R (R Z676 u30 30) u46 46)⟩,⟨(R u38 Z1717 38),(R Z5668 u117 117),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2772,(R Z6354 u18 18),Z2772,Z2772⟩,⟨Z3789,Z7047,Z3789,Z3789⟩⟩,⟨⟨Z1032,(R Z5239 u109 109),Z1032,Z1032⟩,⟨Z1888,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1888,Z1888⟩,⟨(R u121 Z3046 121),(R Z6548 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4135 u84 84),(R Z7273 u104 104),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4167 u84 84),(R Z7295 u80 80),(R u1 Z5 1)⟩,⟨Z1051,(R Z5246 u127 127),Z1051,Z1051⟩,⟨(R u38 Z1925 38),(R (R Z5801 u107 107) u127 127),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6572,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4570,(R Z7494 u18 18),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5464 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2202 47),(R Z5990 u28 28),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3415,(R (R Z6796 u18 18) u28 28),Z3415,Z3415⟩⟩,⟨⟨Z440,Z4967,Z7674,Z440⟩,⟨(R u126 Z1541 126),(R Z5561 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2521 57),Z6156,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3606,(R Z6922 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z686,(R Z5103 u84 84),Z7839,Z686⟩,⟨Z1746,(R Z5674 u107 107),Z1746,Z1746⟩,⟨(R u62 Z2790 62),(R (R Z6364 u18 18) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3808,Z7061,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4354 u117 117),(R (R Z7357 u28 28) u104 104),(R u65 Z25 65)⟩,⟨Z1103,(R (R Z5284 u107 107) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z5823 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3198 126),(R Z6634 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4630 u109 109),(R (R Z7527 u18 18) u28 28),(R u7 Z310 7)⟩,⟨(R Z1363 u28 28),(R (R Z5484 u109 109) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z6032,Z2256,Z2256⟩,⟨Z3458,Z6832,Z3458,Z3458⟩⟩,⟨⟨(R Z519 u15 15),(R Z5013 u109 109),Z7722,(R Z519 u15 15)⟩,⟨Z1585,Z5588,Z1585,Z1585⟩,⟨(R u116 Z2599 116),Z6206,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3649,(R Z6948 u18 18),Z3649,Z3649⟩⟩,⟨⟨(R Z782 u15 15),(R (R Z5137 u84 84) u127 127),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1776,Z5693,Z1776,Z1776⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6410 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3860,Z7100,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4422,(R Z7416 u80 80),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),(R Z5308 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5846 u127 127),Z2083,Z2083⟩,⟨Z3319,(R Z6716 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z333 71),(R Z4671 u127 127),Z7572,(R u71 Z333 71)⟩,⟨Z1388,(R Z5508 u127 127),Z1388,Z1388⟩,⟨(R u47 Z2310 47),Z6072,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3515,Z6859,Z3515,Z3515⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5032 u109 109) u117 117),(R (R Z7754 u28 28) u104 104),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1654 u128 128),(R Z5618 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2646 116),Z6264,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3707,Z6975,Z3707,Z3707⟩⟩,⟨⟨Z909,(R (R (R Z5168 u84 84) u109 109) u117 117),Z909,Z909⟩,⟨Z1822,(R (R Z5760 u107 107) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2952 121),Z6460,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3882,Z7152,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4482 u109 109),(R Z7455 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5435 u109 109),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5958,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3355,Z6757,Z3355,Z3355⟩⟩,⟨⟨Z387,Z4927,(R Z7613 u104 104),Z387⟩,⟨(R Z1469 u30 30),Z5527,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 (R Z2427 u15 15) 47),(R Z6116 u18 18),(R u47 (R Z2427 u15 15) 47),(R u47 (R Z2427 u15 15) 47)⟩,⟨Z3563,Z6890,Z3563,Z3563⟩⟩,⟨⟨Z637,(R Z5063 u84 84),Z7793,Z637⟩,⟨(R u65 Z1694 65),Z5641,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2723,(R Z6320 u80 80),Z2723,Z2723⟩,⟨Z3762,Z7010,Z3762,Z3762⟩⟩,⟨⟨(R Z964 u84 84),(R Z5221 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1854 116),(R Z5779 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3018,(R Z6514 u104 104),Z3018,Z3018⟩,⟨Z4093,Z7220,Z4093,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4208,(R Z7301 u80 80),(R u1 Z12 1)⟩,⟨(R Z1072 u117 117),Z5252,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z1931 38),(R (R Z5806 u107 107) u127 127),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u116 Z3105 116),(R Z6584 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4587 u127 127),(R (R Z7502 u18 18) u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5469 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u47 Z2208 47),Z6000,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3427,(R Z6802 u18 18),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z467 76),(R Z4978 u127 127),(R Z7691 u28 28),(R u76 Z467 76)⟩,⟨Z1554,Z5566,Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z6176 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z6926,Z3611,Z3611⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5111 u84 84) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1760 u102 102),(R (R Z5679 u107 107) u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 Z2816 126),(R Z6372 u18 18),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3824,(R (R Z7072 u28 28) u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4376,(R Z7372 u104 104),(R u65 Z29 65)⟩,⟨Z1113,(R (R Z5288 u109 109) u117 117),Z1113,Z1113⟩,⟨(R u47 (R u7 Z1995 7) 47),(R (R Z5828 u109 109) u117 117),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 Z3206 126),(R Z6654 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4643 u109 109),(R Z7539 u18 18),(R u71 Z320 71)⟩,⟨Z1369,Z5489,Z1369,Z1369⟩,⟨Z2279,(R Z6042 u80 80),Z2279,Z2279⟩,⟨Z3472,(R Z6841 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z545 u107 107),(R Z5017 u117 117),(R Z7735 u28 28),(R Z545 u107 107)⟩,⟨(R Z1601 u127 127),Z5592,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2629,(R Z6216 u104 104),Z2629,Z2629⟩,⟨Z3663,(R Z6953 u18 18),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z828 1),(R Z5151 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,(R Z5698 u117 117),Z1788,Z1788⟩,⟨(R u57 Z2940 57),Z6420,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,Z7121,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4443,(R Z7427 u80 80),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),Z5421,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5853 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z6725,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),(R Z4695 u117 117),(R Z7588 u28 28),(R u7 Z337 7)⟩,⟨Z1392,(R Z5513 u109 109),Z1392,Z1392⟩,⟨(R u126 Z2390 126),Z6079,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,Z6865,Z3522,Z3522⟩⟩,⟨⟨Z599,Z5037,(R (R Z7762 u28 28) u104 104),Z599⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5624 u107 107) u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2658,(R Z6276 u104 104),Z2658,Z2658⟩,⟨Z3713,Z6985,Z3713,Z3713⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5174 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,(R (R Z5764 u109 109) u117 117),Z1829,Z1829⟩,⟨(R u121 Z2956 121),Z6472,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3903 u84 84),Z7159,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4494,(R Z7462 u80 80),Z160⟩,⟨Z1222,(R Z5439 u117 117),Z1222,Z1222⟩,⟨Z2177,Z5966,Z2177,Z2177⟩,⟨Z3373,(R Z6764 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z401 1),(R Z4933 u117 117),(R Z7623 u104 104),(R u1 Z401 1)⟩,⟨Z1475,(R Z5542 u107 107),Z1475,Z1475⟩,⟨(R u47 Z2463 47),Z6128,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3569,Z6894,Z3569,Z3569⟩⟩,⟨⟨(R Z650 u109 109),(R Z5067 u84 84),Z7802,(R Z650 u109 109)⟩,⟨(R u65 Z1701 65),(R Z5648 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R (R Z6330 u80 80) u104 104),Z2735,Z2735⟩,⟨Z3778,(R Z7017 u104 104),Z3778,Z3778⟩⟩,⟨⟨Z969,Z5228,Z969,Z969⟩,⟨(R u116 Z1864 116),(R (R Z5785 u117 117) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3022 57),Z6532,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4108 u117 117),Z7242,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4246,(R Z7316 u18 18),(R u1 Z16 1)⟩,⟨Z1076,(R Z5268 u107 107),Z1076,Z1076⟩,⟨(R u38 Z1943 38),(R (R Z5812 u107 107) u117 117),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6602,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z287,(R Z4595 u107 107),(R Z7515 u18 18),Z287⟩,⟨Z1352,(R Z5475 u107 107),Z1352,Z1352⟩,⟨Z2243,(R Z6010 u104 104),Z2243,Z2243⟩,⟨Z3443,Z6812,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z479 76),Z4992,Z7705,(R u76 Z479 76)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5573 u117 117),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2566,Z6184,Z2566,Z2566⟩,⟨Z3616,(R (R Z6936 u28 28) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5119 u84 84) u109 109),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1764 u102 102),(R (R Z5683 u109 109) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2839,(R Z6379 u18 18),Z2839,Z2839⟩,⟨Z3835,(R (R Z7077 u80 80) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4393,Z7384,(R u65 Z34 65)⟩,⟨Z1119,(R Z5294 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6672,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4650,(R (R Z7547 u18 18) u104 104),(R u71 Z325 71)⟩,⟨Z1374,Z5494,Z1374,Z1374⟩,⟨(R u76 Z2283 76),Z6050,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3500,(R Z6847 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z580 76),(R Z5023 u107 107),(R Z7742 u28 28),(R u76 Z580 76)⟩,⟨(R Z1605 u127 127),(R Z5609 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2635 u52 52),(R Z6236 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3675,Z6959,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5156 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),(R (R Z5704 u117 117) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2944 57),Z6427,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3874,(R (R Z7132 u28 28) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4453 u117 117),(R Z7438 u80 80),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),Z5425,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3331,(R Z6733 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4719 u117 117) u127 127),(R (R Z7592 u28 28) u104 104),(R u7 Z341 7)⟩,⟨(R u76 Z1430 76),(R Z5517 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u47 Z2403 47),Z6086,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3531,(R Z6874 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z618,(R Z5043 u117 117),(R Z7771 u104 104),Z618⟩,⟨(R u1 Z1672 1),(R (R Z5628 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2695 116),(R (R Z6296 u18 18) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3733,(R Z6993 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z919,(R (R Z5182 u84 84) u127 127),Z919,Z919⟩,⟨(R Z1839 u52 52),Z5769,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2960 121),Z6492,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3947,(R Z7195 u80 80),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4506,(R (R Z7469 u80 80) u104 104),(R Z166 u12 12)⟩,⟨(R Z1229 u84 84),(R Z5445 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,(R Z5974 u18 18),Z2186,Z2186⟩,⟨Z3382,(R Z6774 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),Z4956,(R Z7645 u28 28),(R u65 Z415 65)⟩,⟨Z1487,(R Z5550 u127 127),Z1487,Z1487⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6138,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3575,Z6900,Z3575,Z3575⟩⟩,⟨⟨Z654,(R (R Z5072 u84 84) u127 127),(R Z7811 u104 104),Z654⟩,⟨Z1712,(R Z5664 u109 109),Z1712,Z1712⟩,⟨Z2743,(R Z6348 u80 80),Z2743,Z2743⟩,⟨Z3784,Z7026,Z3784,Z3784⟩⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5234 u127 127),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z1879 38),(R (R Z5791 u107 107) u109 109),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3032 57),(R Z6544 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4120 u127 127),Z7259,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4319,(R Z7338 u104 104),(R u65 Z20 65)⟩,⟨Z1092,(R (R Z5277 u107 107) u109 109),Z1092,Z1092⟩,⟨Z1977,(R Z5818 u109 109),Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6611 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4618 u107 107) u127 127),(R (R Z7523 u18 18) u28 28),(R Z296 u102 102)⟩,⟨Z1359,(R (R Z5480 u107 107) u127 127),Z1359,Z1359⟩,⟨Z2248,Z6026,Z2248,Z2248⟩,⟨Z3449,Z6822,Z3449,Z3449⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4998 u117 117),Z7712,(R (R Z514 u12 12) u15 15)⟩,⟨Z1580,(R Z5580 u127 127),Z1580,Z1580⟩,⟨(R (R Z2585 u18 18) u58 58),(R Z6196 u28 28),(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3642,(R (R Z6941 u80 80) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5130 u84 84) u109 109),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1768,Z5688,Z1768,Z1768⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6386 u18 18),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3841,(R Z7089 u18 18),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4407 u117 117),(R (R Z7405 u18 18) u80 80),(R u1 Z39 1)⟩,⟨Z1125,(R Z5302 u127 127),Z1125,Z1125⟩,⟨(R u38 Z2032 38),Z5841,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u47 Z3231 47),Z6698,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u71 Z329 71),Z4665,(R Z7553 u18 18),(R u71 Z329 71)⟩,⟨Z1378,Z5501,Z1378,Z1378⟩,⟨(R u76 Z2288 76),(R Z6062 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3506,(R Z6851 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5028 u107 107) u127 127),(R Z7748 u28 28),(R u76 Z587 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5613 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),Z6248,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3691,(R Z6966 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5163 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z5755 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6448,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3878,Z7146,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4466 u127 127),(R (R Z7446 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1194,(R Z5430 u127 127),Z1194,Z1194⟩,⟨Z2151,(R (R Z5871 u117 117) u127 127),Z2151,Z2151⟩,⟨Z3341,(R Z6743 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),(R Z4915 u84 84),Z7605,(R u71 Z361 71)⟩,⟨Z1458,(R Z5523 u107 107),Z1458,Z1458⟩,⟨(R u47 Z2412 47),Z6108,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3546,(R Z6886 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z625 u15 15),(R Z5050 u127 127),Z7778,(R Z625 u15 15)⟩,⟨(R u1 Z1678 1),Z5633,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6310 u28 28) u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3754,(R Z6997 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5192 u84 84) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u116 Z1847 116),Z5774,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2964 121),Z6508,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4076,(R Z7202 u18 18),Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z194,(R Z4555 u107 107),(R Z7478 u80 80),Z194⟩,⟨(R u57 Z1248 57),Z5449,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2194 47),Z5982,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3388,(R Z6787 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),Z4961,(R Z7662 u104 104),(R u65 Z427 65)⟩,⟨Z1498,(R Z5557 u107 107),Z1498,Z1498⟩,⟨Z2507,Z6148,Z2507,Z2507⟩,⟨Z3591,(R Z6912 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5095 u84 84),(R Z7826 u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨(R u38 Z1723 38),Z5670,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 Z2777 62),(R Z6356 u18 18),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3801,(R Z7048 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R Z1044 u23 23),Z5240,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1897,(R Z5796 u107 107),Z1897,Z1897⟩,⟨(R u121 Z3048 121),(R (R Z6550 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4142 u84 84),Z7274,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4171 u84 84),(R (R Z7297 u28 28) u80 80),(R u1 Z6 1)⟩,⟨Z1054,Z5248,Z1054,Z1054⟩,⟨(R u38 Z1927 38),(R Z5802 u107 107),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6576,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4575 u117 117),(R Z7495 u18 18),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5465 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,(R Z5992 u28 28),Z2204,Z2204⟩,⟨Z3422,(R Z6799 u18 18),Z3422,Z3422⟩⟩,⟨⟨(R u26 Z450 26),(R Z4970 u107 107),(R Z7688 u28 28),(R u26 Z450 26)⟩,⟨(R u126 Z1542 126),(R (R Z5562 u109 109) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2522 57),Z6168,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3608,Z6923,Z3608,Z3608⟩⟩,⟨⟨Z687,(R Z5105 u84 84),Z687,Z687⟩,⟨Z1752,(R Z5675 u107 107),Z1752,Z1752⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6366 u18 18),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3809,Z7062,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4367 u127 127),Z7364,(R u65 Z26 65)⟩,⟨Z1105,(R Z5285 u109 109),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3199 126),(R Z6636 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z4631 u109 109),(R Z7532 u18 18),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R Z1364 u28 28),(R Z5486 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z6034,Z2259,Z2259⟩,⟨Z3469,Z6833,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z520 76),Z5014,(R Z7723 u104 104),(R u76 Z520 76)⟩,⟨Z1590,(R Z5589 u107 107),Z1590,Z1590⟩,⟨(R u116 Z2602 116),Z6208,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3651,(R (R Z6949 u18 18) u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z5148 u84 84) u107 107),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1777,(R Z5694 u117 117),Z1777,Z1777⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6411 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3861,Z7101,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4429,(R Z7417 u80 80),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z5848 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,(R Z6717 u18 18),Z3320,Z3320⟩⟩,⟨⟨Z334,(R Z4679 u117 117),(R Z7578 u28 28),Z334⟩,⟨Z1389,Z5509,Z1389,Z1389⟩,⟨Z2313,Z6074,Z2313,Z2313⟩,⟨Z3517,Z6862,Z3517,Z3517⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5034 u109 109),(R Z7755 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5619 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2647 116),Z6268,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3708,Z6976,Z3708,Z3708⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5170 u84 84) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z5761 u109 109),Z1823,Z1823⟩,⟨(R u121 Z2953 121),Z6464,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3883,(R Z7153 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4484 u109 109),(R (R Z7456 u80 80) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1207 u23 23) u56 56),Z5436,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2164,Z5960,Z2164,Z2164⟩,⟨Z3357,Z6758,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),(R Z4928 u107 107),Z7614,(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),(R Z5528 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,Z6118,Z2454,Z2454⟩,⟨Z3564,(R Z6891 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z646,(R (R Z5064 u84 84) u107 107),Z7797,Z646⟩,⟨(R u65 Z1695 65),(R Z5642 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2729,(R Z6324 u80 80),Z2729,Z2729⟩,⟨Z3763,(R Z7011 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z966 u84 84),Z5222,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1858 116),Z5781,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3019 57),(R Z6516 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4094,Z7221,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4227,(R (R Z7302 u80 80) u104 104),(R u1 Z13 1)⟩,⟨(R Z1073 u117 117),(R Z5254 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u38 Z1934 38),(R (R Z5807 u107 107) u117 117),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u116 Z3117 116),Z6586,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z247,(R (R Z4590 u107 107) u109 109),(R Z7506 u18 18),Z247⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z5471,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2209,Z6002,Z2209,Z2209⟩,⟨Z3428,(R Z6808 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z470 76),(R Z4983 u109 109),(R (R Z7692 u28 28) u104 104),(R u76 Z470 76)⟩,⟨Z1557,Z5567,Z1557,Z1557⟩,⟨(R u121 Z2541 121),(R Z6178 u18 18),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z6927 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z700 u80 80),(R Z5113 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1761 u102 102),(R Z5680 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2825,(R Z6374 u18 18),Z2825,Z2825⟩,⟨Z3825,(R Z7074 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4387 u107 107),Z7377,(R u65 Z31 65)⟩,⟨Z1114,(R Z5290 u109 109),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5830 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R Z6655 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4646 u109 109) u127 127),(R (R Z7541 u18 18) u104 104),(R u71 Z321 71)⟩,⟨Z1370,(R Z5490 u117 117),Z1370,Z1370⟩,⟨Z2280,(R Z6044 u80 80),Z2280,Z2280⟩,⟨Z3473,(R Z6842 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z574 76),Z5019,(R (R Z7736 u28 28) u104 104),(R u76 Z574 76)⟩,⟨(R Z1602 u127 127),(R Z5594 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2632,Z6218,Z2632,Z2632⟩,⟨Z3668,(R (R Z6954 u18 18) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z830 1),(R Z5152 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1790,Z5700,Z1790,Z1790⟩,⟨(R u57 Z2941 57),Z6422,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3866,Z7122,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4446,(R Z7428 u80 80),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),(R Z5422 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z5855,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3324,(R Z6726 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z338 7),(R Z4707 u127 127),(R Z7589 u28 28),(R u7 Z338 7)⟩,⟨Z1393,Z5514,Z1393,Z1393⟩,⟨(R u126 Z2393 126),Z6080,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z6869 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z605,Z5040,(R Z7765 u28 28),Z605⟩,⟨Z1659,(R Z5625 u109 109),Z1659,Z1659⟩,⟨Z2665,Z6280,Z2665,Z2665⟩,⟨Z3715,Z6986,Z3715,Z3715⟩⟩,⟨⟨(R Z915 u90 90),(R Z5176 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,(R Z5766 u109 109),Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R Z6476 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3923,(R Z7163 u104 104),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4498 u117 117),(R (R Z7463 u80 80) u104 104),(R Z162 u12 12)⟩,⟨(R u120 Z1223 120),Z5441,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,Z5968,Z2180,Z2180⟩,⟨Z3375,Z6771,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z402 1),Z4935,Z7637,(R u1 Z402 1)⟩,⟨Z1481,Z5544,Z1481,Z1481⟩,⟨Z2472,(R Z6130 u28 28),Z2472,Z2472⟩,⟨Z3570,Z6895,Z3570,Z3570⟩⟩,⟨⟨(R Z651 u109 109),(R Z5068 u84 84),(R Z7803 u104 104),(R Z651 u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5649 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2738,(R (R Z6332 u80 80) u104 104),Z2738,Z2738⟩,⟨Z3780,Z7018,Z3780,Z3780⟩⟩,⟨⟨Z976,Z5230,Z976,Z976⟩,⟨(R Z1866 u104 104),(R Z5788 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3029 57),(R Z6536 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4114,Z7244,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4247,(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨Z1079,(R Z5269 u109 109),Z1079,Z1079⟩,⟨(R (R u38 Z1945 38) u46 46),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6604,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z290,(R Z4603 u107 107),(R Z7516 u18 18),Z290⟩,⟨Z1353,(R Z5476 u107 107),Z1353,Z1353⟩,⟨Z2244,(R Z6012 u104 104),Z2244,Z2244⟩,⟨Z3445,(R Z6813 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z481 76),(R Z4993 u107 107),Z7706,(R u76 Z481 76)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5576 u127 127),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6188,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3619,(R Z6938 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z742 71),(R Z5121 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5685 u109 109),Z1765,Z1765⟩,⟨Z2842,(R Z6380 u18 18),Z2842,Z2842⟩,⟨Z3837,(R Z7078 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z35,Z4395,Z7387,Z35⟩,⟨Z1121,Z5296,Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R (R Z5837 u109 109) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u47 Z3228 47),(R Z6674 u104 104),(R u47 Z3228 47),(R u47 Z3228 47)⟩⟩,⟨⟨(R u71 Z326 71),Z4651,(R Z7548 u18 18),(R u71 Z326 71)⟩,⟨Z1375,(R Z5495 u117 117),Z1375,Z1375⟩,⟨(R u76 Z2284 76),Z6052,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,Z6848,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z581 76),(R Z5024 u107 107),(R (R Z7743 u28 28) u104 104),(R u76 Z581 76)⟩,⟨Z1606,Z5610,Z1606,Z1606⟩,⟨(R Z2637 u52 52),(R Z6238 u18 18),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3677,(R Z6961 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5158 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R Z5707 u127 127),Z1814,Z1814⟩,⟨(R u57 Z2945 57),Z6428,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3875,Z7137,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,(R Z4455 u117 117),(R (R Z7439 u80 80) u104 104),Z87⟩,⟨(R u71 Z1175 71),Z5426,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5862 u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3333,Z6740,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z342 7),(R Z4731 u127 127),(R Z7593 u28 28),(R u7 Z342 7)⟩,⟨(R u76 Z1439 76),Z5519,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u47 Z2404 47),Z6100,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3533,(R Z6877 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R Z620 u15 15),Z5045,Z7772,(R Z620 u15 15)⟩,⟨(R u1 Z1674 1),(R Z5630 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6300 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3735,(R Z6994 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z921,(R (R Z5186 u84 84) u127 127),Z921,Z921⟩,⟨(R Z1842 u52 52),(R Z5770 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2961 121),(R Z6496 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4050 u84 84),(R Z7196 u80 80),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4510 u127 127),(R Z7470 u80 80),(R u76 Z182 76)⟩,⟨Z1235,(R Z5446 u109 109),Z1235,Z1235⟩,⟨Z2187,(R Z5976 u18 18),Z2187,Z2187⟩,⟨Z3384,(R (R Z6783 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R Z4957 u107 107),(R Z7646 u28 28),(R u65 Z418 65)⟩,⟨Z1495,(R (R Z5551 u107 107) u109 109),Z1495,Z1495⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),Z6140,(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3577,Z6905,Z3577,Z3577⟩⟩,⟨⟨Z657,(R Z5090 u84 84),Z7814,Z657⟩,⟨(R u38 Z1713 38),Z5665,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2744,(R Z6350 u18 18),Z2744,Z2744⟩,⟨Z3786,(R Z7027 u104 104),Z3786,Z3786⟩⟩,⟨⟨Z1023,Z5237,Z1023,Z1023⟩,⟨Z1883,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1883,Z1883⟩,⟨(R u57 Z3033 57),(R Z6546 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4121 u84 84),Z7265,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,Z7347,(R u65 Z21 65)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5278 u107 107),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u7 Z1981 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3181 62),Z6614,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4619 u107 107) u127 127),(R (R Z7524 u18 18) u28 28),(R Z297 u102 102)⟩,⟨Z1360,(R Z5481 u109 109),Z1360,Z1360⟩,⟨Z2250,Z6028,Z2250,Z2250⟩,⟨Z3451,Z6823,Z3451,Z3451⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5000,(R Z7713 u104 104),(R (R Z515 u12 12) u15 15)⟩,⟨Z1581,(R Z5582 u117 117),Z1581,Z1581⟩,⟨(R (R (R Z2586 u18 18) u52 52) u58 58),Z6200,(R (R (R Z2586 u18 18) u52 52) u58 58),(R (R (R Z2586 u18 18) u52 52) u58 58)⟩,⟨Z3644,(R Z6942 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z774,(R Z5132 u84 84),Z774,Z774⟩,⟨Z1770,(R Z5689 u117 117),Z1770,Z1770⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6400 u18 18),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3854,(R (R Z7090 u18 18) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4408 u117 117),(R (R (R Z7406 u18 18) u80 80) u104 104),(R u1 Z40 1)⟩,⟨Z1126,(R Z5303 u117 117),Z1126,Z1126⟩,⟨Z2035,(R Z5842 u127 127),Z2035,Z2035⟩,⟨(R Z3233 u64 64),Z6700,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4666,(R Z7556 u18 18),(R u71 Z330 71)⟩,⟨Z1379,(R Z5502 u127 127),Z1379,Z1379⟩,⟨(R Z2289 u107 107),(R Z6064 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3509,Z6852,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z588 76),(R Z5029 u109 109),(R (R Z7749 u28 28) u104 104),(R u76 Z588 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),Z6252,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3692,Z6967,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5756 u107 107),Z1818,Z1818⟩,⟨(R u121 Z2949 121),Z6452,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3879,(R Z7147 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4467 u127 127),(R (R Z7447 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1199,Z5431,Z1199,Z1199⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5895 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3351,Z6744,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),(R Z4919 u84 84),Z7606,(R u71 Z363 71)⟩,⟨Z1459,(R Z5524 u109 109),Z1459,Z1459⟩,⟨(R u47 Z2413 47),(R Z6110 u80 80),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3547,(R Z6887 u18 18),Z3547,Z3547⟩⟩,⟨⟨Z626,(R Z5052 u117 117),(R Z7782 u104 104),Z626⟩,⟨Z1680,Z5636,Z1680,Z1680⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6312 u28 28) u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3756,Z7002,Z3756,Z3756⟩⟩,⟨⟨(R Z942 u23 23),(R Z5214 u109 109),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1848,(R Z5775 u117 117),Z1848,Z1848⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6510,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4086 u107 107),(R Z7204 u18 18),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4559 u109 109),(R (R Z7479 u80 80) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5450 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u47 Z2196 47),Z5984,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3390,(R (R Z6788 u80 80) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),(R Z4962 u117 117),Z7667,(R u65 Z428 65)⟩,⟨(R u126 Z1530 126),(R (R Z5558 u107 107) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2509 57),(R Z6150 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z6913,Z3593,Z3593⟩⟩,⟨⟨Z683,(R Z5096 u84 84),Z7829,Z683⟩,⟨(R u38 Z1724 38),(R Z5671 u127 127),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6358 u18 18),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3803,Z7049,Z3803,Z3803⟩⟩,⟨⟨(R Z1046 u23 23),Z5241,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5797 u107 107),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R (R Z6552 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4150 u84 84),(R Z7278 u104 104),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40156 ok40156)
