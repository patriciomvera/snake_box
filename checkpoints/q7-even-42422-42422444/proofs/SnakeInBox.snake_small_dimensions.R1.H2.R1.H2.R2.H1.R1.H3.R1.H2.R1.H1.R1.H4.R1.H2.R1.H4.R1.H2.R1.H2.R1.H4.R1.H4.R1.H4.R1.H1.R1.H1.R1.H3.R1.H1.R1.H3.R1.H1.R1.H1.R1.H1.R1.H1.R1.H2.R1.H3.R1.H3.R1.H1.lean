import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s37724 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495776267) (lf 90117) (lf 90117)) (node (lf 10773132750418740527108) (lf 9150611980239078457396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736546106405347334) (lf 1130496975025029142) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2056437) (lf 720657308937617428) (lf 2056437) (lf 2056437))) (node (node (lf 42334217707533) (lf 116554675683352) (lf 42334217707533) (lf 42334217707533)) (node (lf 26391299309604) (lf 8043735284817523802176) (lf 26391299309604) (lf 26391299309604)) (node (lf 131955221430416) (lf 1130500274902138922) (lf 131955221430416) (lf 131955221430416)) (node (lf 3211529) (lf 101165807747104) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 8412670146501176623132) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 9150566957436944203852) (lf 1466419) (lf 1466419)) (node (lf 51683154018330) (lf 666607513386516488) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260747) (lf 111063023288394) (lf 3260747) (lf 3260747))) (node (node (lf 10738704524) (lf 9150566939844758159404) (lf 10738704524) (lf 10738704524)) (node (lf 105565935583390) (lf 1130480481410842632) (lf 105565935583390) (lf 105565935583390)) (node (lf 66528037642343) (lf 666609712409772044) (lf 66528037642343) (lf 66528037642343)) (lf 102261695397895))) (node (node (node (lf 1204359) (lf 981879282806915096) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 9150449853951027707962) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 138000118136858) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 972878684514615316) (lf 2007269) (lf 2007269))) (node (node (lf 918828892453707908) (lf 125351439925272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 1080969471202164800) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 138000521297968) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 101166076461092) (lf 3178773) (lf 3178773))) (node (node (lf 117110136283283) (lf 8855464061865049227292) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557179428) (lf 1026937269984690260) (lf 3557179428) (lf 3557179428)) (node (lf 53332690018337) (lf 675614717875765256) (lf 53332690018337) (lf 53332690018337)) (node (lf 102258473893899) (lf 909834881834991684) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 14966595743) (lf 837768491569725492) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744801) (lf 137997836664840) (lf 141300197744801) (lf 141300197744801)) (node (lf 58830449360938) (lf 6272568601973985820684) (lf 58830449360938) (lf 58830449360938)) (lf 1116998268757737483))) (node (node (node (lf 4630814725) (lf 918836583665713176) (lf 4630814725) (lf 4630814725)) (node (lf 12416589989) (lf 8412697184591615311930) (lf 12416589989) (lf 12416589989)) (node (lf 5167988804) (lf 1130507970812559392) (lf 5167988804) (lf 5167988804)) (node (lf 1121531563521802424) (lf 6493992586751244533782) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433759) (lf 810733701276532764) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1080976068271767624) (lf 16040452267) (lf 16040452267)) (node (lf 1098995421161226388) (lf 1130525565012131902) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277089) (lf 8781505954281794551846) (lf 3277089) (lf 3277089))) (node (node (lf 13745439023113) (lf 837764093523214380) (lf 13745439023113) (lf 13745439023113)) (node (lf 3355754518) (lf 119853881753690) (lf 3355754518) (lf 3355754518)) (node (lf 1035953273856082082) (lf 8781397851398063046664) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 837755296490422283)) (node (node (lf 53330676293657) (lf 954862082686779444) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 1130496974353940492) (lf 13624713411) (lf 13624713411)) (node (lf 7449960551) (lf 8191075021639542636556) (lf 7449960551) (lf 7449960551)) (lf 1117009263874179083))) (node (node (node (lf 1122439) (lf 105560230330392) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 9150666026733141884986) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 134701181108260) (lf 5302214727) (lf 5302214727)) (node (lf 17249018049) (lf 855771894291628058) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456905) (lf 864776896805077020) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 7114326088) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 138002266128458) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 7453340386469849055280) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 1035922479140896812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 137451705688242) (lf 126450951569504) (lf 137451705688242) (lf 137451705688242)) (node (lf 61029942616103) (lf 855758702970912776) (lf 61029942616103) (lf 61029942616103)) (lf 1116987273641295883)) (node (node (lf 2886000675) (lf 954862084163272756) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 1130493676355878932) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584202856) (lf 76972793839628) (lf 7584202856) (lf 7584202856)) (lf 131948912312331)))) (node (node (node (node (lf 548871) (lf 864776894657298456) (lf 548871) (lf 548871)) (node (lf 15369281699) (lf 1080962874132480052) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 1130507970141470742) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 6272631656766815633428) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 1080980466318344216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 954868681233039424) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 138000118366250) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 7969849211738563002400) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465171) (lf 8412697168098940895260) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 1080976068271931468) (lf 3557187603) (lf 3557187603)) (node (lf 137453652033738) (lf 828743704423596040) (lf 137453652033738) (lf 137453652033738)) (node (lf 3342687) (lf 130854232637544) (lf 3342687) (lf 3342687))) (node (node (lf 2214846491) (lf 1080958476085887020) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1130485978969063432) (lf 1581121) (lf 1581121)) (node (lf 62129454227529) (lf 6272559594774731063308) (lf 62129454227529) (lf 62129454227529)) (lf 1116994970222804999))) (node (node (node (lf 1597587) (lf 98960878764056) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 1035930175722291258) (lf 6912598055) (lf 6912598055)) (node (lf 99740291233317385788735498) (lf 138001863180314) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040055) (lf 972858889278636052) (lf 2040055) (lf 2040055))) (node (node (lf 647185) (lf 1117019159478976536) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 8855464081656258527296) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 16845832262) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 8781442903887011250214) (lf 3162391) (lf 3162391))) (node (node (lf 117110136283269) (lf 9150620974244193681436) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 1117009263874277460) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510280736) (lf 828750301493461000) (lf 6510280736) (lf 6510280736)) (node (lf 116557292929048) (lf 1071964470836248644) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 999903581619609750) (lf 9150422829054728552500) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 141300197630113) (lf 1130525561388253192) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676941) (lf 765688905285713932) (lf 15906676941) (lf 15906676941)) (lf 125353386082376))) (node (node (node (lf 13221568645) (lf 1026922976333217816) (lf 13221568645) (lf 13221568645)) (node (lf 101166882275492) (lf 1026922976333529146) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758980293) (lf 1130525562998865952) (lf 13758980293) (lf 13758980293)) (node (lf 2105595) (lf 6494019608349008805910) (lf 2105595) (lf 2105595))) (node (node (lf 1187857) (lf 9150395794262824747036) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 1026937269984591944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577716441) (lf 138001863196740) (lf 16577716441) (lf 16577716441)) (node (lf 3211559) (lf 972868785957175334) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346057) (lf 837764095804915756) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622837) (lf 8855464095949909688410) (lf 16711622837) (lf 16711622837)) (node (lf 57181383442468) (lf 765686710423339016) (lf 57181383442468) (lf 57181383442468)) (lf 85768349646859)) (node (node (lf 106113677910173) (lf 1035926877187407924) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 1130507969470382092) (lf 15235375299) (lf 15235375299)) (node (lf 7449927727) (lf 828755799320117260) (lf 7449927727) (lf 7449927727)) (lf 1035947767908483083))) (node (node (node (lf 40133852274697) (lf 116553870278680) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431523) (lf 105559559307328) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1130500274633703462) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 101166210138138) (lf 3187075) (lf 3187075))) (node (node (lf 1450129) (lf 8855301932278463594524) (lf 1450129) (lf 1450129)) (node (lf 16174686383) (lf 125351439925320) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865689) (lf 138003608305758) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178821) (lf 882809992917844030) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236565) (lf 8043699245025388494892) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 136347495776352) (lf 4362592315) (lf 4362592315)) (node (lf 61029808136231) (lf 882780300735184904) (lf 61029808136231) (lf 61029808136231)) (lf 981883680853491719)) (node (node (lf 11208532131) (lf 8412697181293080428596) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1130500273425743892) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194349) (lf 828744804740546580) (lf 16175194349) (lf 16175194349)) (lf 1035953267681312868)))) (node (node (node (node (lf 286739) (lf 1035913683047514136) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 7527136375461634375738) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 137998776188950) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056419) (lf 747678908983590932) (lf 2056419) (lf 2056419))) (node (node (lf 95118293049477) (lf 1035947767908483096) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 8412697187890150195264) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 1130534359763107882) (lf 6107586627) (lf 6107586627)) (node (lf 3260685) (lf 87967910117408) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 9150566931048665137180) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 8855473095452583051340) (lf 12550840499) (lf 12550840499)) (node (lf 6510338127) (lf 666607518621007880) (lf 6510338127) (lf 6510338127)) (node (lf 3285391) (lf 999903577189695550) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 9150611975841031946284) (lf 2080595991) (lf 2080595991)) (node (lf 4362584096) (lf 1130494775062216712) (lf 4362584096) (lf 4362584096)) (node (lf 13282160193960349040712) (lf 7231790286609372577804) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 918839882200645643))) (node (node (node (lf 872488965) (lf 98962489376792) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 918836585008037946) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439491) (lf 138003608223770) (lf 120410416439491) (lf 120410416439491)) (node (lf 991336) (lf 999880488116797460) (lf 991336) (lf 991336))) (node (node (lf 81605370723245044590002182) (lf 774704902646890524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 9150620994035402981440) (lf 7449468967) (lf 7449468967)) (node (lf 396363501956268052) (lf 138003608961118) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3293463) (lf 909828290939273254) (lf 3293463) (lf 3293463))) (node (node (lf 954862087049461892) (lf 7084360466799689891884) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319124) (lf 1035944469642133588) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7181492323) (lf 720650714149552136) (lf 7181492323) (lf 7181492323)) (node (lf 125353386082328) (lf 111057654333510) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 53330676293663) (lf 8043645206227906461748) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231053472) (lf 1130484879725854732) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1957999) (lf 76970511777804) (lf 1957999) (lf 1957999)) (lf 136348502523976))) (node (node (node (lf 11074183301) (lf 1116994970222805016) (lf 11074183301) (lf 11074183301)) (node (lf 101166882259080) (lf 1026922976736215098) (lf 101166882259080) (lf 101166882259080)) (node (lf 112713566560397) (lf 1103475378200330276) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 972878684648833046) (lf 2007277) (lf 2007277))) (node (node (lf 2214731785) (lf 8043618171436002656284) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 1117009263874179144) (lf 62126769446957) (lf 62126769446957)) (node (lf 135254830153938) (lf 1130534361507938372) (lf 135254830153938) (lf 135254830153938)) (node (lf 3326247) (lf 101166479114282) (lf 3326247) (lf 3326247))) (node (node (lf 48930482233353) (lf 8043645201829859950636) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 9150621008329054142554) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307497435301) (lf 101164197134344) (lf 130307497435301) (lf 130307497435301)) (lf 85769020735499)) (node (node (lf 105563922088092) (lf 7822338320538517733428) (lf 105563922088092) (lf 105563922088092)) (node (lf 46734412161093) (lf 1130514566540247052) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957436235982) (lf 101164465569804) (lf 131957436235982) (lf 131957436235982)) (lf 1117012562409111563))) (node (node (node (lf 9740205143286557491204) (lf 126450682888216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102266259734699) (lf 1080969471201968192) (lf 102266259734699) (lf 102266259734699)) (node (lf 1958095) (lf 1130511269750145062) (lf 1958095) (lf 1958095)) (node (lf 3252619) (lf 738678304516898848) (lf 3252619) (lf 3252619))) (node (node (lf 5570207763) (lf 1026906483658915868) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 1080990361923141704) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426767385) (lf 5460866824533992112136) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162439) (lf 1071961177267748926) (lf 3162439) (lf 3162439))) (node (node (lf 144131132739452940) (lf 954857685445673004) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 4228341807) (lf 9150621013826612281444) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846502) (lf 74773770584072) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 98963160465419)) (node (node (lf 11476983971) (lf 1026919677798645812) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 1130525562193559572) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177905) (lf 101165002080276) (lf 16175177905) (lf 16175177905)) (lf 1117018060974129252)))) (node (node (node (node (lf 1106053) (lf 837764092583575576) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 8412580091001303466042) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1130534358420930582) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 765693307493105684) (lf 1859763) (lf 1859763))) (node (node (lf 774704907479523460) (lf 125351037239320) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062946280693907596) (lf 9150566950839874437184) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 138000521019440) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 828755800930730020) (lf 3244303) (lf 3244303))) (node (node (lf 83417800140907063963435012) (lf 1080949679992864796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 981901273442500692) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393756454942) (lf 828744803935240200) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3219847) (lf 972881980096708670) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 1080958476085968940) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 138001058430984) (lf 106115691389089) (lf 106115691389089)) (node (lf 58830516477995) (lf 8191020978444014092300) (lf 58830516477995) (lf 58830516477995)) (lf 1035933476472012864))) (node (node (node (lf 1409392645) (lf 1080962874132037656) (lf 1409392645) (lf 1409392645)) (node (lf 11208532105) (lf 8412670162993851039802) (lf 11208532105) (lf 11208532105)) (node (lf 119860459299010) (lf 1130494776672829472) (lf 119860459299010) (lf 119860459299010)) (node (lf 141303956054201) (lf 720658408449245206) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695889) (lf 9150359765465805717532) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 954875276826345544) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 138004682702958) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277083) (lf 1071957877524906022) (lf 3277083) (lf 3277083))) (node (node (lf 10256524826167014998022) (lf 810742497369554988) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228276247) (lf 1117009263874359380) (lf 4228276247) (lf 4228276247)) (node (lf 15369789635) (lf 7231871349203642138632) (lf 15369789635) (lf 15369789635)) (node (lf 136347495104519) (lf 972888577166475338) (lf 136347495104519) (lf 136347495104519))) (node (node (lf 53328528777233) (lf 864790091615698996) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033730115) (lf 1103472078054785036) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929839) (lf 828750301761896460) (lf 62129856929839) (lf 62129856929839)) (lf 1117004865827602443))) (node (node (node (lf 73735) (lf 981890277923356696) (lf 73735) (lf 73735)) (node (lf 58827026571307) (lf 8855473085556978401338) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906480269) (lf 138001058660388) (lf 15906480269) (lf 15906480269)) (node (lf 901182) (lf 82470351978518) (lf 901182) (lf 901182))) (node (node (lf 10805715085) (lf 9150422815860589019164) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 119853881704520) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135254830153878) (lf 16442523718) (lf 135254830153878) (lf 135254830153878)) (node (lf 3260715) (lf 8781505956480817807402) (lf 3260715) (lf 3260715))) (node (node (lf 50031738724379) (lf 8855301941074556616748) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820228122) (lf 1035953265466703968) (lf 34088820228122) (lf 34088820228122)) (node (lf 9003074083391570215076) (lf 7231979435594699227144) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 837764092583575563)) (node (node (lf 1335331) (lf 9150503893848021368884) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1130485979774369812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080995317645164718) (lf 8191210129628363997196) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126452897726560))) (node (node (node (lf 221195) (lf 954875276826345496) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 8412634137495366893632) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174932173) (lf 1130525563401519142) (lf 16174932173) (lf 16174932173)) (node (lf 3318163) (lf 828759099197227040) (lf 3318163) (lf 3318163))) (node (node (lf 5570256915) (lf 1116978477548503068) (lf 5570256915) (lf 5570256915)) (node (lf 16174817457) (lf 1117024657037197384) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 6051162634893771505672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293511) (lf 118759604551750) (lf 3293511) (lf 3293511))) (node (node (lf 17594132365324) (lf 8412697176895033917484) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691405487) (lf 1080990361923174502) (lf 106115691405487) (lf 106115691405487)) (node (lf 1108016365720846502) (lf 8191327221019652587528) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 102263641669690)) (node (node (lf 1351717) (lf 1116991671688233012) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 137998775828502) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 155653) (lf 1117024657037197323) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 1035926877456089140) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106338197510) (lf 1130500273559961622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007267) (lf 7969714097152671875092) (lf 2007267) (lf 2007267))) (node (node (lf 42334217805837) (lf 1026937269984591896) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309580) (lf 954868680561950784) (lf 26391299309580) (lf 26391299309580)) (node (lf 131955221430416) (lf 138001058709546) (lf 131955221430416) (lf 131955221430416)) (node (lf 3227913) (lf 909828290536620064) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 954848890023739420) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 1026932871938179148) (lf 434227) (lf 434227)) (node (lf 50033282596890) (lf 5903624711100845686792) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293515) (lf 999917876880851032) (lf 3293515) (lf 3293515))) (node (node (lf 10537304204) (lf 1026915279752134700) (lf 10537304204) (lf 10537304204)) (node (lf 864796144299262110) (lf 1103463281693196296) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 62129454243913) (lf 5903624713299868942348) (lf 62129454243913) (lf 62129454243913)) (lf 102263641948218))) (node (node (node (lf 1335431) (lf 94564442800152) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 954865381221662778) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 138000520839194) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 101165002719252) (lf 2007253) (lf 2007253))) (node (node (lf 139275) (lf 1080989262411497496) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 1116998268757999680) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1130534360165761072) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 828755801064947750) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 9150611967044938924060) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179412) (lf 1035944469373648980) (lf 3557179412) (lf 3557179412)) (node (lf 6510329944) (lf 720650709317664776) (lf 6510329944) (lf 6510329944)) (node (lf 105557411430407) (lf 972885277557702724) (lf 105557411430407) (lf 105557411430407))) (node (node (lf 12819095703) (lf 837768493180338228) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 1130514566271811592) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175177957) (lf 6493929530858903093260) (lf 16175177957) (lf 16175177957)) (lf 116553870278663))) (node (node (node (lf 9463472261) (lf 954865381221548056) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 8486484160886587736122) (lf 11879620745) (lf 11879620745)) (node (lf 5167988748) (lf 1130511269347491872) (lf 5167988748) (lf 5167988748)) (node (lf 1153058410180837560) (lf 828753600967917590) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1695903) (lf 8412526031313100505116) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1117004865827602504) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070629994644) (lf 138001460822078) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178789) (lf 882796791127900198) (lf 3178789) (lf 3178789))) (node (node (lf 48929945346069) (lf 8043618180232095678508) (lf 48929945346069) (lf 48929945346069)) (node (lf 4161060886) (lf 1080983764853325914) (lf 4161060886) (lf 4161060886)) (node (lf 1876069) (lf 6494019600652427411464) (lf 1876069) (lf 1876069)) (lf 864776894657298443)) (node (node (lf 53330676293649) (lf 981883680853655604) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 1103478675124649996) (lf 14161584323) (lf 14161584323)) (node (lf 7449960527) (lf 738667311682322444) (lf 7449960527) (lf 7449960527)) (lf 119853210615815))) (node (node (node (lf 1237127) (lf 1080969471201902616) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 918839882200711232) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 137999715991588) (lf 6375989323) (lf 6375989323)) (node (lf 17248952513) (lf 882793492458504218) (lf 17248952513) (lf 17248952513))) (node (node (lf 1187977) (lf 8412580074508629049372) (lf 1187977) (lf 1187977)) (node (lf 106114751783085) (lf 131948912312392) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332377) (lf 1130534361910591562) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260721) (lf 855780693203468336) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897477251082) (lf 94565114118188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451705688234) (lf 1080990361923141728) (lf 137451705688234) (lf 137451705688234)) (node (lf 57731273252903) (lf 8781505937789120135176) (lf 57731273252903) (lf 57731273252903)) (lf 864790088797028363)) (node (node (lf 3422871587) (lf 8855392017465150701620) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 1130494775867523092) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129789796400) (lf 1071933684510670860) (lf 62129789796400) (lf 62129789796400)) (lf 136347495694343)))) (node (node (node (node (lf 155659) (lf 85766739034136) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 1116991671688314932) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745223) (lf 1103489670912180246) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 1117009263874179096) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 8855392024062220468288) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1130514568553513002) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 855771897110446112) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122323) (lf 8486484144393913319452) (lf 46732801122323) (lf 46732801122323)) (node (lf 483379) (lf 1117004865827766348) (lf 483379) (lf 483379)) (node (lf 1126021967331868874) (lf 666607516339306504) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3228009) (lf 882809985267433534) (lf 3228009) (lf 3228009))) (node (node (lf 2214846487) (lf 1116987273641721900) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 137997836304392) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500738633) (lf 6493920523659648335884) (lf 66527500738633) (lf 66527500738633)) (lf 1116994970222805003))) (node (node (node (lf 1597603) (lf 918833285130780696) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 102261695512634) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 16844898330) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023655) (lf 81370840350740) (lf 2023655) (lf 2023655))) (node (node (lf 385031) (lf 131948912394264) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 9150611986836148224064) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 138002266783818) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 855785095410728998) (lf 3211543) (lf 3211543))) (node (node (lf 810733704834072708) (lf 1080949679992946716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 1026937270387376212) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 7231844327605877866504) (lf 1859683) (lf 1859683)) (node (lf 119855827861528) (lf 909834883848290372) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 1318945) (lf 864790089333997620) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 137997836943368) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676909) (lf 101164465209356) (lf 15906676909) (lf 15906676909)) (lf 126452897726536))) (node (node (node (lf 10000375941) (lf 1035930175722176536) (lf 10000375941) (lf 10000375941)) (node (lf 96768164659336) (lf 1035930175722487866) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906480331) (lf 137999447556128) (lf 15906480331) (lf 15906480331)) (node (lf 2056429) (lf 7010528442413815775254) (lf 2056429) (lf 2056429))) (node (node (lf 1140957193) (lf 7084387479601361141788) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 1035944469373550664) (lf 1450033) (lf 1450033)) (node (lf 14967054487) (lf 1103500669115629636) (lf 14967054487) (lf 14967054487)) (node (lf 3227943) (lf 828759099868315690) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 9150422824656682041388) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 9150612001129799385178) (lf 16711688377) (lf 16711688377)) (node (lf 55531914428452) (lf 7231916385199915925512) (lf 55531914428452) (lf 55531914428452)) (lf 1026906486007955484)) (node (node (lf 106113677893777) (lf 98963160629300) (lf 106113677893777) (lf 106113677893777)) (node (lf 1017928978064244931) (lf 1130511268005314572) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 110620845065368920025317422) (lf 765688909446594572) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080983766396960858))) (node (node (node (lf 9739988966106397196292) (lf 119852807815192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082649251) (lf 1026926274868215872) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 12348604442) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 9150449837458353291292) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 1080989262411497544) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769417) (lf 1130534363252768862) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195205) (lf 104465953243198) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236557) (lf 918828888426643500) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592315) (lf 1117024657037197408) (lf 4362592315) (lf 4362592315)) (node (lf 131407143526567) (lf 8781532959386884407304) (lf 131407143526567) (lf 131407143526567)) (lf 981883680853491723)) (node (node (lf 11476967587) (lf 981883681927544884) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1130507970007253012) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248952559) (lf 675621312663830548) (lf 17248952559) (lf 17248952559)) (lf 1035953265466703883)))) (node (node (node (node (lf 548883) (lf 85769020735512) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 7822284280641524072506) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1130514567211335702) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056403) (lf 6494019607249497178132) (lf 2056403) (lf 2056403))) (node (node (lf 112710479093893) (lf 119853881704472) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 8486484164185122619456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 138001058758704) (lf 1745107) (lf 1745107)) (node (lf 3293453) (lf 8781650066171335786528) (lf 3293453) (lf 3293453))) (node (node (lf 29139004465157) (lf 1026906483659112476) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170915) (lf 9150621000632472748108) (lf 12148170915) (lf 12148170915)) (node (lf 6510338079) (lf 5903633718300100444168) (lf 6510338079) (lf 6510338079)) (node (lf 3309935) (lf 104460584534078) (lf 3309935) (lf 3309935))) (node (node (lf 4228112411) (lf 1035922479409578028) (lf 4228112411) (lf 4228112411)) (node (lf 35738289045536) (lf 1130496974085505032) (lf 35738289045536) (lf 35738289045536)) (node (lf 13282196226605860028488) (lf 666609715362562060) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 954868679756480523))) (node (node (node (lf 1409359877) (lf 1026919677798285336) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 918836585679126586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300482) (lf 16845176858) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 991320) (lf 1071938082557460500) (lf 991320) (lf 991320))) (node (node (lf 1187975) (lf 774704904257503260) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 1080969471202246720) (lf 7449600047) (lf 7449600047)) (node (lf 46734747664404) (lf 16443179112) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162395) (lf 972878685722574886) (lf 3162395) (lf 3162395))) (node (node (lf 7822230220957683957892) (lf 810742495758942252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 8855473099850629562452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181459523) (lf 6272631650169745866760) (lf 7181459523) (lf 7181459523)) (node (lf 126452897726488) (lf 999917870841004102) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 18143888220177) (lf 864790090944610356) (lf 18143888220177) (lf 18143888220177)) (node (lf 1153027619828400288) (lf 1130485979237498892) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 62129856929895) (lf 909804095509053452) (lf 62129856929895) (lf 62129856929895)) (lf 1026932871938015243))) (node (node (node (lf 13221666949) (lf 105557948629016) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8855464078357723643962) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1130496975964553252) (lf 130305886871693) (lf 130305886871693)) (node (lf 140754267570412) (lf 101165136936982) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 3288473609) (lf 837755299040804892) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 119853210615880) (lf 62125695672337) (lf 62125695672337)) (node (lf 122060287918230) (lf 138002265882694) (lf 122060287918230) (lf 122060287918230)) (node (lf 3162411) (lf 7231979454286396899370) (lf 3162411) (lf 3162411))) (node (node (lf 396334361072533512) (lf 864785692898099244) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 32439015923739) (lf 1080983764853407834) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820260036) (lf 972878683709308936) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1080949679992307723)) (node (node (lf 864779649745649808) (lf 8043699249423435006004) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55530505183301) (lf 1130525561656688652) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957436235950) (lf 972878683977744396) (lf 131957436235950) (lf 131957436235950)) (lf 125351037239303))) (node (node (node (lf 9740205143287027277830) (lf 7114129432) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102266125508770) (lf 1116998268757803072) (lf 102266125508770) (lf 102266125508770)) (node (lf 14966972619) (lf 137999849930790) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 828753601639006240) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 1035913683047874588) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 1117019159478976584) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885013) (lf 5534653800828964536328) (lf 16711885013) (lf 16711885013)) (node (lf 3211591) (lf 107764488126532) (lf 3211591) (lf 3211591))) (node (node (lf 17594132414484) (lf 954857686116761644) (lf 17594132414484) (lf 17594132414484)) (node (lf 516155) (lf 1080989262411546724) (lf 516155) (lf 516155)) (node (lf 130857387704486) (lf 1071931485487415304) (lf 130857387704486) (lf 130857387704486)) (lf 1116991671687872519)) (node (node (lf 12013887651) (lf 1035926877187604532) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 134700107366420) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248952497) (lf 855765297221812244) (lf 17248952497) (lf 17248952497)) (lf 1117018059967332363)))) (node (node (node (node (lf 1204357) (lf 864785690750451736) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 8486367067296275890234) (lf 15369281669) (lf 15369281669)) (node (lf 58829174317131) (lf 137999446966298) (lf 58829174317131) (lf 58829174317131)) (node (lf 1728691) (lf 7453277320681902964756) (lf 1728691) (lf 1728691))) (node (node (lf 918820095555379332) (lf 7114326040) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062944631225090188) (lf 1026926274868412480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794259) (lf 1130514568956166192) (lf 1794259) (lf 1794259)) (node (lf 3260687) (lf 765702103586127908) (lf 3260687) (lf 3260687))) (node (node (lf 83418980732527781374738436) (lf 1116978477548699676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 837768498751226002) (lf 8412697198885266473044) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14967070927) (lf 7231799291609604079624) (lf 14967070927) (lf 14967070927)) (node (lf 9059893259) (lf 999903577860980798) (lf 9059893259) (lf 9059893259))) (node (node (lf 6375858207) (lf 1116987273641803820) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 1130507969201946632) (lf 141300197744825) (lf 141300197744825)) (node (lf 60480320979018) (lf 666609717644263436) (lf 60480320979018) (lf 60480320979018)) (lf 105560230330379))) (node (node (node (lf 2483134469) (lf 1116991671687872536) (lf 2483134469) (lf 2483134469)) (node (lf 12416589991) (lf 954865382698156090) (lf 12416589991) (lf 12416589991)) (node (lf 119860593516738) (lf 1130496975696117792) (lf 119860593516738) (lf 119860593516738)) (node (lf 1153058410315284696) (lf 7969714098252183502870) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1302663) (lf 7084360458003596869660) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 112156629106760) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 1130511271360757822) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326235) (lf 855775193363628070) (lf 3326235) (lf 3326235))) (node (node (lf 10671546515) (lf 8412526040109193527340) (lf 10671546515) (lf 10671546515)) (node (lf 4228177943) (lf 9150666041026793046100) (lf 4228177943) (lf 4228177943)) (node (lf 15369789603) (lf 747672309632122888) (lf 15369789603) (lf 15369789603)) (node (lf 136348502523928) (lf 999917871512141912) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 53330676293661) (lf 8855301945472603127860) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 1130493675819008012) (lf 5033746499) (lf 5033746499)) (node (lf 7584211047) (lf 7010483400919983849484) (lf 7584211047) (lf 7584211047)) (lf 116557293027412))) (node (node (node (lf 188423) (lf 105559559241752) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 9150620990736868098106) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 1130507971080994852) (lf 130305886822541) (lf 130305886822541)) (node (lf 770110) (lf 972859989864153110) (lf 770110) (lf 770110))) (node (node (lf 11879456909) (lf 864776895194464284) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 1117012562409111624) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135254830104726) (lf 16845176902) (lf 135254830104726) (lf 135254830104726)) (node (lf 3309867) (lf 882798992432857130) (lf 3309867) (lf 3309867))) (node (node (lf 50031738740763) (lf 9150449846254446313516) (lf 50031738740763) (lf 50031738740763)) (node (lf 32438948806682) (lf 125351439925344) (lf 32438948806682) (lf 32438948806682)) (node (lf 1099008066820014244) (lf 855758700689211400) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 981879282806915079)) (node (node (lf 2617548835) (lf 8043735278220454035508) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 137998641610772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407076245678) (lf 855760901994168332) (lf 131407076245678) (lf 131407076245678)) (lf 126450683084811))) (node (node (node (lf 352267) (lf 112156629106712) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 918839884214009920) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174915729) (lf 137999850209318) (lf 16174915729) (lf 16174915729)) (node (lf 3326211) (lf 792721500045443104) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 918820092333621276) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 954875277631717452) (lf 16174686353) (lf 16174686353)) (node (lf 50033349713947) (lf 6272523563778688778248) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342663) (lf 12348883014) (lf 3342663) (lf 3342663))) (node (node (lf 88521223348365) (lf 8486484153190006341676) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 1117019159479009382) (lf 106115691405471) (lf 106115691405471)) (node (lf 62129454243941) (lf 972852293282758664) (lf 62129454243941) (lf 62129454243941)) (lf 981886982408585274)) (node (node (lf 29140078338083) (lf 8486529193584326639668) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027628456416746422278) (lf 1130491477466808342) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987)) (lf 1117019159478976523))))) (node (node (node (node (node (lf 286725) (lf 810733698323546136) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 8855473082258443518004) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 134702523662358) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007251) (lf 8191075026037589147668) (lf 2007251) (lf 2007251))) (node (node (lf 80999653353768227677749252) (lf 1035944469373550616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741830492172) (lf 8412670166292385923136) (lf 24741830492172) (lf 24741830492172)) (node (lf 16107815056) (lf 1130507971483648042) (lf 16107815056) (lf 16107815056)) (node (lf 3260681) (lf 972878685319921696) (lf 3260681) (lf 3260681))) (node (node (lf 945853788350218387) (lf 8855392004271011168284) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3959857203) (lf 1035940071327137868) (lf 3959857203) (lf 3959857203)) (node (lf 137453853434066) (lf 6124985639985762959368) (lf 137453853434066) (lf 137453853434066)) (node (lf 3342667) (lf 118759604682840) (lf 3342667) (lf 3342667))) (node (node (lf 87971467526284) (lf 1035922479141093420) (lf 87971467526284) (lf 87971467526284)) (node (lf 105565935485086) (lf 1130484879457419272) (lf 105565935485086) (lf 105565935485086)) (node (lf 66527500755017) (lf 6051198665889813790732) (lf 66527500755017) (lf 66527500755017)) (lf 102261695397899))) (node (node (node (lf 1597575) (lf 1116987273641295896) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 102261024423994) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 16845832218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007221) (lf 8191237155624174780436) (lf 2007221) (lf 2007221))) (node (node (lf 253969) (lf 1117018059967332376) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 8486529200181396406336) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 138001461477438) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 7010528451209908797478) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670533) (lf 1035913683316555804) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 116555346870356) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332622901280) (lf 6125039683181291503624) (lf 53332622901280) (lf 53332622901280)) (node (lf 105562176487448) (lf 999906875724578884) (lf 105562176487448) (lf 105562176487448))) (node (node (lf 14966579351) (lf 8412553066105004310580) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 1103500665089097736) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175177933) (lf 675616914617319436) (lf 16175177933) (lf 16175177933)) (lf 116557292929096))) (node (node (node (lf 10000343173) (lf 981886979388424216) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 981886980462428218) (lf 12416491657) (lf 12416491657)) (node (lf 42336164282380) (lf 137999447277600) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056411) (lf 747680006213517334) (lf 2056411) (lf 2056411))) (node (node (lf 1695919) (lf 810733701947621404) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 981901273039798344) (lf 16040452263) (lf 16040452263)) (node (lf 14967054547) (lf 1130534361105285182) (lf 14967054547) (lf 14967054547)) (node (lf 3195173) (lf 882796793409601574) (lf 3195173) (lf 3195173))) (node (node (lf 18143619768329) (lf 837764095133827116) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 1117012562409160794) (lf 12953526453) (lf 12953526453)) (node (lf 57731139018789) (lf 7010528434717234380808) (lf 57731139018789) (lf 57731139018789)) (lf 918820090991050763)) (node (node (lf 87045020344130017658339344) (lf 98962489540660) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 1130500272888872972) (lf 15235326147) (lf 15235326147)) (node (lf 7449960495) (lf 828753600296828940) (lf 7449960495) (lf 7449960495)) (lf 119853210615819))) (node (node (node (lf 1368199) (lf 1116998268757737496) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 954868679756546112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1130534359360454692) (lf 7449731147) (lf 7449731147)) (node (lf 141303889133760) (lf 87965628104730) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 11879587985) (lf 8486367050803601473564) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 136347495694408) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426865737) (lf 134704670769240) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309873) (lf 882802290967740464) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 1080958476085690412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 137451504287914) (lf 1117019159478976608) (lf 137451504287914) (lf 137451504287914)) (node (lf 61029808365607) (lf 882780298453483528) (lf 61029808365607) (lf 61029808365607)) (lf 98965106786356)) (node (node (lf 3422904355) (lf 9150539922645040398388) (lf 3422904355) (lf 3422904355)) (node (lf 125908377247941) (lf 1130496974890811412) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584202800) (lf 6124994653782087483412) (lf 7584202800) (lf 7584202800)) (lf 136348502524000)))) (node (node (node (node (lf 286731) (lf 954848888546885656) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 9150666023434607001652) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 1130511268676403222) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023635) (lf 7453223277486374420500) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 119853210615832) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 9150539929242110165056) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704933443) (lf 1130525563669954602) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 882793492593016864) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 981870487788011548) (lf 29139004497941) (lf 29139004497941)) (node (lf 417827) (lf 9150611993433217990732) (lf 417827) (lf 417827)) (node (lf 1826911) (lf 7453151213295266594824) (lf 1826911) (lf 1826911)) (node (lf 3309929) (lf 882809987549134910) (lf 3309929) (lf 3309929))) (node (node (lf 4228128799) (lf 1026915280154820652) (lf 4228128799) (lf 4228128799)) (node (lf 35738289045536) (lf 1130491476527284232) (lf 35738289045536) (lf 35738289045536)) (node (lf 66528037642313) (lf 828743704692031500) (lf 66528037642313) (lf 66528037642313)) (lf 105557948628999))) (node (node (node (lf 873787397950718084) (lf 954862082686615576) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 1080966172667084858) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 134703730999322) (lf 120410416455883) (lf 120410416455883)) (node (lf 2039929) (lf 7969903248337021779988) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 136347495776280) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1035933474525855808) (lf 7449468971) (lf 7449468971)) (node (lf 48384216547396) (lf 134704671424600) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227927) (lf 882806693175001126) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 1116978477548781596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 8855464092651374805076) (lf 101716973625493) (lf 101716973625493)) (node (lf 6913040483) (lf 720650711867850760) (lf 6913040483) (lf 6913040483)) (node (lf 9060483096) (lf 972885278631592004) (lf 9060483096) (lf 9060483096))) (node (node (lf 53328528793629) (lf 7527136372163099492404) (lf 53328528793629) (lf 53328528793629)) (node (lf 1153027620231119024) (lf 1130534357481406472) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906480301) (lf 855760899175301132) (lf 15906480301) (lf 15906480301)) (lf 9060565064))) (node (node (node (lf 11074117765) (lf 102261695397912) (lf 11074117765) (lf 11074117765)) (node (lf 101166211170440) (lf 1080966172667281466) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758980237) (lf 1130534359092019232) (lf 13758980237) (lf 13758980237)) (node (lf 2105589) (lf 855785094336987158) (lf 2105589) (lf 2105589))) (node (node (lf 2214731789) (lf 837755297430192156) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 116555346772040) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577667223) (lf 1130525565414785092) (lf 16577667223) (lf 16577667223)) (node (lf 3260711) (lf 792726999885283370) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233365) (lf 864785691287486508) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261812) (lf 1035947768177016922) (lf 136352328261812) (lf 136352328261812)) (node (lf 57181383196708) (lf 792708305905909768) (lf 57181383196708) (lf 57181383196708)) (lf 1026906483658555403)) (node (node (lf 864779649745649808) (lf 1080962874132201524) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1613893) (lf 134699570216972) (lf 1613893) (lf 1613893)) (node (lf 132507192058063) (lf 792710504929165324) (lf 132507192058063) (lf 132507192058063)) (lf 1117012562409111559))) (node (node (node (lf 79791760533807327459983364) (lf 6443040792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654370) (lf 1035933474257174592) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695947) (lf 138001058676774) (lf 1695947) (lf 1695947)) (node (lf 3219847) (lf 118759604551706) (lf 3219847) (lf 3219847))) (node (node (lf 1543675923) (lf 981870486714122268) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 1117018059967332424) (lf 12953460909) (lf 12953460909)) (node (lf 53332287234073) (lf 134706147213416) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227973) (lf 972881985465417790) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 9150503889449974857772) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 1035953265735155812) (lf 532543) (lf 532543)) (node (lf 135805726941351) (lf 909801896486158344) (lf 135805726941351) (lf 135805726941351)) (lf 98965106982964)) (node (node (lf 12013838499) (lf 8855419039062914973748) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276964839618) (lf 1103489670777962516) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 141303419363505) (lf 7969669061156398088212) (lf 141303419363505) (lf 141303419363505)) (lf 125351439925259)))) (node (node (node (node (lf 548899) (lf 1080949679992307736) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 8043645209526441345082) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 1130525562327777302) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056371) (lf 7010528441314304147476) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835717) (lf 1080983764853276696) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 981890278997311552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 1130507971886301232) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 1071944679627227168) (lf 3162383) (lf 3162383))) (node (node (lf 46732801187861) (lf 1035913683048071196) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 1117004865827848268) (lf 12148170899) (lf 12148170899)) (node (lf 6376087631) (lf 6124994647185017716744) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 1071961172301365310) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 8855473077860397006892) (lf 6375596059) (lf 6375596059)) (node (lf 4362469408) (lf 1130500272620437512) (lf 4362469408) (lf 4362469408)) (node (lf 61030076801099) (lf 7453151215494289850380) (lf 61030076801099) (lf 61030076801099)) (lf 981890277923356683))) (node (node (node (lf 2483101701) (lf 1035926877187244056) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 9150503897146556252218) (lf 11879637157) (lf 11879637157)) (node (lf 113263389532354) (lf 138004682096666) (lf 113263389532354) (lf 113263389532354)) (node (lf 8121024600) (lf 6493974572352735019030) (lf 8121024600) (lf 8121024600))) (node (node (lf 1302673) (lf 8486276978811053899804) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 1116998268758081600) (lf 11879702699) (lf 11879702699)) (node (lf 48384216432660) (lf 16845832296) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163))) (node (node (lf 954862087519248516) (lf 7822230229749414133804) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1098979476296204436) (lf 9150621005030519259220) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7181459491) (lf 6493992579054663139336) (lf 7181459491) (lf 7181459491)) (node (lf 126450682494987) (lf 118754235842630) (lf 126450682494987) (lf 126450682494987))) (node (node (lf 35736342732825) (lf 8412580087702768582708) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 137998104739852) (lf 1597507) (lf 1597507)) (node (lf 7584211051) (lf 999876089398640652) (lf 7584211051) (lf 7584211051)) (lf 112157300195339))) (node (node (node (lf 13221798021) (lf 918839882200645656) (lf 13221798021) (lf 13221798021)) (node (lf 25841543503907) (lf 9150611983537613340730) (lf 25841543503907) (lf 25841543503907)) (node (lf 15906480325) (lf 1103478676735262756) (lf 15906480325) (lf 15906480325)) (node (lf 7449862207) (lf 882787995034877974) (lf 7449862207) (lf 7449862207))) (node (node (lf 3288604689) (lf 837755299711893532) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 1026940568519524424) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568621060246) (lf 134704670638150) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195179) (lf 7453340383171314171946) (lf 3195179) (lf 3195179))) (node (node (lf 32437539397651) (lf 8412580083304722071596) (lf 32437539397651) (lf 32437539397651)) (node (lf 34088820293674) (lf 1117012562409242714) (lf 34088820293674) (lf 34088820293674)) (node (lf 1099008066820260004) (lf 101164197412872) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116978477548142603)) (node (node (lf 105563922088080) (lf 918833286473154612) (lf 105563922088080) (lf 105563922088080)) (node (lf 55531042054213) (lf 137998105378828) (lf 55531042054213) (lf 55531042054213)) (node (lf 1080995317645164718) (lf 101164465848332) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 125353386082400))) (node (node (node (lf 79174032212100) (lf 131948912115736) (lf 79174032212100) (lf 79174032212100)) (node (lf 102266259726498) (lf 7822338327135587500096) (lf 102266259726498) (lf 102266259726498)) (node (lf 16040714443) (lf 1130514568285077542) (lf 16040714443) (lf 16040714443)) (node (lf 3285391) (lf 747685503771656224) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 85769021095964) (lf 5570224147) (lf 5570224147)) (node (lf 132503030833297) (lf 131948912394312) (lf 132503030833297) (lf 132503030833297)) (node (lf 16644776148) (lf 630578716367486984) (lf 16644776148) (lf 16644776148)) (node (lf 3227975) (lf 972885284000301124) (lf 3227975) (lf 3227975))) (node (node (lf 17594132414476) (lf 9150539918246993887276) (lf 17594132414476) (lf 17594132414476)) (node (lf 516143) (lf 1117018059967381604) (lf 516143) (lf 516143)) (node (lf 135255434215590) (lf 7969903241739952013320) (lf 135255434215590) (lf 135255434215590)) (lf 1116991671687872523)) (node (node (lf 15235113123) (lf 98963160825908) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 137998642249748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153054011731837104) (lf 882786895388688404) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 126450951569419)))) (node (node (node (node (lf 1335429) (lf 94562832187416) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 864793390150582330) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 137999715434522) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 792714905257377812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918828891648401540) (lf 131948912312344) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693858444) (lf 1035933474257371200) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728707) (lf 1130522265537675312) (lf 1728707) (lf 1728707)) (node (lf 3293455) (lf 792723701350400036) (lf 3293455) (lf 3293455))) (node (node (lf 99516339626131) (lf 8486529180390187106332) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 981901274113589332) (lf 1482805) (lf 1482805)) (node (lf 14967070879) (lf 675614715594063880) (lf 14967070879) (lf 14967070879)) (node (lf 126452897726475) (lf 8781650082664010203198) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 10805829783) (lf 9150666019036560490540) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 1130511267736879112) (lf 106115691323553) (lf 106115691323553)) (node (lf 60480320978986) (lf 8781316788803793485836) (lf 60480320978986) (lf 60480320978986)) (lf 1080969471201902599))) (node (node (node (lf 2483200005) (lf 864793387331960856) (lf 2483200005) (lf 2483200005)) (node (lf 11879637129) (lf 9150539925943575281722) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 1130500274231050272) (lf 1679437) (lf 1679437)) (node (lf 1153058410315284664) (lf 720658410730946582) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1433735) (lf 810733699665920028) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1035940071326974024) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070630109380) (lf 138001460543550) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178785) (lf 8191210143922015158310) (lf 3178785) (lf 3178785))) (node (node (lf 86871553228934) (lf 9150395803058917769260) (lf 86871553228934) (lf 86871553228934)) (node (lf 4161159206) (lf 1026940568519573594) (lf 4161159206) (lf 4161159206)) (node (lf 15504007363) (lf 7969741112153366380552) (lf 15504007363) (lf 15504007363)) (node (lf 774704900767711243) (lf 1071975465952804952) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 35736342700049) (lf 9150449850652492824628) (lf 35736342700049) (lf 35736342700049)) (node (lf 5570650179) (lf 1130494775330652172) (lf 5570650179) (lf 5570650179)) (node (lf 62129856897103) (lf 7231844329804901122060) (lf 62129856897103) (lf 62129856897103)) (lf 1026937269984591883))) (node (node (node (lf 319495) (lf 1026926274868150296) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 1080966172667363386) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062962225558880396) (lf 1130514568150859812) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7382745150) (lf 1071939182069088278) (lf 7382745150) (lf 7382745150))) (node (node (lf 1187981) (lf 7822284264148849655836) (lf 1187981) (lf 1187981)) (node (lf 11216124835161333678096) (lf 125351037239368) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777753) (lf 138004682096710) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 972878686393663536) (lf 3178801) (lf 3178801))) (node (node (lf 50031738707987) (lf 981879282807144492) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 1080989262411497568) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 7969849198544423469064) (lf 1892455) (lf 1892455)) (lf 94565113888779)) (node (node (lf 2885984291) (lf 954862083492184116) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 1130491477332590612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974385) (lf 882782497476739084) (lf 1974385) (lf 1974385)) (lf 9060565088))) (node (node (node (lf 614411) (lf 1117004865827602456) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 8855355995265201438784) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107815116) (lf 1130534359494672422) (lf 16107815116) (lf 16107815116)) (node (lf 3350935) (lf 855785095008075808) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 9150503880653881835548) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 9150539935839179931724) (lf 132504104607889) (lf 132504104607889)) (node (lf 51683154083914) (lf 6493884492663606050824) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162443) (lf 130854232637510) (lf 3162443) (lf 3162443))) (node (node (lf 87971467526284) (lf 981879283881033772) (lf 87971467526284) (lf 87971467526284)) (node (lf 864796144299262110) (lf 9150666050922397696102) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500755045) (lf 1071931485487693832) (lf 66527500755045) (lf 66527500755045)) (lf 981886979388424203)) (node (node (lf 29140078338053) (lf 1026919678201331764) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 1130493676490096662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6577340466) (lf 7010483405318030360596) (lf 6577340466) (lf 6577340466)) (lf 131948912394251))))) (node (node (node (node (node (lf 548869) (lf 837755296490422296) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 9150620987438333214772) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 138001058545686) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007219) (lf 720657311219318804) (lf 2007219) (lf 2007219))) (node (node (lf 81000833945388945089052676) (lf 116555346771992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 8486457142587358347328) (lf 97318390292645) (lf 97318390292645)) (node (lf 16107798672) (lf 1130511270018580522) (lf 16107798672) (lf 16107798672)) (node (lf 3293449) (lf 101165808025632) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 112157300359244) (lf 3557187619) (lf 3557187619)) (node (lf 137453853434058) (lf 6493920521460625080328) (lf 137453853434058) (lf 137453853434058)) (node (lf 3318163) (lf 1071975470918910040) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 94565114314796) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 1103464381204840456) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642341) (lf 6124985642184786214924) (lf 66528037642341) (lf 66528037642341)) (lf 1080966172666970123))) (node (node (node (lf 1335443) (lf 864790088797028376) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1026922976333332538) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 138001460477978) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712130791) (lf 882786897804951572) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 1080990361923141656) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 1026926275271098432) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369429) (lf 16443179078) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326229) (lf 828759099599880230) (lf 3326229) (lf 3326229))) (node (node (lf 117110136348821) (lf 8855473069064303984668) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 1080980466318442580) (lf 3557064724) (lf 3557064724)) (node (lf 6510329888) (lf 6493974564656153624584) (lf 6510329888) (lf 6510329888)) (node (lf 9060286488) (lf 107759119417412) (lf 9060286488) (lf 9060286488))) (node (node (lf 14966841503) (lf 837768493851426868) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 1130522262853320712) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175177901) (lf 675616916899020812) (lf 16175177901) (lf 16175177901)) (lf 9060483144))) (node (node (node (lf 11074084997) (lf 102261024309272) (lf 11074084997) (lf 11074084997)) (node (lf 12416589961) (lf 9150566947541339553850) (lf 12416589961) (lf 12416589961)) (node (lf 5167939596) (lf 1130514567882424352) (lf 5167939596) (lf 5167939596)) (node (lf 2056379) (lf 747680008495218710) (lf 2056379) (lf 2056379))) (node (node (lf 927837191354318982) (lf 8855247889082935050268) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 116554675683400) (lf 16040583343) (lf 16040583343)) (node (lf 14564352151) (lf 134703328313412) (lf 14564352151) (lf 14564352151)) (node (lf 3162407) (lf 91266445000742) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233367) (lf 8486340038001930223660) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184565) (lf 1026940568922259546) (lf 136902151184565) (lf 136902151184565)) (node (lf 57181383442500) (lf 765686708141637640) (lf 57181383442500) (lf 57181383442500)) (lf 981870486713761803)) (node (node (lf 87046200935750735069642768) (lf 1026919677798449204) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 138001058463756) (lf 14161633475) (lf 14161633475)) (node (lf 7449927759) (lf 747674508655378444) (lf 7449927759) (lf 7449927759)) (lf 1035947770123173978))) (node (node (node (lf 1122313) (lf 112155286896664) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 981890277923422272) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1130496976098770982) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 999887084514967578) (lf 3162371) (lf 3162371))) (node (node (lf 1319057) (lf 864776897476165660) (lf 1319057) (lf 1319057)) (node (lf 12953460911) (lf 1035953265466703944) (lf 12953460911) (lf 12953460911)) (node (lf 48933972287513) (lf 1130534362850115672) (lf 48933972287513) (lf 48933972287513)) (node (lf 3350935) (lf 96764003139632) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1116987273641525292) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 131948912394336) (lf 1564735) (lf 1564735)) (node (lf 56631493189671) (lf 7969876220142187741192) (lf 56631493189671) (lf 56631493189671)) (lf 918833285130780683)) (node (node (lf 6644129827) (lf 981883681256456244) (lf 6644129827) (lf 6644129827)) (node (lf 117111747289221) (lf 1103478675661520916) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584153648) (lf 6493929535256949604372) (lf 7584153648) (lf 7584153648)) (lf 136347495694347)))) (node (node (node (node (lf 548875) (lf 1026906483658555416) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 864793387868880954) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 134700241305622) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 1026940568519524376) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 981890278326222912) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 138000118644778) (lf 5704933395) (lf 5704933395)) (node (lf 3244301) (lf 882793494874718240) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 8855419025868775440412) (lf 46731190542357) (lf 46731190542357)) (node (lf 417811) (lf 1035940071595622476) (lf 417811) (lf 417811)) (node (lf 6510338139) (lf 7969660047360073564168) (lf 6510338139) (lf 6510338139)) (node (lf 3342697) (lf 8781532989073698357310) (lf 3342697) (lf 3342697))) (node (node (lf 6375612447) (lf 8855464070661142249516) (lf 6375612447) (lf 6375612447)) (node (lf 4362584112) (lf 1130493675550572552) (lf 4362584112) (lf 4362584112)) (node (lf 13282196226605860044900) (lf 7010429357724455305228) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 105562176553024))) (node (node (node (lf 1089541) (lf 981883680853491736) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 1116994970222919738) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 138002265882650) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121024600) (lf 909808495569223700) (lf 8121024600) (lf 8121024600))) (node (node (lf 647215) (lf 1117024657037197336) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 8855473088855513284672) (lf 4228243495) (lf 4228243495)) (node (lf 48384216547348) (lf 138003206307928) (lf 48384216547348) (lf 48384216547348)) (node (lf 3277079) (lf 101166210400294) (lf 3277079) (lf 3277079))) (node (node (lf 954862087519248530) (lf 9150666010240467468316) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098979476296319140) (lf 9150611997831264501844) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7181475939) (lf 7969714090555602108424) (lf 7181475939) (lf 7181475939)) (node (lf 6442647563) (lf 1071964470836527172) (lf 6442647563) (lf 6442647563))) (node (node (lf 35736342749209) (lf 7822284277342989189172) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231119008) (lf 1103463281961631756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1080994217999302828) (lf 882782497342177292) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 131950455947336))) (node (node (node (lf 13221601413) (lf 1080966172666970136) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275464) (lf 1116994970223116346) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886871749) (lf 1130494776941264932) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105581) (lf 101165136658454) (lf 2105581) (lf 2105581))) (node (node (lf 3288473613) (lf 7527109337371195686940) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 1080980466318344264) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716375) (lf 138001863475268) (lf 16577716375) (lf 16577716375)) (node (lf 3309863) (lf 972878685991010346) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 7822284272944942678060) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 8855473103149164445786) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 855785093397463048) (lf 125909316706469) (lf 125909316706469)) (lf 1035913685262712860)) (node (node (lf 88521290514576) (lf 1116991671688036404) (lf 88521290514576) (lf 88521290514576)) (node (lf 42336097181763) (lf 137998105100300) (lf 42336097181763) (lf 42336097181763)) (node (lf 132507192058031) (lf 792710507210866700) (lf 132507192058031) (lf 132507192058031)) (lf 1117012563415990362))) (node (node (node (lf 9740205138888510980100) (lf 125351037042712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95669055742114) (lf 105560230395968) (lf 95669055742114) (lf 95669055742114)) (node (lf 1827023) (lf 1130507971215212582) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 828752502127362080) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 85768350007324) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 126450951569480) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769369) (lf 138004682096744) (lf 66526963769369) (lf 66526963769369)) (node (lf 3342661) (lf 104465953521726) (lf 3342661) (lf 3342661))) (node (node (lf 18143888187405) (lf 8043735273822407524396) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 8855473108646722584676) (lf 4362592303) (lf 4362592303)) (node (lf 135255904018658) (lf 972852292208869384) (lf 135255904018658) (lf 135255904018658)) (lf 1026919677798285323)) (node (node (lf 15235063971) (lf 9150566944242804670516) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 1130522263658627092) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175194289) (lf 675621314945531924) (lf 16175194289) (lf 16175194289)) (lf 1080989262411497483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548142616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 864793389479493690) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745161) (lf 137998776467478) (lf 57730333745161) (lf 57730333745161)) (node (lf 1859795) (lf 7453250299084138692628) (lf 1859795) (lf 1859795))) (node (node (lf 112711552966797) (lf 1117012562409111576) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 8855419045659984740416) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 1130511270421233712) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 828753601907441700) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122309) (lf 85769021292572) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824099) (lf 9150666036628746534988) (lf 12550824099) (lf 12550824099)) (node (lf 6376087583) (lf 6493929528659879837704) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 909831585313407038) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 9150620983040286703660) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 134702523547656) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076604459) (lf 7969660049559096819724) (lf 61030076604459) (lf 61030076604459)) (lf 105559559241739))) (node (node (node (lf 4630585349) (lf 98963160465432) (lf 4630585349) (lf 4630585349)) (node (lf 12416508069) (lf 954865382027067450) (lf 12416508069) (lf 12416508069)) (node (lf 119860593524939) (lf 1130493677161185312) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905775325369) (lf 828750302432985110) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433745) (lf 8855211860285916020764) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 9150666030031676768320) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 134706147819630) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244315) (lf 101166210678822) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 8043591158634331406380) (lf 1237015) (lf 1237015)) (node (lf 4228276263) (lf 1080980466318524500) (lf 4228276263) (lf 4228276263)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (node (lf 131950455947288) (lf 130849266532422) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 53328528777241) (lf 8486367063997741006900) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 1130491476795719692) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929871) (lf 1071933684510310412) (lf 62129856929871) (lf 62129856929871)) (lf 1080976068271767563))) (node (node (node (lf 1105927) (lf 954868679756480536) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 1035930175990972474) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758931085) (lf 1130500274499485732) (lf 13758931085) (lf 13758931085)) (node (lf 901214) (lf 882787997316579350) (lf 901214) (lf 901214))) (node (node (lf 9731940489) (lf 8855274910680699322396) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 1035947767908483144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254427451542) (lf 138003608223814) (lf 135254427451542) (lf 135254427451542)) (node (lf 3244331) (lf 855777394668585002) (lf 3244331) (lf 3244331))) (node (node (lf 50029725442067) (lf 864785693569187884) (lf 50029725442067) (lf 50029725442067)) (node (lf 34088820293658) (lf 9150666044325327929434) (lf 34088820293658) (lf 34088820293658)) (node (lf 1099004218327990436) (lf 1071957875511640072) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 837764092583575559)) (node (node (lf 105563922071696) (lf 918833287144243252) (lf 105563922071696) (lf 105563922071696)) (node (lf 55531042086981) (lf 1130534357749841932) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957436039342) (lf 7453340366678639755276) (lf 131957436039342) (lf 131957436039342)) (lf 125351037239307))) (node (node (node (lf 106507) (lf 136347495497752) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8043699256020504772672) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1130522264866586662) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 7010528447911373914144) (lf 3293443) (lf 3293443))) (node (node (lf 3422773267) (lf 1080949679992668188) (lf 3422773267) (lf 3422773267)) (node (lf 12953460881) (lf 136347495776328) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 5903588682303826657288) (lf 1794139) (lf 1794139)) (node (lf 3260743) (lf 107764488405060) (lf 3260743) (lf 3260743))) (node (node (lf 15944663597068) (lf 981879283209945132) (lf 15944663597068) (lf 15944663597068)) (node (lf 516127) (lf 9150666049822886068324) (lf 516127) (lf 516127)) (node (lf 135255904018598) (lf 909801898499457032) (lf 135255904018598) (lf 135255904018598)) (lf 864793387331960843)) (node (node (lf 8338730055520019054755) (lf 1080962874132398132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 1130534358286712852) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 811091) (lf 81368558288916) (lf 811091) (lf 811091)) (lf 1080990361923141643)))) (node (node (node (node (lf 1597573) (lf 954857684640038936) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 8855301948771138011194) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 137999849668634) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 855785094202769428) (lf 2040053) (lf 2040053))) (node (node (lf 918828892453732493) (lf 136347495694360) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1433647) (lf 105560230592576) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 1130525564072607792) (lf 1728659) (lf 1728659)) (node (lf 3326223) (lf 855785095276511268) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670547) (lf 1026906484061798428) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 9150566961834990714964) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610177917086) (lf 7969669054559328321544) (lf 122610177917086) (lf 122610177917086)) (node (lf 85770966892568) (lf 1071961172301643838) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 12819112095) (lf 7084387492795500675124) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744817) (lf 134699301781512) (lf 141300197744817) (lf 141300197744817)) (node (lf 60480320782378) (lf 6051207673089068548108) (lf 60480320782378) (lf 60480320782378)) (lf 1080969471201902603))) (node (node (node (lf 4630683653) (lf 102259413696536) (lf 4630683653) (lf 4630683653)) (node (lf 12416508041) (lf 981886979791339578) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 138001058627616) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445854497302812229816) (lf 6272631657866327261206) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1695879) (lf 8043591149838238384156) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 112157300195400) (lf 12819226795) (lf 12819226795)) (node (lf 1098997070630109332) (lf 1130514569895690302) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244321) (lf 855775195645329446) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768341) (lf 7084387488397454164012) (lf 18143619768341) (lf 18143619768341)) (node (lf 4161159190) (lf 1035947767908532314) (lf 4161159190) (lf 4161159190)) (node (lf 15504007331) (lf 747672311913824264) (lf 15504007331) (lf 15504007331)) (lf 810733698323546123)) (node (node (lf 53328528744465) (lf 918833285130944564) (lf 53328528744465) (lf 53328528744465)) (node (lf 6644392003) (lf 1103475376589717516) (lf 6644392003) (lf 6644392003)) (node (lf 7584211023) (lf 720652910891106316) (lf 7584211023) (lf 7584211023)) (lf 1117009264881107028))) (node (node (node (lf 581639) (lf 1035933474257109016) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1116994970223198266) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1130525563267301412) (lf 1695823) (lf 1695823)) (node (lf 17249018097) (lf 101165807435802) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805715081) (lf 8043645193033766928412) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333661712) (lf 126450683084872) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287332425) (lf 1130525565817438282) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211569) (lf 101166881767472) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 94564443029548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998078634) (lf 1117018059967332448) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 61029942616135) (lf 8191210127429340741640) (lf 61029942616135) (lf 61029942616135)) (lf 1116987274648551468)) (node (node (lf 3422855203) (lf 8412670159695316156468) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289283) (lf 1103472078591655956) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856913457) (lf 909804095509413900) (lf 62129856913457) (lf 62129856913457)) (lf 7114326027))) (node (node (node (lf 1155085) (lf 981901273039798296) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 9150503900445091135552) (lf 26941055082509) (lf 26941055082509)) (node (lf 13826097296) (lf 1103478677137915946) (lf 13826097296) (lf 13826097296)) (node (lf 3178761) (lf 882806692772347936) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 954848889352650780) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 981896875395989580) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51683154083866) (lf 630578719320277000) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195211) (lf 972888582535184458) (lf 3195211) (lf 3195211))) (node (node (lf 10738704532) (lf 8855419034664868462636) (lf 10738704532) (lf 10738704532)) (node (lf 105565935583406) (lf 1117024657037197418) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731273498697) (lf 5534689831825006821388) (lf 57731273498697) (lf 57731273498697)) (lf 1026922976333217803)) (node (node (lf 55528894341157) (lf 8855464075059188760628) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 1130494776001740822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2023669) (lf 7231844334202947633172) (lf 2023669) (lf 2023669)) (lf 136347495776263))))))
set_option maxRecDepth 524288 in
private def p37724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9c323837f07120b747f7c5df191d3f3e38886b884af00ac00e864b05860fe414b82590c92191c322822f06fe3eec1c38389013a02640618187034e068c0cf843d02ce10ec1d9823f0bea3f3c12b8c0317fa2fe46098c1504f2165c27c897c84af016c7f7859704ae26642dd899284af165c232864504ae09e460e8c5f18c613e42ef8b5284af30f46118b95193e051406882569f9f3f3c6004fef855a01ec64d8c5d188e337c13c80d508d63f327e7cc3b190230846468c8b01aa0a9c03c80f308d613e400443f98c8e403a12cc64b0c8e09641fc8fcf05863fbc14b900f83e209d2805c55d08053fee3238ffa9f9f0fe412c864b0c8e402c0c38fcf189a097414b900d857e0e1a805d00b19463fbe3238fef06fd402e1fc8c7d04b209dc32582cb052e0afc61a80792016400406a8c4d1ff232e2805c647057e09d40118fbb08be3efc06381a719d54006151805d0c8e401c7e643f987f2061c80082590516324403d828f19460a840d38ceb1f7e068c60c805b033e313406a80b10d2a19a436e827705ae4026323900787120dfa1fcc64707f23f56161838687f3400412c828f1946401c5d680d30516324463e81e100ba0fe40b38c35009a3eec04d82a100f609dc323837f07120b5c36e866908ae113433386d319a2338c12f80370772055400b43f99faa0fe48038bac87f3400412c828b19223fac1618c7d03c202f41478ca3054201ec323837f07120fe2803c2451971401638b86c6a0032f5c12c8ffd04ba313406680770c964004648829b200a069c0d18ceb183230d48048145200d402602d8fbf1f9e3fcc05882a9046a31f2802c2591ffa0ae43239004a00f090c5d650059fde0e0a801c7190d6940065eb82591ffa097462680cd1f9e0ae403b82770c8e1914143827518ca00ac01d8c3502d6021434586690d6640041c180c3034e068c21d8ceb1832338c07984f902c1400612c8fef1ffb192c3238299053a0afc7fe4fff853a3ff60f582749fef1c5c37847018d6a19d638c86968013058435a86b90cda19d434b870101620024211425d833e191c15c839d0705096612e8cb884af03cc02d807b0c8e19147f980b104ae09640af8a450d66143c33486bd038d3fce079805b1fe53f9606a81c501623f1c35e425d9fb63244323825d00c202ec05e8bad07063fe41cb8c4d1fee328a12ec6471fca3fe412e8ca31ff70e5c1bf4ff98c8e067c1cc838284bb3f6c648825d04f231947f28c4d048a2eb47fbc05901aa3f3c150807b1fd6069c0d18ceb183230d47df814501e63fd60588ff38d323fb633886ad02713f9612e8fdb192201ec32380b701820a7c16182b918fa328c0f0827904f631945eb804d0132059c1bf8389073231341fc824517590fe61fc814b028a2fdc60c8fd781f604f21fcc0d51f9e01740e286bd0d7e19a433886950d8e1a0c058822b00e60fe466e4fc58d521c5c33f475b8e321a8a12ec6471fca0dfc323838707123f6c64886450c8e3fb44a1897d04ba1d6c7eb807b018a0ae46518fc5189a0e6465c4fed9fb63fb46484fef872e32e27f6cfdd07123f947eb864500f63fbc6758feb018a0a7c16182b918fa328c02e8fec9fdf01ec7ee83891fca3f5c32383871f7e1914062829f05860ae463e8ca3186a01747e684f9019e3fbc6714ff1889a10da7f7c437089a2f5a7f6cfc51eba31327f5c647070d3fa633c86ce9fcf14bc2cd4fe58c2618247f1c1a70346136a7f0c6cf1fbf02c433c869c9fbb191c1bf4fdb8c8e3f6615f82709faf3f3c7eacc4d19723f4e3238fd187320dfa7e7c18918693f3616b8fcb81623f2636e8fc78e2e1a527e2c64501aa0b5c36e86690d2a02c47df851f19d53f0e0b3816902d62fdc5eb8fc1809602627dfc46719b93ef632380bb017a0e1a7ddc6471f7302d47dbc0b7070d3ed625d8130870308647c4437f870203041bf4fb38c8e0b1c2ed80c307053ec6275858d0c5d18fe31184f30c7d3ebe2c2862e9f5b0b2c1c741d381ce074a7d5c61f0cbe18f231dc61f0cbe18ea7d4c1ef00593e9630f849309e63e927d3c1c107213e9609384be9f4706ec1c84fa18cc2187c1a5863e9f3f187c31d42fd8c8e0d841b1831704dd0bae17e82eb018d150601380290a813e760fa8f9b858209ba7ccc1cb011a06027cbc6110c06194a243c2bd04dd11f623e80b9090d3e5631084bc9f270db419e4f91803600a41f741ed83da07ac1b24f8f86c20d940f58f8d857e09ba7c5c32b01fa04aa7c4c625068a0cba7c3c2d91f0b1b1c7c1c7170db90d9632383649f0302e406181ce9eff1bdc7bec7110d5d3dee188832e9ef3068428f4f77817e00b20f7c1ed03de18727bac47308753dce23b80c689ab182c30b84d48c8719843214f718c4e19027b7c0df033a073a7b6c0df1ed7018403a4f6989ee3d747b041d781f604b20e8c1d7016a07427b3c61f0c853d96237848489b3136430684d29ec711bc24280b50a3d3d865d184f917513d7e31282190ab510ce1e084329ebb06847adc46f0a3d3d660308f5781c601d2219c44908da10ca7aac223041e00b27a9c4ef0c653d463098f4f8c0a194a7a6c41f09f93d2e16082709e93107c2cf4f478b5a194a7a2c41f0a0516e624b8499005916de2db85b901613d0e16885e69e3b0c2c788c36906a93af678e8f110ad23af27a0c1f1057a08ca79fc2d10501) (ReplayFast.packedGroup 6 0x421e28f8c789fa3095c32390871fa230e2843c25904ae028c45a8bff00b6119403e82a70c8e03540c580b10d2a19a436e8c7b0bbe421a849c6472071422e63a856919a522d645a908b21251a3638c868c9f973f2c16c509384ae0964848cc730abe31ea847c0cf211b41345de508b916a0964844c5690ac2336a843d00705b9421660f90838ac230ca840c64501aa3d7461c507f86fe0e242dd82dca0cf037482ac04d013140a603d805d03c2109c13086c91fdf1c6436a4f87808601d2587c05d084d22d612c80a304ae192c32486110c1215e47f79067116a2c3c2fa8992961f09e413b807b208a0a9c32285df20e20b4c12d8b4d0b7e03748268b0f0162056c6194b0f80f6411434b86990cda19c437f86cb084e31cc63a8c4f0776109402690549327191c8298b78916b419c7f7807b04ae411412c80a3054e22d460f81e1084e1b2433686d504c2165c8268c2e916b192c7f78253116a0a5c0fc821520ce095c82286090c2215e412c80a3054e0374826902913262c3c493906f128d2c3e2ef8ce09327191c322859715de295c5a68b7916da05642ef854d124a0f4c04b8b0e928f31d45d1842701a63e1a45ad0671fde01ec12b86090c2215e405182590c8e19144bd89471326165c2e180dd209a31d4617815b02b2400445a80d501a641bc7b48c46a0cf3fbc03d8257208a182430885790346096405182a70c8e19147fe9067030241fc840827b019e25ec4a388b502b2307c60d8985035a4002840c07b177a2ed45db842701aa06247f0507f8c8a117c23584690a3e335a833d07f016e4122830c9930b6a403a7f7c257208a1824308857904b2028c15386451fde41846338c89172611a40699067178200c48358409190e10cc645908101ce41fa840cbc11842406c3228181187605ac83e8925083e242a83fc1a300c6073c7eb8182a0fb06240b580b1010e41de34a87170d15419e83b8fef20c22e4c64490670812321c83dc0dd08ae41e6027809ca0ef3fbc8308b9319123ff48338409190e037422b9049201b031423f4fef8346191c80682570c1218442bc82590146192c3248c2101c641bc7f785f5124d41d6067827f05b141ce0218098a0e3191c2da8a56924f191c3228b4f14b20564493506f80c601d4836c043008a060a835c031203e01bc115867f002a19a437883fca09b11b4826506988ca11a4669467d8df602c433e869ea03f1b1c36786690cf219fc37c901ea0cf095c830904504b2028c1538c6719122e4c23480d3209203148268c8b07760ff437886f90cd219e433f86cf00de001411550658ce2418e34c80b0a0c3068c827505f81621a5434c86690ce219fc37a901fa03e01ba82ec0b107fa1a6482dc7150de9416615f8c82a093068c7f550478d9e1c1c37c504580ba017c639504383b209d281fcc491fa632c2213c1e10455028e12b825918d2411482480a30192410c0d1904f190240fc02181e118460ac482386c90d9e19b433c84270df2327c237904100ba413464d8c9920af15a4825504785620174823503f972a034461e8fd3049d109e82086d50dfe40fc8268c9b0b2e13e4130842704ee415621e809ca09b19147f85043a09241345ca80d1208630f2828c17b0399413612b8259208a413482790490192324c0218c691902192c30886090c0209142b88ca118ae155414b856120a20272829c25b14b1414622b844d192e326c2a2859716d9413660190490192028c82282592082095c63482b10182030c0cf8c23187a03cc0688b95205e09146508561209940be3248647205d4136021805d0c96191c62b81db04561b24367866d0cf219ac37c904d00560ed413a8017052e010404e8457192d4136322843b19363264825c3bb0805412612c904104ae31a4158805d0c8e41240608187184601e405886990ce21b2c6508561045607640f082751901412612b8c6904b241248278c8103c20ac402e904718464104158805d0c8a1b2c33886990162412c0ca904d1879413e323900ca09301e461150438c8e410c1bf504584b2410412b8c69056201747fe8bc51fb601dc6409045209202c48258c3d0c8a308c0ca904d9eba327a825c189184541260f082b100ba1a6433886cb208f08ac2b08ca0a08b191c1bf8bc5019a30f4821c399192541062348c98a07f11ac2368c9b193240f62cb83bb09f210a2809c5690801095e32382c304ae061c1c3500f932a17044cc425784b2403c12b82c30c8e404c81cc19f070d404e3248647205e0ab403d82c30c8e08dc11f837f070e0e240d381a3207240f481d8bb717662eec8098b80a07b30f462b8b952026300a81dc07b04f6033c80e503988d640de2348cd6a01f095c7fe8fdb05860964323900f070d40d60798c20a04b409405850338d1a40c638c86dea04f11b4063425784ae08dc3248647204e067c817c3b306fd40b638a86aca0572acc2e08aaea053192c32485f4a04f0b0c7f550258d3a0b6c811c6790dc940868108c3103322fe2810c191032a305280fc00707f940761538fcd00b6017c608501b80f201ec610501998420644600501782f63f0280ac7170d512f860b381690132012c5f0501380b600d40688145202301ac7e3c0b11f8e19fa12bc2c304ae019430886090ade08ca807c19f0346069c0c38c81184230046468c3b054e01e402d846b01aa02c434a86690dba)) (q (ReplayFast.packedGroup 6 0x309c61190a50c8e09dc11b82451716034c8548c1f018a309c61182a50c8e1e143c08c210592078413286d70daa1c5438c86cb0dbe109c1b6855d216b0b742ee85d0a14b0a9432383570f0a1e0413b8271184209e48528c1d171608dc0698c1f1866078413286d70daa1c5438c86cb0dbe109c1b6855d0ac20b7461a85dd0ba542ce13b86471fb6428c6108c251ff24124852884d183642c65fc8145171542be65282370476316c13c8c94a15b406465f50ab997e119466250a983d609ca853c57d0c6142961238245184609e460e50a3858e426e15c80a286af0c2c1b98356a02f036480b509788ae0272351c6a30e321a0284ac30506ad423e6108597185d423624585fc9ec33d845c5508b8c8a3d7216fc2df207141ce3088609203941ae23880c6a0c30a841518c66a0b311dc28f50398596028c16386490c8e3f7462ed03907650b7e7ed82cb0c8e028c1638ff920923fac0618187034e176c2eb901b0bba416411f892706fe0e2416f86e10e2a1a0c8308c0117122fec60a82a100b231747e55061924e016c8308c3b1892311415084671f95418602d906505423f2c62e8cd717524184674506580b62e4c6478c8920c30514207807298bb119c2318ba118ba334a82cc6110c1215d2828c0d720e53f0605a8fc097bb2f748288bb102d22ed2828c16f02d62f6a5eecbdd183605b45db502f8c2218247f59021818640762ba85daa01f018c0d1813c9f770b2c05146798cf2426c5e04c5da0323044018814500d5264e3228437203210f44a3c031010d22d638a86ca8cf309fc13d8c528ce31c54341466d80ba425a334c59718e9028e323837f0cd2095c3368c7504b2028c45a86792042319c03d8c7308d218243088579211e2ffc338864b0c92191c1c483991872062c80e85f518f6096c2ef855f14b119e6639846917fe191c817837f033e424c1c480c5057e4254633903b211919a645a825901460a9c323864500ba19a47de902f06fe3eec84980c5057e251c21d801f076a0f044c98c11181a30042348569084e1b3c33c86f907fa102403a8b8893270e246418ca9184a11a40c8903b209a2f1a4a3c6690cda32aa334c05d0ce219b445a825901460a9c12b864b0c9218443048669048a17d42b88c5d18262e8c67085df0ac2229c0a28c471ff20afc6458993128d3176122908918ba41848268ffc98c70c141904c5da112408460b82a718ba177c838825b191d317602e87f7114e264c2e18b931912300464790a50282103c61d8be520d6067c7fc8399178202dc82846698ce219b4051825704b2192c32486110c1217d42b8866918ba318c81085df0ac20a5c629899320c119a630886010c961554125866920420a5c80785df0b66323c13c9060a01f403c13c827f19122f04647856901ae010c5b7809d0a8a114464350218c8e1914810466983b60174153864b2116338482c822b20c2177c36382970cd20afc36e909305b20354623505984ee09e47ed8c8a9fa7039c0ea4c1781a6033c8268b808ce3191c1bf866d116a191c3228671182e304c8108c00982f19c433688b50146095c12c86470c8a305c7e98c6720430afc13a802b0876400606183869fa7400482c8fd2a003191402d82a707323f4c06282bf0876322461d83b508d215a406a818b08061bd480d90649fa7191c30986091fa30e1c0d384da982f191c6458c75057e09c48498277188e03540c58c2f070e01e40d3900108d6337a338c66d0ce232ac45a8671205e424c062838904b2028c322904d1eba408460b901919ae11ac81d4c1788d240ec5e3467180f622d4051825704b2192c32486110c120e642fa85711fa2305c84f8fd303160354338846919b540663228437089a2f3a7e8cc7b0bbe31cc2af8b78924f03540698b8c8cdb028c12b82591fa219b44938597203203547ee83991fa5406612c89270b2e428c3368fd108ca01f405182a704ae19c40c5819120323f4c1cc864b0c92184430485f50ae241fc168908316f141fe55685bb205540660f0864704c21b4c33486dd200e0b5a7e9c64b0c92184430485f50ae2427c625467180ba0a9c32380b10d2a1a6433486710dba1b2c83f8426924f428c3368fd100ba0964232807d01460a9c4938fdb20323f4c61d818b01621a6433886cb214a2e4c1228c8f18a615840ed822aa14b01740c580b10d3219c436586950cd219fc0a2806b000a323c2b0822a9fa73f4c33650199fb6032406980cf17262f04588c0611f0d249e3368fd100ba0964232807d116a028c153864b04ee249c14b8245191e2e4c2ef80d320323f2a493cffd04ee428c7e8825908ca01f405182570c96192432286110c120afc84990a52002035460d85f50ae2312c2ef8561169e249c5bc841f012e2c42852c18b0322306a851cfd104b2119403e88b50146095c32390a318020afc138909304ee2fec06a8bf903124002851c597182d428636a903105b1305e32586490c2218242fa8571182e427e2ef856116f119b645a8c07205e424c062819f0cda0664322851f196119b645a902f21260afc323837f07123eec7e8825908ca01f405182a70c8a320c81d8bc7184a03cc7ae8cb109f219b40698b99213b010c7b6466d80ba4004058827704f21a5c62c866d009a1ad404c816702c1426e13c8bbaa13301147b64fd184ae3f446365097806601aa84ac6450332) (q (ReplayFast.packedGroup 6 0x31347ed82f30bad410e06180c100b2191c61f8397187a034c8668c4d0bb6175c2ae85dd05ba1b8438a86cb0456109c82150cd8b62028a1c6c00101824334885838d184e424c60d510b8342069c620438d818204dc00090cd220e0e245ed80c30c8e3f741c682a305520ac488590e0871b1b4c02c911504561b3c38386f9222e32fc231838ca22f030c322843b197a0ed42338402a22b030c060855d0bb63314888c56119850e3603c818700b21a7405880d30719442e6428cc504e20bbc2eb51079982424c62450cd86762f6a7f9cc310342306a7f6c6450c8e0dcc50a4bdb800230e40d081370b7b182430984da86e319546374001a20e0dc400085bd1ff631b22dec371018603043088609203a028a000c14501a2016400086bf0e2a1a0c356806b028a061c02c8003027100067f6814501a2061c02c81c502ce2f6c35486af0e2e1c4433f86dd0d361b34035802f0002001401880371fe6061c06180b501820a8c16b82dd016208ac13b85dd0b7a02642eb8bd69fe702d45e2910f192d2f6e0c380d1028a07140b390cd0c92191c1bf81ab1fda0ecc02c8ff3183a04e407580ed17b60144881c32d025543363238fed028a03440608059128e19fc34187170e2a1aa43708ff318460a8c16b827704f209c46104ff3830e03cc09c4fed834e0514068818700b23fec6128cb101e63fb462c9113128d3fb66128079028a03440c380c300b20a1c8668c83038a3fcc15486c101621c4423184670d22264c655494780b2440a1b8c1ab220e05140688187018201644a38c1f18de01e4079833922162ef41b8816702d22f8c7e082772222319c1558351222a42fc62781dd04be3fb436b5115983e31bc633835117c631b4324864b0c8e0ec414b832d0646267a888c27700b2434c1458c69189e0a9401a82d700d6443633886e086e3442c5de8c1f220e051406881870182016432381c5220a1b041b883510e22319c371827121a609dc16b8c68a217307c03c9107028a03440c380c100b2191c0b581c5220a1b041a8871118ce1a44138827700620212882c0f300f244124a3c14501a2061c02c833b184e03cc4a38167221a07124a3c33b128d441e323838906fe441c19d910b128f251c61380f3028a03440c38059222201b4889c67f0e2e1aa409c5111816a00bc01880371792443c65d46d38182191c0ec81e10da5251e4a38cbb081232f24a3cc2701e601e40a280d1030e030c05a805902721aa438b868b222211fc21e8457128e2f22888c0b502d205ac5f58bc90096443e22b809aa21b3fb435f510b83560604323837f0676309c0798145030e030c05a805902721aa438b867f221632f4204847f08ae32ea885c14501a2442602c8072a20f0e24323837f06da31ba882c15f1fda1ada881c03500d54406018816b010943fe2ed8ca2a1fb0aac1508c94a1f7118466b50f999d643de2cb8cdea1eb016401b841500d943ce1598c90a1e343042ee8c891932311465e82ab01a643be1c582dca017030c06080bb0c8a32fc21d8cbd00560ed480582329973319411b8cb8a1db10241fe5043a08630ea875c46b1f7d43a61b98776a1cf42c460c50e5a1a62eca871c4671821438664a833b1805437e81686b68ceb005c05886750cd5437634e825f0db71c1c36d50d9a1b230d2143c1eb050d436e0628484a1b30d4464850d78876326a376c7150dd943560f58298a01f03ec80746fb8dce1bea869c647051209c283bd0770161434634b80b08e030d44058870102bd433e6408351192943360b3816b217e2f1a143c647050e09ca865c6710d1d432603d825ea18f173430886090add43161b5838ea1870ad413a50c18c8e42f285fc0db051e415285ec1f1057a09d285dc409185142e636d80170e0e19da858c5ef0bad429624584e9095d412634e80b09f0704fc1914999860a0c8a3c1c7831989263621d8cbe8f07177c6614781846e3292369c27519090fe64cc8c2706da1e044cc8c272092263461182a50c92192c81783ad07f2308480d90a5052e307c12281e11716098406986d31f060b5a1fcc649131a2664613902f07620fe41608782a0730c141ad502f8c8e29723c1cc350c8a19547ae8c3087f32664613898d0f0219241fc8c1f205e1e0c81c83b087f30fe4852cc270c96412414b823718494126323837312911e0e4c689990c9240bc1d6834b0f0540e60ce833b17f12ab661a865518611e0e556898d1846266461382a50f02192c32389490f06297c19d8bf9027a009c13a8c21052e40a410a8c330afa2942817c999184e191c8598aad93320dcc6134a5d86e628724ccc98d0f02308c4cc80a3214640ba4ccc2df2146192c1fc9039046e0a5a4c6c781131a191c1bf83971849263652e837320920b2c661838f0c221804120864b0aaa263411d860912ae2a9c1778ab30af615d4556498d85da0d2c17c8999131a161c4cd504994ba0dcc6524a5d8c8e252417782ed143a4124852864714ba180430886090c9608ec120855514a20db4661857b0aea295a3c0d0b90f020d5c824cc2504ba306c8518647048e4124858884ca1731e041ab86010c2a18443258647184e30941208c1d0aaa29440ff89a71f1242ca85bc36d071d42ce1b68a1ca14b0db46524781984a308c1ab90b3184e191485280c1018a1e0460e827918420b0461a86550a3e30c23c0c3572166) (ReplayFast.packedGroup 6 0x32fa5fec14517fa08dc6034073816a016403990f500d6103c664802f212e2f3a458c0010de217748608067191a069c0d29035190a3004877910d20c90b6e32580010de21774860901b030e016482a8299209a0b6c6468c891916069c23090351f950b6e32580012182415414c904d0de2177480d818700b20a8484181a711620b6c1c58c2b185e118481250838002430480d818700b2335c66f84611f950b6e15086490c96000486090550532413437885dd0356406c0c380590c8a191c1d888b107160d4481282db142a287437086df08421c5438c8ce119a61a0c36a840f04be0014037505580021bc42ee81ab2182192432382df076240d4458838b127f0dcc49f48b180b233046618cbd034a103c60482d9028a1b9403987070d0d1e061c58351127d1bc60d580012182030c322864b0de2118c23390371912334c66d904d086640640c08299199205ac13d841511611bc62ee80012182406c0c380590de240d40588fdd0d2a1c5c36e90ef0f0140d687e82a519093f760588fcb0d2a1c5c36e90ef190a09e462d46f18002430480d818700b23f741c4903505421bc405850358002068c860818700b2019c6009035028a444c8325009a182323c15080b10d2a1c5c36e90ef05ba40246615043a03630840f08fe0a06f119c6154fc981a617bc61e40018186030483980009f8702c41c586f19f920b721b8c4671979000600081a306e216de2db82b1056631ba2dbcc7d055e33121b8c6f1000206740d185b7030e030402c864706e231f461a8c4d198a33ac7df807901621a5438b867f0d863f0c648827504e207640f5827718ca00d47f0806f040615fc6774fc3986a01e40c380591f7e02c434b87190daa1ad406180b50c8a0d440f0825f04ee3f0c0af8163000613e46718437087a41f4369d04d17ad0dc63788001034616dc1b88c79198230c43698c8d06a240dc3698c8d03c230c403c81870186016432280b10d2e1a6438c87150daa1bd4132859719be10ec66b83b5078215a44c9d0ed19991b4e6188079030e030c06080590c8a191c13a802b03b210ec66f84651fc215a466b43718de200040d19043132641541b8908303461954369508388d6061c02c807901621a5438b86dd03463f8432a80c10c8e321464a827104ee16ec16c50558002068c32a8c269327192400081a3033a410c1d8846b030e01ec4c98c1f184e306c61181e107164152821c46b0de2061c06180590c8a410c1fc8c1f2106406c84780b108761a648428c2b076a0f0438a8c290dea43b2841c18701820164323827521a607645da807721063f82821c001033a068c82186551881410e23586f1030e016403c80b113261a5438b868b0002068c32a80790182191c642827121a609dc8808bc897b31954642499388d61bc40c3805900f202c434c87150d961bd434b87190dfe1a5438b868b000206740d180c30c8a2f6421b843b087a0ed41e0904d208643348498bcf02d6264a866c07918e22ef401b816b010d424e02c907f8ad2109a821c05918723114621903b8ad243b25ecc07908d619143238655197e13e42cb8a4508520d4c5ec4337866e17f2349c6450c8e1a4c62046f1800206740d185b70182191432380d101a6032c60d8c411892313461e8bb721a6413461d8693988e0d442cb84f9148900062db8001030e030402c8bf917fe305403c869321c61bc4600904318320ac481d8fe101a6032c8728c02a08700045fc85b7182a030c32380c10de230045ff827121c61a4c03c818700b2176c2eb855d20863f8415182ef18053f867f0822a8de300042db8c1521c62ffc3498bf900f2061c06180c100b20aa43788c190bb6175c2ae822b0d9e1c1c34e80b12087034c2f78c028de300045ff82a90b6e30548718bf900f2061c06080590c8a191c3788c1309f2165c522865506a630248498bfb01a202c434b87190dfe10a45ecc3bd077e17f2378c69317f201e40c380c300b2191421b843b182210f4014801f076a0f042b48c0d006e10241fe86f10de61bd438b87190e2a1ba4335869907b2005c05884a501de03440658bd917f62ecc0bd812c8b6f00040d281a718120db400081a517fe1a4c0d38c09055e030c06080590b6e08ac2ae85db183240ee2b48c108d27030432381d903c209d460045b780b200040d281a718122fe45ff81a117f6034403c82af030e030c06086490d9e1b1c38387170d3a1b7434990e107620b7481785dd0b6e175c60c4693834a00040d08bfb01a22fe403c8bff034e3024157818700b21b3c383869d01621b2c38a86d70d26030c060903b180207841a882650b86439a81dc1a517f201e40d08bfb01a20304323827121a609dc8808bb297b711a4622400197b60cec000438d818603048584001a08600046208bdb026e03048859107071a329481d907f198a030c0609072a0ff309c03c86d3026e061c06080590c8a0ac4235905521c2444411586cf0e0e1a7437c80b1222e032c65f8bc909f2434c54a859719094156158805901a602c434a86990e2e1c5436e86cb05ba08ac2ee85b30aba41fa81dcc2700f21b4c0c380b50182016432381c90746438406982a31f0a33142358fcd04ee09c4642903b04f22f2482a8c5a9f0b0a8c06180c10bb6175c2ae85dd04563e1416e5043818200041c68bdb0186424c7ee904305460aa41588c3d1876)))) (q (q (ReplayFast.packedGroup 6 0x26340f38c12931b0d4400090c12036061c02c80b10d2e1c6437f86d50d6a03cc0af816720be26345db8c47212f165c1318083084926360398001030e01640a2898ca1270d440398001030e016467581a1034a313460c8145131a44140b3905ea0171824309850d2016067426d508380024304834c3f9211e30d2805c367030e402c0b3905f20d205ac3498c4ca0d32f445eb84f920cb165c214505f816a443a805c35102c613e47f9c65519c532e63088bc70c260f2c00f80012182406c4a0818700b20e3462580b10d2a1c5c35e80b5192222c461d8fbf08ae026c0b387838f0600048608c21030e016465c4fbf8002430461d8c21030e01645e0816b0caa323465cc1a51802051488283690389312e15590f2978f25041c680012182406c0c380c300b2191421b843b0892413421e8bc71922321c1598bcb980602c25e3c3b5003e00a44a080012182406c0c38059055602c45e38c0318522f2c0188c4520fa06746214c458a1a16f2601c6950e2e19fc02c8bfc978f0004860901b1282061c02c82ab01621a5438b867f178e06846668bfd806e2fe6204806e978f0004860901b1282061c02c82ab01621a5438b86e90d1606045e38c43176e00dc20483d9010e12940968bdc978f0aac4a080012182406c02c8bc7034a30c46668bfd17a52f1e15589410002430480d8059178e30345d98bf917fb00dc83e4bc78002430480d8941030e016415580b10d2a1c5c33f8073028a26346148037081201b24c6c351220a05ac11d8bc692830e3400090c1030e016423484670d0630d4648825919d6413466281a1034a2f5c1a88c4d183205ac466c14522090e361c680728cfb10ec64543bd9ff632c21a9cffb180d01ce00081870186030402c807318460d4c64a819f0346069c12b8c3d1806327c2ed814501e615746508c99081e119c09c8f7f08010d4e00090c100e63204611864706a20d4c6508c99081e119c2308c9f193606848268c3d03022f140b588cc86a701cc1a98c9883cf165c52281e584ca13ec0f381e50bf90d4e00090c1203601cc64082ab030e016405886990e2a1bd406186451942103c1a983fd076a0eec86b4353818603042ae855f21fd01ce00090c12036061c06180c100b2191403983530bb6175c2ae85dd077a0a944c6819d034219f405886990e2a1bd44a08bdb2096338420183b508752f6e20783be92830004860901b054a061c02c80b10d2e1c6435a80c31856335c6448c1106a203cc0b28fcb09f209ec80c8cd28cfb192c00090c101861914323867d1856335c6448cdb08c60d446699019209a10cc13d8299199210544a0467d8c960004860864708ce11847f98c8d19d2337c1a8840f209a2f4c14c867c931b0ef415280c301820d4c32580010bb6157403990c12036061c3238c1b1876312c6228351081e0efc2308c47209a0a645db867d84f625021dfc05920bd0ef61a98001018603042ed855d00e6430480d818700b2442c1df8c3b1896311462482a107790efe039910b06a6000406180c10bb61574860901b030e01640cf9035198632f466083bd881e119c33e840086a701cc00090c12036061c02c8257206a0d4c1de80012182095c81a80732036061c02c86490c8e2ff41df80b117b61a6460d8c3b07621c541a88a1d0dea165c4c64bdb834201cc0008257218240d41de8bfd2036061c02c80b10d2a1c5c36e8655191a32c411b8bdb18bd2ff600090c12036061c02c8c4d192206846758fbf01621a5438b86dd19722f6e13c82d6943f0fec2048cd0877b0164000807304ae430481a836d0779264e1da83c121760fea4c6c3bf0186016432286550b8226340d08c47087631141da83c107fa1024621498d818601643228cdf0876335c1da83c113250efe5ed846b077d0ce619c85fc916306843c1c65519190efe23481a119ad0ef6860901b030e0d4e8858c41184e33146428cc1033a0dc460480b101e61a5c38c86b50dfe1e0c2cb84f908520ef40b283bf06a617f23c1c18706e202c434c87150dea402a378c0012182321480d80c300b2191401a81dd002e09841da8597131901ce00080c3018201cc2eb82570de222c41c58782916301cc00080c30182175c12b864903560ec437888b1218240d480d818700b21914325864717fa287c61a8c9121b21e0450a8a1d05323f34210904d19c5287e00090c12036061c02c8a1e97fb0004860901b030e01646628a1f8b7e3f32458c0c30182175c3c182d1205e030c06085d7000243042da8c9104f232e2378c6490356000406180c100e6175c12b83b12182191c37888b1143e2acc12d8373190922c6860838b215e3212378c0012182030c06080730bae095c81a864903560ec40c380590c9622c41c586f1184e01fc0b58181053222da458d01b0c8e409450f8ab30b86436466246f181860e2c66286f108ca11a485646f18002430480d818700b23f2a341d06919ba118467142db9982069460440738de20004860901b030e016416d827711620a8413c827b17fa1a0c0d38ce917a601cc826867f19be1c5c87d90098d2a02c25fec00117fa069462f823719611a0e16d88b104f609dc00085dd2182406c0c380590d0601cc66d900917aa11848268ce08d070b6c458827b054200042ee81ab2182406c0c380590cfe1a0c38b87150d2a1b8405890f121de11845e49055a09a) (ReplayFast.packedGroup 6 0xe2416e86e50e0e1a74058846719a530563228c149887191c2878a24986f13e4000864508e2175c6068c15887600945f84c0d800211c42eb85ef17c23034063806520e52f86323827500462f82606cc9b19160d9c324864b0c8e039c06e8c47076230265e88299180f09ec3c04bf18c8a2f9421b4be18c96191c1388275018e07ac5e5437180260fea0adc15b06e202f41638be119810dc6000864706e219f61c38cc086e3191c1a88be1191a008c13a415b82b2056c03c80590cfa2fc414f82bb058e0b043788c8506e23254065803104f641dc0424bf188e2000432285d717e210dc21d847b17f300940634bf18cfa13e4000864717d70e1c65f469384f20b7a33ec4f90c8a191c1a886930046009405e80bf04ea19f25f0c0010c96191c1a88c8d058209c413a81eb08e22f825f2c47b018d1a4e27c83510d2632245e38cd297c3175c06385ef1797037414e4bc78c8e0b0413a802b0c8a11d421d4a338aba3f82349c35109f205640ad80790002016432284670d26039c238898d19161abc21b80cb0062031c21e8087053e41da349c46709f201e402c864508e226346458c3b0d5e10dc0688031087a41f414f82a50d26175a4c6c4710c22182486082c1203901ce160827480030304061807301a6032c0008c23176a413485890829283175c2f78c9880032f2c00048cda09a2f4a378ccc1179213e482a46af991a2f0427c904d19151a4e2f78c80800301cc06980d1187a00047fd8c3e800301cc06880cb176e41346238001218230ec3578c4d0b2e19143238c410d260d441dc8a451886107422b8a328d2701cc06880cb176e41346238001218230ec3578c4d0b2e034c61e80a7203631043498351189206945fd80f30de208d461b46f180b200d40ee90b904c91abe03980d1018603047e485d68d5b306466280f306a2059234fc65521ed0d4e32a8c9082ab1a7c058407382aa01cc1a98000871b195466f41e586a2165c0f24353847632a216dc7150cdd079e62586ae82bb195466e41558002430480d818700b20e344a08155186a30844c682ad016105560f3838d00024304322864702ba055416d8a4506a6069c6428cc517ca165c65f435397d616f216dc15d02aa2fac0f3818700b20b6c1a981a722162334604435382ba2fac4a0838d0002430480d818700b206a412c835301620ab435680f318010d4e16d815d17e10b6e0ae8beb12820e340ab86f1034e1ab45f0415d97d62f1a0aac15517d6079c4a0838d0002430480d818700b2057416d80b117f216f216dcbeb03ce01cc00090c12036061c34b87190d6a05840798353181105760aa8beb03ce25041c680012182406c0c3805902ba0b6c05886ad17f3069c357cc85055a3312356c0012182061c06180590c8a06a412c82ad1876300464684f90f06322c357843b0e220ed41e086f707f6102464342db83ce061c34c87150d5a2fc428681a722161e0c16d4bf18d2a1c5c35e8beb00e6061c32381a91ff630fc5f88145200e07125f8cbeb0186191460a84f9182610ec60183c118192fae0f38941071a0004860901b030e016409b81a305b6321466282ad01621a5c38c86ff17ca40f465f4be58002430480d8941030e01640f3838d198a321415680b10186191421d8c03078232ea0aac6090c2605545f2819d0342136a5f2c6f1034e1bc40d185bc97c31bc40d1807300023fec4a090c12036061c02c80b10d321c543568c3f0f06301a378c16703ce25041c680730002430480d818700b232146628c41055a05a40b580b117d62f2434b90bf1f821c6462d82770cd61b543784bcb833a2f1e0d085bc977702c434a87170cfe01ba4c6c38d01861914841843b18060f0461448b1887a10da3c1c059028a04e20f3c0012182406c4a0818700b20e3462580b10d2a1c5c35e8bc72106079c64888b118763efc3c186950e2e19fc0398001218201640b38169217e2f94629804b006a417c5fc8c8683cf0e345e390830002430480d8941030e016462580b10d2e1c6436a8351131a097c13b81e6931b0e3400090c1203625040c38059189602c434a87170cfe01cc0028bbb081e01ba0f3c1e7071a2f1c8418351000201cc4c6840f177708ec65a498d8002430480d8941030e01641c68c4b01621a5c38c86b50d2a1c5c33f8073016a08d40378003006200d40af8c3717c22eea131c0591795079e1c68bc721060d4400090c1203625040c38059189602c434b87190dfe1b5435a80b5033a06840f38c45199a30546758cdf077203cc2cb815f04c610940b38277087a020c04f8bd283cf06840ce838d178e420c1a880012182406c4a0818700b2312c05886970e321ad40f38053009e311460a8bf117a603cc0b6815e83cf06840ce838d178e420c1a880012182406c4a0818700b2312c05886970e321b540f381d904ca311487c41e783420674622838d178e420c1a881870002430480d894100b2312c05886970e321ad405d81e7005a03ac0af816720be1bfc36a909319be2f4c1dd909683cf0e345e390830002430480d8941030e016462580b10d2e1c6437f86d50d6a1844309801f076a0f2c65c83512016424c0f3819d0342305466f80f30b2e07940b241e786a20004860901b030e016405886970e321b543228647131a06940f38cde931b0d4400090c12036061c02c80b10d2e1c6436a86450c8e)) (q (ReplayFast.packedGroup 6 0xbd617a80c6a0e331e432a8c7ca0bf013c04d415d82ba335a82acc67066e2ef2827cbc9066e3212621c2c7188540fe15c8386a07b191481e501d8c22182414f901ca07b3d74620503b8c8e06241c38c40a027191421d4fbd9f7a031a805c64720e22962803c065056e031a7e4c6451eba30f27dfc6451eba30ec19b8bb69f6b324419b8bd6990f18443048c8699c311cc28f4ccd858a2fc2662c6450002117c28f4a3380b228ca643c2bb203931de322847308760f0400083670c9232246438469081232448268bf11eba2f040c082bb18760ec40b58c810716236a638c47317c70004361c6450a3d080634b87190cd61a5438b86c30cfe01e402c864704e209d413b801d004e07640f58c4f006a005c100806f01de0c74206840917c631dc7da8c70995307647f04c4b81d2031a466c0591199055e0ab8c45800230de3228f5a97c332448608c7d0002191c15a82750046009c19d813d1831287e0f2898d1911079623081e48de30a941578c6886a70cec600425785822f820f2c98d1915056e15d90b082af056c1a9815719ae079437886d31982095c0c4903e84af33ac12b82ad08d201e402c81e1119b15a47f046d38de201e40c986d28de3032c46646d399d60ab43228cd708d2016405886950e2e1a2c3698c9f209a11b44588bd28da71b4c6758cd708d20ab402c80b10d321c5437a8c3719d6335c2348059202631e20f2c15b06a633ac0ab8cd708d201e464690c118f20ac42b48a1f03ca33040c986f0943f0d4c646815701a6338415a8c9e8de31b4c1df8cd68da7191466b8409086633320abc15b06a633ac30886090c8e337c0ab80d101a6032c6248c9f17a609746608337191a165c1a88cd70ade33a433ec55f14ad159663c8ceb0c2218243238cd70af20ef62b48a56866f0ad4869415786a6337c0ab83371981095e63c83bd04ad0cde0ad83530146000432382b919520e0a0f2c001209d055e0ad835319d6119403c805903260acc05886970e321b540ab90c103ca32320abc15b06a633ac23280790326016415980b10d2e1c6436a8c7902ae32342cb835103c209920abc35318f2056c675846500f2064c02c82b3016213ec0ab8c9f066e177c674441d8b2a17f219bc2b30c8e3f2c13b827303b23f842b2833682af1a5c38c866b0d2a1c5c345835300f2016432382b521a609c413a8bd304ee07640188c15010a10740ab801686a7056c000867d06a6287c3698c4501961bc41618bf904ad31161a9815b0cfa287c3698c03055a43ac0ca807900b2191405886950e2e1a2c6258257192a311437848b184f622c2625c67d143e30de00082b717f11b4e0ca8079186e0adc6258c37056e1b4a61bcc37000201940649026986f30dc369c65521d60aac02c80b10d2a1c5c3458ca30c8a1b4c622c27b08da22c64588c14943f19f40ad8c45143e331406586f10572312a662c15b0cfa311450f8645018a10ec1e083b5053e43ac0ca807900b202c434c87150dea426c0ad8c0300b232f4637903b1975287e32280c508760f041da829f21d6065403c8059143e02c406586550da5287e32a86990e2a1bd48758059143e3372622c67d000231145fc8c4a988b0d4c0ad8c45198a3efc8758079032a300c156805901621a6438a86cb20fe028c6374fbf814632f2662cc370cf92fe63228bf8988b056c33e8353032a01e41a88655188a032c3694c4598fa0784155864521d6016405886950d2e1c5c38c867f0daa097c61b8ca317fa09ec1e08bd708a210e261bc64500022fe623680e917f210ea5f5c56319dd0d4e000864706a62fac8608fd519092fae0ad8353180619f4875819500f219145f58c45018a0a7c15f82b5087632f46378c95078215a40698c37197531165f5867d0c8a191c66d4c0384b233125f5c353190a310c0ad8c9118ce0ac433e8645018a10ec1e08c4486a719f45f580c5053e0d4c15a8c031897413465c4c0382b6191433e843b078243ac0ca807900b202c434a87170cfe19545fec05919ba2ff4668435382b60d4a5f5c67d02b643ac0ca807900b219146708beb2182322462580b10866300c6434ce18002191c06480cb0d5e09d4011902697d7056c1b385b70cfa43ac0ca807900b202c434a87170d1619545f54cdb84ea00ac667c46d08753056018808897d701e43228647192209c413a8277005607ac21c8c65087a113401a808917ad19f627c8beb0cfa13e40ad8ff297d7056c27c80010c8e3fcc5f5467da14632fa0adc07900020164322815b182a19f423a8bc70876335c64683c1199a00dc204904d17a6032c5f8829f05760b1464f8c7904f6078412f806f0ce21b5a5f8c4750c8a10ec0128bf10bad19f660a807900b2337c33e829f05760b1416382c1193e31e46608c8d01a607840c98cd708c23f842b18ce88cfb11c460a8cdf00f2000432385d70bde327c5f08ce9191a19f415085db0aba335c664c0d308c22f6a33ec1930cf932a61cb8cb0988700047f54c15982a031427c819502b601e43228ca9086e11246218ccf1992105466d4ccf881e10246674cb981a6032c5e24c45832a01e402c86af1912321c065803108ce3112654c2c505760a7c64d8c7519c2334c629c0d308ce158c5ed4c4588122eea61bc409077d305627c819500f2000402c8647186e11c42eb85dd0bde2f8460a8cbf1916326c1c180d30542) (q (ReplayFast.packedGroup 6 0x80622f825682c7095c640401381ee004c0518c4300270dc407b815700f201644c68201218240d405886970e321ad436a82630ace004c65e81e7206a263403c86450c8e0d44522816502c60044077816704be09dc13d8279203219a42cb8cd28027159c131898d00f201641b880f70402430481a80b10d2e1c6437f86950e2e1a2c0ab86450026300c8328cbf209a11b44588bc88027159c131898d00f201641b880f70402430481a80b10d321c5437a86970e321b5435a81570c8a191c1a88a4502ca058c009801101de059c12f827704f609e433485c1080519a65fb8bd718ca01444a04567840243046448201218232141318c91131a01e402c837101ee40d405886970e321bfc0ab86450c920db47f683b11eba19543694263931a01e402c837101ee0804860903501621a5c38c86d50d6a0b14131856708e2176c2ae8cbd17b6330a2b3c2c500ca055c03c800106a20594008825f04f611c45f885db018e30342ae80dd17aa33245e74263858a430423885db0aba32245ed8c8e840326341b8807900b2159c2db80b10d2a1a5c34c87170e321c5436e86b50daa1b2c1008bbd197a055c0f385b7131a01e4322864706a229140b2801104be09ec80c82630cd231f2131c98d00f2055c1a8816501d6191c322877b000201642138263027a1ab25dec201197a08046398201131a01e402c85670b6e02c434a87170dba0dc40ab8be3177a3374131c6450c8e17042dd826314892f8e1008c88977b02c434a87170dba191c7f081d906da09cc13b82d68403263403c80590ace16dc05886990e2a1b2c34b87190daa1ad434a87170cfe0dc41008bbd06a231bc83f8c02977b1824308857902ae01e43228647148a05940b18a43002203bc0b385c104be2fdc5fe827704f6014c5eb894181ba0262100c6090ace18442bc85b7131a0dc40ab807900b21914323820118de32146018569169a3f840ec85b504e609dc7e542018ace263403c80590b6e02c44a08c7d18ce08045f18a338caa31e2100c0c508da08041dd8c749283159c4c6807900b216dc05886950e2e1b741b8894119a21824308857902ae1914519856918960972519c07906e22f8c6758c5319dd25062b3898d00f201642db80b10d2e1c6437f83710c8e03142378a33128209c2519cc9117b21b4a2b3c98d01ee159c5f490fd197a01e402c80b10d2e1c6436a86b508e20dc40ab835102ca058c008816704be09dc13d8279177a016405886950e2e1b74519836d21692fa64c6856708e203dc81d8c88931b064c0c4903d207d159e2b380f721fa0dc40ab807900b202c434b87190d6a1b544c68c6f06a205940b1801102ce097c13b827b04f22ef65de9067189d263634c87150d961a5438b86dd08e20164213855d0ac617442ee82dd06da330a2b3c37108e2263480e8c850326159c2078c8e928309dc838437181ee0dc40518c4306e303dc1b88c4517c10dc607b8c95032611c45f490c1058a25046408371081e32825f4c0f7192a064c03c80590de202c434b87190d6a326407b8c950326055c03c898d1902433c1b8816502c6103420480eb01de059c64e8c9717d2014c25d812ca15b09c4642507180f201641b68fcca077000412b4cd18bba0db416e4c4b8b6a2d325f0cc950b33328c32a8c9e86e301e402c80f721fa02c434c87150dea1a5c38c86b504a6055c86783708acf01e402c80b10d2e1c6435a86950e2e1b7433f815718ce3214841806f0aba000c2e881650bba098e1b482dc84bb19145a985c1169d03de000856700ca0adc07b845f189503de2b382b7000203dc0c9903b04ba422c81f40f78ace0adc0008647070e03dc2b382b700ca000462581e788de079c65e865519ad079e2388cdc81ef159c15b80010c8e0e1c07b40f98162425c34b40f78ace0adc07b80650002312a07bc567218201e402c80f708e2079c05880f908de330207cc6970e321bfc2388567218211bc36940f78ace0adc860815700f2000402c847103ce02c434b87190dfe03dc6428c0317f2419465f40f780f2016405886970e321ad40ab86450c8e2f841a88a4504c6059432a8cd101f203dc2198ff30b3217f2369c15700f233ac64686d319be41961dd906497c319545f0503f8326065466045678002191c81f856692f7000415c864707060e5c12e8c3e8acf055c000856701d241c422f897aa0e3159c0748157000241c4660846f12f541c62b380e902ae00040ca907112f7056c65e87c7980631bc32286110c12191c2b485790f8e2d3452180c70b6a0ad45a78c8505ca096c4bd50718ace31bc03c805908da11c465f8cbd0b6e300c1dd856901621a6438a86f507fa103c6614567800219142b3845f0a3e41c48758ceb08d20572838c45f02b5159e62290ad02b641c40c9807900b242b40ad85b70ace02c283ec0e92125159e0ab80010c8a184430486470af205742b385690f8e2d3452183510caa16d4646907d169d159e34b87190d6a064c0ab80790c8a191c5f0835102ca290c07c80f70ace17f2856c4710b6e057430886090af241c40ab86450c8e42b42b48373148542b60c9807900b202c434b87190d6a055c322864719d62f842368ff306a229140b2859901f203dc2fe509b8de6425e38c86fea1270ad4063437186e2059283ec2b520f9420e02c80b10d2a1c5c33f806f000a3f8283ec64704e2) (ReplayFast.packedGroup 6 0x1ad436a815d04f2317c1228cb0877b19242b3438d8ef6327a19bc07f0c920ec46408c3b0d5e098a143c64b0c8e0a640c0828706a20cdc1c684f91892301c5e9438d8c8a191c50a8943071609ec5db43378c8a191c61e8bc5193e05ac27c88d0850f19146408bc1187632340b5838b09f2237a0f2c0010c8a191c5c98b95171a3d841a881e483cf192c14c86450c8e2f145e984f9128619e412281638c920eb41b840138002191c00980c1016a030c0c38163184e30bc5c58c1f00fa017415780a920d230d4143833704e209d42328c1d176a09dc00e803b071a079c0668f6d18350e3621e82ef09010b6e2cb90b282c70b6c000816285b7004c16d8c750da6030c6438ce3034a0e3216dc0130186321c2db8683208a01e40c380c10c8e1bfc3e381a10d3e0ef41298287066e09c413a827703b219f46398bff1872415462783bb01e605ac01d80cd002e0b6c042467d867630445fd8bb30ad203347f043bd8c1218442bc8647077a31cc6338c7b06a2165c33e47c78b7a1bfe00980c3190e19240ce81a50f8e091c1d7897b06e10ef619d83bd06a23002009c64700260ad413a8023147e1bfc2de4a3f81d2263623780c68dff191c00982b50dfe09d23e3c001175a19545d442db85b61a3a37fc027004604f20f3d0770111004e000801302c71f1c5cd401383ce1bfc4c6801320d230dc0b148cb86da232a1dec6470676304460c819b0779264e0008b9106762e224c6c1e704ae3212009c1e700251f1e1238ca48acb00045c88b8906762e6a009c6090c26004c26d41e7931a02a483481e70c1218442bc899301c2191c2b28cbf18de32f460187c70ad2165c51f45658c1218442bc80e100c60d442b28c7519a6338c2b4900b14870ba4063456586a2182430885790c8e058c26585650b2e295c84490908acb182430885790c8e31f466e8ce719de102c2b18a2882c70d440b185970caa15920b1c6090c2215e466e8ceb09f2058a0f3c98d015211bc0f34a3f94ae0564837892483cf079c65f86699fe6337a0f3c1e7198233ac1a885970ac9079e30486110af213e40f381630cd2165c60141638c8a191c1a8865502c6290a4c9c0010c2218243238b9117362e8c5d683510b2e15e41de8ba0931b00045c98247190525ee27c8cb0916331e43bdc4f906e1057612f801103c2059463a84f918f1004e23b8c868003004c851864700020e1c009c013184e1dec00980010c8a22c40ae90c1119a33344bd8ce100d125ee0098c2b00260164611901b186a034c23480b10d321c5437a846d1326404a0aec8b1002605740348473147d05760098c2b0ef622c4378815d0026016461a8c23183e421423480d308da404c1e08c290812420c80f800d04550576009805908ea2f1c80983c11852308c6158c1f184200dc20480d300de19fc38b86c702ba109a458caad12f6263486088b097930e2c0e2419b833630625decc9b1902165c651498d8ef625ec2db86830026191461a8c2f183e26342b4807d0026308c0698bdb186525ee4bd8aad802630aa51fc0130002191428f806892f711c43bd80130c8a308c61782a500fa25ec16285db0aba30cc664898d831a01a47ae8c1a92f71dec0098c230002191428f8013183e01f415280691862314c61948cda1fa40d4640477b8026309c3bd86450002147c0548013155922c600990688ef71dec06280a92182004c1fc8001186a2fe4847477b802611bc61580c500022fe40098069015216dc22f80c500260fe43238c35183e30bc847807d066e09d45da81d90196233237fcc750da70cec609469f98320d4e19d8c7c84af0d4c633419b8b2e30020aec5631865056e7fb867e815311c40ad4069833630c2009c0010026032403480a90146055e16384711f7902a6034801301a225ea034c01301a60344034815d015200040ab80690c8a18443048257056e2fe434f8c03197e32f42cb8cc30ade157c5a6469f8002055c0098257056e2fe405480c90c8a191c1a88a45200e11bc34f815700d2095c32386450c02184430486490c9608d411d855519de15bc31e8a41148615f452342578152055c00980cb00d2095c5e48c03209a32fc2cb866998de300c32286110c1215e465e85691699095e323864502ae02a41a88069148a184430485791486170463e8beb19b9058e5f58c7c8153004c069806901a202a40aecfc917c102a600980cb00d203447da8fbf209e02a48608bd9191902a600980cb20aa03447df80691f6a055c03486110c1215e40ae8569015219542078ce88153191456b40698026034c238815b193211c40ad801301a600040648cb90c8e19140ab8163192a0d443bd80c7058a31a48268c9b0152029403c805907764384422813d00d203ac1fd816501ef400c379401381ee004c0518c43002507961c58a148027095c65e80f702ae191432486690026095c66b401383ca0d4432381570c8a004c2888a3e84af095c0f2801308be000432284670da6147c66046d38026119c23080f702ae0d4466282530c8a192c3238cdf209a0a645e986ad84f6250a12bc0f704ae3262334cf5d0acf0ec41b8c36d1fd9095e00980f708c2119c64d8c71193d079600980f702ae0794875825706e211a46628cd686e319143248c0319d63d741d88c4d04c70e2c7f64257a082328a0f2c01301ee00041008c851912119c0f28c771919))))) (q (q (q (ReplayFast.packedGroup 6 0x320461d8a1f1912035402f8fc28163430400086450c8e2e4c5ca8b8d04be0d441c58a1d142a2e8420f8a111756115c5078407173901a600980010162004c00080690152004c11e8001175a00048608b930c9208ec1d782da816308f45cd4069847a2e8a009c64501623d74058815d185e01f40098c27186201a432a8c3480d3309c19c8c25183e308c2388c31206e01a40008b8b01be018437886010c22192c12281e3183a30cc2aa8c290a8a066c11580cf04c508ae0ed805d1fc23f2c2ae82790456176a0cdcc2308e2192c2ee819b0bae0b5416982c1052e255219ccc1f184630c481b8c2700d200045c580df00ba0184378864907120eb41228c1d0672098e7c38bb484570b0461040b182ba307c02e8c2f00fa004c61386f118460fe432486470762306c0c6838b01aa08ac8348c3508ca02c434a87170dba3f3487782770b6632a4139422b984e307c1fc822b0842098a115c0d5031a01f411585dd033508ae06a818d00ba3f0a0cdc05d08e2175c2e882c10aba410a0aec0130c8a057465f819b1eba0dc40d5903d198213e465280011736037c03086010c22192c323824503c632ec2ac835318b63254322864b190a0a5c13c89790a8a330a0f1c0491eb1066e0ae8013197e31040cd90ab1806325406a818918de0a8c02e80790c221824324864b0bea15c4661822b0ac2427c27d8fe10b2a078c2fe4371998213e4115cc03192a184430486490c9617d42b88cc30bbe09720cdcca5192a310406a8c6f054601740008b9b0c8e066c23b824518b6076c1b885dd0d8603042ed855d04561b1c38b86dd05b209dc13c90ac871b0b042ed43718c8a3d8a0cdcc41031200045cd806100f2191c660846301c6066c1a9c2c104ea007403a419b80022e6c2388c9501aa017415180b10d321c543658c85033609147ee419b854601742ee85d10aba109a0aec64503363d740ae42db8c8e0d4416d42c989f617f20aec15d0cd20b240ae801306a6166432a8c790c221824324864b0bea15c467485df0ac240ac1b5900a86a71dec67542c98c92004c1d6819b02ba0b2451982c90c221824324864b0bea15c432a8ce90ac20dcc805433984fe033c7e642c98b320e24378819300f200045d68ceb048a43ac1648bd7008600047b68bac85933194067827f0ac90a1e13c894283370574164819b18ea3fcc66f81a50da5066e16480c10c92004c1d8815d0c8e0e340d2819b04e20d4c13b837109f61bc40c98079050e0e2c06a902f084215942ca83bd06722ffa2b2cc7d077b01747e6419b8c920ec40b1819b06a719e461c419b871640bc0cd83530b2e0cec633438d8c92004c1d8856507190b26009815d0de2064c03c8645077a31d464d8c47071603541648ff319be147c22f85b68593326c623838b00022e8c030864907620b24645833706a2035c4c68566877b004c32283bd1eb615922dbc05d0c8e031413882771f9915963248013076205742db8565116116de62686551891159632483b10aca064c03c80d500ba1bc423280b10d321c5437a864907621dec232805d20ae335a2b2cceb09f2098a1dec649076219143bd8f5b193d095e02e822a83cf192c3238fff04e1058e3238bbd219e42ca0aec0130c96191c0ae82c104e209d401181eb053a058c06c906b02ba0b04323827502c600747b6819d1325058e009815d0582184430490210c960b04323827104ea07ac14e802304ee0804378819300f2079c0b1800117222e34493805d07163f320f3c001172a058e06b906a82bb004c0b1815d18ea079c0ce86d283cf322c0f0805d1936311c1c580d51f0905760b1815d033a06840f3909d0ac9079e009825703ce16da0aec163018603042eb85dd0bb6157400986f1032601e43248647076205740d28371077a0d44143867d187242045ff838b21de016c50e86e508423f7a33ec351032601e402e81e1084e1b3c36587070e2a1a7436b8265084202c406a867986762fea1dec1a504ad0a1e8708c6884bf192c14c800117260a1c5ca415d8026057463c84f90779058e00986f1032601e40b18c75191601740f083510cf2097c000909d1745097e6458c9b0c8a192c323829917a209ec067894304be1b5438c8697016214547ae8cde8cf3322c1a88c9b0c8a19241d88c47071641642b3c6450c8e285466f850f142d0cde6458c9b0c96191c60441638026191419b8f5d01ce159c2db81e71622039c3228f5d00261bc40008b910aca3d840f0816306e2018c1a8819300f2000430086110c9604f4013801b01d6059435c87110db2097c13b8279013a2e3c22b83450aa608920f3c35100261bc40c980790c8a192c32382990cf2079c13d80cf12861d5c4a484f9084231e405881e121b919e600086450c8e3d843568b808b6f0d4407386451eba00043258647172a327c03084f902c6091414b8c57128609f47c38bc48acf039c3228f5d0de2064c0008b931902319c646806100ba118c27c81631f0e00045c980e700f22f0406780b10d2a1a5c38b87190d161ad40e780cf00f2059c0b08245000619e4042433788e2004c32286490c8e0ec419b8c6718d230e41a8838b142a13e4843433788e2191428f815c850f00043238b8d180e2e020f2c69b0161057602e864900260ec4378819300f2191c0f28287066e0d441c683bd09f231241c580d5143a108405886970e32) (ReplayFast.packedGroup 6 0x300a624c3e50981311e2758632988b198c17c85f49887086419a4c4189d218ca61ec50d0cad30ee1818c3986da0cfa61bc6170aaa154c02a83c307dd30ce24984be9863143432d4c2987ca156239ac7350fb5309e2c38630984b16d42cf4c2389c218ca60ec5390aa51cd67a9873498370c041914c198a7600b260ac07900fa14062878500982701e403e85029823198c17c83b287070afc1c14c0d8cc6194a604c1c10a51301e09284c08e2f14ec38b4c03830a06ac2944c01892a142a5ffc49b0a090bd617282f497fb13743194bfb824e0cca5fcc11502ed2fde311865297e307ac1374beb80fa01dc2214be980fa01ec5f04be385da0eb20bac07900ee06ec0ba47eb80fa01ec2d187eb0fea2f8629785a097bb049c25f45038916140a006c05d0df2416c7f49063001a095a5ecc07d08ca1b725ebc68d0de52f561dd840f17a70ff45e8c15b00dd26360d080e713192f3e0b78084978b00dc069841500dd2f0601b840907fa056c0364bbd8086026a5dbc4710ba92ed628d8506976716b422e4bad817202dc2eb47198c3a07bc38c48cd84f207744664ba9975205ec0e84bab812e06025d4c3a3202e05ec0258291051e2e143118ba28e0301ec1558700974f1e0c1f74ba38752194a5d0c4930979234614888d0973b182c31e4b9b80c6068c0634b99a196021a5cac05101f6440a5c9c1a50279058e03181628be317cc2f88652972313dc0b24b8f86a2064c0af4b8d86f6031a5c5c2b9034e28fa5c4c5a50ca52d360d38b4c970b04b409a80fd065d2e061db83fa8acb068c0318564969b0b1c7b94b118d4a1a3a556d015119d28ce09c8a1f9efa19ca50ec30506a9285633f837085270a4c3294a1180560fc24c9c11d040e00b24bdc4ab023525e609c90df02c10df61a7837c92ab07bc11249498c4a187c1a64943808e3daa468c4590139233e0c880f30271233615090a104c122c6338806a8f8f19fc80a86f08f3b40b409c4783878a0f0c30e4781858e0e123bdc65f1ecd1d5e073847e8e33089438bc53900591c56245871387a212b2388d04707f9002603e80088e1f01747f0470d80ba3e12385c0451ed51c2603e8cc88e0f0a8c629470580be407a37fc2a521dd055e0cf81568dfb118c82546f58c8e3e3a378c18b0f051bbe03b8c148dd70aa481446e780023d82037c05900dd01ae02c806a80e30164038406d80b201b20afc07902bd022603b808884c301ec130416180f205820b2c07902c90ffe02f83fe87fb017c1fe408580ee0212212c07d08490fee02f83fa8807017c201440180be100209cc05b0271108e03e8422810f01dc043426580f60992214c07d085119be38a866e8dcb1c5438546a58e2a1a9236ec7172011199e38b86668db31c5c37e46d78dce1c3a36ac6e70e111b4e37386ee8d9f1c1c38946cb8e0e1c32360c7110d8119ae38c866a8d8b1c64375467b8e321b1200bc67b002d19de33b80168ce719cc00b466f8cde005a335c66b002d199e333801687f306241fc46c7a1463faa31fc6290c7d1b0e30f8f708d7301447c546438c3e190a35ac0e71ec91556310855486671894199423380ca08ca1b0c64706c112fe31184be8a0b191428245078c8a141a284c6450a1104f6031813c8aa718842a9455b8c42156a2abc6210aad156631085588987188c26144bd8c4612f2260c62309810cc63128330866b189419a432f8c4a0cba31ec61f0c79190630f864086c7191c1b1435f8c8e0d7a285c6450a15096620c82588d67189c31d46af8c4a3dea356c0491ed91aa60328f408d3f00045d4469d80022e9a34dc00117451a660008ba08d2f00045ca469580022e4a341c001172119f60008b8e8cf300045c6466d80022e22334c001170918060008b808b6f00045c5459980022e6a2b3c00117551596163906a89f705440e34427833a10860318fd687f301e4077816902bd0ef6288865686e3034c336435380c6067409e43398b5a0a5a19bc2a501aa0e2c16b42dba0621b5203ac04300c2035c03a42878e2e1aa43c1426381ce121212ec51f0936142212cc0130572191c1c380c306fe1914308860904ba0a1c17c85d716a615c41318258850f097414383f884bb004c7fd8c2500260ae4323838701860dfc3088609050e0be42eb825c850f004c15c8647070e069c7fd897a84c716ec5a6425f8dce1c1212ec57104b216d412e422b8e2e1aca0cdc077019e09fc01d808482bb00045cc40b181861212034c05b00ba2ffa009c001002601a45c5823f184901a60098001016201a400990c10c9605740cd822b047e08e414b8cab21160d443228647192632c427c894304f23162115c19b06a20574034801321820004115825f046e2e6212fc001172a19143258647171e0a5c143422b80023da20cdc013218200045c9823f19050576009823d02b9058e0ce80c682bb000411d8b9880d301a4009800101632e6c11f8ca480d3192403483b10026430400080b11746311c19b804300ca3d5a058c64900d20ec400990c10c96191c058815d033608e414b816305b6313463282790f01066e0c9864907624304466901b0c9632046488c3b08ca03541c582390bea323c2ef879d1fb9057600980690c920ec405881932182233480d8065058a11c42eb85dd02ba0d447ab86450c96191c022804320da01245ee845d11a2235420f88ce82bb)) (q (ReplayFast.packedGroup 6 0x439a875c4930981439e71590690fca43262c290e69c63018433490e5017e02cc03290eb0812103c8648e271c2238c4242847f20e210f42248e2f21361f642b490cf1c6543b63e38946a1d741a403080651a0a43943f28d110ac6439e2c587d9216a1f523ccc1c10f314396834852309d613b439d50e38b6201942af85730e6607046228798a1bb33dc83890dc9ad735f42038d6aa1bb188c86750898c661cea836c5370aa91fa62c2858b0fd1415e30b860b09ad3cee010801919c604c279ccbd90cfd3c9631590889cb702fc0598409081a3cb479d847f087a112484d8f388aef15dc67b9069017e02cc03184dd215e13d431190570812396c242907121a63c947475057a0d213d43118cf7017e02cc0318e59090a41c48698e911e4b0514318873a8aef01942b9906900c6105c20a840f21ba3ccc8578f251caa13240a290570aed3cce799862b20d9437667b80bf0166437466a848520e2433a870cc0d03a9437667b9069017e02cc8578cc71d1a121486cd07121a5435e331902ea1a730348664e5b9cb642bc72b4de580ae37940c59010a1370eec23080bf0176157428f84f72136100a867c5eb0ca515de39d858b0e6115ce2bb860b0ae5433605d80b303a9432601280190c4618841f98beca17742ec20a84091df542ee779840f1ded39962f8824e962305bc5884db19b6239940b68dbe9b6305bc0b48db0a173018c71c81411c0131262498c48a16b18ac82b50b383b64152858c025003216942d183f0a15f12ec27a509ba136108a856c36b0cb5348e1dd84229a07122c2564cf7817e02ec03086450a3e1a7a67accf51a0633c40b58d0099eb33d467b816d1a4533d60b7816919e92c460438b1102352f4e2d28434800b00540028bd2a1570c0c7e150a38b46154a83fc06300c241fa850c67f1fee0fea84fc5ab0ca54246314901ca11f044425a4bc1876e2f02845c6292111421e88682d8a0d3421c314906920db02fc05d806320da147a844c0630926135a843c06320d21362842c5d70aed420e2dd8656a0db126c26b4d199aa6051c68c5069a0da41a283fcde920fe34240318061210304fc68c507f80c637a40308d289bd341fc0a2814b1bd141fe6fd81411c6d41b605f80bb0a3e132430f906d0c72191483bc65320e302fc059848520df169423f50698c5241a4836c0bf016618f432f8484a0d3018434f8b898c3e02fc0598639090a2e2423f506586da196a6f2c06500c605140a58de51bd6158c6f7505780ca14dc2ba505585461c3a382c70504ad413e30b861b03ed41361db840507f5412e0ed90458562095a821c0c301720752381c0b9016e176a212c4250b961b3c381504189f2059281ec49d079218725dac42d176925e60c880f302d204fc4bc503b83560e4281bc1b5072140d623a83c9086940c68189035101e04444805035821a045444150319066230c08789dea05f191c32944b187aa12c42fb854aa0570f54814c52f0a8d40860cf8c92a03f3ffc2fb859a895317dc254854aa03b0d2c7c2501b830205fc025809ca03314dc2a950178afe402e296854698bf15542a9805518bd40262da8fe6a00f0c5409083329fff143c27e4ffb8b5a025c14c4ff586da0e427f9c04f01413fb669b8feb9d5a3f862048eae9fbf3a8c75885971d713f763138f849faf084419a4fc99da2375413d8ede9f8714c42fe4fbf86163ef61b98cc89b9309fc6e44fb58cc218fa7c7c6611f1718a431e4f878c4e18f27c2c6610c793dee1eb85469ee7168c3294df19bf637c40b58d8c9ee304441914f69822a0c8a7b0c3031ebb04341914f5986060c8a7abc10703053d0629785489cc3138c64f4df38916138c08884ae9b7712542844bd588c22f52677c5370c3933ae2988ce984b61672669c30b199133466688cd299cf122c2878f4c99a333446fe816d1b75334e6698e6099c718943294cdf8a1e13fa66ec49b0a11335e2c3862e99a737cc0b78dac99a305a40b58d8e999b170432c4cc984b60d520f9c1f303ea1872662c61d03ea0d92214c4610776100c84d8428998711941dd8569080533065ff843a997f036c144809c997b03946474cbb8342031a136c1eb04d932e62c586309963162c2c38af095d716042c2857d15d532ae03184d897bb124c5ee4ca989e218ca651c4db091212b2650c52f0a95327e24584ae993b0b441c74c9b833e075200bc25f002d326627c8422992f01440984c95816e07524bdc03f12f5324e15f80c68d47104c25586a300d9324607680f31b011a8e351811a991f067c0634c8d80b63fd2645c0ed02da32260c8879d0d6e057a643c1dd04fa432216dc2a105ae0b6c8644c8588d2157c1fe4c838106111a640c59d06ce094c1af4c7d81b6027263dc25b0b6a3b6228ac5150b86195a63cc09703091fee29685488fef0d2419846438696190a3edc211065d04d63308652825f04d400d812e8f9316d432c47358fb601f403c87350a021f223fac6170aa51fae15f83848e6b191403e807b0fea1cd461287f68e6b1cd43fd861f0cbe1fac3294c778c8a194a63ac65f0ca531ce26f84b498e301dc03d8c6f83fe0a121fbc5f90a950fb61f6801f07ed31a6226847c98cf037404e4c65809e114462fc3c107dd316e7cf860b0aa93166181832098af143c2924c53892a12fa627c495098131361b583589897087c1994c03812e) (q (ReplayFast.packedGroup 6 0x18c71c81072172019473a837106761a1c81182a301a602cc00c809904ee0e4416b47c7882a115c74647bf80c638e407681072172019473a83710d021d6c34680d30066046c25287bf1d1a105474847bf804a00641f7843d08ae021c6df479981da1f1c1b8474b8e96062c35881bf00c6052c0688033017e02cc23f843d1cb2105472a806b08ae1a046d2868d0f751d2e35881bf0296034401980bf016611fc8388485087a1efc3cc874b142922c601988b0942b10f40a580d10066018434c80570ca617c42f58a15082a01ac33f86810d1a1eec6e68de31bba0a8c2248bd91bbd28560a580331bc23b9c3dd90cb06e11d2e08380630c4235ec6078cc7179a0614076816f16220f543a54799817e02cc242907108fe115c22687990fb3331c20a8cd88f33052c068803300c21a6402b86530be217ac3cc82b10fb210547908f3900d51f66158814b01a2015c7988ee717b228523dfc0bf016611fc35881bf00ca1efc6e384571d86105476347bf80c6019472280ed017e02cc23f843d00661eec347902d0de11e6679484151e6d1ac603080631a3a06fc6a887991a5a062c076813f02721ac481186ab00c234b405f80b308fe12142ee87bf0fb200e401f8cff08ae35923ecc43d0d1a01840318d1d01da019469d80570f7633fc22b8d65089a1f646b68d4707721f523ecc0b30032026413b806500c234ec1448d4d0546035416c47bb82de1eea3dfc43d0d1a01840318d1d1a5a03b40328d3b020e02f402b802302ce31e43df8cff08ae11346b28d6d007e0ee43ea826f1a8d1f5603d81e10cd51efe01c87bb819a021a3ccc061173e1a64392d0cd074e41da38ec7bb09d61efa334c03902da046a2bbc7d50ca5108e30b84c0837f02fc0598577084619a424290710e4a06fc030869921a634b46b880651a761c743ec85eb1ae615843cc47d980c21a64329479980ca15cc2fa87d90e66198c3cc471d80c21a642f98652837f1c9483880bf01661214032806300c2119c2de81bf1a72346c6b490d30332158c695871d1a9617bc2b98d6b21c61f6238ec563054603540068403001e005482a41bf8b7a119c39280bf016641c4242806500c601841db84071a42434c0cc8d311a7e433c03280610ae635ac02b82b10ad21f64399871d0806416c0df90628e6f43ac27a472d80ca18ac2ba45bd8a1a018c2de472580c2008400c86250c4604c45c1471f9a36101c6904669a0e21cdc20a8669000202fc05984850e3e33648698e908e3f41c439b84150cd2108c85890bb1c5602fc05984850002018c72c81450e3e18e42798f3a8e3f1cb467b84f5181a1c940dd871f024e0d3264dc27f01111cee1cc8c9a8e6f108c3348ef32162018c72a8cc7000202fc059848520e21cdc0a290d31d191cde7938cc70e6e1cec31c86528e6f16142c6858b0e661cdc398872b8b464062334c669081e1024000842300c6389c39581451cad1cae67b80bf0166121483890d31d1d19a62bb84230812103c334819908ce1b5438d806500ae3b147fc8ee50bde15cc7928f2e8dab02fc05984848cd3018c72b4423a1ce43948588d750aee1cac211840f0cd10e961d286528cd3108c0308669087a119c6bd80bf016601940318e111bde12042248457090a06647178d9b00fa0eec01880cb0daa100c6618e330bde38741518de521a6381a36ac0cb00fa019470880bd00ae008c379905b0d1a418c37782a904ee09bc70c442380c210f4233806500ae34142248d0d077634442b186fd0de6425c21184f91a0114660aa86d50a3135d62bb850d004a008400c84bb1aea0fcc098832d21e21552879c25b1e3943c60318deb8c2e182c26d4d798b76342e1b686588e571204030869921ca35ec85885770a1a02fc059848508fe11246bc90f1096e142c0318deb00c2342c34c90d31c020514395850f0e5943c6030869921df12046bd86530c7213d26bcd0af0c7235e2872cd7b017e02cc032806102ba43767328484a1b3186c864c60f09b542c62bb909b8a1a32aa7fcc0d30546000e36e8c8d0cfe000c0354faf881610446b24f23817e02f401290131ff2004a718ce311e46105c7934e31882638c2796c409081e10347964f3583c21c3a799c1ff064d332e6bd8cca961f0aa45874481817e02cc22a90b109013c962b487329adf35c42028d689acf359c6b74d7b804a0064311862107e535e625d8d751e751a4e34986949aeb12ec3ea4cf78042006431286230261096612c869a8fab009400c83f30b520fba2bbd0e520d21f942bb84dd0faa3ebc3ec47d58aee41a405f80b300ca15cc27a90dd090915de2bb90e520d21f9479287d90b0a43ba2bbc57721ca41a43f280610f7613943ea8cf71acf359c2038d7a99ef439483487e50f76139403087d51af215dc012801907de10f403084491aea01940308d3d1af6426c2b187d88fab439483487e50f7613942bb8635881e18d22bbd0e520d21f9403087d50aee1eec2728cf71ade3c8c718c4151e6933de83484f48aef439483487e51c623ccc8648cf70b0a15dc3ec4cf7a192188c87280bf016612143968cf700c639640a290d91d21432687290690fca01848648d709e672e843ead0e520d21f9471887d50f76139485790690fca3cd479985850fb11f5687290690fca439c1f287d50b1643be87290690c621f92873c0bf016611fa718ce3121ca) (ReplayFast.packedGroup 6 0x17047494e2f83761492715c48b1ffd389e5f086331555389626e84d09c3b2f844da4e198c66248a708ca8917c22a12473c8e7153e2a9c5448a9514de045428783d51c4931d630f8c7499bf122c66f4de597c227c26f1c26708f210ec0128647181a181c23d8b8d06c13786178829c826b187c09a4ddf818207526eec5b50cad37460f585588b3f2f842cf4dcd85da0a72399c73315e9371e50e88d493ff0454257459f8b3e16d44ff47ad80021eb26dfc5f90645369e4978115167536962dd86589af7198c61289f69aeb04547ac4d6d83f20c9a6b5cbe1184a2d726b4cb5b16d235966138b669abb2f842d08b21122617e47b44d518a5616826a6c115064d352e0dd8d4786d60e4269ec0010ec934e65f08c251659349626f84e115d9347626f84e117c22bb268dc4df09c22bda68ac4e119ad344e2d086311415343610a829c9a0b06dc42e4d01822a12d23d2c0010f4933fe2c4902a99ef1614318480583822012679c2c10be9336608a81bb1bf5332e0dd8ab693bf277c5f089e0998f0d9c1d84cc3895e32f62fd832299630b042eb4ca38b4217e4297835b1349326e26f84e1139d32265068c25141531c60dd8528884b11942124993842e264a380c1930e01314e1e9901689f7034427d4c4381c61c2a334c0ef0cd130d601d8c9a985f3cb47184c2b8b6a407a610c1952081307e2be8cb0981f0ae465e40f381e632225e7c039179d1bfe06a86fe82af039c0ab46fd80be1bf23ddc0390f75302e0d18fd4980b15ec3fd4781834e1e025e6c1a103a52f1e1a28c4291a3037446846ef81961bba3b3c07900fa30bc615807b1842430460f8bc7186a18443048766977b0c441af4b9f89e6422a5c4c437086a12545c3c3c109812e0e2b480049623007c575c46d0869285628289838c360d923f6c07900f640e23dbc4770582031a3dac5310b411d9e2b485790e691d763b38beb00fa01ec3ae85a30b521dc63da8c250f6d1d763ae87b30b4a1fbc3f6876f80fa01ec612475d98e21d742d6876e8ebb2fa43ae476f97d21ed23b3cbeb0ece16a43b88be90edd22c6313901c8ff3034c00247e986220d823f2c3b707fd1c1613c8336800b001438247d988ee1efe0d3851e8f330f5c650474f8b12160c2c68b708e6716ec2da8aee8e6321dc2c088708e5b15ec2c4858715e51ca65768aeb15cd1c9606b8bbc8e3f260c1eb89708e371254282466d8c3a1e0c31ac53f0059174e270862e890f07c424345d18c5615ba2dec1a3070915de0f48232837f174406285d28333437c0b24057860617f200cc569208900060318061000219b402b8019037e06645c387251a2506662048199081e018c030866d0e4a38f20dfc001003206fc08381ab0aee102420781990b7a061403180610cda02fc059806520e2121432985eb1b4e391c72e857302de15a43a745bd8812103c03187bf1cad15de0df800100c601842bb8cf302de06ac00c8107017e02cc0c29071090a018403180651a2a2e1c33686530bd634842b985630e9d15de000801900c2018c3df871e8333018c6bd8c0a800315dc000863500ae066439284818c46187c27a4199837e15dc0a0871b0032103c20484810c6a03b408380bf0166019424290eb09ea41a47478ec50332119c0688799191a3b9415885ef1e5d15de2408635037e015c2bb813f020e1cdc3f28b888aef120431a81bf0b7a13d483485770a1a43c22dec10721d515de03084f30e5a1ca483887330aa61cc41ea857f1ad112066bd863500ae00640df80bf0166019403085770b7a05043f287d9116213cc2408a151a4a158c3fc87e907ca11fa50acd7b0e49120603285731622120450a4b11817e02cc2f58484942b1f946bd8652916343bc3f2c0611e4619e23ecc0610e4a34c22dec6350b7a13cc02b86350b7a18dc1e684dd00c61ca4834850d194516f631a84dd211115de31a84dd037e04fc8448d7b0c6a015c31c90690b7a13cc2bb47d5874e43323e3c5ff09b51c760c587d48c6b426c00c86350e3a41a420684091996103c00080bf0166019483884850ca63b2472d85eb0ff215a479e463580321c7420686348e3b06fc3e3810700c61364619850d20d21c7426f84e50fc91f5606a8c8c8f8f01845d2869d017e02cc24287c70cc641da3e3c06100ca34f405e80bb06760e146ae4057837e041c02b907f00c2057403187d5180a1f1a3eac06100ae06fc0a0815d020e41fc5cb87c7817e02ec059907121c2121202bc06100ae01945cb815d017e02cc86e47bf817e02cc0444057803202fc059840f00ae032c85d8dd50113115c23f4057837e00cc0358019081e06fc01980bf017a02cc032806300ae008c340868d21763adc72980ed08fe10f422484571e0237541dd80890faa09dc1378ed08e97062c358c0ed02711a660cc813880331ac400c90bb0d6206fc03180191c9e050401980bf016611fc21e84571ba2032c03586810d1a021c0b68e6a86e311242198c5307dd006600c86b100c21a641b887248cd70b441ca43cf848215521b8cd7b0fb1006635881bf0e963a041b88e7b0032439c3e38e908033018c71c80ed00ca39d408390b90066015c01280191b7e01dc0658db10f7e1a3c043843d048239c44a381db0d0219ac3ad83cf02363a3425283ee8f7f36fc0658107217222c21b8c1bf0e961ac43df8db1037e1ac43a587bf02ce)))) (q (q (ReplayFast.packedGroup 6 0x1ec23c7c0010f1d167e061813c82672ffc09980970b3e276c0c18c9702620a7400e90c293b7009c0148275018a10ea492c0c10186276a490c1071331230e014801f0261167e0998bff04a61064461859f13be24944ef859f04a6248452049df8b3e025c129841913be34341298c2504a62f8459649df93be290620c8d14924b248469c45d386060c922cfc59f124a174c5208a5112422caa528cc27166d29062cf89250ba624844928419148238ac6b28b5a948324945a38c2716a5174e2e98ec7166d174e04b8d0d0ba5277e04b8d0c8ba710642e98e2b14ae226a490c0971241009601289de8ba72d1c5a985870ba62d02492c59f0c8e24945208b39026a2a247198b2494831064715848b012e2da40c181070c5212bc26e84d108da35aa51dc49d0059249658e8b41124a300c0838cc2924b137c56c48c397fe04cc13382530832249451d8a4114a2230c66b8b210c6613ac5644cd784a62f82461c8c308321ed47158be10c66328e5ac84dd0c562cce26886170ba1295e08890a494a3191c63a841914a22f845974a518c8e10645f08c75083238ac5af4a41924a094c20c8a4114a22f8458d4a5184a610645f08a4598462cf2520c64718ea10645f08b4a94772ffc09980970b3e106451d8a41164a3ffc2fd8183020e0c8a520cec50916191c63a84191ffe2da251dc64718ea2c7451ccb5518462d02515c2ef0539269e5068e5b13f1230e323809708ea10ec012847b0bd6031c32986070302067c1b0459f84ce094c20c88c3124a335c51586470c42194c2cf89a71472395c3328e2b1af528e661287b5140928ae20c8e38924b191c3108097181a2486490892493bf02fc21d492588da154c1e4843a92430f8421d80b90186247e0ea8180921b0f34256490181ce0602461c2530832277c461890117c2240e71589f09203106412988c311ab38ac4fa48c393d62f844f4413397fe04cc12984191186240446a890319462f846128b2d12422ccc529490384a610646518be1184a2d2246acbff0266230c1298903121a23541b98dc6921b094c651890c923b18a4268490d924a28ec528848b022a12cc1ea8a2a92072ffc099890d1185240612984191946240c5f0891f123a28e44928900923b328c481841904a62f8448f8cf3217a29043da85731239290620c825317c22ccc20c8e2b1491247e58d89091ad22902481c253121a247c51d8903124b056481c491f9946243467990bd148a295c48f892d0c6215f42b9892494af10645998a5f14a218c42be857314ad291632f8cf30bea0ad466d490d948a243458e8d69822a2662679c4750582276a461cbff0266230c651c8c504ea031421d8c89879235a24d3cc2513d9269615a8cf2918b07d40f585549187094c20c89df118a2f8465189a513d2056446148c5934e27ac4628b3382b2140a4edc275005610ea2cfc9db1c622782099c267026638742cf8253083232245998e59184a3b1e5668e6b8b1a18c272ccc2516712cce66b825308322cdc3da8e6b16653226644813317fe387412984191cb239ec6128ec59d7a18ca761c5810c613af62708e9389ca2b8273dc6331ceb1384738c4e515c5396612984191cb230946ba892c9cd714dc2e84e6786ce196272ccb57125e122c08a84af15f2139c4574c898266094c20c8c8913c230944f14c898832094c0998e1d19123964612863309ca273272cc41904a6322431984e51395391e2fd84ae9c4f13742574d6b893a10ea6b4c3c10aa5167e70e813317fe094c20c859e99af11d42eb459f8b3e335c69c8d159ad630945f08e2699af335c59b8b39184e2caa66bcd691c8e335c4968d15123d335e08a8e5909c2327c66b8b469cb338ac5aa459f8b3e396272dcc2b13dd396650589fd141227d468a89e09c3b11b470e4e578a6e381272ac1bb02f1393e296857b0a8d391e7158b529c8b0c041b04d0d85da343271cc9f513c238ac4f54e3193c630ac4ee4e279c562d22598cb31166d38765ff81330876121405a8cd89c3306ec2934e118d520922702c6270add3796314861c966316ec5984dc186da26aa6aec5b50b822bc268ec5b50b822cca66cc3c7005218a461cc13d09b504ce23c8132973700b418c8917893e1872473c11502222022099c2ef02651f1e61c8b6882672ffc21d83c10792154c5ff843b078e009471c8133035311ec1338e45018d04ce145843b003e191c63a802902660f041e48de304a6106423d87c711ce245c5f081a916422cf44898b5f15ba122c08a84e5095d06a620c825317c210ec014801f026606a44808b1b0376143c6e08e6702da38120d4c41904a62f84133843b004a031c68e81a906ce3e8c70c491784a6357470882531a3a094c71348e791ce2e6c592891716b62da4570811507aa139425a4b9b97360d9c66c4d1396722cac65c8acc99b33e8c496891f197223d261cc50f16a92e6e13482670c8e0d84303860f0ca617ac2b7823317362c7461c8b3097372e6c48689251873143c1b68ebc97370d3466c47c78c8e31d46f18e470832094c6f18e1d1bca099c21d8025018e0f241e3864704a610640d4835d17361f1c30e8e311192230c45e852f0b16344a0d4c36103520c0409b8c389c8f278446289b913ea282c0dd84e10a513916810819d21920d8271cc44d053938ce28790649c63094c0dd8be10c5627a41c689fb0a1e) (q (ReplayFast.packedGroup 6 0x38e289fcf6b04a1275e4eb8f8d86ca3e341b0513d8052007c095513b8c4644de2d290d6984f44b46139136a27317ec7ff513788720f041e3911d01e544d689a83629cb30c5c72c513584a61682613c0f3184e18ca899c633226313745d04e578b4a114472b512d8e3603ca892c30322470c946f1854aa243041c7ac511f8a7608242aa511d97fa12f2575c5a315d5444e29d820d0aa905ce0868172a1bf13041e68ca0a17718ac30e4c2789ba309a779c4dd0a51378e1e681070981374684d8b649837041c60d4d139eb218cc08384dd097d27a624a897380aa014426040f397fe328c4f485a51de603ca149d07f12e503ce07982931a2532262d18c88852727a41498647157d2c6e1a582f9049128e651c826e85272c6c14989e89667181c817429397fe1694149802508da11ec21d90d70056181c599837906c12cce063826f06f60d7a149c5a51bc60a4a58dcbff194603cc5ff8419163614bc6e88a8d21362a1c2cd85b1166537466e890bb0832437a877c0c5018610ac016838506320d7a86fc52f0b42094c86e91130c614376287865b21970d9c1b14b338c5618cc26e8b32a1772c64798c63309d62b1258dcbff01e62c6c5428e3316413cb616590ee9ba32c7c7198b289947168c88f4abf8b4a31d2501c3d71a0503ce0798bff0b4a3892367c6cf0df1275e307856e81e73bcc07948d587ae0f5455f413393fa275c5018c53139503ce0798bff0266449446a4a398a76374246ac419224228e446a8e2b16d2261c89181ff0c6612ac1fbc3f70641295e26f8a5681e73bcc0794a5787aa12b2522d0b113b103ce5ff912501e5209e84d89f28a07170432b44a787a20c7e26f8d0281e7209c5ff8419063e129c07990df0a5e140c481c48b00ad140e3318fe70b6217047cb8b5121ae17fc2b740f3883203cc20c90ca81e70d3c522848b14ae38ac281909b01e62d6431583030bfa0d0429582270ae9129e20c911d0832437420c8902863f04cc5ff8419225a129c18f8ca31c562a8a651cca31c5642ec4a94ca39c562a6a18fc48b063e3cb486f431f891638ac651852f1e620c7c3194ca38c66426c8618ca2a25f12a42fe44a78832129c4c0907f21bd129e522852f1e6218cc253831f8bfa12ac18f8ca0a25b44b42458e2b13e23cb629785a10bfa094c796512d93ce308c4f7512b870a0bf2894c30106bd449e2728adc904f2ffc4139125991210ec23c8438904f04cc4138bff224e045420c9124a24f106446a89eaa24b4484891cf3312fa38ac4c3413397fe04cc7125121968e38ac5ad511f9912333a871c26f06bd437e5af8e2b16953cee0ff8f4093f7036404c48279aea209a4f4cbff1c49209e5ff89fb1c4a209c4f484191fce16c486b90e30bfe180c2b749e997fe27ec71288270832446c4814827883227a44818fe70b62447c236843b07923cec70290df104d3cee8728f3aa23f197c88ec9f91c5627ba4fdc41913f643765f08fe704a616c486e8cdb06c9446e31090d69c4b11b421b4cdb8c1e18642b749fb97fe10644fd890313d3322466d4903920627a24fdc43907820f241e384190aa6426c4fd862b1c4a18ca88cc38506c512c627384b08d971b2c37c5117988e2b3260cc55b0aaa0fa460c4fad86ce3eb288ac2f90759444e590858b158d444627589c0a21f41c4836510b9e4610b450a85050c2e186c37a83610ab20afc22883e904de060487c80232041441e30c86f4a20b07e42aa51038c5218ea880c6190aa543fe83f898aa1fb044440550fb86ce196a87cc08d0262060a87bc1ff1a99391e7238324a1df06ac1ca50e38c8e31d48714827935626f41ea86b309ba209c25a50e78c3e435a86ec63309c24372872c5b10bea0b2c85b502b8afe40aa871c5c1140d290e17d8a42a1c306ec0da8830a1bf273c4fc81bb09be14a286ec5c113e5434e83f8974a19f16c42cd50cba1163f9a864c3031f25430e2d88d0aa17707fc79986330956328285cc60f203942c61eb8be1088a09f43cc50a583f241b2798c631064e0c8c2a28f3095d732245754cef8c5633ba84dc5310b82166a845c5b11889422604184429e9f3d3c282507f83fe31624d2c9a504dd41de0418444a0e30c0c792504583763fd2820c2ef052d407e0fc82cb052d3cf61778ec49e7717044db4f3987ae3b92798c5fb09653cb618083649e53037404d4f279aa21562792c1f906413c8e25185049e4301fc14e4f0187ae1102779c64718e93b9e1e984409dcb045465eccbd09653b263198b74904f043c4134ec78c360d82762c215052d04ce09983650c0e38e2149c6470cc60bcc14b82990526396e30383648f4f00043d34e398c8e38e272cc38506bd395e17782989c7311342f882989c6301e403b8bf89af719948174b8788da1212480c71b1202276c6bd802509262e1c09581eb21d611445154dc7837606d444c4c278926309a480c71b1b8e025c23681a91202121270ec11f005906a604b8269004a35ec2dc846d035206026e3c2690e3600946bd85b9170e00a46674d7b803e333a6b5c1b70a513596287865a970f00b40958b869a0b34144714d3989d613bc4374d15803e336e23c843a99af030c1c24c27889212f2603c63316bd300e2c3858915ed2cde2c4854c965b0f9c6034b2b8c4631da528c58b14a12b664fa8c4713952946275862e9483137431989df8002) (ReplayFast.packedGroup 6 0x1c9a3eac8c50c5d1f3e60d835e8047008c0fb826b018d18be8b08cce841f18bc10783e307d6124c5cf8629220e333a107c62f07d60f8c31086470f9e0c44093833106661544107865302fe1f5466747cf8c5e1f3c24a871b0a1211cc3fa49a789de13ac41447cf8f9e18bc1f290b5134e43c4504915d09d63ec2878d16921e142d63e7862f07d60f8c1f2849322c642d48b5915d1f6213ac276883aa2bb45744ec50b58b461884323906d216a18ac0f78ccea2d745ac3198a0b13de44a4503516b8c6627628b1c9f922c645a641884f113893ec64e591331385387629885b30b3918be3e78e1d092a1c6c25e84c10a1a142426e812708e6260c26491071f1a186485190f10c5e3ec48b29169139e16044e451698b1a160c50351658aea15bc11885d69f634594506462f8c5e3ec46ee89ca9f6337747d88a0a8c5f18bc50650f193f244843174e1d93061f3c24984bd0982137409390f11c3a269c504c62f141244848b2858d137e2cfc4e151659ea620e270ec5a91c3a154a878d0a31c3b124c2608125023e14ec29c8e1d1eee02ec28f90f0a2c718cc4fc5161817a09ba8afcb0506c2456e0cf817ea2ab16344e44a09941216344e55121938a16344fb49a7941627bc4ec841f134d3d8e60d8360999f3e3460dc317063200b22cfc4370b3e136a582c17f030603640ea4ae1999e1172480c987193a2a7a3e7c7cf092a142438d84730fea130425e84c9220e306c7c647f587ca1f761e084348f9f24047b1850d0f9e44843ee8ae122be2c148998adb0fea225a899c41f1ffd2c1643e87f515852b868ad88ad15ee1fd627685228fbb240428687f50fba2b846ee8b4295c31f744808f630f9e44841e68ae1160944861f583e309261434314906909e612fc08f802d220f188432383170a761872582cdd116151f3e582915522c21f3a59fc41f18552c1659f89011ec6441c3fa8ae116092cfe4c18b3f22b645545aa4b3f8fea2cfc5b44f6387ca44847b14b09846e18f2480d13307ca2c248b1890108fa188432385a3223a435c8b28adb1532225c8b3c4ed181145962878fff083e419453f4901a2c644cc584916512022d528b2c3cd0a1e4594223852700fe06ac0c0516587ca240458a5163a2660f94584915b22bf457c8b0c63309de13ac4354c818a6217046408658a2bf3ffc20f863322bb13bc2758866a2b718cc8acc4ef09d621ca899d15922661f3e4c187cf0926130408381251c3a35b42ab515996124556287852309ba12f430d9151a1f60d82894c41f213544862d18cf6a23b168c63a4b098fea2c245a18ad31cd624045a25107a266260c5a24e1d8c2e14ec5b1c5391c3a1302584d10707ca1f7457087f516123d244808b0a96130f94584912116d6107c84d88b116c5441e3ee8ae10fea4404582cb051e92260c5854f498b6a3d2486587c8a20316a467bc553220e156a582c98316d52b863fa8b05079a0f948808ae1083e33dc612863106021634190844504fa257a887d129064144065848dd1883e110267bc41f184a2d86129835f06ce1f22570ce6b15751f763fa8b67130e2cfc5b48983079a0f941f183eb160e2b8422387dd153e0c0c190827f0bce40742c1862716c11f763ee86210c8e0b447a185e50b0616c45b085370c4e15c4117802d0b720c6430e49838926260a59fcb6715c216348aa862e960b18cc88e84dd0c2e130c2ab81071ad91fd632385a318ea1fd45a28ad319ee443c59f47f5a202456432385a318ea1fd420f8b0b157633dc8878b048feb191c2d18c750fea31648528dd08feb168c3fa83cd22b641b40fc91510c65456e84d844116091fd62d187f4a2b3191c2d18c7522af2da43198ae122ab13c444d51018b460f9488091548feb1fd488e51558b460f9437a855aa29703040d382fca29318842d4902e9fff143c7ff85f70b42196c865c253219544b62ba8475058a175a890c7e116862a84181836d067e342c28a838f06460e440768f830b8a1c727abc5f90641395e192828500fe3d5a71cc107035605fa702c4dd0a4534561b08365057e16f2613d07f130d294629b855693fb0b442f2498389e612f248ec3c108712406249891c835306a42c3858d15d106a65b9858b15e904ce1f280f38b52154a012ce3901e644b40128439079210dc23a8c89184e282c702813281e744b401280f308720f041e39120804b38e407991491306009450589f513fa29444e5402581e644b42d2914b1a2a06a401289011cae448689084c0835306a48a5c9831c7203cc8a4914b22a7124c6895151864e13740838c32930744b46514025804a260c13485b8a29f169c817514d8c5619b28a5cb7520fe266a8a2c53b0aa538e68a280f31c72452421c83c71239452632f86230b4a40ba8a3c4f30d6545160798e39092a24728a1c1ff19412476279891c9c7344b471c8e24a28307fc8914e39984e38e44fc912d01e644ec87fc9bd1c6627ba71cce3921fe06a689680f30b4a188c0d450ff81e6309c896849321fd44661b68a98a1ff44ec20c8ca3223214bc72c90ff2272448c0ff90ef9c66256a72cd07f130138e6079912d228244ec20c8be104a6396424b8e390875396620c913b17c2094c012914307ce0f0421d80c5018639648775143898211b489e843aa28303cc89d8c27225a328c88ccb4b16be38cc5554e398186031488c41a98352))) (q (ReplayFast.packedGroup 6 0x24c67b89eba0fe27aa58ec4f322e230ca4abc9371f4a024c719895712fa16d488b895c92af255c33581c1112633fc4354957963a16d488b8ac4926f024c49b89512306255a49bc937012645f42878b37219626e46f98860a197024c8be852f0b6a143c32e90cb0b39460e2878ddc966f37744dc8a8903fe260c53783cd166d45fe0888326926f3e94049917d0a1e45fc49b88612303138c2914937812645f428785b5126e19728bfca890b6a445c532517d952a16d488b8a66a2f70d243204f3f84a644424fecf3f0b2e27f28b8c6290c3e124c4c18b9f024a45c466249c383f2270a8bcc3cd0a9545de2da9110992b05fc58280c1033e0bf2049c61f012618a45ff849b0a361424662843506220c6400f83c122d6260c09840938c3e18a45ff849b0a3a14342849069085e331460d8093225632540c04cc58c8e33147c65175885e306a8b9c34b0c7d45c61ef8c1aa2db459c44747f78622049c3fb51178b121782888c52f0b39441620f8fe6a14b07fc1904e9382223cca46ac3d30882328420c81ff129e36ec4a8431f9d26235418f8a6e9d273a4c5318fb189be0f546814f4582223d62749c4a7083e42c44a64e2786221bd44e1c3490d5d1f560838e268ccf0c441a3862e873705fc0c0820f809604c2040c081041e1f541cd86670faa02041078bff073645b431086470c52126c28d861d0a120c6474947d58faa270a75ec4ed15a12ae6061847e935b139c4e2439f88e610da0f6c2190aad02060f680810faa0e7a49bc3670fd11f562d4831115991d963ad86f28c5f1bd4197439f841e07b4040831122e107b63178647212226b48b7911d073e0f843ea81ed13ea26cc49c8ab913ed07b684889ad22de191c88e839f07c21f54317820f03da24d44f089e3157226ba0f6d091135a45bc323911d073e0f843ea83cd0c5e07b44f5893713da2ae44d841ed863e18bc3b281ec8fab16a43ea89cb86220d924d6c9cb0c5e26b44e189d4935b272c31789ad1386274a4d6c9cb212218bc4e18e331359272e848862f041e10f429989c38622083c8b84827869218f2299c533138a27d44ee89e707a2107c681882709ba3d2435989f68a67270c21e89cb0a6627824e5c4a72266272a4e1c9c31362459c4174e93886a007c73ac13122d519be1a58c108c5f0c7433790910c5d39c68b58cdf809e060a58fcac522ce21fa317c39b041e18bc5ff916d0a1a452c83481ed0fd6186c18c850908e610d400f83c1163e45aa317ccdf0c5e11f267bc5b51a1518be8b7862e873f45bc2d4839e99bf337c1cd4ce78a6e08dc2ba462f8b5218ba66fc64722391fae1b287eb06c1322616885e2963f325c2ab4b15859e0b340f247158a1a4192317ccf703da0f8405d80bd070a18ba333cfb10a1a41a40f6c5a919ee0fa40f645958b2a015a1cdc081041e0e6c38a866f0cce28344e88a0a8cdf0e6c10780810e2a2ffc286866f162a45b458f8c891bba196c281836716fa195c1b183610b62121c30785789913346c2914b1f9672377459d4b1596d237745b5466f81022ffc286866f06062c54293466f8102083c1cd87150cde2c7c5ff850d1bba3a4c3194b1f9ce218ca337c081073619ba58ace3906452ae616885b50bc91c562d18bff0e2a186c2848c89147311cc21a471586ca0d8415f8a388ccf02041cd87150cce18cc75e8e7513a31ba45ff4667a2da083c33347cd8a1a141a38ad16d041e19bc33391170c6613ac5ff8acf0dd314346ee466f841e45b456386671cd62c9a333c5a318be30dc28445358a1a148a299d13313a1144e33386e907b5057e2d1906c807b316401e830300ae14d40af44458b46156a0afcf4d0bfa3d140ca853301de057a040c39b0102083c64d844513b2273c4f2871513dd1116040820f193618ca040c39b01010b262d191048103083c55c844518460b2456d8b550f9a1f444c08b0109be0f4418184ad096a111c29184410bee123424781170102118c289832103f609f4337859d0b8a418a164ccdf0592129c6738af685932c547ff850f06060b242ca86568fc7143c2914445841e2ae40b3834f163e2c2c57287e70fc645845a28b6922e60c0c1e88f4d0bfa107c2229111032a14d429980390216057e0af8fcf0ce52c7e31984e51d7a2aec569841f1e920c0c84d8ae306422b7c2d190a4957345d455c8ac5188e2c7a55ccab9167244cc57e517595f62ca45638b19164a107c3198631082211028b9cb0b22c22d147a28b68a2e345b437a8f8d003a00ac1f78556a2d705fc0c180d9013945262da85e0947328e41379101803a00ac1f750f18092092a566d16d0dea155255cc63309d62ae456291331599333e10d855a83db45b42d485530aaa0f840f68cce983b45ac85a4bb589c2139436ac4e910d90e7e36a9145183a333a1cdd1011f3218842d490d707362ed4242439ba20245bc8b691490b52154c2aa83e10dea18bc60d839b073e43c28b7c5a9003e024c1f48ae0a2d7138c2738ae4a20316a488083e107d218bc8b685550dea186c30783e907c245aa8b6c6190a763e32885d10b150518be1b08363062e18ba8b5c6210c8e187460d80bb017a0e128b0cb4509162ca2888c4b31651326e64d89cf13f2137c4f24c9ba2ba326c888515d938a13944ee510b89d62992878c06100ca093a85ac89f10ee137c4454fb18b52442c2834a098002) (q (ReplayFast.packedGroup 6 0x2dd412e861b0602186418b830d1696122c7ff841d12fd0c365ba85050a1a140c32b8b710b62275a12ec081007a051c5978b7516be09745a5848b0f9628047ff859512fd09760a3803d01022d7c12e81f5155509765ba8c8116e2097417ece33169509764e987f106c20d947c6801d00562ffc24d862b2296146c2848cc5192610d431290f8828f00f412e898b028e41fc4fc425d828e00f412e830d063e24f44cd852f068e186c307861905fa240c4c042fd807a266c28285090a1a106484d899721f60bf41b182c1090e15e21a3c03d03ea0d0c4c041f586ca1bd47c6848700470d940fa802b06c20dec5ff849b0a3614240118f9908690c7e186825d028e0c7c30383010c36429401e8a0b0a5e0d1c84689ee868f00f450585050a12143420c830f14890c7e12e8147007a0c7c1a3834316a90d1e297834703fe0c0c8978324868f00f44f783438a1e454218fc36106ce0c7c50581ff0fa50c7e1b2825306c20d9c5f084190f9a196a187d1371bba2832186c03d061a0d1c01e81470cce00f412e8147061a14bc345848b0a1e24da186c1470fee0b3e30d83190a0a147489580b712b9051e18887c3007a0c7c5b4852f13160c4412e8aa310ce2d148b08c810fce0db48328d0b0bfa14541c783910a2e1714186830f059e41541a18c8d027e051c257486786221fde3f5914b17fd0c7e18f87d786221f0a1a3d0ef13010c7e01e825d0fd20c7c18883670dea0c441998107068e0e4432d81c10fab143c44b434790ca398454c431f86221fa41b287eb06ce094c8a5850708322f841a3425d807a25d412e831e8fa70c0c72b865b04a6143450a47cb8a1e43ec3f4425d862209743e1c6f51f11097601e8b2904ba434c4f2425d8fd20d9c12e471f92ee14bc481468b9cb227ba333d07f141512ce36c868a883707e46504347956a0e440e088ac863f41fc4f242cd8b623cfa12eca8d072207044454093994212ac193403d859a0c7c040803d012625645904093807a0d1c049866704b90d1e166831f010200f45ad8b3d09160d1c4f883031f8622c45ac4347868e00f2049c31f01020b343238abf16ba27445ad403d859a0c7c040803d16421fdc4f8830312ae0c8a01ec2cd063e020420d8b0316b61f5c3e98167069e024c59e848b1c4e27c4181803d0645106e166831f01022a6c3238abf16ba33dc5ad425d8c3e191c3148bff0936146c28e825d198a0c6409e8866859b0c7c1668987083641fc4fa441b868e0b3418f889b153e106c5838093168212cc7d28b248967122c1eb8d03096605347fa441b859a0c7c3238abf16ce2a7c1b68900859b0b343ea8879063e020420d871f12ee25ac20f8fe7110e16d432f89888e3f260c1e688870cbe32840ff89e713aa3d244fb441b8c52106c4bb896b0e3e25c47a48d031312137431d441b88361f0c3cc8b4703fe279a3e1d07f13a9106e4b489dc859b1f5443c831f1f4a0d1c166897712d6208c4b88a0309ce257a166c2cd08362d1c43d8abb07aa139c681441b859a2a0c57d841f06da2f841c78ac704f21f2a166ca8f0f8a1f0c57f836d111a2c64858865b08363fd41c780d5035e0b3428c47d5863e191c55f87d512a625644f589c320fe277467f89c48963044425849538c8e2afc18f89530faa0c7c3238abf132641fc4fb49938faa21e418f8b1d132614bc67b8a83120626ca4f5c98912e233fc4af49c393ee2c9c0ff89ea8fab191c55f8879063e0d1c3ea895392a633dc4c447d59f4a0c443238abf0c52299c4e18b2709160d2419887d50c81270e4e18f410b1229a44fe900894cf191c55f8a8f19ee2d0a4f5cca107aa2b8a4e9c0271f19264e83f89e692d341fc4b848798c3e191c3148bff09363314286851b0a3a0974188831920d2024c330887892bb07541cd49598cc245ca4abc10711a924de32d85fd06ce391218fd091063d23562798c3290f304f44338f99018e0de41b1909306960eb2433c629086a135c00f84f31ce90d1e31483471f0914ce18c8f8c863f02040498959063e14cc719916d15a914ce5538a7922662a4218fc5331c660c7a3e5c3d319410c7e4ac89370a66143c18f913314de148c2768860863f29f432f8887063e29d2299c7cb12b2024c433853312ba459c410453381261f2c4f5809312b224dc3e5886710f2255c32f8533110f18a42798f9e8a672c7c3cc81ff0a6521e64b4907f13a5219e4d88a77152a25440ff8a670f3223523e5c95913261f2c7d2850f10ce21e48998887094e21ca43cc6290382143c5a44867969e21e42458a5710cd2d3e31481c11693149426e917a968f107c85849ed824e0cc23e5c993126e024c3e58a7b11251f2e31489ed0f9529ee0e08ff4932724dc4ac89931f4a2d1c53d8a89094e29ba5a3c629168e107c5a48a0309ba138c31d886296933b9c5324b478c5229f44f6c65f104d264e049895914ee2a547d28a8107ae270c6504959812602043238abf12b2264c5548e331691264e4ac80810126264c7198cf7168d264e5539183152125fe287865692fb143c8c049598126191c55f893712ae389c719886313762acc4ac81ff19420f344c18df31515255e4bf8b530f9641fc4f647cb8f9618a430f864706220d2419783311902264c5a7903d093a1e0c29e83ca926f255c2879065126d255e49b809312ae33dc4be4b378222330a4abc957126e) (ReplayFast.packedGroup 6 0x30760cf817c980f02dc8064a03893a0f2a111c22314052e4e0cf87ea971b3a846ea827d1da12bee6f48d292102342216fc69705be180254fc3e3092e130248bc62b122d240e40f8903153e2bec1b58d6496b7168c2aa4b599d96372474c4b539d9e3b7413d8dd2969f069c1b04b498b4630dc575850a8d271a5c00986930cf92d1e15a8270957302d455c4b1f93aa2c7638185f4920728f44818d03148d1a5602a855285bf3f6c16f827b0d292c661888330960f096c81c472795fe1c9a581c3c10059279e4f38a2509ca28da4f3c4e113cd2bfe57f8e031a1e05146f64aff95fe347c0a58e3a95ff04fc0a08d2e8d273f6434942618b2e098257dc9f918c6293a55dd01300252a7e4f78c63148d29f616385da94f305fc0ce810493fb27f44ad4a779eee11fa53ac49f0209299e2518505148b28e42844a23823e457a4eac9d50be9280e7aa89d7140526161b689849407047419844259e0e3c147678ef91dfe0eec2af8597084927f65108fbf156927ae1828cc893cf13ac51144c586d633320f7c4c5099207ba4f0c11d0059275e1898315005925ae1f1896a93ab11c423f49d388de11fa4e8cfb30025270e4e1886909de2b1a4e1c4e909c221b24c9c05d1ff1261e162823292d7049c4b4486790ce2c12462c8c512d526161b98a2092df307485a8ebd165125ae806827492d3401c19983130059257652f85c114b5254e0938334926f16e4016811f097d207e40f8aa2920728f451a83d1145d24064808a73151a137c5514901a21613942708a6891430dcc509489b9532143c55140fd81fa03fc30e48798c4e15d2433c1a102fd207e53f8a99151a129c53947f786d636923f8c08b03011f4e1b9899e8f87069c1c2476d86f22e323afc44b0ca51c7e31585708ccf135c5c984d0861b186c596830c8b3f02dc05a8384868f265c0ff8a06861b186c8ba850885fb093c4a18248859f15fc5be4293868a30420fac31f065d00f61eb803c812726740ff8a0c81030db464e403d87aa2b0a011c1f500460204049803d16be0a4c333915313e10a4e0fa80230102024c01e8b5f224e2c820fac0230102024c01e8c068127008c01e808101262dd40fa84ef114107d6040803d00463b24049c0930046020469c86330125051e298859c81270204011803d028e024c0fa861b0c320c5c1498023010200f418641f58126008c01e8081028e07d4149cb4b0a1e44cc586913b1bba2dda049c023007a0204555809306da0b3c6b28b4a8127008c01e80811556051c3e982fc8047024c01183110526309c4fa42938126008c30d8293068e167c26e84bd079a1c7c8a1882309e2257a38fc0230b3e0d1c049831122d1167e3198347807a024c011831113f2186c149898b06021f0a149c29301260d1c83f871f12e10d1e149907f0046186c28484190c1e14bc04986190b36426c2d8856f13090a4e04980230622051c8ae8346812700f4049829322b222b42768af6852718cc2cf8093007a266c14980230c361f2a2cfc09300460c4401e863314150a4e04980230622051c1a384e105262782049c0230c36024c3af859f0c66137427584ef097a0f348a1881c8b3f1d7c049859f09de138483f881e8ebf024c0118311134e167e319809286870e7c2cf430f8b1626aa167c31106860b3a049c30f01261db40a380230602186c01e87c31302143c3af913312d91d7e89d8ddd13390c3e0118311007a024c4f7876d028e14bc18789d9083e426c503859b0b62336a187d13b23062832049c76d028e008c1888319062e181c180861b007a1c6c284850d0a36024c092830f08321f0c3af802d085e259c773896c8f8714bc8a0430f88320c3c4ec8ee7139d1db60a380230602186c01e876d0f8607fc4ad882503820c8c0838ef318651f0e29791228edb008c0a38343062200f487f434386320c5c30d871b0a12147464a912b024a02f405b802d03aa10bc04e8180812713040c184511711008e049834300461db43f889868edb024c249876d0686008c3e1830312be162c8148de306451f0e04984930f960d0a3b6c343004600f44c587f101251b56315861d0c6b14f431a40938686008c6138347028e0d0c011896910ce07fc04943478c66051a1a1c023068e1db436a86230686274c32387f709ba124c61984bd024a45343e14347868e1b52433c97109d2208a36ac34300461fdc318858b0daa2b1a3fbc63306851f0e85389f28ccf13745ee451787be13021a1c023007a27e4011803d028e2da409385170665008e1a187c30cce07d4433849300461fdc26e84ef097a208444983cd2285008e011866703ea20bc7a987c290cf199c0fa87c30fee13bc270887e8fef18cc3e147cd8cc64452333c7c30f9a199c3fb907f184625ba3e6c7c300461f34333c66717fd1fde3f88f5310411fc624987ca8fa7199c38d47cd9ea620ba3e1c3430f851f2e0ff83270642041c2fc917909811f0e0a3803d00461f0c0fa89ef13022d540ff852f092644923e1c1470926188c01e83650fd63314129914b0c561c6c5a88b550d17170488846678a3a1faa011c347028e308c011459597fa12fa28bc1f90926437a28ac4dd18650d1e09386f506650c7e10382170059008e3e18023028e18cc277885706da3594798402386ca1bd47c6848700461fda12ec385058e0b0c2b94147807a02040a38b5f165e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178a1d7c43d0c9e245473582ed0b7617741a585af1f0a183c30585570cb20d9c1b983af11a61ab41af86a9049939ae1a583ad06ce3692730ce57122a22cc7308ec3123139862d190a71225395e45988e11162246c72b85a3122623bc73a86309caf395c4704c35986a1f2272bc9191162246c73588ee9c8b23840fc8e611226395c72289149caf39b472b8f8f123539b61a590a71235395e2be87fa986b0d9c61a4e3b84a62872459c8e11c7622cc72b8e6d12323a6448d86311d86161c48a906d12253a66458834b1f0a2454307860b1f121554460891303fe15ec7504e6d9cae1c0c48982f91c7639b44778e758afe162c48a88b1123539b6459863112360d2c713825120a22e32381c2f90cc6057c2fa855b08e2176c38182c5049639660248f6a9caf07e472b89152122246c8538e59122539860fc8e59843231644604e579162246c3188e57123216344774e579c76198c17c85f50b62173c7228913041209bc32c836706c60dcc4694e459162391271dc2ed1c76244c72b8e459c8a246a72bc7a711620d2c3308915075a0ecc1b3819f1b4a24642fa82c709893916318858b11dd38ee1768215052e389c48d86310aaa14dc48a858511dd389e458834b1c2132be2978caf0a91380e1798ded8cc60ec26f4c64519c5379e02a8b029bc7169c86b4de180c63d8a6efc5690ac23bea3fcc2a30ff1374e1dc80410ce52eee02c8bba986f00cc077816901a2058461b806c9acf119c82643fb88c20eec1fd44fb8a42063c27d46a380661a8a6a9c3a10ca534be07189d29a2f052c0a28de69957034c03747118e2a32aa257c46903b61c4207ac0f501da12ba687c141027e34c2667c30b06d20cf2657d11103f2094c14b4ca38b4e198c17985f490f314dc0328878986b0b2c1d64c298b56108c2ac4c23834e1e0486b83868e9704fc3a54bcf812e2eca5d3c5a918512d260678c3494ef03345e74a238b56444a3cec1430f39240e5e883fa8e2315a438880188f5b0bbc108825085e30bc417180c68e4f014c7c8812c8d77085483644cf80a60fba262c0e720d50e4e1688392884b022c6f043db8182030c2eb425f8b46097c7af82190aaa185c30c860b066642bc08e866684bf168c262825f012e0854515425f898a23142d1911f04be0f9438c855b0aa607e430b84c1023e34bc016425f898a1eb446284f504be00840308063016602ec09881d50f4a277c0008bb50e4d097e26280230f5a231421e85a3223e059c2a1825f0aa614e4139860b0c2e13d42689057005a143407d80eb069a0dfc2128ef51e0a3b3c77c8e6d1c423bb41db8407171e00fc1ed86d30d750ba66178d6684bf13143d688c50b46447c12f85370a9e0d3426780b705d244fa267c34d0466240c17d824884bf097c26285a3223e23141f0802d094611242844425a0ca240212fc5a30aaa07e40118b490b46447c26288c50f5a0f8401684f50c42097c24f862b084a04041a68a76884b127c26b425f8046168c88f8273098a23143d683e1005a03ac27a843d02ce188424f842501f60404511834d06fe004c77f8e6d1d9e3bb430e8b8f099e1aec7818ef904be2d8e23184f91a4510962d1911f04e617741a6837f1d9e394477682ab06763acc1198ca3058a10925a4cc9b12de318c4f34a77995e18722e8c5cd0ba1288e63281828c1b18343078104918b168c1f48cce8f5b168c3108663188a3e5c329855308ae11240c08157002513162d1911f0c42131410a82ef1e7a41b42ad8555053a184430c860b0a72013c0458c5f174e29dc0108a231189027606b809c8e3314e41f185528993156c2aa853907dd13162d184c520da07e4264872b07c61eb488f87191a5e24da38cc4c516921caa2f6c14b027e345a262c5a3223e008c31085a3099217b46f184c5163e19243d685b916c6156c2a984c10c32182c08f871896c7008c2d184c90bda378c26287ad07c62d2449b44c5800213125a4c5ed0992168c6f187ad0976319c64a81848f5b168c3bcc3eb199d17b62d18b4920da090c120815d046a14dc31086530bda1c7a262c78f0f5a1de426287aa9693308c104821b03f213242d18d2f1692154c30b8b629693308c0fc8d2f048208d412182090436008c5a382fb09920f8c5a484dd126d2d26697809d1a1e047c25d8b031691343e04e818298470ba417d82f90992168c2ad855507d614ec1198903869a3dac12644c98046168c2649145199e1cac2ad85530a72308c62f81f91205317e3318b1e986f400c3404c238b461324667855b05f2154c29c81f900464514481cd0f1a5e308c4814b538ada18725a4cf051df23b3c6e98d531dfe3acc230840f0ac6032c15480048993377c6f481f91a1e168c6ef80231bd2153c62f8c370c42378c1bf80131f22082418d861d04e607e42ee890316921324267834d1dba3bfc77c8ecf1dda394403e805f08c20aac0cb89d301923f2c06e8b529bd318842d18de30aaa184430c860b174e01241a682509bc7198c4ea81cb01ba06026efc5a3186e008c17c8ddf03f2153c6878c5f0a12240a6efc2fb20f2168c31085550c2218643058ba700a6060a6e4c46d08fd240e31989029447306c5114d2f98b234f268fc0e3049d343e62c8c9a92d70fac4b54d098706067c0c04a23944600b267fc0ff0305330e05b8dde992b410c3ab4c2780a604c2611ca670059) (ReplayFast.packedGroup 6 0x35fc6c681a3034a08dc11d8d8f1b0236646cd8d851b160a9403c8687806a364c2078467177507c60f88d96866f03540698d8302c633c20f8c0c11b1a08fc11b8cf11b0a45ec3439023230a363c6978d7f033a360c38283371b1209dc0f84d2f9b1a08fc6978d99230240546488698a30b460480a8139830e068c09c8d7ea30319fc8bd904a8fcb0a9c3f2517b9b36365c069917b221134be0d381a11a5e360a8bec4691b2545ee2078d92a0971b5c6784e998caa36626cbc9031b1534be48180c11b16251e6788d8f07160a94068912b1b0a251c13b82791b1207c60f8826e920708ec6c647e58bbe0b7237cc40f015e029c14f83bb0df215742bb8d85006a240a37cc0a717aa00d48b045919b220edc2c8416382c61b5e11f8d8c82c7364c0b18d971a5e36643568d910dae361c6cd80610ac6101c1db846707fa1be47f48b0f1b120b043f28d7f033a13123f2cd871b36158c0b18d970d5a364420383b71a5e366423383fd0df23fa45878d890dae0cec6c7819f22f5058e36b8d8701be018423887e502c636223f2cd871b36364c2b186ad1b2210443f28b0e8daf1ab46cd8d871b3a36448be86d71b2e10448998e988daf36748be8d9b1b0e158481e8d850dfa412c36886d70b1e18b439b517d9b36177c8a64e999b0a1bf474c4163a0420b046c78163225d45ee0308f06a2f30adc15c91759b0e45ce19d8d8ea2db45b48b8c0e319e145b60ee81f91b26366c2ae80c9017200d4207806f17aa1a046ca80e90cf6362c13c82030dfa0f042248434a2d3051409e8d7ea2cf039c6c151619b1a08dc6c24139992204e28afd1331b0941f6224847e85530a8c1548d8b20fa3622697cbb101be1ab46978f65157e1cda8aec4cb1b2d45662b18d9a87470e8c6c6514d9b161b2e1238d8c85b309e416c45918abe364437e8407190a1b2c2c844298abe165c2144f3580f63cd28a5c56908d2416c45a83fd002a00628a1cd910fbb11243ee513f80f23602899c2451b1944be19d8d7ea1bf437c6c6512b846e3632893c4cb1b2e102c6cd50dfa1be360c6c081931b1e0e642cf873aa1bf06246c0501b8032364a5dac5a5203525be4b789c393862ed427884eb11013a164568cd310a137c62d382ef21bd36ae6d58df094330db41b98a1894370db450d493f86da24fa720c57704a138de7428d29029238da6d1c373142d367e6cf827d04f2368a6cfcd9f04f63902892ca8d11d604544de4869876e3212202c4ab080a21a288ac5451591444e32f8886a21b07046a3510b892642ea70fc3691991382e20f8be09a1b16ac6864df784b644426dec27d04f6382a6d8c2ef0be935ce32f8f8a8b2700c42c98dbd0dae1a226a1ce7d028a393269ac1411c3d33f62b18d7299f736c46fb4cf999f634d467c827919f934d613d827d1a6934ce2d185f4961314dc3138575161241b237ecd850a8a364207bc6fd01ee308267dccfb1a6609fc6a150ff8c52190260cc5a9183143ee2d38c7488470f942118ba6a1f31284284430d8c8e188c18681811aa60d82877c53b041a2e9a86fc211052d434e1848109064540f606f89429107434c44184ab207a044431890de80e301c40adc15b07f5437e30f8621114a40a4456503da07a189427284e91051434e86f861f0c46434c27684ef15a1434e86f861f0c46434c44550df8c46187c594888109e2270a869c4eb10d1432e22b905ea16b065c35850b1804a142a843c91b022a2ca2840cb2f1a4a2d7a82ac4e520a941a656e8d25159141562758b209107415431189c30c42188c2728882a0ab187c311896ea09b0dcc32d50478b122daa441c4f10b16220a81ec61f0c4a20ec27389cea02720ec0ff88a4a01b241c08888c89fff173c2fa4ff986e619627edceb71ca60cec7774fad868a1f325f1c34b17c52ef614b8fad17793f66045829c9f6714bc02b4caf859632ba7cbc26906c9284600e8a109f1307fc631421f8b56087c8364f77842a3d262d585549de70f9425e4307860e0c8a754c2ad05520a8475449479de6251a04ec04301392aee55d83c100253c0e02984bc86ab0dcc18583549cbf16d42ce46bb8b561aea6d5cf031cbe36aa79fc5a90ab53cc607f85049e0f0b042624f0382de36aa77fceeb0ac63aaa3f2d0470fc9398e071894294370dcc50d4b8388d22e0a6dec0cb00dd36be6d7816d02d236f26d7cdaf02de398a6fbcd931c0205ac6fb4dab9b7205a46d54e5f82da397a728c2c70bad346668c8151028a394277cc02702550216018808485af09ec15082d69de7443416b4d17806201b23eec46d0fb9341e04188248f07006c3c145ed9a2e17b46834ee780f601e46d442db83ba09e416d478380520fc218dc02b00520c6c3c14edd85420b72767c5ab0aa53b2e06f819d03a923b6477850f11d93b26582819d02fd3b0e02281309d7b037c0ea4e998ac2412c36886d70b2139d600683fd001f003c387c0150e1d1b3e1e08a388b971b3c2e54e6d88d6148a735c5a3188939863278296943f169c14b48e18682238402d8a1e8b7f40b435843bd8b7e0ef272bc0d3210e01ba722c34904320cbc30786190c7a193c2aa49158a7a15d2470c33d0682065c09c48b38c8a31d21d7c8e11166391472b8e61123624541d78918922b0d2c17c866f0f9a094447dc19f01be073a1d7c9150c9e16ec73582cb075e23ec2d489130af6)) (q (ReplayFast.packedGroup 6 0xcdc8bc8d8a804303a413040199b0633c400c813900420aec51f4019803204e403280eb1b0d00866c18cf11b1603dc6c3802119e2006413240219b0633c409c8019004103de00c813901d70cec6c78021870e0d3c6488d81015a1f6427b81990de1006616282c722e9005600a8d80801b15a4006400fa2b20036006800f080500560758d8f002a008409c80190052006c1c38c1b14e903ae0e68d87003244ba00ac0151b3a07346c380191afe0b1c8b94015839a361c00c8d7f0322364c17d856908d2005419d81b31b1d00566c981cd1b0e15a400c8d7f01d6008409c801501920cdc0638d8b067611bc2368d8f1b1a36646ca839706fa03da00acd9308d207346c38569003235fc0c8807900b60bec82481551fd21bec00a41cd804e07340f083371b160a1e15b823283c307340f080191afe064403c8d9305f60a1c6ce8d8d047e366c678855f17b50a1e0e68027130d07866c9802708d2261c6ce41cd803207340f082c3055a00646bf81911b2603ac010813908e213146cd80c71b061754071867f050e33c2156c0190e1e07320f0cd9b003235fc0108139039a0b140f0845f018e039c07480e31b06362c6788265828a251a0f0c019039a0b14387855d003235fc0c880791b260bec6c6823f17b633c20e6c60d19b615bc30b810483670ae415f8d8b1b120cdc79a41658676361a081c9031b0d00666c98103003236741628d87058236240f082fb02ca456412b4165820600646ce82c51b0e01746c082c71b1e0b046c483510576362c19b82ad018a01e417d80eb00521b2445a90031a5e418a00cc1650d92040c00c8d8b056e361c15a83be82cb360408180191b160ae46c782b51b120d4415b8d8703c20ab406282fb01d600a47f7900304ca05942cb8bba8033364c00c8d87036633c402c8d8102060b0c6c782bd1b120cdc15680b700f20bec075813908d24124380902302ce0b6c1c4838b039a360a16dc3370fca366a0d9cd81020600646c382c31b1e0af46c483511b1e058c6c1838b066e0b6c11c8d8480330cdc0d98d9908d60ab402e8d8100f20bec36b4015802a00620d9d17d00ba0cdc15681031b0201e417d904920463fa41fe8d8f036633c40b18d830dfe177c6cd41b3855a01746c0807905f6418c6c981b322950ff615f83bf9b12078480d42ad820602dc6c082fb004202940ca8189032636646c18d8f169a058c1618d9d19e2361c6c98b83036710348ae4103804204e40d980c722ce040c6ce917d1b0206241df8d8700ba360403c82fb004204e40d980c7019207947e782ad1b2a10a46c780eb00521a1c1c34015802a100a156cd93020636741df8d870ad20ab2081c1b30852363c0818029175e29f42eb855d1b260ab46ca86e317a6308a156c021027206cc06380c90852363c1df8d871b020bec0758461055a36641fe818922cd0ff68938e74855b017403c819503ca3f3c156439da0b60fea0d9c1b307fa362422f80b90852363c1df8d871b020bec2b2846f1b2636746cc8569032a3cd20d9c4291b1e0efc08181390e1e11bc236850b036633c406980d11b16360c1ce8fd2836736042368d9508de366427c8d9d02c605f42b981631b06361c6c98569121606cc44843fda1be11b46c0807905f6117c1df8d8700ba07947e7867b1b3a418c82d80eb004e365413a834f184236646c985690776449c1fe467b81d6009c23b84751b3219ec6ca44299b020404075802706ce1bf43668fcf085211dc23a8b531b3110a63668fcf0dfa1c3c6c08367077e361c0808027176215746c9842903260bec075802906a23cd4697c16508c22eee27b843b1b292ec62ed86fc96a73654610835108511b8e282843a8d9b040437e8d81032601e417d83bf1b0e017438781e5004204e422f80c71776366437186cd06ce009c0738a3f1b06362c1c582dd0bba17642ae8b0f08511c3e0108139019241aa37ec0210272367437e80c9018e11bc74c44298852362237ecd9d1b02064c1df8d8700ba01e417d917d0daf418c82d8d930ad21c3c201442986c209d21dfcd93175e2ec40818101004e08cc3658d9d0aba36041df86d719e211a4075802708da11bc6ca8d991b360eec27c840f07fa10a43798d89200619ee610834f04e90efe0108139018e45c40108139018e03240818101004e08cc6c082fb175e2ec43658d9d08d2157403c8d9b081e437c1df45d581ce038c6c18cf1028a103c88442fb8cf60bec6ce82a71b2d0bee238867b053e00840138139018e1bf413a8d890542362c17d916d22c10bee17d85d48dfb0a7c010867b0052006c0138bb1175e306c24f82330d9715ac5a9467b9b0e0084154c2b11b3a04e423882a8855b30841a7838684c30aec835420381a2054403641f1855a098209cc1f11b1604e43658cf083e302d40f88d870546366c09c8cf10182078c7b589430dfa00740178d8503b62e4412b86c90cf6080c13b827904de36225c8c5631b2504e66cd81f11b0e04e40688d83033a067c5c841399a5e07c46c381871b26158c2078e75055e363c82581391f8a4422825c19f0346360c0a28d7ea02b07cc13a4d2f9a5e2eec6cc4d2f83e2361c0d281a7172345cc6bf468788760d3c5c841f1830e07c46c181630342067c6788d811b32363c03c8d8d047608dc6cd8d8b1b0a034c15286869777119c6c941f1a09607c40c3814501a2) (q (ReplayFast.packedGroup 6 0x6840ea47038b461c0a5e0c4611a450bee33182fa855b18ac156401581d200525ddc19d1fa50b7e7fe82de976b032c68b4bb185e6287a48ac62b12292ebe23a8cb081b305ec06c4b9180ee3b9a5c1c6090c2215d40df4b6f81ba432a3cec0ed0f392d4e0698bd48d27191c3494b118b563cf2587ce41049d2c1e0288fa8810b09ec0424ad9809e0f0422883f090d3101c4344a7d824a047c31a457d8afa2bba53ac4f30da128fe1bf8eee919b160c46649f58b4e2fda4dcc8c7004520de4fa8837137128ee17b81cb076527d656c89f48e0b1c146514a2b8c423dca505c1eb00e527d68488a0a906f27d41b68fa7106d278e3138ce720d9264e2d68bf6930f327c4a3c10702fd242e29b8ba6920b16247a149038c4e3e7a466c5bb0bc1231e2d6902e916b188484f489188e20182160c20905811fe61e68c828fcb0f94395474f8b560bb476241cd8cc60732394c6e30d520d7a387c70f16fa17045bf470f8b6a16ec5bd47099a86353a383c51d0a091c1623887cd1822039c03041b38b7606ca380c4bb08010ffe1ff8d9f1b411bfe26b80fb0ccd1bf602984bb1f2204c237cce731c86051469b46f19d460d4475546e3858608ca11ac2350be91b5e2968f7a8da3124c61984bd00a60fc401486668d9b0dcc4a546c98a420e42351cf570a911a1e1ea84b48cf717040a3463f85d637b223bc4770bad183623b8a7c8bab05344bd4591829630da214c10d0222237220dc65f1b61100602988c307e50ffe03f8d9f1c7e09fc72443fd803a009c09643bf804e00ac8808c1907e50e8e091811d0c690e3607786a28717118c64c437d97a20fea19dc25b1c3903fe07f8a3a866f0e3453e835e864b197c31f42fb8b4e2caa167c04b1e51036606c804b01350036006874f059e162c2c28b6e859f1d3c5bb85430e9e0b3a16dc02b04e50b662d38bb485831c5c2ab42bd8b4e084c51542b78aae186419942b187ce1302156c53d0add0aa62d6829c84cb043c08888c084c309840878111118d0986482810d13c5095e2368ff083d311cc65d40198032373c6e182791b95078632783ac839b0bcc1d641b38af617820ccc0e91ec9065e68c8e3682cb0c140ff8b0704b631bc0b6832482c7124c77941558b6604e62c185e0820716ac2ac40f78cc6338a075c3cd08322f3a072c29d079a106a059c21d02520cca057c5ad004502b64a0845c80df191c5fb4061858e323a01ac451123900be06a816280430db41b9883c80330064766827d1d39006613f827b1d35005615d85ef05fd003e2268b1118cd00363948c1f0e5a2be2003c04f160500164b78e20800700346c38903001a361c07b8d7f00c233c40038d83028a000c05780050192362c1508d891b26366c35486f90aba36545e09142801b000c00280b30551001e07380048007000c6c980f71afe0014030846908ce039c6ce80191b31000e00380f71afe00140308cf1000605146c68d830732167a005c3110665000e86f800b1b0e44fc0018d8b000a03240308cf100b240440178037006a003c6c8400b81ee35fc002806119e2002c0a29166801703dc6bf8005227e002c0c591668017002c6c580f71afe01844c98cf0801744fc001c0f71afe00140728d83031603240308cf100b2000a003c0f71afe363c0b28d9701ee35fc6c7816501ee35fc6c7819700c233c402c80050192001c36e867f001a3644005802f006a003e6c281e9000a02dc059806119e20054119855d160636546c987091b35002e07b8d7f1b1e065c0308cf100b200140648007002a04e40059010801b018467880370019001e6c780f71afe001c6c2833b2256361a006c005019201846788015027201ac005c0e700dd001e002916700c233c400580f71afe0014064814521d900166c98005015a001a002c06119e2008419b80eb1b0e0a8c8ac80051b35001e0068063001e11842338d95000e3662007c02101d6361c1518337001d001e237806119e204e4813800708120552003c02101d6361c151806119e20cdc5c18d9d1b360b042b18d89161e1b4480286fb0cfe0ffc0038caa801b00840758d870546018467883371afe3634081855d001a36746cd800508ce366400c833b1b1e2d341cc90cc801b00840758d8705460cdc0064103804203ac6c382a3066e040c6ce800d88d20032081cd7f004203ac6c382a300c233c409c8d9b08e2158c20787350ff21c243838d951b3200640818d89161e401433f8bc502ab41f46c841038f563c1a075c103057a36241628d9d00420cdc0308cf11b36177c8958d85119a03ac2cb86e11b2a19c43ee8bc51b21040e0328139204e36546c980651b3600840308cf10272031c2388d9d0abe0a9c86f870881d70a8416c40219b1600846cd406fa2d2360a010c10317220184678802100ca05546c38d93081e36341208d8503b600d4037867f1fee401412b80af0801008608180211b3a018467881390562066406380eb1b2611a4002419985620184678845f0332364c002c40f00090666030815519e1008609c802082c70a9c8314061a29a038c0b18d8300c204e46c981990366367423880c7058a0b041638d871b12363c58788b50dc21c148af41b39b26366c2ef913303c616420ccc0e31b36018409c85630abe361c6ce82c520d505560688d83066e362c09c83a31fa503ae07580f7802a04e409e40eb9afe) (ReplayFast.packedGroup 6 0x27c253ec1210059279e1c8814d06451f5e7d18a6a89ab13543eb490181fe42ea277c49d0da9138604883f089ab0c441a287da867f06d47fa433d86e63592113c13715ca28bc1b98d650cb6324456d4137826e18cc113833d1e5a0d5c56984ef10d50cf651284ef107d089e48087a50c6504de31989e720d20c2c1b984dd09c20cfc19e90a70cb6196409b822709aa2b2a270c30b06e61374270833f067a429c32d8659026e089c56f84d58a1a1352480c9011e522b1431984dd14fa13bc41f886f06e613bc26e8c33024e20a483f8d65103a0bec4354a7d944a2b741858373214e30cc56f833d0cb229f411385b10e3d2b164b78632920324045628ac714d23d4c4294ac78c6613746198107024e2b1c43690ad0a42351a563d10d13322712562ca251ea620fa480cf071e5e32bc56289010c652b166678ac70cb614342878bff15893cd62d39040999f196c31984e109ba14341858ccf067e429c32c8227026e135456f4caf995e2b22797c9e70c653cb61b9865b1e57143438d4d3986e634e2794c587145e2be457683731a722b6c66e841920122bda69ccd6515c9161e318858715ba34e43194ef38c623bcc2c3c5870c652e7e1b98c98948316d45cf4425868a3f5c10882ed1482048c128864f084a3daa78bc52f15ed13562d884d49e0f0db41b98a0e9dff272483f89609de708743194ee798c628ba76dc9f500453b3683f89ce9d8b124c36a48ef8b7212fa3d2c8f9101613bc477421d95da34e456e420b89821e9424c8497043a082c0164ec18856360a388c3110e212b8e18d83f08b0f161c43a84ef15c53a76117904e9d37093473a82489d33093412480491ceb03847b5429180ea0a441254e499a7a43f21fec3fd0665036e06d809e9b630bbc05e4001800236c26cbc0011b2d1ede00087b697cb00045f24d91800236426c7c0011b1d36ce0008db2960f00045834d818002360268bc0011a2d29f60008a7c91230004448470580021c12521c001148507a600081e8877f00041df40ff800203fa31ac0010c691b5600086d4874700041d1463f800218fa720c001204d001e00080069bcf00046f3406180020182186c00106191c5e0008716973700045cd4e3f80023c1a3e7c0010f9d0bc600082f0898b00042624b0380022c0a111c00104451db6000876c926f000449b49d78002275a4b5c00112d525a60008968863f000418f4c1b8002306a71ec0011ec530660008c188cdb00043364e3780024082710c0012125324e0008c92981f000460742f580020bd24c6c00113192d360008b4c971700045c542eb80020baa703c0011ea9031e00080c6805b000401645b9800216e269ec115021e20a2692cc591eb207e408380bd1e5a31e267fc097030532be657863293cf279c5174caf9a4a2b725fec1ff0d4529061a282ed042229025fdc6251e8d2ece2d6809705352e7e65785e28837169c20d4a419fae094484c83b2942b02847f9804b09812826763850893c3036c17f403d95a200f457649df837621b20fac00103e90b0600082c0878f09a404b89df07860f1c5d949df800233fc01648798002285428282691b1d1ebe1ef84bc8f4f000409189e0800300043d3834b0f4e3e3c00047a793be1ebc3d347b1876e0f623d7cf5314111eae2d28bf68f4b1ebc19940f7827e0cfa032c5a501ed018e09384c08003019403180010f561e923d7c61b09811eae1a48bfd0f611e9603187a506991ea62d58bf68f4b34f45cf87a51e8a28223c7cf83067d1c461088bfa85533c7c76085631e2902fe0888cbc817b025c15440a5814a01b205dc1270982186c198406380c60196388878e80c7290405e80bb070a1e3c00080bf00ca1ea41b688790f56018a05fc065017e00043d7836d0cbe018c31e86270f573bfc3d540bf8bba02fc00087ab0af6018a05fc0bf017a0194313908480c701940318fda9bdb168c7af4ddf8b6617823f8c1cb0fe1337e0298cde9b9f411c5724dcb8e1e3c7a5f2c47917c9370e0da8e069b7b3c7c78b85971dad36ce3108647220e2e6a6d8c62301fa12e45834da18ca219342fa4c0394c2162451741a983522dd46018b7e9b3f020c0014d9d87e60fbc6cdc5a920d9366603b807d1b65365e2dc84c08de70f5c22343dd8de61b141ee4d9580be11a482e4d93895600fc1ee4d918c8a18746c7c4a3094200b269acd351a9d3636251810489ab135438f40b1816a02c26c5c025180136267978edb0b2e3caa6c3cf091bbe3ada41cc261102a045441c4d859b7a000a035c03301a2052c0354d8381d212126c0c61b092e126418f8bfa9383025c2d68ae0935b36044e089ad13b93606414883109be20b26bfc3d52015270627684e31381350e5a4903320e934be238848486af05641ab4d23842a0bbc2228b6f053934662ef838e91970dcc4654d17840a084c016417382b205ca678ccf1201a043c08689e499e3222c40b81151075339e30c871e8dd73afc3758ed6999716d42cd4cbb860a3dc2658ce071a1e38f2655cb650a062da264cc65b192314345ff4aa9955244345294c8f8f061302157c9d9021a23f2155c2af05563a8a633c89d10c606ec40a4c3796d6332c4974c2382d2351a60fc21508892f6e1b5909480e7186430786150c3607cc85e80730ae1224607388908b2306242c84bd58c46442a16bc42f21f1033e06782d697a7)))) (q (q (ReplayFast.packedGroup 6 0x238c40781c11225201640288c0937f04a45cd49a79e2635842048f0c931316b41088fd70fb60c4c1708b85012a09d614e827505350b865d980bd04eb0b8413a49618c360ca44b0492b893a136a46bcb4704911f5e32387d6916f235c4958fbf116d25ae4c48b671f7e2932477c207042e0cb44774969842e014c19a49658c36258628b82b0920329f418f833485630c4c53e82b113ad23de2da8c350bc523d6215916489330d1430d8499092e07d2479c0830c61229e11883db08ee30e243dc53d14050a3e1478c7c8e0f1c1c2dc4731820e313a383c2691d391b2672681491a9d0e8e1d18900857b024415e462f8a12141c30d8b4e8b2b00a400d8e3c8b0b00942834581863236322abc2f904a2093c2bb82c505863cba15bc3fd042e081c15b44f18e0e126c7918c3889d3186c18a866687fb0cbc19a812313ad0c3e3d38332856f1e9c4eb8330843f069c0d184d8840b02dc05a80b903960e1c31f41ed862218ba09bc31307f902ce30d850a810718b405982b7026e003427880830b56288c7bb8f5f0c3214e41e687311896041c53e820509d212d2041c0b3026e13c415b862d001a020c3988ffd18820812041c13709e202cc18781ed0b02259409b84f101660adc2ab8ac101062bd4316800d0432161453890f3043e002c0838731036a05e22c2c4f1056e02cc3168137001a2f1c73d82048aaf18b400682191e7e0f941028c410e6107b605984f1026e0c3c316800d056e2bbc4b08557157a42246418419083e0f3456b81ed0c2e14222abc4f1026e02cc15b862d001a086460c83150702155a278c0b3026e16342c28ca9114d04de15b84f1026e168c88f821916b6185c29c8f5f0d9229f42ca46c98a72186426783328afb2ae426244f1856e04dc27889c2826f0adc364862d026e0c44059857d19022b7c7a988708feb169c6f8821105de1aa4583829c8d93270c15b90090432168c8038f6289e316941f28c49088a0484563435b9c7a060c1b2817f01160e848218e36856f270c15b80b322a6281215bc35b056e27147a9882886b70adc4e18623016618b41ad84f104be04dc2be8de306061fd436444f1938623cc4e182b7016615f443d84f08afb02cc2be8ae88d932b7c53686c90c6523ce689861705930b2462c435b86060adc1ad88f51eba21ca1adc30313861fd41ad487b86061fd67e184891a250d6e15b80b311e60c0c191810d10e10ade05982b70b0a0d6a3d2c3e51fb513262d584c88b9b169c69144c9817a0a7404884c88aaf2bc44b0808114d913c677f8ae686b7311c4f9430f91e6160447b421f945a160451442059596160456741f78b6239aa059c20503ee270c278862d043e04dc18880b30c8e08448038b9a840b07dc35d8204843b3b144ea4205938613c40fb862d1de604dc10e820510f616c40fc8c591a160c3a10ec4f103ee18b477989c3026e328c89d85b10b9a1d5c7338e0283ef13c44e1862d043a3bcc0fb835b04321e920fbc5570c661374278862d043a3bcc4e181f70c8e14dc315849317aa3e54883831907d60f8c01647a592d629421adc9c309e208742498d1310523d4c890415982b20d6a2abc4f1043a270c3168ef30c6613742ab84f1043a270c3168ef302660f344df82b7a2a6270a10ec21d02be086410e84f11386057c0fc872b07d6168c38c853718b220dc4998fbf0c56124c6d989a0843b13c431681370c8e270c011863309ba087415b87a50faf0c445ea853f199d0ade535836d056d1e9627887a50fae1b26832836d0d911f5e4af907f13891e964a6907f061d0ade47887d715b9087631984f10c5a04dc011821d0f4a13544d3907f1ec220720fbc53704320adc1f583e312d2275c53e822f03ee3d2c38f41338a6e04ca278c7f50b1a18cc27884eb11393ff610c896b056d2f1e15b8bc707020f8c1898a7c8feb1fd435d90089d8b037414c4b9b8c463b12583c07504950816315887b0426081432382ef0c4618b41568d1718362e6c1a68b071e532ae43f54b079ffa18ac5f2813b169e2c1a43dc2ef0b4e18b414e834d00ea09423fad009138618cc26e887b0e560fac2d187190a6e057c31584931e5236cc3fa837f0026000425f487ba0121cac1e689c30a6e04cc316825f071218cc27884eb104621ec64183aea013162c31984f109d622626cdc2191b35401609780029387270c3194fff863e002a7fec0b704620bf2529cfbf14a53fce31a8570945b29642c28a2c9ef718842a78f7a92cb16142c089648e631cc443a4ff187c203ca7f4c0fd02593f160268051030930662d48c18940b28142c09154940b27342c28a04856f086415b45578aae3f1425e4fdb8b52312479f811f158d3f1624b84990437086c104802c8aaf155c30b84bc856f155c15b8fa98a7214ec53e4d2f975a34ba4dfc933137e320c45e4ac78e3218842a986170c22182c563425984b2004a7bdc4b70c393dce51c80249ee32ae40e94f638ab615541f587169eaf198c5154c198ab60f8460c4a439486092a7aacd8f0a15224617c866311220eca79ec49309b51c1e24d87069e5f198c0f085f49e5317342b742eb8cc60bac7ff80c684b3096416f4f0384d20a5a667c6170a7a12fc53ec12914f932be08681b51bf52c1e30b84da958b3c0c25f49a7934e2b12569c1e304952b1e58384c080ab0154878430f861e26d2562c9c50b16) (q (ReplayFast.packedGroup 6 0x33244564901901e085c1a28901014211ec04c4901901e0cac1038217195208641a2804703a2189462186010be22dcc5b6802906fe23cc19284ef12021c244128851114a22b4454825b0d152dce014813d09de0304587460186fe16642db86790c0205ac4654901804225ac215480f868a048c197861507271894687434583da0d121c0c0b721b50d161a2812381c6048a1a2c345040e085c65483810052081c10b85b9008e074448081970cce18a41c94381868a081c10b8ca9005216e410c804703a22dcc1c0851715f602844078c4f160614221c0c047068a0864103821716e60e043158c0a87030d1419580470432081c10b8b730b720e04605c4f303a20e4c006842a87031894667838096e732a4480c029016204f21a2c32f200e186c30783450ccd0e4e01088f3104a205c457889f10ca06ec1c94345865e0c4c8038901066a04a41a28123175a0c4c1568b7293bf277c4294b73816e08cc74d4345865e0c4c803834512010f2e1a183ca96db13cc1134345866a0cbc128861b0976186423e83451b050196312812300ea038405b806495df35cc27a4a538c521bfa4c7cf071dd925ae50d857f143125a606080b505fd24168078360901f00841bf81d105263344404880b102a241440742d785ae00b2453c60f0c363f8a411c17b08b91efe8078c470f7e136a357c8a7055913566f58d9887530ea40c0442b9aaa3a1c0a28e52884b148c4b5438182ba18721a2c42b07950bde4ce8b7f1f7e2982149c81910460cf4410412392863dac0228334808f0d140234065a02a0a52023c04705263484032404780ca048c121804705ee2c647b68d4885ef310c0324123865e019419a860f0c364264357812304920eac111c2c318163f42091c065066a011473a4065868a019409186150662049c7c784f519f5048e091842500c9048e0918e4500ca0d14091822309ea0e04158c60f09d10a3e014862b15dd048e032834502460a3c33183ad0766072c0118c4700c241bc2fa428f80ca008c0328345051e0cc409381231f1e352435a8dae851f0c54307861b068a0a3c7c78aee851f01941a280bb093211f2091c2f909aa0a3c17b8065068a0cc4091811d0c4a0adc2778f8f05610bde26a828f05ed1b8e69a8e4c88f311e44c742f7862a183c1a282f6851f01941a28127017625a424c828f030513561a28065065e183c4a98335023a0bde7c282f688f3294c5b942f78c1e186c57742e7932216244ce41f598062952032c34502ba0d147c7806481ff248c5a5835714a901966c6806501fe198c2d28de9068a0a4c17381f506610b9e6d784791ef103fe03280ff068a07d41c082b1801a13d44b78f0483eb186c30781f481ff0d1407f829305f23eb426a819f1faa093a07fc065068a0ac4103821701fe0cc46978cda81ff18ac07f84f50dfd0ac63158345065e186c0fac31515dd01966c68065068a07d45b68737024230d41588207063e1b8c17382f701623d9409e8e411e7a182c50142b1868a07d45b68493065e186418982b107963b043714c359b1a0d140fa8b6d00ca124c26a8dc7199e0f2c2158d83186a35226c6cd8d08f9371e6678bd5062a0c4c4804d8d85f236326d7c42709ea13626c6c663068a0eb41d9819f1a7a13541c3486d90d6143c4364d23831216da67dcbdd12de1a721a1c343005210e2658d0af09ea2584199472789761c9a617ccb1029605146f742e985d230bc7d78d2299eb33ec67a84091b5e000c6c6816b1be9366648b84ef005936366ff8d61881238026a0c02907e5348681e8d608933049c24c4d0f8be2094262ecd0f1a4107863278c5d03c11b8e1278b0f0dc635026bbc92d14be0d5c5aa4d5d915e16244524d419a7a0eaa399cd5d0e6532a64eb8ca882933acc0a48e429a7734ec2b085631df934ee757855f1d7133f667e8d3b0abe35026b7cff9107d358684c833499fb158467e4d499a920eaa69ec0b71a79352662380b11f6e121269ec0c1039d165e6bb8d490b2e35f2691cc2f1add2db625d849987be2db20fac499097a12fc1ef8121056207d2689c3e508f934162d48bf6999f186429e853f195329f41984c7da0a62652625c25b12e9311e062900083af0cbc198805103ad31063878ff8986b3e041314c2387aa151e25685f70a8d209e3138826953f191445a442388460f942d48a9f15c201346cb90ef12812f8e24a8a45078214225edcbdb184626622f3c5e10a52148c2f38e6d054e063c7f24bd388460f9487782211b2d0bd617a8fd9018d2f1e38b8ece97670f946274b9b80560bbc68b85a71e052e165028e0718312db61588330948b1254522871a96cf0f348754b4786fe32921aac25306a92c1e3f08af582ea1d4a578c1b511d12bbe27a8666844702ec1f18222873728a41cd48e79eea0092214c8e70852215a574c423174e2b9e092811f0e2d222635d82150b56384414b483996e635e45b64261907209844444ac7988610246aa4ac19a7a392445e40639b02018a402d0e110092af60fc8e9892332e9c7d4842291d323a40e08918918323046e38d0515350ac630d82b094eb191c76d4a71824e33fa039c60700e50216065808494cf19845f14a2d81ce2f4a514c02914cd281629c8ff0938701e46cc4517892e145a489c62914e9238e1e88440877f00741df438d829e0e321fec07d1ba5088e11183fc9183) (ReplayFast.packedGroup 6 0x96c70a8e4b028235120f6cdbd03d904a66178c5d1a2103fe096858d0b162aa45ae4099808e0cc416d8065069219942498129065e0ca404c831f14890266023806506920b6c198812911e62614332832f0652124c11380ff21d602646e785891aca2d5a24cc589186d0cbe023837f00ca0d2447989850b32089c5ea852b0a7e14f453e833303f208442d7832f1656152424c8589116d04a616d8065069213a4023833106fe199447989850b322fdc09484550e6d13a623e8047066201941a482db11de13a2198c2db06621c4401143318622191c16d80650692011c19884dd17aa14fc29e88f314fa002c0fc864121d60f342a04641918214a45af43318fae0b6a17bca7d1ffd0b6e0328349008e1994312896f09ea11f434e85d706fe089c7a388f30662261417b858905b5176610886f48baf011c18880b10fd513a64b083330253124c1bf86250652048409488f3130a166436a4099879a23cc04c850901fe40a46bb44e5a23e0a1a254c9a7095235642078f0a895310542038d5a856f06fc479837f056d0e4e265871a83db07b4375428f919610ac14783928933162c601858906ae2d5a23cca5504b62642212cb8708b90b6e27a896f1e310ade4c284e4851f043c0104099923a1b3c38d40739a52026473f406580e60c4403287db0045048e0628cd6817712746f2407380ca0adc14780bb0fb637c403987f48177011c032828f05b6097c113812311e626141bf80bb079a0ab4198847912ba405c21244799e3e15fc2128a5a85c33c7c78a840f1ac50b6e7d584790c1e27b205dc02b04e6011c479837f017637b423c8227130a0cc416d82ad12ba0b841ea84250afe3c3223ccaef0ef510964cb8fbf16f50b8659c85c116690b6e7878ed907aa1762147c02b0246011c1bf806508fa23cc21282e1140a0b6c1e68499078612a427286c908f21ccc14785890afe2de44ca8fbf14b112a650d8a19095215fc78344798bae11e216dc12308fa01943208425008e0dfc502802b05c20b6c23c85d71de10b6e05d802b05c20b6c023837f0e121ccc27483d51e1a3b4c2bf858918fa2de2384c0470d930dfc778464180ca02ec23e8a05084a011c7838a190856286c1ea896b20150a3e39984e90a9a308c0fc84dd051d176659c8c4b1479175e2da8839154d13a668e8b3085c3084417044a99432402c50d442582460ab219ac5610abe3aea147ca530669048e023837f02461094009828f0b4a17ac671433194aa0cc44c84475896a12a4256428f80ca0a3c0df8627037e0adc238853d22c90a3e21281bf08ea01940918499056e0f0c147447580ca21ec15b44258246109423a8abf0c123eaa23ac065008e048c15b88f3085e16c4320442580ca011c15b84750bae06fc5d683db058a13a42ec86270849176602386651706338a274c453123d048e0918d730246391427480650bb20adc43d81be8bb33e941f642e9816e02e42ec4123808e0194364847d17ba25bc12f870907da048c17447ad85760bfa364c065056e1b24108895309e91b2600f806509ea049c8b544e98c4a40d423a8065056e13a436486090c5606fc2f585e90ca51b2600f802b1b2210da274c60f0d9213a2384c37f131d1b2681a8065056e0f0405d8aef037e183c8964687a0d2415484046418cae342c44d46158b6a2cea272c00d1b950e4e50c842b09ca1a1a1a2c34507262cba197ca1911e60cba300c8f30e1e261432c44e5930a139421545418a9a32840d4442b86da2282212c53d11e90a1e128828704990cbe52a8b7506160cba1c9c3d107aa2c321a2c3d307aa2bf2198cfbf16e90cbe52a8cc913210c7e28b850908622e2216bc6c91dd90ac64568851115e31ec4124293836e06d455141ed9dae3b8c13d8dda83af227c0dd8864825b04b46ae419991e62612096c58d0b16228a04cc4091d01019604c8211025a1f6c30a861b0622183c03287ad131211f2096c0990fb60ac404c87db0c2a084430d83110c1e01943d684f30fb61854023866517f611f204cc1ed063e026409683310c1e011c32088f3033104b6621804711e604b43bd819992de0dfc4c28eec825b011c1bf88f303a218940eb8197004206642cc8e450d860a4c10b812d0a8218a407e429385620cba0ccce851049026618f8199066a0cc4091821713ae0c541038aef008e0d1416b8293013242fc05b8bad07250a4e0e88293084a2bea149c37f03a200841498cd110263efc403442595de04f406083db12d20e4e1568b0e8333310c18f8aef03ae066410b89410c4a011c57784f51c8a11f4096802907e60e4c31484dd06fe07443008fe90a82209c3278ae11e6214342128021134e10ac4608525113110ae2c48523113910961bf8709085628642c4842483332bbc27a81d70c520cbc30d84db033209421c9c37f03a23c1c3848d6f10ea16d4439434595de11f20ebc04703ae1084195896904a10c7e0f6880f063e0ac4198431f868a203c3bd804706fe23cc0e8812102520c7c82880991f8202dc09e8271032e0084412881710a2227c43288ad04b606ec73b431f825204841a2880f0ef6011c0e88c430c020e4c103831f0b721ebc5b689008727310c1c94b6d957204f40cb490191e621441858b6c901f011c1a281d1101e081c10b8ca90052240419885170602183c7d58b6d157204f40918afa96db23cc010882510a2))) (q (ReplayFast.packedGroup 6 0x41238fc4bb184d14fe4de8e19119112de4db8835038227ca0ebc4b707e501960eb853f00c91c6e00e8ef8895f1c6c11e82431a763a8475b84af1e111c6e6ab855f1aa918fe38b80f2800b13d400241cb8c7e072c06347098e361c240418af88e371c243188af88e1321d4005870913991c4624984f30c521bfc25f47099e8a3d644ab8ace84430d2c382420d84420834016470786e6214237ac05f00fa118483146eb91d206dc5788aa084e3008c138469d804642a220ac69d080e105469642cd8f3207e465182cd17611b2e3088f768d93124c1f183eb1b651abe1bf80128d53306c3f5432b904a096c42841638d5e1aa424984bd079a058c5af833f001627e4364832b1b9e40a45b446c9931607fc6508b688d5f124c562800b0d5204ac61946a9801627e4619811f113e3d8448d432b85de345c05e40bb81fa325c703832b01751a76746840f1a5519b65c983608c83006c6a04601a086098a2f6ca7311f221dc65789ce8bb342a446b45d785da085405e45afa0262092112c02700360892233ceaf08ce3ad224ec49d1406338426d409f904a21f40978cf1013e367c40b45998b46447c4628a05005916364da81c1106516062878ad48adb04844df454992ea045445c45418b6a445a075d02901d6166a212c42508f914fe0018d8504fe384a29ec8b9021a209228bd13d0a2d13be17c8c5e89d3049466f84c089ab0cfc49b83e7024a130a24cc2e90f59081e1e681f9040d125e5cd802c88f32bcc1e98b1288eb096c4cf445b8182030c2ed444f9e8220da211c5f304a10ffe71f8ca287d33f1411243db928e26621d1ca110f06001a1add00f02fd0d5678985691d7d0d260ff8280868b41fc4a640bb8c3e02ea160c01d05810cfe24b87ae8667002c4aa43318cc629d2197cb031ea90ca682b8b5a863f1704675431385da2222187cc1b126e12ec1ad40a385da028a17bc10315ce30a2070c0e105390bd630c85390a760c3a16dc897083e21f200bc3bb002e2f0215ec5a705e90ade5d98422852703a423f42918b12308a147cefb158e3bda10fc5a90c32275c1f4855884330b2c790403d868a00f210bc47916e908462498c8e840f152c650852d16f507d61b48850826f17b46fc8d27028238d2025cae100962502032cd851c11018e2dd8c88801707d402380650692002c479898500c604dc5b48a4f19a608444c5413783ea018c09b8207042337c41298f1c840f07d402380650692002c47989851f4e01941a488f3026e22b47df8824826f07d402380650692002c4798985026d07d602380650692002c4798063156a28840fa895b06aa37c20fac98519a628820f6c36d1b4504de7d3885081330a4c09b81c11235002e04c806300161fd204cc023013106a65af88a514f62aaa08ec7eb043e0d8204cc00b0622018c03280470132047410c85a3223e06a208ec0650692011c479809900160c4468a821103f20cb41038217056e07b405b847f023a23bc6cb851709ba0f3417b858103ea0c7c53941f591e60b9c148854d0afe0c4a08ec1d112de13d40fa8aff023a0a3a108c06500c6026400583110c4a084412586470be10846354836483531ca40f682db148502661228098826f219414988ea80170c4432380630c4a04dc0d48211057a0ca41d1800a8353008c09bc0630622191c31281a9026e084417785a7053a002c03a804b049615b4365856b0e0e3fa209bc31100c606a42e783650c8e2fc41378f9d17aa04da0d4c04700c60c4468a86470c4a06a410882ef0b4e37c4194800b053a099c02582cf17ca2d3c26a42db818209bc1b2429191e621944758aa311360a4c29241a986220a4418886250c561c7c30b8cc4823b06a443b406380ca0d24023806311e604745bf8ab70bae0cbc53086bb1f7e267208ec047023a01941a4860100c6011c032834911e604744c286bb05b619642da8c9d13350ac61298e1c823b0474479806506920ac4197c70f1a150ca613489ca863f21dc19f88f886270c4c45442b180c60c4402385370d760a44158871e823b011c479806506922ad408e8ab10a6216d4188865906ce0d7c1298e5e823b018c10c800b062218945288053063e3ff408e864709de367218fc04711e601941a480630d76256c10c8a511b3623cc53f87f911d50c4e19f892885cf23047fa8aaa85b723cc4fe42b797e20d92158c3db0fd50a462438364851f11d445241f5920e2a3419f888a83db031409190e283af0ffc0a08cf883ab22b42da88ae835322941ea888a80c701941a4804700c606a41228099056d06a6032834900c6011c15b8065069218940238665035226e423e41a980ca0d240318047056e011c032834900c60c440d485d9001506a6188800d120a23cc0e881bf0e1e3a546be8e5d028a03fe0eb881680c701940238063048a08fc07f807518860ccc673818507b63af207fc04700ca0d240318245047e026407f900718860ccc30d8313122a00b402484c081ff0744113837f12de13d41478e891e32230407f84988133310c005406380ca0d2402386650c4a0b6c198837f044e026409380631b022f74764862b11e626142cc865303521e0c50885af0306084404882910d5e00b20d4c6250692011c33285990ca618ac6c08063024e15745968cb112ca2fec227845b0cda090411b90a9030a29e40ea8bad056207b40d481f505ce) (q (ReplayFast.packedGroup 6 0x5260298ead188634dc004814e810f014c7568c431a6e00dc0b380091b8a0524043868f0ce2053e87a8eb682931fd421e843f1572301c7208eb081b3036403384f48287233c73441419a6e014c7f540d9820e019c87f8eb30016053a029c0670fea014c37c80d9099e0f141f6814118d631b43938c2709ea18a405d82f508f9036675780091a6e115c2248dc51d6220d40a140539d5e3acc0298d3701b2002422b84491b8a052475840d99d5e103403380090fea133c1e08eb102920fec6e286f701b2417c3608e7302ce13ec4e98eb480a7014c3fa8f6a829f3d6464d41419d5e019c00480fb1f22390c7348191119e40b47be86bf02823acc26c850d029e34dc84c8e7308ae37140b580cd20ca07120a7c685001210345da84571b890506033864109ea1fd46358c6d0c521c2c07e854f0499019e00487f500ce05040a789d31d6a30046218fed10d9053e033814d8fea37220a0c0670fea12ec23e847f08e23adc3bd85731a76020c103406798da019c0a08ba108aa2fda0a0c43d094a00246368c43097634dc756803702823abc7f687b10da61a24069cbb500da37140698ba91d4d05067568c431a6e0504739414b88163ada0a4c40d02870eec23090a11769019e21e80671ce6050c7598ba103c6115c2248d371b8a3ac40188eaf081a0eec23090a10405050e2528c43097634dc75681419fc2034401b800900da1a0436287b11d5d019e0048067097611247598eb1026a12e42858eb51cd213e4446886b09d6225c1928fb50c0104d651686630d69019e621864f18d631b40338e6504c5019e23688231f0100260338e73028634dc0048eb30292053c43a4009828634dc0338e730fea04d40e7819f03a234f40048dc518d631b455c80b1087a16940e68ba321ae3a9c0a086ef169209ec74b826d1d4505060338e730fea04d40e78c6b03a231b40a18d37033a390c0a08e0f008e02c455c85a517463a9c09784bb1d5a1a3c3388bc51d6d04d60b380671ce6050c6358c6d029639a409a8ead1cca00246e281431a6e00c406587f51eca121475a846d096504d600584bb0e021bf427a8aef0b5204d4300414b80ce39cc0a18d3718d631b470781411c862eec0a5875704c61694606414b828634dc0048dc50062032c2368eaf1d6220d41be41438012019c73987f503c6050c62189430306073c0e880b116361cda0a1c1431886383a0a1c10700ce39cc75981431c863dbc0c18009801203e603a8d36801305342268eb108b210f40338e7301f239a40bd8e0f01de059c6358c6d0282053c7218eb31776052c2658d5317463ad47558ea708c613e415280d3001105360338e7301f205ec70787f518d631b403a8d3700663abc23f847d08da11c42f88eb11d723adc753855f16a503e60338e730fea073c03a8d3700b22dbc75680671ce631b40c381a1033e06747348eb51d56390c03c81411c1e2ea406c8ea7087a113406982a51d620ee423180f90715052e0ca84cb1d69019e0338e43027e052c707406780ce34dc0a58e0f029a3acc70787f50df206ac4a18075001605f475b8e9709963ab42a2803f1d5e119c1db840717022b041ee46f980923a6c12182fc8297019c69b87f50e15019e03381ab02a23acc3eb84671d5e052c70786f901f60344005871f1d5a3fb401b8bd1170112ce2598eb090eb109c70748399a6e3abc41ac40f1d6d1fd60748d1e8faf132c37c42f585ea2d6a3d7cbf517e6194a075c52f01d51bae4588b2286d30da43fa4679817a282c7fd45d7940a086c60c44838dd6319a23cc36b0f91005e02f807d002d0d266d38a0c868f348c33c433797560cdc2eb8600866f097c10cc6cb21f5082e0dd839504323952103cb65066e2ac410390451251081e2418a5b08f20cdc558820716fa265c168820b16e2002c503834706920e3c1298367221d11e60058a070f5e2c4c23c8b7b088e110403f8839166a060c0838cbc88f3082c23c8b708417081c2418a5b004616ac31083371af5081e103825f16e1081e5bd88351626081c59a848314b6008c3cc820b04a62f8420c841f19ba2d42105c1f91e69081e5bd88351626120c52d80230b4e0cdc558825f16e220e45f082530fae2ef4093820704151f5e2418a5b10ea2d443eb8d8b06ce30c243acb650906437452d48398832107c6dd8b50906b120c52d80230f5f1ebc19b8d251561209e63181f9071e2874165881384a6287a3fac921207631e2241c7af066e2ac424183db9a8e06ac1ed47d7866e2ac41b0861b0e2a1412241c929066e2f6c55843378fea120c651800b090622a4503881314b60cdc7b08928866f11c419b86070fad203e1338298890711f43fa84830016281c4948b7d06063da459a83230e1e041c2f08bd30019120e40787f50906204c52d826706c5120e3fa8827016a030c0e48bab0905209e5bd8827101e2df44098a5b0fea2d946158b5106c2186c3f885050a36031a413c80f16fa204c52d841914122dec5a8918316c9203e1b3880e9027204c59a87af1e8a22a2409cc4116ca1fd41b982fb1aca2d423fac7f51252002c5038f611151203e38786588feb265c5bd80231f7e296a3edcdbf0b391f5e6f180228f5f002c50347ad889211f2348c8f319e10a06005883684ab1a44231807d019a29dc0f281c503f6095458a828089670ee421f838b0966021a082c6170c32) (ReplayFast.packedGroup 6 0x14c70780ed02ce39a45c787d91d55017e75780351d620eec2308e43007e046c201405b80222f347394059806a3ac47578e43007e0eec230840300a6383c07680090fea1a6485a8eb51d562d3408d403f80121bdc7be81428073390c75780351d62014c70780091a6e00cc41c805907f500de0298e0f1c8600d47588eaf08c2002401b8ead087e371401c8d371fda00fc5c080598dee1bec7be8689014a1ac201cc011213a39ca01bc43d18d631b40f18e6508f9004601b8ead006a3ac40298e0f0022371421f87bb0d1a016c7574011806e3abc00880751fd9004601c8011031e00d47588059073a1bd202dc039006a3ac40088463031e01f402f90d100b3033406880f91b8900e605380531c1e00dc756803f006a3ac400480391a6e3abc7f6806c807300e472180591d4e00dc75680351d62014c70780a91d723abc03a8dc5087e3adc3dd8bd710d101663fa82a5054e3aac2b28eb8807302ac14f80351d6200dc75683b900a6383c01f8011031e01f400480ed0e9628cc01c8d3700b6371402c8ea705423a8c124828b0d3a414202cc1d904863a5c0ee8ea3051209ba01ccf7d0d0a01aa01bc03703c620e201bce69002200d475880531c1e13e42c881e31a6d004601a8eb100221184757401180ce3acc04380111d720214755818d00ce3acc01a8eb100fa014c70780591a6e00cc0688203006e1a0434282a505561a343608ea700723714734828902d20e3483d8eac80b3021475580671d6600d475880531c1e022404e8059054a3a9c1218e971cd203bc0b481e31d6e3ab42a283b90baa364c36986a6813b017c7574089819a01d46e2405980223ae40428eab00a6383c02c81691cd101660c680351d6201f436e86bd001204d40548ea6807306340298e0f001205bc53b8135038a09dc7538389002900460428eab031a019c75980351d6201f40298e0f001216c415980111b8a00e4066816f011200dc757805f077636545ec84af0d7a04d4753403780b200da044c0671d66021e0a58eae806f3f1c101401180223ab475a87f508de0222008c0671d66014c70783cd0956004401b84c30f4500de03380d28023019c7598087006a3ac403e80671d660214755818d056600dc69b80531c1e12ac1e68011019a03546e28ea70086234475b82431d2e156c2619114802300d4758807d031a0acc01b8d370772014c70784ab007e002483190d117b21a943768fef0d7a0f6421e843f1b8a010c392809d02ce09dc09a897b1d4e004465f81f11d4500de02c841301a23f1c01b40859d6a069c3fa846f19263a8c0338eb3006a3ac475783bb1d6e102c5a68b8b1d723f7c7548d3b1d4e32142ef85ca80cf019c75780851d5a101c75b40858fea019c75786f9106a34da033ceb51d5e00d475880531c1e132c1fd80851c8500d60338e7308da00d40c3814c810b3dfc3a54067831200d4029846d04c643ac5774035810a371403380430fea00d4226809a806b032c75a8eb31d5e014c7078e6901de02146e2800902ce036401a8eac819702146e2844d0196007c51c40cb82923ab423980531c1e39a407780851b8a3acc00487f50136059c4bd86a10456032c7398437145213dc0b0819106a6390a065c0531c1e3acc73480ef001225ec35280cb034a05020a4c085006a3712042ce69010a39cc0ad8eb500a6383c0b78eb30282069406586a5029d032e35f817a810b3acc0298e0f001205ac69b80cb1d5e10345da8e6902da0e3404281491d5905ae7578eb300a6383c00487f51ed6012475684c30809056e20c815b00a6383c7598009019a063c0b78521038e05ac35f8ead20b6359c757415b9d62019e7598d370fea11b423f80531c1e00cc004843d089a11246e28ead0826019c0b68e6880db056c03640358326014c61987f5009e11441e083f520f2065401a85ab1e46083438b8554832b114436741938fea114482f8c65074613cc12f8c68831311240a6411b9a763ada042c0531c1e05b4077867f0d0208ac346816100a6383c0b687f5032a064c75a8eab08e638dc60780848233197c7c3405b8316014c70780ed00b605bc01c807d00121fd43a586ab205a3df4346875b0d7e1eec08d8119087a10fc2528ead00920fbc4e983b51d6a095433941878fea11340c38dc50d1e1a942428e6900a6383c0048669094a2bba035c05300d6383a0a7c0531c1e05a407780091d66053c4bd8d3702d63ab20c3c0531c1e10f422687bb1b8905ee3fa8e4108da014c70786b707f205ec7538e2105721bc20bdc1890fea39040bd8eb91d5e062403c805f08d200ba0bdc00905760b1c75381351d5505ae1e0804906e1053e0298e0f01a20e3475684331d5e13dc2068590828306240298e0f01de390c0a08d3701a21e741c686b71d5a05840a4c4f7086505060298e431c1e03bc00481e31d5a25ec55686a0826b03545e440d99ace1d944bd40d39d66021e2088eb6806f00dc10140859d4602147534067976a032c5cc4053810e019c73980531d5a1fd43858d37006e31ac6368eaf01a619fc7fb8b8107f6117c2338eb108fe04d43af40d3801231b406940878fea1c2c0a040678fea1c2c69b80531d5a3f84004808700ce011c4ef880a80cf021c033812e810f06ac06c87f518da310c69b80d11cd2021c0a4867f0db2053c7b2847d18d23ad47588eaf087a2d8a0a7c2d918e9))))) (q (q (q (ReplayFast.packedGroup 6 0x289c0c48331032106564798aec83271604832417b82f606540c98a6a832b21bc1b983050f1e351a0c9d091069e089a0c4c1890326061c79581888327160456e4187830e29ac02389c715923d1443741898312061c5358047138e06464788f6110dd062656e8189209a289a0c4c18714d6161c57686610c3e26e4291818912262b220c4c4e310dd061e56e90650a1a2ffc2c0417b8016271a0b7c3031a16419462c8f9308d6063c8594163a2c6058c0b5416d85da1d3c10a8e2682d726cc1b6816b13ee1f2441b416ba2c626cc036815282c70d2c4798f8f13f1054e0a989f7106e23cc4fc8163116233dc4d9416391e627e44f98629203a26cc0a989f7106e16cc298893919d2053c01188050cd5054e41b815313e6058c0a788f313f224e4458830b1c3e26ca0b1c02302a627cc47989f9116226cc4028ff482a723cc4fc865f02a627c44438837007e40ac4e24153906e24e40a9831f029d054e0b188f313f2008c4e285a321ce26cc01f910309ba010c09781d1100a09940a98d610969058e479911313f10586172880e829f002c4d1814f007e3d14423414f829e293c0b08632829f002c4d1814f09e6058a0b0c8f3149e13740a7816102c7211c443864f1ec2447c38c8779126e234a0a7c16b144a292400589a302c605b45268589029e292c0b78d7f007d058e00589a314922894518817b149e053c525816f0afe1b5c01f414f82c6053a0bdca25197229220b7ca4b09e6002c321816f0afe28920b7c37f03da285c42389a30606279c78c416d82d6002c4d1816d128a106c177867911a63d84423416d801641fc4d1416b91e6293a0b1c8470a86189c30f849309e641fc7b0894511a6260c25f86d107be047c44384d50b5a025c68b864903e60a6a0a7c8470c4e00fc27381630d663e7c5268661029e16241bf8f1882c700fc1ea84dd108e002c84789a282c3002c4d1415b85e608720a7c66103d90536412893d022225d20a5c429117505267488e8f081234c20a1c66317ed050602288e68237046c01190ab1095046e855881081f3002c021c0f90e22010a082c5b5106d03e6479883a8197197c06540ed83c6250c2ad40d385b622b2056c00b139d029e34a8554814b170441b40958a721562047c44503c60942026c87d1a0e205a022c045012a197c005808f0cc6008c06985a511e602b4053862f08ba17cc5f29051009a092c24382c3046202941af40a7812a02b404780f9008a002c0118599004a197c331801d1f1a0c0428684190cb60d9c1b1825311e60b9c5f080a6815b002c0564045801602540698c4f0cc6197c056804513d20d3421140ad81a6023c01185a501da02b2069c105012a0f7c1f3800b1836362c5a7808f0cc6008c07c802d0cbe193432285f317ca08b456988f30a1a07bc0694105812a197c005808f0cc6008c32686450fba18bc082801d0be22f9402a823111e61ca4052c61b014a14348584105812a023c07c85990cbe198c01185eb07e600ac479832f0a1a0ab405240f9804e14ca077cd3b1b0d03b604a8663004a147421786a881d7188467740d983d62692069cc3302c6041c7ac853e8197191451540ab8eda0d7a052c2071956140c0524095812a19142d28e5b0ca5029e49688371ed22ce2052c92d16722ad468d8e2e812b023c2d28095134a09ac28e8be4812b19147a7408f8196169432280950ca618bc05280ab05de181c2d2829906be023c5a685f4812b193406580a7012a0346284861b1f2e363a065c0a50b4a191421680d10196194a068c607169e0d841b2847b1925032e17780cb085e169468b80cd853a398404a82690059032e0528319169e0d94055c26717c902960528f230a16181425080a7012a125a053c62f0b4a19142f8880f17c902960058024813b16d40754089862a381c10f40878b46446a042c51b17fd01c67c0875680d733c4802405f80ea060202cc26706f20d8a021c9ad008620ac418805f00b220ba021c831105a26b4021882880b320c4416848b105226b452b805880bf324429140599066148c28680590a1e20ba02ccf230bad010e1e8871311c6148c681848908321434285882e807f00fc02f805911fe0e24021800b13ba22040e8812f021a370a02cc05912e20e2401f806b164e01b6861841a80d701644b885dd00ce18045d540678bba11f2021c04315060db40334043807e01644b880430dd5019e32c803f00b225c42d8841b1a322c9a02dc6cb1ead016601f8b2500b62c9c2da805915061964375836706e6387451b825321720d7a02dc059150609dc02d8023007e0d2c458866f0aae23ec3e6405b946e016c592405fa1222a0a02dc373001627ac4ee4059807e0204593865f001627741b68c59216e19640ff82cb0b6234cc59040538b4e22ca021ca6704420d9c6d28b26807f23cc59440398aee0b1411a40378d46113a01ac9851cf90046082802c8013014c0088009006701d40c140099d5e34dc41a80531c1e00cc01a8eb11d5e00240384011802239cc01b819d0fea073a01bc037006a3ac475780590d56425c5e080391d6a13e473440399d5e00d475883bb08c2390c01b803f080601643559097178213dc801855d0072004473987f50342017c3db8ea300ce016c3068eab1cd215740088e7300a6383c00483511916371402189fb0e0a06fa033c0111ce606843fa87b71d46) (ReplayFast.packedGroup 6 0x47647988fc80530aac0f881d1004e006c0148783195239fc21f88f3055e21f206bc0351866035c249891d0981035e15581f103a213741c98c4f04222844581804911e62bec294889e811341945394073806a0b3c0f880350e4a07445b782ab00e6089c58c88f30bd900d62498035011218ac06b8ec910ce136a06bc0d7062600d40bf81c9011218ac0c1809709261304136878303e604f479e90590559035e02380890c5600d40c1808b012e05fc24984c109d2188c39d83a70d762b640098bf715c60a341b14089806a060c0458097092613040bf8be3123a022406b873b074e004c4fa847c81af00d42498183012e022427484c105820574144847c8113124c01a84c10306025c5f184e905820f340bf871103e223cc5828cc302ba081c22d82b9142208cc0444035823a0a3c093849309d2035c388829103e223cc1bf89851a9e3bb401a806d115a22bc20b9148806b0dfc4c28eed1a9e0b5c0a8842700690a46147812705220cfc23e4291892613a408f8127005a12f4162842717560a42162c493024e134c14787f11ec90a465118a10823b124c093811f023a1fc4249811f0cce183c482822d08de136208ec6670c1e0472147c493024e13a406b82c5023e1c4414481f111e60b1c1478291067e199c3078f28851f0dfc4c28eed1a9e105c7774127892613a408f812709760b2416d82c505121c4412f829105ca0b9c0c0808b051e274c6c5428f91e606a416381f105b2081c2bf828e85cf3254172cbab179e28b401242db897611f42d68bab01ce0b5216cc62b0c6a0f2a164c2c505920dfc7dc8c4705121212164c2c505920a2416c85ad08f90b66162828909761fc423e82d5812e1092164c4bb092613a406b871103e223cc4c28ee91a9e0b1c2048eea858f01b45398a7b15c9035e84c8f6b01ae0602162c7110926191c16284bb058e07c44798985168d0b1e32286110c12191c3df801306862eac4e081c9084e1272162c6090dfd0b063568f6b01ae061215dcc25115d0ae646a87a904be1992044cd3b01110ace0f881d11d0e0aae47980988543435414e403586fe00d214fc1f103a223cc06980991d050a6e5af8b4b067a2952148c02d18363e5a144c66313e909d665a82450acd09b627084c081c301d40708f6a81ff318c0214099813203fa096c12d00d909ae6788326846b07241d84005847e0014019c23d0cc60ecc06f83ad0586067c38280c71f02008c6234005846a08fc00581e30986190c019800500be1a42002c4c3000900ce06f80331f021212132c53d127909567ac8162846b426411e823f07560d9c807865b0a1a1362116c76d06c108ae631805282b3094c0ac421f80862664029421d8202245a106c57b0afe1c22105c00b0329080e005816283e712546278ad90a1107ae4b3857f1321046e00589aa822f191c87d4089a0162c345a5912916e9014e044884900a6002c021811710323cec426411783de0224424800b0086045c42782ef083616c44268c59222207e44094117823613740f784f300da0a44421408983e6014c0f785370112213c4588f77107a3d0c40c4089811221040f5814e811307cc29b81ef0236137402981330b5203cc421906d079a07e4044884f0cbe04641228567095a338c2fd83210085022604483371032045c0f9408983e607bc0998843023613740a780530c3e201c0448fdd18e220f2044c5a920da14dc07983cd140a0914680856700862e14044891683e7082c0a781f312fe21120f9c2031082212c0f9884f0b4a22cc0f7420b8416212a101c84b0406082e2e0884c840730f4036843d109607cc427820318a62bac4244203823607bc2798843029e01b42538507108907ce466806c823707bc08d883d1f4218a40f7411ba0ca053c286850f17fe211208bc05303de3d0c458883c80a707bc029806d022e212c2c19113109d045e08b884900a604cc420814f0236213c0f5c1eb1099046e0f7855d0016010c39088b10405045e08b81f3109d045e029911303dd014e07c81ef0c52014c424884d10861c84181820b109e440c26e821910320c8c7b48117021631640fc81fb088a057c1e6884b0236340c246884511c213c42b08c3c841707bc314901d109a33dc41e405383de1c84029884f0af6212c00588b10086080e0b7883c80a721344218053109615fc41f40538016010c0f786b309ba20fc1ea8ca11a0607fc4228053103107ce2c4806c83e3002c1a641ef91e621420f5c8f310a2168c0f588b3108907ae47988510cbe107c71588871085012e0228517056e0f94025406d80da21ca0eec38f18c60b2c0fc8e3b052d01b60f5885303e207bc03681eb10a6077432f85a31a1616c42e085f510e209040af41ef80da002c02181eb10a6077467b87091f56182c164406d83ba05ec0f7806d0cc20d2c458822110e21c242bd88f680db214c03681f199ee1c22036c85303de01b40ee41ef82f6002c021907f103907ae84881dd91e621da0ecc6cb1a09075e27684e7007d05be1b690b707220b540b74149882a05220a0c1411ee504d60c68134839b0f0c0eb41c781ce274a0e2c5371e91067601382c0832b23cc5064193a26225ba0c8c1f9041506262d1911f042a307c5b78274830f04546a68cbd03f20f3479f417b830e2b740c4817b144e06540228191032629aa0cac9130329064602389c702f6)) (q (ReplayFast.packedGroup 6 0x209403d807d08a6114414288ad00163c9c2d7407d801604bc67884f512de38b203dc00b025e33c404f80a1016e02e400e801f04de10d470b407980160c9c021404d8016010c1c4804d02f201ec692807880f7002c021817900fa205c0738389113e01e404c807b087a0e54152819b030e041c28a87d50a49061e0c3832683370e24005804302f2205c03d8099072a0a9403c843d113e039c4458cf11a9a061e6a18e5482f3039c457825f009a039c2e688ae809b01f40c3887d01a605e4026844282f3008c03e818701a622b407388af0016010c029832b02f2318c3da88a503f2057c1034187915a20940058043030e008c029830503ea33220c3c00b0086039c457819b114a169440b81871116012c6248107043d066e45688250016010c29781ff02f2008c40b90f7064e152c445810716cd05e6412800b008605de7c4805282eb0c042fc817196c2397a07fc053001603fa0a8c10719fd01f603e88af01cf33dc456408f8d76081a03ec07d03de002c1c48045011e039c0118817009a02640bc8cf1092a2bac28440e7811e035e12f85cc811f01f40f780450016010c1c4807880fb002c021807d17b6205a03ec00b07b6010a03dc86501320e4203cc87d114a01e44458f3907ae205c65e81070de601fc0c14079914a22b443e831d0a5e00a42d7854b07a621da03bc07f0de501ce196871b00a204bc2dc8b95097601cc30484d680e70cb4097854f00a204ac31180fd0aa20f94311862b03e20e9462f8d12805700ac04186310057002c015817701ae01ea015c07b005605d4397402b801600ac03b807302c501de03d81b500f201dc086817080f700ac005873f011e1d0c073873d02a23164168875300fa01ec0fc81ff0e9a2d6c6a8875082a300ac07381510e7905de015808f00f201dc3a1819b0ec5039e0d080e70396073c01f80d781ae01e403b895702ed073e60987c48397068401587488343039c015807900fa06842808746834305d4073808f00f201f4280879483372fe43c940e781ce0684047807900f6066c0ba81ce834300ac047807900f61d04626874281cf00ac07381a1039607843b787de83c32fac0ba87448397068407380d70ece072c87d87fc8397072c06b81e10ece43ec3b3807d00f62f8445a87ee83c3197c3f041cb81ae00ac0e5865f15e9072e24d80d70c52187c3b3807d00f62fa43da85a10e6a14ac30e83110eba2cac58487b302f6238c3de41a181ce023c5f5879081cf035c3b3808f00fa01ec55f80e70f3630943cf40e78ece035c55f80e700562c1a073c02b0ede1d440ba87de81af00ac3aa808f0f4205d43f3402b8056039c01580d70ec200ac03e807b10022f843f9833717d61ee206bc02b00f201ec06b8277004500ae047802a819f044401f402b819e008c01580cf00fa01dc03d803b06fe07ac0d0875906da3b546eb81cb0f0e0b4477082b513c1072e03e807b0cbe28ac3bf8be10f0900ae03c81e10e2a00aa0d0c1a100f201ec1ac41a186da43a2015c0cf034209c413980c5005633020d0c0cf001e2e42067c0cf1386033c5c881cb03e633cc10883830342033c03c80771b6a36dc32a8dac8423072c0f989248343033c10881a1030108460f980cf19c2270a0e5c1f3019e072c4e1821719c2084210bc647157e270c05780b5018610ec1e082d48423033c0e58bab03061fac21390d88397033c4e181f3086e030c23981ca83e7033c0f9818120861c444e1807900f601dc6d4826904ce085c005818313861d744618a390421085e0c08183015e10b421787a70e222634108c18103063c8c2828c970c360a74607836083e7033c32290fb00f201dc03d89c31b522ebc6848db71b5a195410885b503e61e7a108c785215a1e6a0f9c36b0f0d07ae03c81e180f6073e3bb903900161d8a0cdc79700f201ec626814e819f033c32f80970335072e66c843883372fac03e807b0ee1033e30f8767019e194a087c10f0085054603b807b0505023e0a8808f033630543e8419b80163054330861f0ed61d743f6902f0ef9054604787e70f8a190c2798c13007d023e848808e819f002c3ae408f80161dd406788010016023c3aa807900fa008c02c87f10ede200c6f185850c0e30b45a78473018d023e04780e780161dd2047c07900ee039c3b08bf90f8205dc047873081cf38c43e0807d00f60bec4018c251001035e81c878a819f1fb43c5408f879a01f403b807b18de1fcc83b83e50f7100f633182350395001600287cd06f60de460880e7039e0cc40438be515de0fb4321896f1dea23cc01e40338c4613d44b78cac800b0be400280e305fa00cc002c00505f2093c11881e1188a22443e640058aae35cc0938005207a3042002c0750e0a035c6b982f90712023c1248005019e020c0f58b59042e15fc517825b15ed033e76f8dd51da23f2406786df0d1a3a8447989911692066c49e8967087a059c08683d31c461c9c77b412791e6081a06bc4870bb101ce0ba873e8077191c3574029805200d47b8402983e200a401a82aa806323f453f81bb161500a674080731b7200a413b80d7007600c47378e631a51035e23e8ab9180e0e1473e8c430c4634a42ee8c3f0be239e474382a5081e395a014c49301ae142401a81f103a20aac6fd80731b72035c7418029024e39fc0f881d11572078c09e8afb053d049e6dc843f1b56) (q (ReplayFast.packedGroup 6 0xc147b48ad117b60bec53941a5863a2bdc0c781a514e61c542c241a582f6069456182fb059a2b420d2c0450342089a0c3c51b0a3a061c0b9c17311f1061e02c87f1018d05ce0238149139d05ae49681499ec2005a08bcb45029e058c0b9891a81972ddc04987fa807329540ff89a88043172406d40118016004406581ca8023073c2d1801108b63112008c039034e030c0e785a3223e086432f89a5036a116c50288c50bea1f3c0a4811709ba447c0608233034e069428684f31f1609041e7855b00220f34083816b00da008417084b5030e22120b5c52302d5073e32f85a31611072e7ad8038836b197c2d1847f05262c72026ccfd0099054e0c382a88073168c01c865f1f160f3c308911c8293197c1218247173a2d6a08bcc5b04823d9a01cc5a3007203b607180ec81b314a40b1403981b22bac06c8449007103662d1865f1612072a01cc65f0b4617d48818b0900720d2c0e785530c3214ac30b82190ab603640fc800b0c6e13742d885dd09e6136c28281d508f606d40118565029212a4036811703ae30240a98cbb029d075e53781d7129905260108f07085607b449f8149038229740ebc59d22fe11d20dac62d0a86419c5ca83650aca06d47838cf5119506d625481b519a223b20eac5a30cbe2c2458f4117822e302401f41cb8b46197c2fa8039069627440e541cf88b63f4a01cc65f049e00e412841cb8b46197c2fa8471157e301c2ed41b59bb2357c2c98f1a8343063c0c4c2ef042a062401a84c8831f066c0c785ab169e307c58882ef042a099c14e846f057a2dba0cdc6191eed063e02d85ab183e0bbc7bb82150c2e182c29c8297053a099c02784db0b7a37820c6cab902c9039e685906508d60db4181838f072231647c980d5031e039a0c3c33506a904e608b8a8b026a2a1c2dd813914c904d601f8135150a2a2408b8a8b0a5e37742da91830b36143454084190a0d04d600586bb129e2a240c38a6510ae008c09a4187935e0c0c509842b1991045e0c38117150e140c5444187807e14342878bff150105e632f85a705de2f2c4ea41178016045c0bc8186822f066c542815f03f2045c011818d135d066e08b894f004626bc0ff818d88520c9a08bc117030f23cc5464179935e284c0bc894f083610ac2d8865882f3318c0fc81ff02be2a1209ac03f11ba075c6b540b9831a0a9409a86c1017105ae01f908f02d502561f1809482df31644f74165898a328a0acc00b20e22792015c02b02dd055601585e6805f00ac017412d8056146207fc02b0ce9039e01590b281b700ac38e40d38056323205cc02b03c902860158676813f00ac7e5409980564092047c02b1f9901f657d801680f73e1c327906c80f30f5465e406b80d609f413f8c7e80d7314413d8c54809b34fc6b885691af9005e02688af00d621f445681d50bca005c20c8441088630947f3859b079a09ec452852b1d9e209200bc8ad009a22bc00b80790dd2300203cc89f009a22bc035887d115a2cfc44b404d80d6227c4568079114a14bc026889701a6168412985011aca0d9c1a8836303dd013603c88a5002e0134432800b0086125417d87cb104901e600b804d10ca097c03c82fb112e002c02188ad00d621f444f87d522523d3410385fb1e4a057a03cc817104a01ac43e88ad00f214c410387f90e5501e603588ad0b4601344328663002e2cac06981f70b3501ae00b88ad009a21940358663227601e445287e5040e14c42e081d90656167203cc00b0086005c026886500d644ec02983050b4a198c456852f00f23d448a09123104a07e417980bc80f322b40058043002e0134432806b2276014c182881702ca209463182fb05e607e444b8159067101ae45781d50bc204b445788ad0016010c0358337104a008c02983050e0e3322035c8ad002e002c02182b7020e01b4193815503f2242c103401780fa209403c843d0016010c03d8817025e33c4035888b064e07ec0fe84f512de27fc64f848f002e38a203ec00b008601ec6788d6d00f216b40268865115a01f445282ed052e094c88885b11946075203ec079087a002c03d8cf1102e01ac445889f00861ce42a1802b197a0c9c7b483b9008217ec0ef830913fe137c289407b80d610644458cdd112e01ec0d5896f130d01ee0058043115a01ec01180530656227c81c806b0832337444b84f912de149203dc079175606ac44f896f0a5101e6035841919ba034a03bc41919b901ae03b825300d622b403c88af00f6173403e407b80d601e4457807704a6222c456807d009a2194331889f153e0cdc44b887d094e21da03cc07704a601ac4568be11c3a023c4524077809a2194035888b00f207e403d88a505da0ce414a807710f901ee02688650e9e01aa03cc06b00f201343a7886480f30134432806b114a0bb4456888b0016010c3cc887d064e3fec678406b915a002c021882500d601ec195827d00f101ee456800b1116026403d85af0b4217dc298820714a225bc486407b8016010c03d822a8133002c02181f900f207e407f407d97c22292035c825115a01ac0fc807d06560a1203ec1f900f7002c0218079804609aa035c8ad00d6008c19582bb0016010c456882500460cac637825f114901ae412800b19e204bc035807b00f2027c05080db0172007c21a8e0d04f2386a03cc00b19e201f422880791e7e16ba03dc00b00d6) (ReplayFast.packedGroup 6 0x4fe0ff83210bf2037c2a5413583fe0fda06fc3d300c5020e005808301be063c5aa8b57034a2a6404180df031e2d5c01589ee81bf2d5404180df03122d5a06fc0830d76081c52381a50fee2a62041c009001627bc4c080df148e020c5ab81cb16a9037e01180088107097c0044033801200cc5ab808304be2d2a041c135148e002409f8a99010626041b480de827f04d4523803316ae00245aa813f1f7e260209fc2f30cf2328a041c1350106291a09ac00900662d5c011800b05de02f40fc816e806700240198b4b066e16a48b7813507c204fc60d8acc827f2d544c08a47001627bc1828fbc826b2d542da800900662d2c19b8981026a14ac30c853b1f1a33a45234135806603cc5a5411b98b2037a019c033013b162403140338012027401940df801627ba057c1c90301027604e8b54803b0f5403140098016007400488bf208a058a004c01d015e002400880df1212411459e40df803a015e02b80e6803b007442c801d11be002c7b089b08013007406f8a8f00122a6206fc0df11e62d1206fc0091222007488c8fa28097063c2d1804a815f037c0058163015e3d8444640df815e037c00e800b023641144d8411b803a0c0c8228f591ed2041c46a813881bf007405788f3153241145a240af801622fc00e88df0056243a056c003118d020e0058f8913dd01ae2a08b548067002c4f78bfd1301007600e88f321220524488401d8016424447989ee801318cc2758062800700740198003015a188430185ff0c3e0024035800c801302b462180090c9a1944041406b847e15c2004c0030012193432885f50902000c05686210c0617fc30f8ce5001a15c411f8cac803b02bc001c01d11e600cc05680090c3e188c312824500ea017c678811b047e2b4c001401d91e600cc05680090c3e188c328862501be091484c8f6b00ea0074024829d000605347cd806a80071944004829d0c42193430f87af17be2f9c5f680030a8a09fc4c8411b8c46189409740af80123682056c0ad0c46187c4b740ad815a12045d240ad8c3e188c05684f519a902b630f862300c6103c27a8ce48067187c019406b801201ac5e18bb904f22efa044c6151671020e44187ae802b266452a40098112002430185ff0ae900260418009002a187c0df870f19d9020e31880158012188430f800c8013020c12380091966005431186210c3e1a1c31940158b16018a004c0890106091c17c861f040e0bbc0048cb30ac2005465b40838112187c17c8083040e02b408d89490012158c6534083815e020c08dcc61048232ca057c2f9011202b60fc89490499022611e823b00c62e5c659840f194d01b61b581dc80c7022405688b100c602bc46d806d1ec2046a057c063015a022431380af001626ac09f813502e605ec80c906d0a6e07e463186c9141d05ce0568063027e04d400589ab006a0d1209fc063001626ac7a2806c80c704fc03180e7040504fe53d806c81e3064419340ad80c602b4536800b01ce2722056c18700c62b2c02389c90112198456f80af0c3e31dc56b8df300d9018e03180ad0aba02241108a670e66399a056c55d015a1c243998da506ce3c1c0788253028e35e453740f180c615743998709015e0d7c30c8f7702f60834602901f0bc502b603180890c3e197c20d85b10cb2453c78340638112018c00887091af202b2031c17b00c602b402bc52d00ae342c7ac836d18760e4485b80f10b92171c09f80da80c702b4005893302e61c24106806282e7002c1c480af0112197c6e090e50cb102b60568172830f25640444173929a05cc0bd800b20fe26aa0b9c11b0112004438485bb015e196462c8f0703f2155430c8c8114dd02be00581a70e12169c0c38023015e05cc4d588bd1b8240dc03641a7801605cc41b8173015e37043e4418782e602bc3258089030e43ec384800b135633dc41b4187815e05cc00589ab134224cc1b5800b02e6334c41b41738c9e192c0c3817b116a02bc0b9894d011244743848a6f06063ef45078c5903f607f42da865906ee0dd42d48a630f1a29a401183bd11b6179464190d321120b4c1dc80fe82e70224325818702f644740b94187834e41fc057818712c62534181836d0cb63ecc7ac8f931876342c073838f07223e9c23580f10452036a0d3c18720fe257a0c3c0af0c96022487d8709030e00ac5374187830e022432590fb02e5061e044864b21f602bc3278a69030e083453686271f3e01b426e8d6b11b600d47a28138830f022432590fb22921c22057c0890696193c7c58088815b4244044c8f3015a02240578a7302e71c24015cd79005502be0b980890e122b940d38a2f15ee008c0c380af012e0bb46e68ffb04260f1c6ee850d0a1e141456d4187834e28bc0118af715ca02243848ac3167e2b6c0c38bfe834f02243848047139e069c4b381b515ee072e182832318c6041c0fc833b040e41b452885a91ce106d60da8966834f2bdc1a780890e12089c0d2c6bb0e9e0ac41034089815a069c0d28adb060602248468ad0834f072c78b817a8113022433181a7039e169c03741cf839605ec4b3800b1d99072e04481a515b62b9428781f70cad022657281a515b6143c04441b59f1205ea0d3ca2f034a34e456d41a5815a06940d38023034a259c0da817b03fe3b9a0dac25f034f052447c41a5815a06940d3825f044d069e0d288f9145e)))) (q (q (ReplayFast.packedGroup 6 0x4141b38bab00160114004806b031e032c00a815b02c600fc10e807882b700547d881391f46034a018c0310722079208bd02901090416177806b020a067c1c28123057e3fec3ab4105833e074c035c6630b4e01ac00980ba80d7011c02d896f09ea198c2d38691025e2fbc05d405b808e005c002806b04a6016c00a8ca30b624444042406b80d60bec00482f30cc6169c5d88299048a328c0ad844d0fb21b9c4c9406b80d6380c0828d3d02c9041670180c1020a44ec0c641059c06005c0d5806b05f6002402380e5067a045a072c047039e3d8408640d5983a08d2065c0d7006a021400a80d50196145c0a040d5808a002489d8b6f21d60aac0c9810718ae0952065c6470b4e117406580e4810b041413b8085037a06e4005883706da455c1c783910cb6196401580e701aa06c428885c9013d08764799086811323cc044401591e60052053c8f3014d05664798158822f23cc08b403991e600e20d2c8f303490866479826480fb23cc03e401791e6005a018c8f30061085e47986cc842723cc1a4409391e6024a108c8f30a9108364798da6840f23cc6e7420391e61c3a100c8f3224907f6479881e83f723cc3b941f791e6163a0fac8f3144107ce4798aa283df23cc55b41ed91e62bf20f5c8f312d9079e47989d883cb23cc53f41e191e62c5a0efc8f31615076e479891a83b323cc49741d791e622e20eac8f31379073e47989a8839b23cc4f241bd91e62ad20dcc8f30ffd06b64798974835323cc4ce41a791e6262a0c8c8f312b5061e4798b6a82f723cc51a416b91e6252a0b4c8f314c105764798a3c829323cc3c4411391e623aa086c8f311b10426479893c81ff23cc46440d391e6241a068c8f316750216479810501a202140048b69002e25f401a8b3881a323cc5b488f3125a021406880090a1e034c0b4852681a3002c41b830301a20c8a069c00b1eb220da068c8f3001620dc4968085021a04240898b690f8e149c479830300121ffc5b487c7035a06e46b2865706ea316427f85010922119407f80d303b60d02042c28111e605ac0a4810500b21fc40688091015e021406340d18292041406888f3020a052402c818710f211dc28687f116fe11cc116908319b6081a0a4c8f302922ce452f801719760a020a4c8f31e5a297a082c8f3020a05ec479865b0a1a2ffc3e34105850223cc1818023125a3d7400b40b98afe018a051c105032902667918008811f035405c408b8a0e0022035c013051101a61ef819080c3142c004401380c2192c1768297218202f403482490c8a182430983990686004a034c2ed00d219241d886c71886456a034c0610c960bb414b90c1017a192413b83890d2e057433e868300ba0a8c0ed8069068e0ec44938fbb011e1c3410040698c8a0e241cc80130b6e10dc1cf8c17207e0522030c64900d2090c12283b3075a28ec051847100c101a60ae864500d2004c12b864905da08d41d880130c8a192c32382a10532079c4ed80c51bce10dc1ff806a80d3191413b8389073206041cb823706b60d1c045809705161a5c03490611f76249c5a6869f034e1774712809908c61a6a0d3c069071239440a4c45f011d00560a481bd155600540d381cd002d005600a829a829306a400581488353005c0058a01035207367b089228353008c5af800b1402005c0d48008835f13f420e8656835337cc0e741498352248c0a48a00835306a400ac015039a008c52a4015835e002c00a41af808e06bc52a8a0103aa26620d7c5ad012e2d7c18681af1149005624d8017140200d4597811103ae00520c3c663030d075e282850900b21fc40f4839a83ab229408881cf806a2cba0e6c373069e326414d41cb894e018a0dec36d16be35940dac009192241920d7c179035e025c00480af00b21fc45d580c7074210b450441af92fa2cba0c3c5a7030d069e0058a0083230f9c187417b86e6297a02ac055049607340bd415182a22662001c00315c50626001821c830f000c63b417b80060cca0bcc003137105ce00186d482df000c18d40fd800603f207cc003226d03d600183a481b7000c81740cb800617c205dc0030ca5029e00585e10195020e86282791e2100ce00189730665002606d8083006603d40088a9700122a4c03185831bbe2a52004c03301ea002448186c30c9e278a004c03301ea002406d808310b20044053847d0b522c22053c00309e614dc31380110c9e192431c80a720da406405d82c11d92180457d40f581b6020c54880f5152e020c06d88590016036c04189b10066197c0318009110e04e42588e9303f225446d8817881eb03d404180db1522018c2c4813907aa40a454a40f58e2200ca06dc0330c524074019408381b603e407a80db06da002c3b483910cb642dc32c81bd035e0a9c04140f586da036c7d380f881b703d453d80da825b160c03140db81b600cc59e8011168633dc5a040dba0fe002406d812c829b13b4031412d92ee29ec07ac0f51042002409681ff18c6014e0118052825b224c019888f002233dc44a411b86d6209a07ac00901b700d4181836d023629ec43f8c3b1f260e3c1c890650546144429080f501b5046e01f8f451119020e235812c80d73e6416a403391e6046c031803301062d2c0358b56806700cc580808316960f4c0fc814d0b4e0bbc14e807f088d053600589ef00662c040418b4b1302) (q (ReplayFast.packedGroup 6 0x3743f2812707ca097c072805103f2041c31f90a3024214ac02581a101b50376072805108fa0f9407e86b9026618fc07980fb024214ac06e40fd8f4a11f2072c0fd01ca049425d8328824b111407ec0fd01ca11f448c890b174e14ac30c80dd8c16037479e40e39ec2076206ec71107ca16a40318127228a041c7b280dd1a1a3e34071406383e207441558e7f1d02018c6218d2881fb1c4412f8ae908f902a612980a881cb108407285a91571039607d8f6281b7174c06d40e39eb2036e0428109039e029467440d59f120052054c0a9024d0326084834f032502ce086811502b902be11087e2815302141018146812b1f2c0ca407d8016075203bc3d707ed01a611081cc80b300940114031818e07a40cf8ec700110096034803102f200940548664806301dc00a80850a5e01a402c803106c2186c10f841922690166034805900d2199406d807d06c61fa41b0828d0c360c640c1821f001228e400f8035026101f6034807d051a0d74336818080fb02141b2861b0c1e186410f8009083202543c0909b058615e4093406980d201dc00a808500fa01ac01887e9013e02bc20f805703c902be297913480fb021403480af030e078420f8077002a14bc89c807c80d305e40128068815f1774057817900d301a433240af80ee005404285b5031a44140ef407d8bfa122c01a80d080b301643f881b100fa002204bc00b013d01a604b8025001605e42d68bab03061fc41d483a105420d84212831900d2309a054c097015e2eac02c87f1131a031c0fe808a812b1f0c1b14077831e01dc3238665116901f60df81c3018d01de03e821505da01da03ec21505da132203bc5ab053a024414b82690c8e2fdc17b8095061d0096056865f00621fa403b8097028201f4012898d175501f604b8337179e10040c14077815a197c53880ca80df06a4799819480cb131c0044055803a0052027c193021101262cb80631b1100b600084f3005a11bc00080a90d6602c43d680b2805b000405484f30926451c46a84d301621082009c8c1013a120a000c0011a2600b4000847d0926344c00a8449040e01843f180011a2600540098206805b005410385350027053400b4001801600041f5801507ce0f3401480770fba004a014c05b0051004e249821e800718ac249846f1871000600580a9002618ac01680010c2214dc0014001802600b4054862b0926002c2e8800107e2000c48a82231575000605485d1002600b431585dd0aba150c1f1815f0d7607dc55c8c070eae11fc149821b21521b941c380c901c61b8455d8001031201f411b807d002e07c409b838905ba3b7415182a51d4900b6054862b092600b41f185371b6500b6323849301521e0c1f88173055a17ac2f48b32802702a422483e508aa0f7c0098b6f001618ac0248231045e2f94016813b002e078c027866300d60be489d8c45134a0894349856b1e7a03f40df806501ca0d5c0eb404f802e07440f88197097601f2024c0a90c560f9400a8449010a14bc0248ff30bd6013c01d87aa809f02a4315801307ca0054042852f00923fcc2f7806b08920f945b7800b03c604ac12c80551865012600a800b009201ac17c822515a501261e681f1157a152a009c01300920f9c054804f024a006c55c8c9503e204f403e404f809e04941f3801b0cc60be406a81850c5604f40e38f3c802702a431580a902a608bc1188161001600d483d801703c6004c1f8802d17ca04ec08f8023183a05f40e481f103321b8a009c2ad08e217ac2f487dd00de05bc01d8abb02ae004c83d818082a702a42b984710b9e17ac2f4907317ed01de042852f0a96374403b40d799420212054c711015208ac1f28d1301ae08ac12f800b079a066c0a98219821208647ac419b8456097c00581e7023a3d8400b415384be320c08986631cd60be42d8819b198e1962054c36d07121c44093822b07ca344c6038ab90b460e1488f823302a611c4054847f01c607c412741238b3e048c242422b824e02e400a41eb83ce2ff40f542298146342a0b2c16503620022031c40900c5089e27380628443137c03140098a0a002210fc509001107f6216800883f710c400441c38a3600220dfc51d001106f625180088363126c00441a58c8a00220b6c16d0349066e603857c82b300440ac4005801600120b0c01104bd05062d381608167337428f409f816606540a081cf010a02cc0ca806b033617142e181d506d609dc0fd81631a8e0e3c0e181b1013d066e059819500d606f2059c5dd0146066c00a80851fce106429781bf1bba3fe428681cf016605c20dfc0850336002400a85b51fce107c0f385ad013a29020cdc6bb037e0214093819b1901074e6328bc6837f06fc5cf81ce837f00240df8195031a058a0dfc1cf00d6097c0ea81631a9603fa0decd0b03a906e66a581ce832702147df81ce831b460c042414180620504504800900d607540b2ce3302c505060188085031e0054297841902820f2484d8361024e183c867856e82b73d640f3410598e6018a006c203037e003479b407983ae06ec0c8407783ce07fc0f5403186ce00c4022c127199a0212018c03106ca01ac453825c80630214129818f002a00c4004807717c100c6035836704a60214022800b031e0054018868b00f100c6705803080f313dc0c7801500d6021401a81fd1c16039c0f3404580c6) (ReplayFast.packedGroup 6 0xf42da8115064e19641b5836f02923da477290d3060e1f6c2fc80410b360ee41fe80a11f9e1b6c6438bf91842195a01ec08508f2043201ac021006a057400581390052034c5ed81cc806f008401ac019000500a602c8199004200a40f786590b6a0212014c03507b600a201ac029004205a401581f48063002c0e7402980fa008400582288043002c01a802102c600a402c81cf067a06d2014c163013e03fc00181b8804300846318021069e06640148035212a28744cc8391071e09e40d3833d12f230ea010c035006200dc02c815d029e02fc01040378052000c018804502b900a601a8031005200dc05f803d0042053a022cee5021900860cc90651a163d6461d80e7216e0e44288810b004100f601a80290b4e06640ee4037805200d408d815c806b00d40fa81f3067a0036006904c806b00a40014031801600d40ea8037032200a40fa8031006a00dc0c88139007a01140f24037806a002c0ea83cd008e01640fa803718c5011e005803503aa09dc09c81131ad2000c0fa4035879a002c01a8059008e05740e6811b035a057406a85a302b2156a023c035003a097c00a4045879a0f5c60f8014807b0cdc02a403783f207fc2228014806b00f402283cd008e002c0248037003a088400a844503f2391c0018115006900de0018036806b043401a83050105012607f8165037614341108524808f002c0b1821d1332000c0a74045807a002c06981cd17b6000c0ae403d8052002c04f85a7007a011405980f102190116005811b013d00f6014800b013e169c036814e80730cf401f403782d606440d380791a8d00d663180b3064d00ce6b481d8806308044cc4027813a151a00fc10d1aea0572004c2130ba5001e0148009016a030c116861b05da0dec1b1808504a60c5c30c85950182087c20c80310762193c14e800702062f8400a4009804e02dc01482e304ce0ce401282950136007c06280090155009e0138035001300a4019861b043e28e40044035804e186c01a80c703f6087a01ac02900d62eb404286190c1e186c10f8419213615bc0934033815a16b418c861b019a0bc40fe821e804f002c0198025005201ac0008213004d00ce0428033038a0054297817080670214014806b024e00cc00a812d0b5602142da85e3059602a414b4033824e1cb46ef4029801600a40008015004a027c0168057013d00a60d0801980160064042800101a233dc09c4019804a027c6ba801903b1001668a81010279000e0118005000600040198035010e00540148037027e06b201bc3d700ee07fc1088105034d00a618e802902b500d600280f900670014001831d00020c0c019821104020db4852801520e2057c02240339eb2000a002c0050002000c1068f58805b08047ac40198056044a002c019000a021200cc019010900a60f68115023900660018001043a3774007c50f001b06c42868008800b05d419180038016000c07f8163036e005a001c1630a5201a4000c711003200a4007800100b244ec15580031fea0752001c711003200a4000913b03e2191c002800304560c442b68b18800300a43888001006a016c0064001801e006401485a50e22001400a8001008e04240e7908b1bee0212000c711000a000c115862b002a124c0f8837f033232940198e9f0a8a0004774400f805200643888017000a000c115862b002a124c016803500b22cb400781f106fe066465280331d3e07fc0d38fa70321003e2d28143040a069486382eb1ed6030417c8c45007a0b7c5a6800f0dcd00b60148711000a0054249802d006e1f2c035806e805b1c4418e80290032001400a84930f96032c03740298e2200140148493002a000c04e800b005900a60018711000a005404e800b032a005c01a80e280331c4400b8005002a000c04e80290016078406f8039006a006201cc049002900a6388805109ba001400a80030052018c01c800b0096035a037c00b043100e600b806300b2002c01c8109042e069c181832301ee14a201cc01500b202146508fbf0071018e00a80df0a8a002c62c81e680a31c440018493000212f2024c09301ad00b604a81a880331c440028015000602740148207005a0762001c711000a000c0fc8018806f1c44006c1f103320dfc0e8800c8007002c001400d855639f2001c71100060acc0018051001a16b401b400d8e22000c00690eb020e009c01bc0050e2200540258036801b000c0288457079a00143888dcd002a012c2a6400380a21c44002801509262cb40318003079a045a001c0050e22003401a90eb0162041c08f8049011a121400181270406029a024c01508ba1064042852f199601ba006c035000a1c4422a8459089643ac04280b11886047c0c08263018a11c4001827100920032031c0590b4a11ec7b58567028607c40cc8a3e80a311f438880050052005402880df03d5014608b80148097005c10c81ff02c603fc016c14d1ad5009e7ac809e803300547a08084800b0014624847d000a124c26085a30e22097c0028c49002e006401680ed00e204a200cc0510e22012c2d1825f000a312424984cd027a009c080806316b6002c30885cd142a0864603802d04de2e3400c80f503e1018e7bd800104e901460028c491571012e61980058e22039400b80dd04be012c0288073000a074415580011d0d01462d1825f0e5613bc031404b8e22))) (q (ReplayFast.packedGroup 6 0x2c0b18017004a138c00c801f0a5100660058163004a138c00c4025800200c200cc00b06ce00cc06c8001035605fc0c083610632083a00bc0151eb2002c00c80170002058c097806b1bfa007e0e081b700e5006600f800100163d6400c8077010224d200cc01900163d640128051010224ea012c227004d00660058f590032000400dc01b02c5006600080191eb2007c03b822702c600d423e80af070216a42eb80ed004201645db8233009a001c09680bd1d2a05140168e5c804306f42d490190892087a00fc00b1eb2058c53d8054803707040148528802f005c23e400d80020082003c00b014a003400340118002007403b4007803600442e085bb0b62000403b801d009e021c18e808b0132137400384b4803741fc008c011001a019c0008f4500ed004600685bb0b82000c027400d86da0e3c2e390c900ba30ec1818f5906da0e440c58f830b7e00ba003c041022200fa002c095000a001c0478039010a02bc05a80970b4a00344958cc0801b00ec05d4007811a02ba002c0b301620034002801b000210840488011000d006e00680ab098e021c00f80b1070211f409e85a90202006c022806d0c9203ac587401f801a002c0128001010e011404980750c9e05f4002800701da0042002c1a3000a01c200dc21500f61392006c01b001a02a432785370aa601ec0fc800301561374005847d0bae127c00f84490fc6087a00fcc5902c5006e00d805f03f202ac26e800b18b2058c0568528803700340018001010e0064022847d0c9e175c00d801f00be028405183810aed028e12780a301dd02867b5823905d203ba02fc00d010e011432780010032156c74c8287046602dc72c401f801a08540708286801b007c04380a100be003402580670366018a006c01f010e0284060889d001a4192060c01f007b002c0158042803f007c1b6803d001a196a01ec00b0002030200fc0870142000402f8077018601fc037801f0079030e0068e05015503060b180091eb102ce04380a080bf02cc23e80c10166005c05983810182002c03680af00be093c128822f07d101b6074806c818302cc00380b300020054008c00b0022004c0609030800f002c0008006818302747774017815e2eaa008c00b00d604bc71180111bf5003600b800c80270db404f8013021e01da05ec0870442148c286850f0362134205cc0b9003a402a00cc2090031005600a8122802700540a54011802a004a002c0150009000e008800280f701ec00140b5802a325201dc015007502ce08c8002815f005430040ad802a12da055d0ff000502a67c38002814f00542c640a3802a1262050cfab0005027e00a8428813743ec00140998836000a04bc0151775025600a8a2c812700547654091802a3b22047c015208502363598002811718ec00140899f3e000a043c6290005021631380028107197c001407f802a2a7203ec01511c901e600a872280ef005409c4073802a22ea038c01506fd01be00a8a9a80db005417f406b802a0742034c01510a9019e00a885c80cb00544044063802a218a030c01510b5016e00a886080b300544db4055802a26ea028c0151369013e00a8ab28097005442f4049802a2a92023c015155d011631e800280830054498403f802a206a01ec015154100e631c8002806f00544cf40218042203201acc9f00623592019c01506da1f4a018c01506da04e2016c4cb00c900a6113814d007d009607d80011d85008601f8015208a04e2003c01504c2001a00fc01d1c9d00661df819c802f143c0d84015a122000a006c0030c52143426d4009819e058a003c00b03a2120c0978dfa8007000400580070012000c0274009812e001e00c801f001a001c0b5800902ba0214176816d002a00848bb81f904a60a5419c807f0de605ea003c017000e00fc6ba81da800f00940018009010a05d47928006804b02148c18008803f09dc001801e804300340ae80171a9a043200fc00d002e007a006c305001a0c8c00b821c801b008401c800c8043005c0128d69069e00840424025805a005400485dd0062027404485e0802f006401480250066053c0ae80171a1a024411087e30a4606c428680610132074a00bc029004a00cc0ae814f002a005c0bd82210a461434780850f0832022a00bc029004a00cc0ae801905da02f40fc917f002d00ce014815100ce0022016c019001205b40424029805202140168fbf035900b60148cbb002d00a6004805902ce05740b5814f029208842948523015e143428881b100c2106404285b50f9230942f2808f04f245fa004c019001201ac0198059005200b40d6815d18c607e40ff8703002900b6014802d0222005a019c00b0d2200b60058019001201ac0018f59009d00a600c800900d6000c00581cf0012006403580c88043075c7df810c801303440c380210012143c2459151060206bc04240098042000c02c800703f2002c00481948043082c0b480d1006605a423e802102a2082a010c021002a05a400581950126318a010c47d02d20cdc00581950b52318c0fc906d024e02140d4867b04b600d200cc021005a082c01b8029004200b41068999003205a201bc021005200b4105820d133200d6001816880630884013c01d004d00b60148031001600b40ea4031804200a401a8037007a00c400580a2806300c41b5865d0a1a002c0b2403d810a) (q (ReplayFast.packedGroup 4 0x262ee8008801b0024000801500ee0074003800d00fe023426e8001000e01fc0028077002612d4680810702fe0eba006c001002a01dc00e800d000201dc00980bf00d1003600c800d0002072c03b40198002005403b801d000201dc00980bf0031005603380090002001c0248077010a003c00a401781060022007c4dd0115001e0008007002e01da003c0b90006005c0378007001e195a00bc0071a15005659b80138002004c00d80428027058c00080770086138c00980411ad601cc01188371f7e00da009c009000201dc021816309c6000c02880111a060032001c003001100360d2809a80130024009800d0016010c1b688ab199a039a009c00d001200f2006c00d0012018c00986bb009604b400a40138012002c0218001007e01dc6ba806500b63efc029400d80160024021800d002600ac0b3806700c2027400b4019826a00fa00bc00100ee01e41108154802b452402d40138012002c02188a300ae018a006c0090016004c0068d750085004e0048815007a0192004c00b0002005c00980090002005c0888a7b00ed004e0098163002a009427185288027000400a80171c72004a00ac0af02c6006400f81c1002a3a2a00fc055229220da00cc1630032070402a812d013a02b40538d6508fa00842eb4019800200a406c40179eb2) (ReplayFast.packedGroup 2 0x580030002004c00380e680030004004801500ee001c0098005001a011c03e8115010e003c008400d8026005c000809f010a022426e8010800b005c00c8085000a022426e8017001a00540bc80131756006c0098177007d006e0008077022200460008077002212d200cc00100ee001c0098f450095)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37724 : (runProg 6 (evenMask 217) (s37724,get4 s37724 0) p37724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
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
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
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
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h77 h84 h91 h94 h99 h100 h104 h107 h110 h112 h116 h117 h127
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
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have u140 := (R Z3433 u208 208)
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
  have good : Claims4 f s37724 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4715 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),Z5406,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1790 u43 43),Z6188,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2950 121),(R Z7075 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z263,(R (R Z4861 u76 76) u112 112),Z263,Z263⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5609,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6452,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3352,(R (R Z7446 u28 28) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),Z5015,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5730,Z1235,Z1235⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6732 u77 77),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3666,(R (R Z7757 u28 28) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5290,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5956,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2671,(R Z6885 u77 77),Z2671,Z2671⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4776 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,Z5519,Z909,Z909⟩,⟨Z1885,(R Z6248 u77 77),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4890 u76 76) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),(R Z5635 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z6528 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,(R (R Z7529 u28 28) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z476,Z5044,Z476,Z476⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5768 u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2461,(R Z6762 u116 116),Z2461,Z2461⟩,⟨(R Z3995 u76 76),(R Z7797 u99 99),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5328 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1642,(R Z6004 u99 99),Z1642,Z1642⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6905,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4815 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),Z5560,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6316,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z3121 u116 116),Z7204,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4945 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5660 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u110 110),Z6592,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3472,Z7604,Z3472,Z3472⟩⟩,⟨⟨Z548,(R Z5223 u100 100),Z548,Z548⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z5819 u112 112) u117 117),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R Z2556 u117 117),Z6817,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4067⟩,⟨⟨Z777,(R Z5353 u100 100),Z777,Z777⟩,⟨(R u65 Z1692 65),Z6056,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2836 63),Z6943,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4834 u76 76) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5584,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z6394 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3303 126),(R Z7298 u77 77),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4984 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2254,(R Z6668 u116 116),Z2254,Z2254⟩,⟨Z3547,Z7699,Z3547,Z3547⟩⟩,⟨⟨Z621,(R Z5253 u100 100),Z621,Z621⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z5843 u112 112) u117 117),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2620,(R Z6854 u116 116),Z2620,Z2620⟩,Z4247⟩,⟨⟨(R u1 Z823 1),(R Z5378 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z6116,Z1744,Z1744⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z7020 u99 99) u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4663 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4738 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z894 84),(R Z5412 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z6200,Z1822,Z1822⟩,⟨(R u121 Z2954 121),Z7083,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z270,(R Z4865 u76 76),Z270,Z270⟩,⟨Z1105,(R Z5613 u117 117),Z1105,Z1105⟩,⟨Z2083,(R Z6468 u99 99),Z2083,Z2083⟩,⟨Z3359,Z7457,Z3359,Z3359⟩⟩,⟨⟨Z446,Z5030,Z446,Z446⟩,⟨(R u57 Z1245 57),(R Z5735 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6738 u28 28),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3757,(R (R Z7768 u28 28) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z707 7),(R Z5295 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5964,Z1606,Z1606⟩,⟨Z2678,Z6889,Z2678,Z2678⟩,Z4413⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4787 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z935 27),(R Z5527 u100 100),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1897,(R Z6264 u77 77),Z1897,Z1897⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7154 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4896 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5640,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R (R Z6544 u28 28) u99 99),Z2145,Z2145⟩,⟨Z3422,Z7587,Z3422,Z3422⟩⟩,⟨⟨Z486,Z5049,Z486,Z486⟩,⟨Z1317,(R Z5772 u112 112),Z1317,Z1317⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6783 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4010 u76 76),(R Z7802 u99 99),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R Z754 u77 77),Z5338,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1652,Z6020,Z1652,Z1652⟩,⟨(R u126 Z2815 126),(R Z6920 u77 77),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4820 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5566 u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1951 104),Z6340,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3195 126),Z7227,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z334,Z4950,Z334,Z334⟩,⟨Z1177,(R Z5666 u100 100),Z1177,Z1177⟩,⟨(R u107 Z2221 107),(R Z6604 u99 99),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3500,(R Z7628 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z555,(R Z5231 u117 117),Z555,Z555⟩,⟨(R u84 Z1435 84),Z5825,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6827 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4095 u112 112)⟩,⟨⟨Z787,(R Z5358 u100 100),Z787,Z787⟩,⟨(R u65 Z1704 65),Z6068,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2843 63),(R Z6972 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4631⟩⟩,⟨⟨⟨Z159,(R (R Z4839 u76 76) u100 100),Z159,Z159⟩,⟨Z1054,(R (R Z5591 u100 100) u112 112),Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z6408,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R (R Z7322 u28 28) u77 77),Z3318,Z3318⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4988,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1215 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2258,(R Z6704 u116 116),Z2258,Z2258⟩,⟨Z3632,(R Z7733 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z653,Z5260,Z653,Z653⟩,⟨(R u27 Z1554 27),(R (R Z5848 u112 112) u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2632,(R Z6861 u116 116),Z2632,Z2632⟩,Z4281⟩,⟨⟨(R u65 Z840 65),Z5391,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z6128,Z1757,Z1757⟩,⟨(R u104 Z2907 104),(R Z7043 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4746 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5510,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,(R Z6208 u99 99),Z1832,Z1832⟩,⟨(R u121 Z2958 121),(R Z7105 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z290,(R Z4878 u76 76),Z290,Z290⟩,⟨Z1118,Z5626,Z1118,Z1118⟩,⟨(R u57 Z2100 57),Z6492,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3376,(R (R Z7472 u99 99) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z456,Z5034,Z456,Z456⟩,⟨(R u121 Z1268 121),Z5744,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2409 63),(R Z6746 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3823,(R Z7779 u99 99),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z716 7),Z5301,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5980,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2689 u20 20),Z6893,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4427⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4792 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R Z5535 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1908,(R Z6284 u77 77),Z1908,Z1908⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7170 u116 116),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4925 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5645,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6560 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3428,(R Z7591 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z490 u76 76),Z5195,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1337 u94 94),(R Z5779 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6791 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4026 u76 76),(R (R Z7821 u99 99) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨Z768,Z5344,Z768,Z768⟩,⟨(R Z1656 u94 94),Z6032,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2825,(R (R Z6925 u77 77) u99 99),Z2825,Z2825⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4824 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5573 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1957,Z6354,Z1957,Z1957⟩,⟨(R u126 Z3204 126),(R Z7253 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4971,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,(R Z5670 u100 100),Z1197,Z1197⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6628,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3506,(R (R Z7650 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z564,Z5239,Z564,Z564⟩,⟨Z1461,Z5830,Z1461,Z1461⟩,⟨Z2605,(R (R Z6841 u28 28) u99 99),Z2605,Z2605⟩,(R Z4107 u117 117)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5363,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1723,Z6080,Z1723,Z1723⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6994 u28 28) u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4643⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4844 u76 76) u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5595 u100 100),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6420,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3322,(R Z7404 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z396 1),(R Z4996 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R Z5699 u100 100),Z1222,Z1222⟩,⟨Z2262,Z6713,Z2262,Z2262⟩,⟨Z3642,(R Z7740 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5270 u112 112),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u27 Z1564 27),Z5855,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2661 u116 116),(R (R Z6867 u99 99) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5397 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u100 100),Z6160,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u104 Z2920 104),(R (R Z7058 u28 28) u77 77),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4770 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),Z5515,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z6232,Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z7116 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4883 u76 76) u112 112),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1126 u94 94),Z5630,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),(R Z6508 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R Z7502 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z461,(R Z5039 u112 112),Z461,Z461⟩,⟨(R u121 Z1280 121),(R Z5761 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2423 u43 43),(R Z6754 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3868,(R Z7792 u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z723 7),(R Z5307 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R Z5992 u28 28),Z1638,Z1638⟩,⟨Z2738,Z6898,Z2738,Z2738⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4796 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z5545,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6300,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3116,(R Z7195 u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z322 71),Z4935,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5653 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z6568 u28 28),Z2171,Z2171⟩,⟨Z3446,(R Z7596 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z515 u43 43),(R Z5201 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u27 Z1353 27),(R Z5784 u117 117),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u121 Z2541 121),Z6810,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4041 u76 76),(R Z7838 u116 116),(R Z4041 u76 76),(R Z4041 u76 76)⟩⟩,⟨⟨Z773,(R Z5348 u117 117),Z773,Z773⟩,⟨(R u1 Z1666 1),Z6046,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2829,(R Z6936 u28 28),Z2829,Z2829⟩,Z4547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4830 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,Z5578,Z1027,Z1027⟩,⟨(R u104 Z1966 104),(R Z6364 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7276 u99 99) u116 116),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z362 71),Z4977,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R (R Z5683 u100 100) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R (R Z6646 u99 99) u116 116),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3522,Z7659,Z3522,Z3522⟩⟩,⟨⟨Z609,Z5244,Z609,Z609⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5838 u112 112),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2611,Z6848,Z2611,Z2611⟩,Z4199⟩,⟨⟨Z811,Z5371,Z811,Z811⟩,⟨Z1734,Z6104,Z1734,Z1734⟩,⟨(R Z2876 u127 127),Z7006,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4849 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5602,Z1077,Z1077⟩,⟨(R u104 Z2059 104),Z6440,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3326,(R Z7434 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z405 1),(R Z5000 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1226 84),(R Z5705 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,Z6717,Z2310,Z2310⟩,⟨Z3649,(R (R Z7750 u28 28) u99 99),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5286,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1581,(R Z5863 u117 117),Z1581,Z1581⟩,⟨(R Z2665 u99 99),Z6878,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4374 u100 100)⟩,⟨⟨Z864,(R Z5401 u112 112),Z864,Z864⟩,⟨Z1771,(R Z6172 u77 77),Z1771,Z1771⟩,⟨(R u57 Z2946 57),Z7071,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4723,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z5408 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1791 u43 43),Z6192,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2951 121),Z7078,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z267,(R Z4862 u76 76),Z267,Z267⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5610 u112 112),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6456 u28 28),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z3353,(R Z7447 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),(R Z5017 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5732 u112 112),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6733,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3668,(R Z7763 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5292 u112 112),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R Z1603 u127 127),Z5958,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2672,Z6886,Z2672,Z2672⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4777 u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R Z5522 u100 100),Z910,Z910⟩,⟨Z1893,(R Z6252 u77 77),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4891 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z5636 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6532,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,(R Z7568 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z483,Z5045,Z483,Z483⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5769 u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6764 u77 77),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z3997 u76 76),(R Z7799 u99 99),(R Z3997 u76 76),(R Z3997 u76 76)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5333 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z6008,Z1649,Z1649⟩,⟨(R u126 Z2809 126),Z6906,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4816 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),Z5561,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6320,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z3123 u116 116),(R Z7217 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4946,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5661 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u110 110),(R Z6596 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3488,(R Z7605 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z550,Z5227,Z550,Z550⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z5820 u112 112),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨Z2560,Z6818,Z2560,Z2560⟩,Z4071⟩,⟨⟨Z778,(R Z5355 u100 100),Z778,Z778⟩,⟨(R u65 Z1694 65),Z6058,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2839 63),(R Z6957 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4621 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4835 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R Z5587 u100 100),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z6396 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3305 126),(R Z7299 u77 77),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4985,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1210,(R (R Z5690 u100 100) u112 112),Z1210,Z1210⟩,⟨Z2255,Z6672,Z2255,Z2255⟩,⟨Z3548,(R Z7703 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z623,(R (R Z5254 u100 100) u117 117),Z623,Z623⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z5844 u112 112),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2623,Z6855,Z2623,Z2623⟩,Z4263⟩,⟨⟨(R u1 Z825 1),Z5379,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,Z6120,Z1746,Z1746⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7021 u99 99),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4665 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4739 u76 76) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,(R Z5413 u117 117),Z895,Z895⟩,⟨Z1826,Z6202,Z1826,Z1826⟩,⟨(R u121 Z2955 121),Z7084,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,(R Z4866 u76 76),Z287,Z287⟩,⟨Z1108,Z5614,Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R Z7459 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z450,Z5031,Z450,Z450⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5736 u112 112),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2347 u77 77),(R Z6741 u99 99),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3795,(R Z7769 u99 99),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z710 7),(R Z5296 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5968 u77 77),Z1614,Z1614⟩,⟨Z2680,Z6890,Z2680,Z2680⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4788 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R Z5528 u100 100) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,(R (R Z6268 u77 77) u99 99),Z1898,Z1898⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7156 u99 99) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4898 u76 76) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z5641,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z6548 u28 28),Z2151,Z2151⟩,⟨Z3424,(R Z7588 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z487 u76 76),(R Z5051 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,(R Z5775 u117 117),Z1322,Z1322⟩,⟨Z2507,Z6785,Z2507,Z2507⟩,⟨(R Z4018 u76 76),(R Z7806 u116 116),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨Z758,(R Z5340 u100 100),Z758,Z758⟩,⟨(R Z1653 u94 94),(R Z6024 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2816 126),(R (R Z6922 u28 28) u77 77),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4821 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5567 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1953 104),(R Z6344 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3197 126),Z7229,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4966,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5667 u100 100),Z1182,Z1182⟩,⟨(R u107 Z2222 107),Z6614,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3501,(R Z7633 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z557,Z5233,Z557,Z557⟩,⟨(R u84 Z1438 84),Z5826,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6831,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4098⟩,⟨⟨Z798,(R (R Z5359 u100 100) u117 117),Z798,Z798⟩,⟨(R Z1706 u99 99),Z6072,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2848,(R Z6980 u116 116),Z2848,Z2848⟩,Z4638⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4841 u76 76) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1060,(R Z5592 u100 100),Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R (R (R Z7355 u28 28) u77 77) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z387,Z4989,Z387,Z387⟩,⟨Z1217,(R Z5695 u100 100),Z1217,Z1217⟩,⟨Z2259,Z6708,Z2259,Z2259⟩,⟨Z3633,(R (R Z7734 u28 28) u99 99),Z3633,Z3633⟩⟩,⟨⟨Z654,(R Z5261 u112 112),Z654,Z654⟩,⟨(R u63 Z1557 63),(R Z5850 u112 112),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2652,Z6862,Z2652,Z2652⟩,Z4283⟩,⟨⟨(R u65 Z843 65),(R Z5393 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z6136,Z1758,Z1758⟩,⟨(R u104 Z2912 104),(R Z7046 u99 99),(R u104 Z2912 104),(R u104 Z2912 104)⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4747 u76 76) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z5511,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z6212,Z1833,Z1833⟩,⟨(R u121 Z2959 121),Z7107,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z291,(R (R Z4879 u76 76) u117 117),Z291,Z291⟩,⟨Z1121,Z5627,Z1121,Z1121⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6496 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3378,Z7487,Z3378,Z3378⟩⟩,⟨⟨Z457,(R Z5036 u112 112),Z457,Z457⟩,⟨(R u121 Z1270 121),Z5745,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2411 63),Z6749,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3824,(R (R Z7780 u99 99) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u7 Z719 7),(R Z5303 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5984,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2692 u20 20),(R Z6894 u99 99),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4431⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4793 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u91 91),(R Z5538 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1919 u69 69),(R (R Z6288 u77 77) u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7172 u116 116),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4930 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5647 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6562 u28 28) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3441,(R Z7593 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z491,(R Z5196 u100 100),Z491,Z491⟩,⟨(R Z1339 u94 94),Z5780,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2524 57),Z6794,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R Z4030 u76 76),(R Z7827 u99 99),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨Z769,(R Z5345 u112 112),Z769,Z769⟩,⟨(R Z1658 u94 94),Z6036,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2826,(R Z6926 u77 77),Z2826,Z2826⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4826 u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5574,Z1023,Z1023⟩,⟨Z1960,Z6356,Z1960,Z1960⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4972 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,(R (R Z5680 u100 100) u112 112),Z1198,Z1198⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6632 u99 99),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3517,Z7652,Z3517,Z3517⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5240 u112 112),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1464,(R Z5832 u117 117),Z1464,Z1464⟩,⟨(R Z2607 u116 116),(R Z6844 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4111⟩,⟨⟨(R Z808 u112 112),Z5365,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1724,Z6092,Z1724,Z1724⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6997 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5596 u100 100),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),(R Z6424 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R Z7413 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R Z4997 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R Z5700 u100 100),Z1223,Z1223⟩,⟨(R u107 Z2271 107),Z6714,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3644,(R (R Z7741 u28 28) u99 99),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5273 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5857 u117 117),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6868 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4305⟩,⟨⟨(R u65 Z854 65),(R Z5398 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),(R Z6162 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u104 Z2924 104),(R Z7059 u77 77),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4771 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),Z5516,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1874,(R Z6236 u77 77),Z1874,Z1874⟩,⟨(R u121 Z2963 121),Z7122,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4885 u76 76) u112 112) u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1127 u94 94),(R Z5632 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6512,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3386,(R Z7510 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z462,(R Z5040 u112 112),Z462,Z462⟩,⟨(R Z1282 u91 91),Z5762,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2438 107),Z6756,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z3895 u76 76),(R Z7794 u116 116),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5308 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,Z5996,Z1639,Z1639⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6899 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4797 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),(R Z5547 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6304,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z3118 u116 116),Z7198,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4939,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z5656 u100 100) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,Z6572,Z2177,Z2177⟩,⟨Z3449,(R Z7598 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u107 Z532 107),Z5202,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u27 Z1358 27),Z5786,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u121 Z2542 121),(R Z6811 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4042 u76 76),(R Z7849 u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨Z774,Z5349,Z774,Z774⟩,⟨(R u1 Z1672 1),Z6048,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2830 63),Z6937,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4831 u76 76) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z5579,Z1032,Z1032⟩,⟨Z1969,Z6368,Z1969,Z1969⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7288 u116 116),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4979 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1206,(R Z5685 u100 100),Z1206,Z1206⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z6648 u99 99) u116 116),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3524,(R Z7665 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z615,Z5245,Z615,Z615⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5839 u112 112) u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2612 u116 116),(R Z6849 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4221⟩,⟨⟨(R u1 Z814 1),Z5374,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z6108 u77 77),Z1735,Z1735⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7007 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4852 u76 76) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5604 u117 117),Z1079,Z1079⟩,⟨(R u104 Z2072 104),(R Z6444 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3327,(R Z7437 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),(R Z5005 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5710 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2313,Z6719,Z2313,Z2313⟩,⟨Z3651,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z689,Z5287,Z689,Z689⟩,⟨Z1582,(R Z5864 u117 117),Z1582,Z1582⟩,⟨Z2667,(R Z6879 u116 116),Z2667,Z2667⟩,Z4390⟩,⟨⟨Z869,Z5403,Z869,Z869⟩,⟨(R Z1787 u43 43),Z6176,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4735 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),Z5409,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,(R Z6194 u28 28),Z1820,Z1820⟩,⟨(R u121 Z2952 121),Z7079,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z268,(R Z4863 u76 76),Z268,Z268⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5611,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6460,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z3355,(R Z7449 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z436 u77 77),Z5018,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u57 Z1242 57),(R Z5733 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6735,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3670,(R (R Z7764 u28 28) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5293 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5960,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2674,Z6887,Z2674,Z2674⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4782 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R (R Z5525 u100 100) u112 112),Z915,Z915⟩,⟨Z1894,(R (R Z6256 u28 28) u77 77),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7149,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4892 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5638,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z6536 u28 28),Z2136,Z2136⟩,⟨Z3415,Z7569,Z3415,Z3415⟩⟩,⟨⟨Z484,(R Z5047 u117 117),Z484,Z484⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5770 u112 112) u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6780,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z3998 u76 76),(R Z7800 u99 99),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩,⟨⟨(R u71 Z749 71),Z5334,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,Z6014,Z1650,Z1650⟩,⟨(R u126 Z2812 126),(R Z6910 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4818 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),(R Z5562 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6324 u99 99),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7220 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4948 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5664 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2216 107),Z6600,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3489,(R Z7610 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z551,(R Z5228 u112 112),Z551,Z551⟩,⟨(R u84 Z1431 84),(R Z5821 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2576,Z6820,Z2576,Z2576⟩,Z4079⟩,⟨⟨Z779,(R (R Z5356 u100 100) u112 112),Z779,Z779⟩,⟨(R u65 Z1695 65),Z6060,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2840 63),(R Z6961 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4836 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z5588 u100 100),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z6400,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3315 u112 112) u127 127),(R (R Z7300 u77 77) u99 99),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4986,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,(R (R Z5691 u100 100) u112 112),Z1212,Z1212⟩,⟨Z2256,(R Z6694 u116 116),Z2256,Z2256⟩,⟨Z3550,(R Z7710 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z625,(R Z5255 u100 100),Z625,Z625⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z5845 u112 112),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2626,(R Z6856 u99 99),Z2626,Z2626⟩,(R Z4266 u100 100)⟩,⟨⟨(R u1 Z828 1),Z5380,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1755,Z6124,Z1755,Z1755⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7040,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4741 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5415,Z897,Z897⟩,⟨Z1827,Z6204,Z1827,Z1827⟩,⟨(R u121 Z2956 121),Z7089,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,(R (R Z4876 u76 76) u112 112),Z288,Z288⟩,⟨Z1112,Z5615,Z1112,Z1112⟩,⟨(R u57 Z2091 57),Z6484,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,(R Z7461 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z452,(R Z5032 u117 117),Z452,Z452⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5741,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2401,Z6742,Z2401,Z2401⟩,⟨Z3799,(R Z7774 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z713 7),(R Z5299 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5972,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2683,(R Z6891 u28 28),Z2683,Z2683⟩,(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4789 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z944 84),(R Z5529 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1899,(R Z6270 u77 77),Z1899,Z1899⟩,⟨Z3071,Z7159,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4899 u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5643 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6554 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3425,(R Z7589 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z488 u76 76),(R Z5052 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1328,Z5776,Z1328,Z1328⟩,⟨(R u57 Z2509 57),(R Z6786 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4022 u76 76) u112 112),(R Z7813 u116 116),(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨Z762,Z5341,Z762,Z762⟩,⟨(R Z1654 u94 94),Z6028,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2818 126),(R Z6923 u77 77),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4822 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5569 u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1954 104),Z6348,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3200 126),(R Z7248 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4967 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,(R (R Z5668 u100 100) u117 117),Z1184,Z1184⟩,⟨(R u107 Z2225 107),Z6620,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3503,(R Z7641 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z559,(R Z5235 u100 100),Z559,Z559⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5828 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6832 u99 99),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4099⟩,⟨⟨(R Z805 u76 76),(R Z5360 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1712,(R Z6074 u99 99),Z1712,Z1712⟩,⟨Z2857,(R Z6985 u99 99),Z2857,Z2857⟩,Z4641⟩⟩,⟨⟨⟨Z163,(R (R (R Z4842 u76 76) u100 100) u112 112),Z163,Z163⟩,⟨(R Z1070 u69 69),(R Z5593 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6412 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3320,(R (R Z7358 u28 28) u77 77),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z389 1),(R Z4994 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),(R Z5696 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2260,(R Z6710 u116 116),Z2260,Z2260⟩,⟨Z3635,(R Z7737 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z657,Z5266,Z657,Z657⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5853 u117 117),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2657,(R Z6863 u99 99),Z2657,Z2657⟩,(R Z4286 u112 112)⟩,⟨⟨(R u65 Z845 65),Z5394,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u100 100),Z6138,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2913,Z7049,Z2913,Z2913⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4748 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5513,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,Z6224,Z1834,Z1834⟩,⟨(R u121 Z2960 121),Z7109,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z292,(R Z4880 u76 76),Z292,Z292⟩,⟨(R Z1123 u94 94),(R Z5628 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z6500,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,(R Z7488 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z459,(R Z5037 u112 112),Z459,Z459⟩,⟨(R u121 Z1271 121),(R Z5748 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2415 63),Z6751,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3854,(R Z7781 u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z720 7),Z5304,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5988,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2731,Z6895,Z2731,Z2731⟩,Z4439⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4794 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),Z5540,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6292 u77 77),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7191,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z320 71),Z4932,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5648 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6564 u28 28) u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z492 u76 76),Z5198,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1340 u94 94),Z5781,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 Z2525 57),Z6795,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R Z4031 u76 76),(R (R Z7828 u99 99) u116 116),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩,⟨⟨Z770,Z5346,Z770,Z770⟩,⟨Z1659,(R Z6040 u77 77),Z1659,Z1659⟩,⟨(R u63 Z2827 63),(R Z6929 u77 77),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4827 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,Z5575,Z1024,Z1024⟩,⟨(R u104 Z1962 104),Z6358,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z3231 63),(R Z7265 u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4975 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,(R Z5681 u100 100),Z1202,Z1202⟩,⟨(R u107 Z2238 107),(R Z6638 u99 99),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3519,Z7654,Z3519,Z3519⟩⟩,⟨⟨Z605,Z5241,Z605,Z605⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5833 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2608 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4115⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5366 u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1726,(R Z6096 u116 116),Z1726,Z1726⟩,⟨(R Z2874 u117 117),(R (R Z6999 u28 28) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4846 u76 76) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5598,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),Z6428,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3324,(R Z7416 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4998 u100 100) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1224,(R (R Z5702 u100 100) u117 117),Z1224,Z1224⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6715 u77 77),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3645,(R Z7744 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5275,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z5858 u117 117),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6870,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4307⟩,⟨⟨(R u65 Z856 65),(R (R Z5399 u112 112) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,(R Z6164 u116 116),Z1763,Z1763⟩,⟨(R Z2926 u116 116),(R Z7060 u77 77),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4772 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R Z5517 u117 117),Z907,Z907⟩,⟨Z1876,(R Z6240 u77 77),Z1876,Z1876⟩,⟨(R u121 Z2964 121),(R Z7126 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4886 u76 76) u112 112),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1128 u94 94),(R Z5633 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6520,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3388,(R Z7520 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z472,Z5042,Z472,Z472⟩,⟨Z1288,(R Z5764 u117 117),Z1288,Z1288⟩,⟨(R u107 Z2440 107),(R Z6757 u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3955,Z7795,Z3955,Z3955⟩⟩,⟨⟨(R u71 Z736 71),Z5310,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z6000,Z1640,Z1640⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6900,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4457⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4813 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),Z5549,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z6308,Z1924,Z1924⟩,⟨(R Z3119 u116 116),(R Z7200 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4940 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5658 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2183 u110 110),(R Z6576 u99 99),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3469,Z7602,Z3469,Z3469⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5206,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z5817 u112 112),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u121 Z2547 121),Z6814,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4055,(R Z7851 u116 116),Z4055,Z4055⟩⟩,⟨⟨Z775,Z5350,Z775,Z775⟩,⟨(R u1 Z1677 1),Z6052,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2831,Z6938,Z2831,Z2831⟩,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5581 u117 117),Z1038,Z1038⟩,⟨(R Z1975 u110 110),Z6380,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7292 u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4981,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1207 u20 20),(R (R Z5687 u100 100) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2242,(R Z6652 u99 99),Z2242,Z2242⟩,⟨Z3545,(R Z7693 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z618,(R Z5250 u100 100),Z618,Z618⟩,⟨Z1484,(R Z5840 u112 112),Z1484,Z1484⟩,⟨Z2613,Z6852,Z2613,Z2613⟩,(R Z4239 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5375 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z6112,Z1736,Z1736⟩,⟨Z2878,(R Z7009 u99 99),Z2878,Z2878⟩,(R (R Z4658 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4857 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5605,Z1082,Z1082⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z6448,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z3328,(R Z7444 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),Z5010,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,Z5715,Z1228,Z1228⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6720,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3661,(R (R Z7753 u28 28) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R Z5288 u117 117),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨(R Z1600 u91 91),Z5866,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2668,(R Z6883 u116 116),Z2668,Z2668⟩,Z4391⟩,⟨⟨Z881,(R Z5404 u117 117),Z881,Z881⟩,⟨Z1788,Z6180,Z1788,Z1788⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z7073,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,(R Z4711 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4737 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),Z5410,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,(R Z6196 u28 28),Z1821,Z1821⟩,⟨(R u121 Z2953 121),(R Z7080 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z269,(R (R Z4864 u76 76) u117 117),Z269,Z269⟩,⟨Z1103,Z5612,Z1103,Z1103⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z6464,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨Z3357,(R (R Z7451 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨(R u57 Z1244 57),(R (R Z5734 u112 112) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6737,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3756,(R Z7765 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z705,(R (R Z5294 u112 112) u117 117),Z705,Z705⟩,⟨(R (R Z1605 u91 91) u127 127),Z5962,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2677,Z6888,Z2677,Z2677⟩,Z4411⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4786 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5526 u100 100),Z917,Z917⟩,⟨Z1895,(R Z6260 u77 77),Z1895,Z1895⟩,⟨(R u121 Z3046 121),(R Z7150 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4895 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z5639 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2140,(R (R Z6542 u28 28) u99 99),Z2140,Z2140⟩,⟨Z3420,(R Z7578 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z485,Z5048,Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5771 u112 112),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6782,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4002 u76 76) u100 100),(R (R Z7801 u99 99) u116 116),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5336 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1651,Z6016,Z1651,Z1651⟩,⟨(R u126 Z2813 126),(R Z6915 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4819 u76 76) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),Z5564,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6328,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7225 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5665 u100 100) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2219 107),(R Z6602 u99 99),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3498,(R (R Z7616 u99 99) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z553,Z5230,Z553,Z553⟩,⟨Z1433,(R Z5824 u117 117),Z1433,Z1433⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6822 u99 99),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4091⟩,⟨⟨Z780,(R Z5357 u100 100),Z780,Z780⟩,⟨(R u65 Z1703 65),(R Z6064 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2842 63),(R Z6964 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4630⟩⟩,⟨⟨⟨Z141,(R (R Z4838 u76 76) u100 100),Z141,Z141⟩,⟨Z1051,(R Z5590 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z6404,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,(R Z7304 u77 77),Z3317,Z3317⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4987 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1213 84),(R Z5693 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2257,Z6700,Z2257,Z2257⟩,⟨Z3613,(R (R Z7716 u99 99) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z652,(R Z5256 u100 100),Z652,Z652⟩,⟨Z1553,(R (R Z5847 u112 112) u117 117),Z1553,Z1553⟩,⟨Z2629,Z6859,Z2629,Z2629⟩,Z4271⟩,⟨⟨(R u1 Z830 1),(R Z5390 u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1756,Z6126,Z1756,Z1756⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7042,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4745 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R Z5509 u100 100),Z899,Z899⟩,⟨Z1828,(R Z6206 u99 99),Z1828,Z1828⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,(R Z4877 u76 76),Z289,Z289⟩,⟨Z1114,(R Z5625 u112 112),Z1114,Z1114⟩,⟨(R u57 Z2093 57),(R Z6488 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3375,(R Z7466 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z453,Z5033,Z453,Z453⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5743 u117 117),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u63 Z2404 63),Z6744,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3800,Z7775,Z3800,Z3800⟩⟩,⟨⟨(R u7 Z714 7),Z5300,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5976,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2688 u20 20),Z6892,(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4791 u76 76),Z35,Z35⟩,⟨(R u84 Z947 84),(R Z5530 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,(R Z6272 u77 77),Z1902,Z1902⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z7161 u116 116),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4901 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5644,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6556 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3427,(R (R Z7590 u28 28) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R Z489 u76 76),Z5054,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1336 u94 94),Z5777,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2512 57),Z6789,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4023 u76 76) u112 112),(R Z7817 u116 116),(R (R Z4023 u76 76) u112 112),(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨Z764,Z5342,Z764,Z764⟩,⟨(R Z1655 u94 94),Z6030,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2821 u117 117),(R Z6924 u77 77),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4823 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5570 u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1956,Z6352,Z1956,Z1956⟩,⟨(R u126 Z3201 126),(R (R Z7250 u28 28) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4968,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R Z5669 u100 100),Z1196,Z1196⟩,⟨(R u107 Z2234 107),(R Z6624 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3505,(R Z7648 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z561,Z5237,Z561,Z561⟩,⟨Z1447,Z5829,Z1447,Z1447⟩,⟨Z2596,(R Z6839 u28 28),Z2596,Z2596⟩,Z4102⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5361 u100 100),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1713,(R Z6076 u99 99),Z1713,Z1713⟩,⟨Z2858,(R Z6990 u116 116),Z2858,Z2858⟩,Z4642⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4843 u76 76) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5594 u100 100) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6416,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3321,(R Z7401 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4995 u100 100) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R (R Z5698 u100 100) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2261,(R Z6712 u116 116),Z2261,Z2261⟩,⟨Z3641,(R (R Z7739 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z663,Z5269,Z663,Z663⟩,⟨(R u63 Z1562 63),Z5854,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6865 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4291⟩,⟨⟨(R u65 Z847 65),Z5395,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u100 100),Z6156,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u104 Z2914 104),(R Z7051 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4749 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5514 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1838,(R Z6228 u116 116),Z1838,Z1838⟩,⟨(R u121 Z2961 121),Z7112,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z293,(R Z4881 u76 76),Z293,Z293⟩,⟨(R Z1124 u94 94),Z5629,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),Z6504,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,(R Z7491 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z460,(R (R Z5038 u112 112) u117 117),Z460,Z460⟩,⟨(R u121 Z1279 121),Z5750,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2417 63),Z6753,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3866,(R Z7785 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z722 7),Z5305,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5990 u28 28),Z1637,Z1637⟩,⟨Z2735,Z6897,Z2735,Z2735⟩,(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4795 u76 76) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),(R Z5544 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6296,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z3107,(R Z7192 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z321 71),Z4934,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5650,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,(R Z6566 u28 28),Z2164,Z2164⟩,⟨Z3445,(R (R Z7595 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z493,Z5200,Z493,Z493⟩,⟨(R u27 Z1352 27),(R Z5783 u117 117),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4038 u76 76),(R (R Z7832 u99 99) u116 116),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨Z771,Z5347,Z771,Z771⟩,⟨(R u1 Z1663 1),Z6044,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2828,(R Z6931 u77 77),Z2828,Z2828⟩,Z4543⟩⟩,⟨⟨⟨Z88,(R Z4828 u76 76),Z88,Z88⟩,⟨Z1025,(R Z5577 u117 117),Z1025,Z1025⟩,⟨(R u104 Z1963 104),Z6360,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7270 u116 116),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z361 71),Z4976,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R Z5682 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6644 u99 99),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3521,(R Z7658 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z606,(R Z5243 u117 117),Z606,Z606⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5835,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2610 u116 116),(R Z6847 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4197⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5369 u117 117),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1729,Z6100,Z1729,Z1729⟩,⟨(R (R Z2875 u117 117) u127 127),Z7003,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4847 u76 76) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5600,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6436,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,Z7425,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z404 1),(R Z4999 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1225 84),(R (R Z5703 u100 100) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2295,Z6716,Z2295,Z2295⟩,⟨Z3647,(R (R Z7746 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5285 u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z5860,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6872 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4371⟩,⟨⟨Z859,(R Z5400 u112 112),Z859,Z859⟩,⟨(R Z1764 u100 100),Z6168,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2945 57),(R (R Z7061 u77 77) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4774 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z5518,Z908,Z908⟩,⟨Z1879,(R Z6244 u77 77),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4887 u76 76) u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1129,(R (R Z5634 u112 112) u117 117),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6524,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3390,(R Z7522 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z473,(R Z5043 u117 117),Z473,Z473⟩,⟨Z1296,Z5766,Z1296,Z1296⟩,⟨(R (R Z2451 u112 112) u127 127),Z6760,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨(R Z3974 u76 76),(R Z7796 u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u71 Z739 71),Z5327,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1641,(R Z6002 u99 99),Z1641,Z1641⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6903,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4459⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4814 u76 76) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),(R Z5559 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,(R Z6312 u28 28),Z1931,Z1931⟩,⟨Z3120,Z7203,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z329 71),Z4944,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z5659 u100 100) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2185 u110 110),Z6580,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3471,(R Z7603 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z547,Z5222,Z547,Z547⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z5818 u112 112),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u121 Z2548 121),(R Z6816 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4059⟩,⟨⟨Z776,(R Z5352 u100 100),Z776,Z776⟩,⟨(R u1 Z1678 1),Z6054,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2833 63),(R Z6939 u99 99),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4833 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5582 u117 117),Z1044,Z1044⟩,⟨Z1977,Z6392,Z1977,Z1977⟩,⟨(R u126 Z3301 126),(R (R Z7297 u28 28) u77 77),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4983,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1208 u20 20),(R (R Z5688 u100 100) u112 112),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2253,Z6664,Z2253,Z2253⟩,⟨Z3546,(R (R Z7695 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z620,(R (R Z5251 u100 100) u112 112),Z620,Z620⟩,⟨(R Z1495 u94 94),(R Z5841 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2619,Z6853,Z2619,Z2619⟩,Z4246⟩,⟨⟨(R u1 Z819 1),Z5376,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1743,Z6114,Z1743,Z1743⟩,⟨Z2885,(R Z7016 u99 99),Z2885,Z2885⟩,(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4860 u76 76),Z247,Z247⟩,⟨Z1088,Z5606,Z1088,Z1088⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z6450,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z3351,(R Z7445 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R Z5014 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,(R Z5725 u112 112),Z1232,Z1232⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6724 u99 99),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3663,(R Z7755 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z5289,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5869 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2669,Z6884,Z2669,Z2669⟩,Z4399⟩,⟨⟨Z882,Z5405,Z882,Z882⟩,⟨(R Z1789 u43 43),Z6184,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2949 121),Z7074,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4713 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37724 ok37724)
