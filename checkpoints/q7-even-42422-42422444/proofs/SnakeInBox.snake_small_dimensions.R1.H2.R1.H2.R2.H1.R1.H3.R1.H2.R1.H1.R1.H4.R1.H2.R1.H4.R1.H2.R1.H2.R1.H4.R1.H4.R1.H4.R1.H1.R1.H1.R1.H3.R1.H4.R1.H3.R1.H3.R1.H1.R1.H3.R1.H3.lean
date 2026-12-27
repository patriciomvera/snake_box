import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s22823 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1026915279751823404) (lf 1138821) (lf 1138821)) (node (lf 132504104607889) (lf 8486529200181396406336) (lf 132504104607889) (lf 132504104607889)) (node (lf 1062977070778040516) (lf 1044939577892519968) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 123156845821996)) (node (node (lf 7748434236364146507923) (lf 9150404814656219037748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144030826654) (lf 1117010363788755030) (lf 864796144030826654) (lf 864796144030826654)) (lf 141303419363537) (lf 702645111867277336)) (node (node (lf 12819112095) (lf 100062672142390) (lf 12819112095) (lf 12819112095)) (node (lf 8560226109437932765320) (lf 16846225544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17249018097) (lf 83571340296216)) (node (node (lf 11208532105) (lf 105561572507706) (lf 11208532105) (lf 11208532105)) (node (lf 1761433) (lf 792710509358350348) (lf 1761433) (lf 1761433)) (lf 3457381) (lf 8412616103305648078876))) (node (node (node (lf 13221601413) (lf 8265042159511796252716) (lf 13221601413) (lf 13221601413)) (node (lf 1387137825643986964) (lf 963880279876485192) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 9076870068535266394310) (lf 100064886734902)) (node (node (lf 118209782145171) (lf 864790091615698996) (lf 118209782145171) (lf 118209782145171)) (node (lf 17248559281) (lf 1117024657037197402) (lf 17248559281) (lf 17248559281)) (lf 679987) (lf 8412535036313332006936)) (node (node (lf 106113677893785) (lf 8486403093894271664182) (lf 106113677893785) (lf 106113677893785)) (node (lf 129755929673868) (lf 138000521674800) (lf 129755929673868) (lf 129755929673868)) (lf 3162395) (lf 774704906270769180)) (node (node (lf 58827831877675) (lf 126450683035706) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232909905995) (lf 15570878600) (lf 52232909905995) (lf 52232909905995)) (lf 3391859) (lf 1080949679992815644))) (node (node (node (lf 11610988677) (lf 94565114265644) (lf 11610988677) (lf 11610988677)) (node (lf 1581239) (lf 1026930674659786824) (lf 1581239) (lf 1581239)) (lf 16712081641) (lf 1026926277485690944)) (node (node (lf 10268876937) (lf 9150548929844295155764) (lf 10268876937) (lf 10268876937)) (node (lf 13490495683) (lf 1035953265735155812) (lf 13490495683) (lf 13490495683)) (lf 8121147479) (lf 8265006119719660945432)) (node (node (lf 12013854883) (lf 1116992771199811638) (lf 12013854883) (lf 12013854883)) (node (lf 15101206729) (lf 1130514567882424352) (lf 15101206729) (lf 15101206729)) (lf 3522869) (lf 7896026204447548293148)) (node (node (lf 6936768500368374268044) (lf 126452293746746) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123160269275294) (lf 7010483400919983849484) (lf 123160269275294) (lf 123160269275294)) (lf 3441023) (lf 1035913684658733084))) (node (node (node (lf 11879456909) (lf 9150620983040286703660) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814563866) (lf 8412724221582542372950) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 62129856929895) (lf 15033417824)) (node (node (lf 1946378261) (lf 1026919679543509044) (lf 1946378261) (lf 1946378261)) (node (lf 1035945575865450695) (lf 131949851967594) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 25233924214) (lf 1116976278525394968)) (node (node (lf 15369412773) (lf 1035927978309894198) (lf 15369412773) (lf 15369412773)) (node (lf 14094467220) (lf 1130534359763107882) (lf 14094467220) (lf 14094467220)) (lf 3547567) (lf 85769020981276)) (node (node (lf 1450033) (lf 8412679173491640680512) (lf 1450033) (lf 1450033)) (node (lf 7181492323) (lf 792727002972291114) (lf 7181492323) (lf 7181492323)) (lf 105563585773596) (lf 9150395803058917769260)))) (node (node (node (node (lf 1204363) (lf 1116987273641410604) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 1026926276613275712) (lf 3959857203) (lf 3959857203)) (node (lf 1062977070777794724) (lf 127556100866110) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 1116987274916986924)) (node (node (lf 10268876947) (lf 963869282075623476) (lf 10268876947) (lf 10268876947)) (node (lf 175926223028272) (lf 1117015860944044122) (lf 175926223028272) (lf 175926223028272)) (lf 141303419314385) (lf 774702704831594520)) (node (node (lf 14966579355) (lf 864791190053584950) (lf 14966579355) (lf 14966579355)) (node (lf 14027415749) (lf 1130493675819008012) (lf 14027415749) (lf 14027415749)) (lf 17248952513) (lf 6641602571436743295004)) (node (node (lf 1368201) (lf 1026930672914726970) (lf 1368201) (lf 1368201)) (node (lf 2040033) (lf 91270203637792) (lf 2040033) (lf 2040033)) (lf 3359083) (lf 900805695837372444))) (node (node (node (lf 7231862348606289805445) (lf 8855337969871575646252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12685058197) (lf 1080973869248626760) (lf 12685058197) (lf 12685058197)) (lf 9076870068535266164902) (lf 100064887128118)) (node (node (lf 963870386017198226) (lf 900818887560986676) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 13356277955) (lf 1026943867457142880) (lf 13356277955) (lf 13356277955)) (lf 2023635) (lf 9150404799263056248856)) (node (node (lf 123708011454621) (lf 963870381855916086) (lf 123708011454621) (lf 123708011454621)) (node (lf 14966989007) (lf 138003608682590) (lf 14966989007) (lf 14966989007)) (lf 3195179) (lf 7379508363183486566428)) (node (node (lf 95669055742090) (lf 8456454202) (lf 95669055742090) (lf 95669055742090)) (node (lf 745501) (lf 130857454076014) (lf 745501) (lf 745501)) (lf 3408249) (lf 8486511165991677591580))) (node (node (node (lf 1302673) (lf 8412724198492798189612) (lf 1302673) (lf 1302673)) (node (lf 2039991) (lf 1080973869248757832) (lf 2039991) (lf 2039991)) (lf 61030076604459) (lf 117661166649416)) (node (node (lf 1269787) (lf 1035926877187555380) (lf 1269787) (lf 1269787)) (node (lf 1646789) (lf 1080989262411546724) (lf 1646789) (lf 1646789)) (lf 8523800631) (lf 864774699795087384)) (node (node (lf 8338730055520019054755) (lf 1008906379203444790) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16174948497) (lf 1130500274499485732) (lf 16174948497) (lf 16174948497)) (lf 3506487) (lf 8486322014807327686684)) (node (node (lf 8707709974640019669132) (lf 1117024657037197370) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510338081) (lf 765694409957523476) (lf 6510338081) (lf 6510338081)) (lf 774702708119928856) (lf 9150666010240467468316))) (node (node (node (lf 14026940553) (lf 9150666019036560490540) (lf 14026940553) (lf 14026940553)) (node (lf 12685058221) (lf 9150593984532266614870) (lf 12685058221) (lf 12685058221)) (lf 132507192058031) (lf 136348770959466)) (node (node (lf 88521223397517) (lf 1116991671688314932) (lf 88521223397517) (lf 88521223397517)) (node (lf 13490512069) (lf 16845553800) (lf 13490512069) (lf 13490512069)) (lf 2105595) (lf 1008889886529028120)) (node (node (lf 125905692565637) (lf 9150666024534118629430) (lf 125905692565637) (lf 125905692565637)) (node (lf 188024407908434) (lf 1130534360165761072) (lf 188024407908434) (lf 188024407908434)) (lf 3244363) (lf 7379562406379015110684)) (node (node (lf 11879702701) (lf 963875881829974080) (lf 11879702701) (lf 11879702701)) (node (lf 15504007363) (lf 15570878614) (lf 15504007363) (lf 15504007363)) (lf 10469851164) (lf 7379517379178834346028)))) (node (node (node (node (lf 1597587) (lf 864785692495446060) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 1035933475868033088) (lf 12148170899) (lf 12148170899)) (node (lf 128108608643271) (lf 1044949475510583358) (lf 128108608643271) (lf 128108608643271)) (lf 98965375369268)) (node (node (lf 10537345173) (lf 1035926877187293236) (lf 10537345173) (lf 10537345173)) (node (lf 12953575601) (lf 1117018059967332442) (lf 12953575601) (lf 12953575601)) (lf 9445818464107210014896) (lf 774702707247513624)) (node (node (lf 8191210140627843104918) (lf 864791191127326774) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15906463885) (lf 1130514566540247052) (lf 15906463885) (lf 15906463885)) (lf 3318163) (lf 7379472334386467536924)) (node (node (lf 1351817) (lf 1117002666804314170) (lf 1351817) (lf 1351817)) (node (lf 2039961) (lf 936838891574001700) (lf 2039961) (lf 2039961)) (lf 3285391) (lf 8486466129995403804700))) (node (node (node (lf 1269899) (lf 8265105209906579554348) (lf 1269899) (lf 1269899)) (node (lf 1396180759832092722) (lf 8486511190180933402696) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 128108608659657) (lf 737338)) (node (node (lf 153933775577108) (lf 8855337974269622157364) (lf 153933775577108) (lf 153933775577108)) (node (lf 13624729795) (lf 8855473106447699329120) (lf 13624729795) (lf 13624729795)) (lf 2056371) (lf 83568923983896)) (node (node (lf 8265006124671624773784) (lf 963870382929657910) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16040714443) (lf 1130493676758532122) (lf 16040714443) (lf 16040714443)) (lf 3457325) (lf 8412526031313100505116)) (node (node (lf 26941055131685) (lf 1035953265466703930) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (lf 3506553) (lf 1008892086894460956))) (node (node (node (lf 1433739) (lf 9150593961442522431532) (lf 1433739) (lf 1433739)) (node (lf 1581209) (lf 1080973870188331080) (lf 1581209) (lf 1581209)) (lf 1630361895557480490) (lf 1035945571368353878)) (node (node (lf 86871888846986) (lf 8412724202890844700724) (lf 86871888846986) (lf 86871888846986)) (node (lf 1613957) (lf 1080989263351119972) (lf 1613957) (lf 1613957)) (lf 16712130791) (lf 900803496814116888)) (node (node (lf 12148056227) (lf 8486529194683838267446) (lf 12148056227) (lf 12148056227)) (node (lf 6107619411) (lf 138000521805872) (lf 6107619411) (lf 6107619411)) (lf 3440955) (lf 819740902544556060)) (node (node (lf 12819243183) (lf 8265042170506912530496) (lf 12819243183) (lf 12819243183)) (node (lf 123710025113761) (lf 6493947549655459119124) (lf 123710025113761) (lf 123710025113761)) (lf 109961363914776) (lf 810742494819418156))) (node (node (node (lf 10134659219) (lf 7379517383576880857140) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 9150611998930776129622) (lf 1564735) (lf 1564735)) (lf 131407076245678) (lf 6641530511643681980440)) (node (node (lf 103914386137229) (lf 1116991672091082804) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490512009) (lf 16845684872) (lf 13490512009) (lf 13490512009)) (lf 2105533) (lf 8855464059666025971736)) (node (node (lf 15503515811) (lf 963875879145439290) (lf 15503515811) (lf 15503515811)) (node (lf 14967038103) (lf 1130525565817438282) (lf 14967038103) (lf 14967038103)) (lf 3490135) (lf 8412580074508629049372)) (node (node (lf 132504104607919) (lf 1080969471202115648) (lf 132504104607919) (lf 132504104607919)) (node (lf 55531981545509) (lf 6493974574551758274586) (lf 55531981545509) (lf 55531981545509)) (lf 85771236130844) (lf 8486322023603420708908)))) (node (node (node (node (lf 10000343173) (lf 8855301941074556616748) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 9150666030031676768320) (lf 1482805) (lf 1482805)) (node (lf 131407277777063) (lf 1044957173300052048) (lf 131407277777063) (lf 131407277777063)) (lf 12080463924)) (node (node (lf 12147990677) (lf 7896071253637961613364) (lf 12147990677) (lf 12147990677)) (node (lf 12953559217) (lf 126452293746778) (lf 12953559217) (lf 12953559217)) (lf 9445818463007429755056) (lf 7379517368183718068248)) (node (node (lf 53330676293661) (lf 7896107283534492270646) (lf 53330676293661) (lf 53330676293661)) (node (lf 15906414733) (lf 137999045279770) (lf 15906414733) (lf 15906414733)) (lf 3547567) (lf 8486276978811053899804)) (node (node (lf 1908913) (lf 1035945568885194810) (lf 1908913) (lf 1908913)) (node (lf 6376087627) (lf 1071950178930245674) (lf 6376087627) (lf 6376087627)) (lf 3457393) (lf 963856090620674076))) (node (node (node (lf 95118293082253) (lf 9150548925446248644652) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819292311) (lf 1008916276150272072) (lf 12819292311) (lf 12819292311)) (lf 136905372803301) (lf 136348770959418)) (node (node (lf 88520954929301) (lf 8265105214304626065460) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235375299) (lf 123153758896224) (lf 15235375299) (lf 15235375299)) (lf 1126035161941164210) (lf 1116976278525132824)) (node (node (lf 11476967587) (lf 1026920777310224438) (lf 11476967587) (lf 11476967587)) (node (lf 1712209) (lf 1130507970409906202) (lf 1712209) (lf 1712209)) (lf 3375413) (lf 810733703289798684)) (node (node (lf 1351106279510458404) (lf 125352782102586) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1576329145255452762) (lf 6272586616372495335436) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3416479) (lf 1026906485403975708))) (node (node (node (lf 1695919) (lf 9150611975841031946284) (lf 1695919) (lf 1695919)) (node (lf 34638576115755) (lf 1035945568885227606) (lf 34638576115755) (lf 34638576115755)) (lf 1941733) (lf 136348770959450)) (node (node (lf 18143888236565) (lf 1008905281033994292) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023109831) (lf 126452293779558) (lf 127008023109831) (lf 127008023109831)) (lf 1117028512710705334) (lf 1008889885857890328)) (node (node (lf 12148121765) (lf 1026920779055136822) (lf 12148121765) (lf 12148121765)) (node (lf 14430134467) (lf 138003608813662) (lf 14430134467) (lf 14430134467)) (lf 3408193) (lf 85767947239452)) (node (node (lf 16040452267) (lf 9150485886046581620800) (lf 16040452267) (lf 16040452267)) (node (lf 1153045214564843680) (lf 7010555462912068419604) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 774704907143184412) (lf 810742496966901804))) (node (node (node (lf 10403111059) (lf 8412535051706494795828) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 9150621006130030886998) (lf 69823216705591) (lf 69823216705591)) (lf 202317723713584) (lf 702645110793535512)) (node (node (lf 846763051944411276) (lf 100061598400566) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128106595131529) (lf 16845947016) (lf 128106595131529) (lf 128106595131529)) (lf 1720444884563640414) (lf 9150620972045170425880)) (node (node (lf 127005875298467) (lf 1035933474257109050) (lf 127005875298467) (lf 127005875298467)) (node (lf 9076798001593970114710) (lf 1130534363252768862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795) (lf 9150449837458353291292)) (node (node (lf 106114751766673) (lf 8486511185782886891584) (lf 106114751766673) (lf 106114751766673)) (node (lf 1603336999258325028) (lf 6494019610548032061466) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 11543199788) (lf 864785690750566444))))) (node (node (node (node (node (lf 1204357) (lf 1035922479140782124) (lf 1204357) (lf 1204357)) (node (lf 8855301943827497320592) (lf 1026926275271098432) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1062977070778040484) (lf 127556637687840) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 1008900883859898412)) (node (node (lf 1220629) (lf 819754096684089396) (lf 1220629) (lf 1220629)) (node (lf 105015575691422) (lf 1026943867054456922) (lf 105015575691422) (lf 105015575691422)) (lf 132507191877809) (lf 9150287705672744402968)) (node (node (lf 14966595743) (lf 1080963973643714614) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 138004682309742) (lf 1663051) (lf 1663051)) (lf 17249018081) (lf 9150666008041444212760)) (node (node (lf 15637733541) (lf 963880277192015930) (lf 15637733541) (lf 15637733541)) (node (lf 15101255881) (lf 93468555804714) (lf 15101255881) (lf 15101255881)) (lf 3539301) (lf 900805694495195164))) (node (node (node (lf 11074183301) (lf 8412616112101741101100) (lf 11074183301) (lf 11074183301)) (node (lf 169328347742228) (lf 1008916274136957000) (lf 169328347742228) (lf 169328347742228)) (lf 9076870068535266394278) (lf 109963377180726)) (node (node (lf 118209782210711) (lf 8855301945472603127860) (lf 118209782210711) (lf 118209782210711)) (node (lf 17248559265) (lf 131949851967578) (lf 17248559265) (lf 17248559265)) (lf 1666396739890462770) (lf 8486322012608304431128)) (node (node (lf 123705863938201) (lf 8855337975369133785142) (lf 123705863938201) (lf 123705863938201)) (node (lf 129756332327052) (lf 138001461198910) (lf 129756332327052) (lf 129756332327052)) (lf 3277083) (lf 6715425576528734748700)) (node (node (lf 163831125213227) (lf 7114276922) (lf 163831125213227) (lf 163831125213227)) (node (lf 52232909905947) (lf 130855172374638) (lf 52232909905947) (lf 52232909905947)) (lf 3539315) (lf 1116978477548650524))) (node (node (node (lf 11611119757) (lf 1080958476085837868) (lf 11611119757) (lf 11611119757)) (node (lf 12953510041) (lf 1035937872572366920) (lf 12953510041) (lf 12953510041)) (lf 16175145161) (lf 126456722931776)) (node (node (lf 1253525) (lf 963869284760207412) (lf 1253525) (lf 1253525)) (node (lf 1614019) (lf 8855473108646722584676) (lf 1614019) (lf 1614019)) (lf 8121147447) (lf 8412580072309605793816)) (node (node (lf 15235080355) (lf 100064014581814) (lf 15235080355) (lf 15235080355)) (node (lf 16174948553) (lf 138004279853088) (lf 16174948553) (lf 16174948553)) (lf 3359031) (lf 819740900128636956)) (node (node (lf 8707709976289488486564) (lf 131948912394298) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609909481630) (lf 7010555458514021908492) (lf 122609909481630) (lf 122609909481630)) (lf 3473791) (lf 1080949679992946716))) (node (node (node (lf 14026940557) (lf 1035922480751755308) (lf 14026940557) (lf 14026940557)) (node (lf 1414162721943142426) (lf 8486511197877514797142) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 69826572574827) (lf 131956697071716)) (node (node (lf 18143888187405) (lf 8855473082258443518004) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575865442498) (lf 136347898544234) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 3080313) (lf 83571340165144)) (node (node (lf 15369281669) (lf 1080963973644107830) (lf 15369281669) (lf 15369281669)) (node (lf 1761367) (lf 1130514568956166192) (lf 1761367) (lf 1761367)) (lf 3227973) (lf 1080949679992553500)) (node (node (lf 62126769446957) (lf 8486466149786613104704) (lf 62126769446957) (lf 62126769446957)) (node (lf 15504023779) (lf 909820593284137002) (lf 15504023779) (lf 15504023779)) (lf 10469720092) (lf 810742499382820908)))) (node (node (node (node (lf 1335435) (lf 94566456180780) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 1035933474525855808) (lf 3959873587) (lf 3959873587)) (node (lf 1892455) (lf 7453340383171314171946) (lf 1892455) (lf 1892455)) (lf 11543756844)) (node (node (lf 99516339626131) (lf 98962086772788) (lf 99516339626131) (lf 99516339626131)) (node (lf 175926223028256) (lf 123153758814298) (lf 175926223028256) (lf 175926223028256)) (lf 132506789224625) (lf 8412490000317058220056)) (node (node (lf 12819095703) (lf 8265006136212335362102) (lf 12819095703) (lf 12819095703)) (node (lf 15906513099) (lf 137999850504204) (lf 15906513099) (lf 15906513099)) (lf 17248821441) (lf 6715389547731715719196)) (node (node (lf 1908903) (lf 1035937872303685690) (lf 1908903) (lf 1908903)) (node (lf 1843353) (lf 108862389682208) (lf 1843353) (lf 1843353)) (lf 3391851) (lf 963856088204754972))) (node (node (node (lf 13490004101) (lf 9150485875051465343020) (lf 13490004101) (lf 13490004101)) (node (lf 12148056213) (lf 1117002666804461640) (lf 12148056213) (lf 12148056213)) (lf 9076870067985174806694) (lf 1116992772475125814)) (node (node (lf 963870386419859607) (lf 8265042163909842763828) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 13624713411) (lf 8855464099248444571744) (lf 13624713411) (lf 13624713411)) (lf 2023603) (lf 819738703521300504)) (node (node (lf 123708011454617) (lf 8265105215404137693238) (lf 123708011454617) (lf 123708011454617)) (node (lf 16040730831) (lf 16846225558) (lf 16040730831) (lf 16040730831)) (lf 3260715) (lf 7896017197248293535772)) (node (node (lf 94569476931722) (lf 1026943867054456890) (lf 94569476931722) (lf 94569476931722)) (node (lf 794653) (lf 675621317361434636) (lf 794653) (lf 794653)) (lf 3424633) (lf 1008892085552283676))) (node (node (node (lf 1433745) (lf 8486511174787770613804) (lf 1433745) (lf 1433745)) (node (lf 1581237) (lf 1117002666804592712) (lf 1581237) (lf 1581237)) (lf 1630363545429098570) (lf 123158724870216)) (node (node (lf 50031738724379) (lf 1080962874132348980) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369576645) (lf 1117018059967381604) (lf 15369576645) (lf 15369576645)) (lf 7986798679) (lf 8412616101106624823320)) (node (node (lf 1351717) (lf 8855446061760190873654) (lf 1351717) (lf 1351717)) (node (lf 132506252353681) (lf 138004279885860) (lf 132506252353681) (lf 132506252353681)) (lf 3522871) (lf 819740901202378780)) (node (node (lf 8707709976289488437388) (lf 131949851967546) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332689952801) (lf 855766402505097236) (lf 53332689952801) (lf 53332689952801)) (lf 98966247473176) (lf 1080949680932519964))) (node (node (node (lf 11879587985) (lf 1080958477025542188) (lf 11879587985) (lf 11879587985)) (node (lf 12685058205) (lf 1008923972731666518) (lf 12685058205) (lf 12685058205)) (lf 131957436235982) (lf 9329164394)) (node (node (lf 86322065875085) (lf 98964503085108) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027399367) (lf 137999045165082) (lf 14027399367) (lf 14027399367)) (lf 2056429) (lf 9150593950447406153752)) (node (node (lf 125906229436549) (lf 1080963974583681078) (lf 125906229436549) (lf 125906229436549)) (node (lf 188024407965783) (lf 1130525565012131902) (lf 188024407965783) (lf 188024407965783)) (lf 3359063) (lf 7896071240443822080028)) (node (node (lf 106114751783085) (lf 1008911876090445888) (lf 106114751783085) (lf 106114751783085)) (node (lf 15504007331) (lf 127557308694608) (lf 15504007331) (lf 15504007331)) (lf 85771235967004) (lf 7896026213243641315372)))) (node (node (node (node (lf 1597603) (lf 8265006130714777223212) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 1080969471202246720) (lf 12282388643) (lf 12282388643)) (node (lf 128108608643239) (lf 1044957172092092478) (lf 128108608643239) (lf 128108608643239)) (lf 123157382692916)) (node (node (lf 10268876933) (lf 1080962874132086836) (lf 10268876933) (lf 10268876933)) (node (lf 12953575585) (lf 125352782102618) (lf 12953575585) (lf 12953575585)) (lf 8892402629997261095088) (lf 8264952076524132401176)) (node (node (lf 1318945) (lf 8855301946572114755638) (lf 1318945) (lf 1318945)) (node (lf 15906513093) (lf 1130525561656688652) (lf 15906513093) (lf 15906513093)) (lf 3449251) (lf 7895981168451274506268)) (node (node (lf 1908901) (lf 109959619084346) (lf 1908901) (lf 1908901)) (node (lf 16711950489) (lf 13288915080) (lf 16711950489) (lf 16711950489)) (lf 3375473) (lf 963856089278496796))) (node (node (node (lf 1400971) (lf 8412679162496524402732) (lf 1400971) (lf 1400971)) (node (lf 1396180759832092722) (lf 1008916274808094792) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 15638257893) (lf 15033172026)) (node (node (lf 18790686740) (lf 9150485879449511854132) (lf 18790686740) (lf 18790686740)) (node (lf 14161600707) (lf 9150621011627589025888) (lf 14161600707) (lf 14161600707)) (lf 1859795) (lf 1008889885857628184)) (node (node (lf 8265006124671624773776) (lf 9150548930943806783542) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14966972615) (lf 137999850618906) (lf 14966972615) (lf 14966972615)) (lf 3178801) (lf 8486313007608072929308)) (node (node (lf 26941055131661) (lf 125351439925306) (lf 26941055131661) (lf 26941055131661)) (node (lf 69825498701915) (lf 693636815382593548) (lf 69825498701915) (lf 69825498701915)) (lf 3539321) (lf 8486529180390187106332))) (node (node (node (lf 1695883) (lf 1008900882987483180) (lf 1695883) (lf 1695883)) (node (lf 2040001) (lf 1117002667207360584) (lf 2040001) (lf 2040001)) (lf 16175177957) (lf 123154631229530)) (node (node (lf 85772310036618) (lf 8486511179185817124916) (lf 85772310036618) (lf 85772310036618)) (node (lf 15369543813) (lf 1117018060370149476) (lf 15369543813) (lf 15369543813)) (lf 16577781975) (lf 8412679151501408124952)) (node (node (lf 15369281699) (lf 1026920777712959542) (lf 15369281699) (lf 15369281699)) (node (lf 1761491) (lf 16845947046) (lf 1761491) (lf 1761491)) (lf 3473723) (lf 864776894657544220)) (node (node (lf 16040468655) (lf 8412616123096857378880) (lf 16040468655) (lf 16040468655)) (node (lf 17248821457) (lf 7010456383720266088468) (lf 17248821457) (lf 17248821457)) (lf 83572212580376) (lf 7084360466799689891884))) (node (node (node (lf 10403094675) (lf 7896026217641687826484) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 1026938371241181270) (lf 35738356244535) (lf 35738356244535)) (lf 1974385) (lf 6715317487938654404632)) (node (node (lf 720662262378037388) (lf 864791188308705334) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912455598217) (lf 138000118906922) (lf 114912455598217) (lf 114912455598217)) (lf 1941693) (lf 9150611964845915668504)) (node (node (lf 12282355879) (lf 105559156588602) (lf 12282355879) (lf 12282355879)) (node (lf 16577650887) (lf 138004280197194) (lf 16577650887) (lf 16577650887)) (lf 3178845) (lf 8486367050803601473564)) (node (node (lf 12953460909) (lf 1116998268757950528) (lf 12953460909) (lf 12953460909)) (node (lf 195719848542276) (lf 7010483408616565243930) (lf 195719848542276) (lf 195719848542276)) (lf 98967589650476) (lf 819749697295401004)))) (node (node (node (node (lf 13221568645) (lf 9150449846254446313516) (lf 13221568645) (lf 13221568645)) (node (lf 29140480991253) (lf 1080969472141819968) (lf 29140480991253) (lf 29140480991253)) (node (lf 135805324288199) (lf 1071984269562069086) (lf 135805324288199) (lf 135805324288199)) (lf 98965375500340)) (node (node (lf 12147925125) (lf 864790090541957172) (lf 12147925125) (lf 12147925125)) (node (lf 12953559201) (lf 131948912394330) (lf 12953559201) (lf 12953559201)) (lf 974947) (lf 7896026202248525037592)) (node (node (lf 53330676293657) (lf 900819987072614454) (lf 53330676293657) (lf 53330676293657)) (node (lf 129756332376260) (lf 137999716368420) (lf 129756332376260) (lf 129756332376260)) (lf 3383707) (lf 774704904928591900)) (node (node (lf 1908873) (lf 117654858416186) (lf 1908873) (lf 1908873)) (node (lf 6376087579) (lf 108864402948158) (lf 6376087579) (lf 6376087579)) (lf 3482023) (lf 1008892084881145884))) (node (node (node (lf 10537279629) (lf 963864886713696300) (lf 10537279629) (lf 10537279629)) (node (lf 9076653868811560468630) (lf 1026930673317609544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175145189) (lf 109964048269376)) (node (node (lf 10268893333) (lf 8412679166894570913844) (lf 10268893333) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 9150666047623862812768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023543) (lf 83571339903000)) (node (node (lf 12013838499) (lf 1035927976699183158) (lf 12013838499) (lf 12013838499)) (node (lf 62128917192777) (lf 138004279803930) (lf 62128917192777) (lf 62128917192777)) (lf 3391797) (lf 819740897981153308)) (node (node (lf 1351106279510409228) (lf 126450951569466) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123160269340878) (lf 6493947545257412608012) (lf 123160269340878) (lf 123160269340878)) (lf 3359103) (lf 1035913683316555804))) (node (node (node (lf 927837191354318986) (lf 1026915281496997932) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 34638576050203) (lf 1080981565830021206) (lf 34638576050203) (lf 34638576050203)) (lf 15906676909) (lf 125359358771296)) (node (node (lf 18143888236557) (lf 8486529193584326639668) (lf 18143888236557) (lf 18143888236557)) (node (lf 963883583378350274) (lf 9150666050922397696102) (lf 963883583378350274) (lf 963883583378350274)) (lf 2039929) (lf 1026904284635807768)) (node (node (lf 11611185285) (lf 1035927976967716918) (lf 11611185285) (lf 11611185285)) (node (lf 1728709) (lf 138004682555502) (lf 1728709) (lf 1728709)) (lf 3440961) (lf 1008892084880883740)) (node (node (lf 12819226791) (lf 900825487046672448) (lf 12819226791) (lf 12819226791)) (node (lf 1859683) (lf 765696609114996762) (lf 1859683) (lf 1859683)) (lf 810733704162213916) (lf 8264952087519248678956))) (node (node (node (lf 12013723795) (lf 8486322028001467220020) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550638) (lf 1035945570495938646) (lf 105565935550638) (lf 105565935550638)) (lf 202317723467824) (lf 8264843990133075312664)) (node (node (lf 846764701413179532) (lf 1008906378532044854) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15638077641) (lf 138002266390602) (lf 15638077641) (lf 15638077641)) (lf 1720444884563640382) (lf 1035911485635477528)) (node (node (lf 127005875364007) (lf 105560230330426) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843415) (lf 138004683096174) (lf 1843415) (lf 1843415)) (lf 3375461) (lf 864776898818342940)) (node (node (lf 132504104607917) (lf 1008911876761583680) (lf 132504104607917) (lf 132504104607917)) (node (lf 195719848296484) (lf 6494019613846566944800) (lf 195719848296484) (lf 195719848296484)) (lf 109962706092076) (lf 900814488306401324))))) (node (node (node (node (node (lf 1335429) (lf 94565114003500) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 8855464081656258527296) (lf 1466419) (lf 1466419)) (node (lf 1044961022799544484) (lf 1044949473765752868) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 1026915282369413164)) (node (node (lf 29139004497941) (lf 864790088797077556) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581121) (lf 123152416637018) (lf 1581121) (lf 1581121)) (lf 132507057856721) (lf 702645113209454616)) (node (node (lf 10671579287) (lf 1116992771199549494) (lf 10671579287) (lf 10671579287)) (node (lf 22146662475) (lf 137998776762380) (lf 22146662475) (lf 22146662475)) (lf 17249018049) (lf 1080947481909264408)) (node (node (lf 1450151) (lf 109957203165242) (lf 1450151) (lf 1450151)) (node (lf 15101255833) (lf 13288784008) (lf 15101255833) (lf 15101255833)) (lf 3424615) (lf 8855337961075482624028))) (node (node (node (lf 13221666949) (lf 8486403088396713525292) (lf 13221666949) (lf 13221666949)) (node (lf 12148170917) (lf 1026930672914874440) (lf 12148170917) (lf 12148170917)) (lf 8781695141208057757862) (lf 123157516910646)) (node (node (lf 819742003801809042) (lf 9150449850652492824628) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 141300197630113) (lf 136347898544218) (lf 141300197630113) (lf 141300197630113)) (lf 2056439) (lf 819738702179123224)) (node (node (lf 106113677893777) (lf 9150485880549023481910) (lf 106113677893777) (lf 106113677893777)) (node (lf 14027448523) (lf 16845947030) (lf 14027448523) (lf 14027448523)) (lf 3293467) (lf 810733698726395932)) (node (node (lf 163834346438699) (lf 131948912263226) (lf 163834346438699) (lf 163834346438699)) (node (lf 52232909840411) (lf 127556905926730) (lf 52232909840411) (lf 52232909840411)) (lf 3252619) (lf 85770363420700))) (node (node (node (lf 6346382602072256233604) (lf 1116987273641672748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711688375) (lf 8855473093253559795784) (lf 16711688375) (lf 16711688375)) (lf 9150666052579048063176) (lf 131954281152576)) (node (node (lf 10805780617) (lf 1008905279020679220) (lf 10805780617) (lf 10805780617)) (node (lf 15369543875) (lf 9150621013826612281444) (lf 15369543875) (lf 15369543875)) (lf 8523800679) (lf 864774698452910104)) (node (node (lf 12013887651) (lf 8412724203990356328502) (lf 12013887651) (lf 12013887651)) (node (lf 16175079633) (lf 1130534359092019232) (lf 16175079633) (lf 16175079633)) (lf 3408183) (lf 8264961085922410414108)) (node (node (lf 8707655931444491223180) (lf 136347495776314) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843297) (lf 693636815919464468) (lf 1843297) (lf 1843297)) (lf 3506559) (lf 1116978477548781596))) (node (node (node (lf 10805715081) (lf 1116987273641803820) (lf 10805715081) (lf 10805715081)) (node (lf 12953559213) (lf 1008923971389489238) (lf 12953559213) (lf 12953559213)) (lf 69826572574823) (lf 1080989264223535204)) (node (node (lf 2214830101) (lf 9150620987438333214772) (lf 2214830101) (lf 2214830101)) (node (lf 1646665) (lf 1117024657439916144) (lf 1646665) (lf 1646665)) (lf 17249018089) (lf 8412724187497681911832)) (node (node (lf 99517413499013) (lf 1116992771199942710) (lf 99517413499013) (lf 99517413499013)) (node (lf 1540295950055694418) (lf 1130525564072607792) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3457353) (lf 1116978477548388380)) (node (node (lf 167130062790700) (lf 963875880487796800) (lf 167130062790700) (lf 167130062790700)) (node (lf 15369789635) (lf 999892585831710762) (lf 15369789635) (lf 15369789635)) (lf 85771235835932) (lf 819749694074175532)))) (node (node (node (node (lf 1597579) (lf 7379562415175108132908) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 8855473088855513284672) (lf 12282405043) (lf 12282405043)) (node (lf 1612353545167495266) (lf 8781505956480817807402) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 98965375107124)) (node (node (lf 10537312403) (lf 1008905279020417076) (lf 10537312403) (lf 10537312403)) (node (lf 175926222913568) (lf 125351439925338) (lf 175926222913568) (lf 175926222913568)) (lf 141303419117745) (lf 774702705905336344)) (node (node (lf 14966579351) (lf 8412580088802280210486) (lf 14966579351) (lf 14966579351)) (node (lf 14027415693) (lf 1130496974353940492) (lf 14027415693) (lf 14027415693)) (lf 1157561459784024256) (lf 774704901707366428)) (node (node (lf 1450149) (lf 109958276907066) (lf 1450149) (lf 1450149)) (node (lf 2040009) (lf 765702105733611556) (lf 2040009) (lf 2040009)) (lf 3441003) (lf 8265105201110486532124))) (node (node (node (lf 900803498022609028) (lf 900814491930394668) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 846776247694688404) (lf 109959619231816) (lf 846776247694688404) (lf 846776247694688404)) (lf 132506789404901) (lf 12885426234)) (node (node (lf 963870386419851410) (lf 8412616116499787612212) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 14161584323) (lf 9150612004428334268512) (lf 14161584323) (lf 14161584323)) (lf 2056419) (lf 864774695634288664)) (node (node (lf 123708011454609) (lf 8412679167994082541622) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893198023) (lf 138004682424430) (lf 13893198023) (lf 13893198023)) (lf 3309867) (lf 810733700873879580)) (node (node (lf 95668988559498) (lf 123152416636986) (lf 95668988559498) (lf 95668988559498)) (node (lf 191321466421276) (lf 5682263784414951669772) (lf 191321466421276) (lf 191321466421276)) (lf 3449251) (lf 8855446047466539712540))) (node (node (node (lf 1695889) (lf 1008900881645305900) (lf 1695889) (lf 1695889)) (node (lf 1482905) (lf 109959619362888) (lf 1482905) (lf 1482905)) (lf 1630363545429098538) (lf 1117002668079775816)) (node (node (lf 155037179543579) (lf 1116991671688183860) (lf 155037179543579) (lf 155037179543579)) (node (lf 13490495621) (lf 125352782151780) (lf 13490495621) (lf 13490495621)) (lf 7986798647) (lf 8855337958876459368472)) (node (node (lf 55528894341157) (lf 9150593966940080570422) (lf 55528894341157) (lf 55528894341157)) (node (lf 8855446076609906933904) (lf 1130534359360454692) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3359035) (lf 8855256896282189807644)) (node (node (lf 11879702699) (lf 136347898544186) (lf 11879702699) (lf 11879702699)) (node (lf 6510223393) (lf 6051225691885624573972) (lf 6510223393) (lf 6510223393)) (lf 10201022488) (lf 1116978477951549468))) (node (node (node (lf 14027071633) (lf 1116987274044571692) (lf 14027071633) (lf 14027071633)) (node (lf 12684992669) (lf 8486529212276024311894) (lf 12684992669) (lf 12684992669)) (lf 131957436235950) (lf 1117024658312331376)) (node (node (lf 88521223348365) (lf 9150666023434607001652) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912455614601) (lf 137999447818272) (lf 114912455614601) (lf 114912455614601)) (lf 2056381) (lf 1008889887871205400)) (node (node (lf 8412526040113556504708) (lf 1116992771602710582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430134471) (lf 138004280098878) (lf 14430134471) (lf 14430134471)) (lf 3408215) (lf 864776896402423836)) (node (node (lf 132503030849709) (lf 1026926274868363328) (lf 132503030849709) (lf 132503030849709)) (node (lf 1035953273856082082) (lf 6051252716781923729434) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 136349911810076) (lf 8264961094718503436332)))) (node (node (node (node (lf 873787397950750852) (lf 8412580083304722071596) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12282388627) (lf 1116998268758081600) (lf 12282388627) (lf 12282388627)) (node (lf 135805726957799) (lf 1071984267414585406) (lf 135805726957799) (lf 135805726957799)) (lf 1008905281906409524)) (node (node (lf 12147957909) (lf 1116991671687921716) (lf 12147957909) (lf 12147957909)) (node (lf 17248559295) (lf 1080990361923141722) (lf 17248559295) (lf 17248559295)) (lf 9445818464107209818288) (lf 819738698957897752)) (node (node (lf 35736342732825) (lf 9150449851752004452406) (lf 35736342732825) (lf 35736342732825)) (node (lf 14027366541) (lf 1130534357749841932) (lf 14027366541) (lf 14027366541)) (lf 3482023) (lf 774704903854850076)) (node (node (lf 15637717129) (lf 1008923970718318650) (lf 15637717129) (lf 15637717129)) (node (lf 1117015867253129368) (lf 792727002032767018) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3408241) (lf 8855401011470265925660))) (node (node (node (lf 1663115) (lf 8486466138791496826924) (lf 1663115) (lf 1663115)) (node (lf 170432221601842) (lf 8855446071655795523656) (lf 170432221601842) (lf 170432221601842)) (lf 16175145191) (lf 868410)) (node (node (lf 18790744089) (lf 900818889976905780) (lf 18790744089) (lf 18790744089)) (node (lf 15235342531) (lf 1035951068054077536) (lf 15235342531) (lf 15235342531)) (lf 1859763) (lf 1026904284635545624)) (node (node (lf 8265006124671624741008) (lf 963870384271835190) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16040714439) (lf 1130496975293464602) (lf 16040714439) (lf 16040714439)) (lf 3211569) (lf 8855247889082935050268)) (node (node (lf 24741897609229) (lf 1080989262411497530) (lf 24741897609229) (lf 24741897609229)) (node (lf 69825498701911) (lf 765694409420652556) (lf 69825498701911) (lf 69825498701911)) (lf 3187075) (lf 1026906484061798428))) (node (node (node (lf 1433759) (lf 1026915280154820652) (lf 1433759) (lf 1433759)) (node (lf 2039961) (lf 1008923970718351446) (lf 2039961) (lf 2039961)) (lf 1974509) (lf 868442)) (node (node (lf 86871821664394) (lf 8855446060660679245876) (lf 86871821664394) (lf 86871821664394)) (node (lf 127007083520195) (lf 1080990361923174502) (lf 127007083520195) (lf 127007083520195)) (lf 16577781943) (lf 8486466127796380549144)) (node (node (lf 125905692565667) (lf 8855464076158700388406) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 138002266636362) (lf 1728707) (lf 1728707)) (lf 3522875) (lf 900805692213379100)) (node (node (lf 11745452199) (lf 900825485704495168) (lf 11745452199) (lf 11745452199)) (node (lf 15101206689) (lf 6272613642368306118676) (lf 15101206689) (lf 15101206689)) (lf 136349643374616) (lf 7379508371979579588652))) (node (node (node (lf 12013707411) (lf 819754094268170292) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 1035945569153761366) (lf 69823350956091) (lf 69823350956091)) (lf 62129856716849) (lf 7084252369413516525592)) (node (node (lf 846764701413228692) (lf 900819985864540214) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15638012101) (lf 138000521560112) (lf 15638012101) (lf 15638012101)) (lf 140754267504828) (lf 1026904286380720152)) (node (node (lf 15503581351) (lf 1008911876090232890) (lf 15503581351) (lf 15503581351)) (node (lf 14430036119) (lf 1130534361910591562) (lf 14430036119) (lf 14430036119)) (lf 3162463) (lf 864776897476165660)) (node (node (lf 11879686289) (lf 105561572720704) (lf 11879686289) (lf 11879686289)) (node (lf 195719848542244) (lf 6272631660065350516762) (lf 195719848542244) (lf 195719848542244)) (lf 810742500255236140) (lf 9150404810258172526636)))) (node (node (node (node (lf 10000375941) (lf 864785694911365164) (lf 10000375941) (lf 10000375941)) (node (lf 169328347856932) (lf 1116998269160849472) (lf 169328347856932) (lf 169328347856932)) (lf 131407143526599) (lf 1116991672963498036)) (node (node (lf 6641530511650192507012) (lf 8265006135112823734324) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115557105825) (lf 136347495776346) (lf 106115557105825) (lf 106115557105825)) (lf 974899) (lf 819738701105381400)) (node (node (lf 106113677910173) (lf 8265042165009354391606) (lf 106113677910173) (lf 106113677910173)) (node (lf 114362766885004) (lf 16845684886) (lf 114362766885004) (lf 114362766885004)) (lf 3178773) (lf 8855211860285916020764)) (node (node (lf 1044931881714614408) (lf 123151745499194) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6107586635) (lf 127556100620350) (lf 6107586635) (lf 6107586635)) (lf 3539313) (lf 1026906483659063324))) (node (node (node (lf 11611021453) (lf 1008900880974168108) (lf 11611021453) (lf 11611021453)) (node (lf 12953510069) (lf 8855464086054305038408) (lf 12953510069) (lf 12953510069)) (lf 16712016101) (lf 963875882702389312)) (node (node (lf 88520954912905) (lf 8486466143189543338036) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 1080987064327864416) (lf 1613893) (lf 1613893)) (lf 8523817079) (lf 7896071238244798824472)) (node (node (lf 15235063971) (lf 100062672404534) (lf 15235063971) (lf 15235063971)) (node (lf 15101206735) (lf 1130534358689366042) (lf 15101206735) (lf 15101206735)) (lf 3424565) (lf 7084369465202851627036)) (node (node (lf 97318390292621) (lf 1080990361923141690) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008928926440472734) (lf 7010456379322219577356) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3383707) (lf 8855473069064303984668))) (node (node (node (lf 9731940489) (lf 1035922479409578028) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629418) (lf 1117010363385856086) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1941677) (lf 136354475212896)) (node (node (lf 2214830107) (lf 8855464075059188760628) (lf 2214830107) (lf 2214830107)) (node (lf 1035941177416278210) (lf 1117019159881777254) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 25233924214) (lf 83569997987864)) (node (node (lf 15369347237) (lf 8855473083357955145782) (lf 15369347237) (lf 15369347237)) (node (lf 1728661) (lf 1130514568553513002) (lf 1728661) (lf 1728661)) (lf 3473729) (lf 1026906483658801180)) (node (node (lf 16040452263) (lf 963875879414054976) (lf 16040452263) (lf 16040452263)) (node (lf 6913040483) (lf 127554087469088) (lf 6913040483) (lf 6913040483)) (lf 819740903416971292) (lf 8412526040109193527340))) (node (node (node (lf 14161207443) (lf 819754095341912116) (lf 14161207443) (lf 14161207443)) (node (lf 105565935550622) (lf 1117010363385987158) (lf 105565935550622) (lf 105565935550622)) (lf 132507192074449) (lf 8412417942723020161048)) (node (node (lf 10805829787) (lf 1026920777309962294) (lf 10805829787) (lf 10805829787)) (node (lf 14027399305) (lf 138002669043792) (lf 14027399305) (lf 14027399305)) (lf 1720444884563509310) (lf 1080947480969691160)) (node (node (lf 1035927981531652258) (lf 1080969471201902650) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1761481) (lf 738667313829806092) (lf 1761481) (lf 1761481)) (lf 3391845) (lf 900805693421453340)) (node (node (lf 12953460881) (lf 9150593972437638709312) (lf 12953460881) (lf 12953460881)) (node (lf 128108474425541) (lf 7453277327278972731424) (lf 128108474425541) (lf 128108474425541)) (lf 11543461932) (lf 94564040261676))))) (node (node (node (node (node (lf 1597573) (lf 1080958476085575724) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 9150611986836148224064) (lf 3691421747) (lf 3691421747)) (node (lf 1062975421309026468) (lf 936853187238428734) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 94567328989228)) (node (node (lf 151734483877909) (lf 900818886352912436) (lf 151734483877909) (lf 151734483877909)) (node (lf 35738356162593) (lf 1080987063388209242) (lf 35738356162593) (lf 35738356162593)) (lf 132507057660081) (lf 6715389545532692463640)) (node (node (lf 12819095707) (lf 7379562420672666271798) (lf 12819095707) (lf 12819095707)) (node (lf 113263322349706) (lf 1130488178260787212) (lf 113263322349706) (lf 113263322349706)) (lf 17248952545) (lf 1116976278928293912)) (node (node (lf 11879637129) (lf 1008916274136809530) (lf 11879637129) (lf 11879637129)) (node (lf 1843401) (lf 15570485384) (lf 1843401) (lf 1843401)) (lf 3457383) (lf 9150485866255372320796))) (node (node (node (lf 13221798021) (lf 900814490588217388) (lf 13221798021) (lf 13221798021)) (node (lf 12148170901) (lf 109958277054536) (lf 12148170901) (lf 12148170901)) (lf 9076843046387410583718) (lf 1008906381418037302)) (node (node (lf 963857191877664914) (lf 864790092957876276) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9445602264933595480224) (lf 8486529217773582450784) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023651) (lf 8855256894083166552088)) (node (node (lf 123705863938193) (lf 900819989488533558) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027448519) (lf 138002266505290) (lf 14027448519) (lf 14027448519)) (lf 3162411) (lf 7084360458003596869660)) (node (node (lf 783720904639398026) (lf 136347495645242) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 794715) (lf 127557308579920) (lf 794715) (lf 794715)) (lf 3375481) (lf 8412724189696705167388))) (node (node (node (lf 1187979) (lf 94566456442924) (lf 1187979) (lf 1187979)) (node (lf 1499289) (lf 1035937873914544200) (lf 1499289) (lf 1499289)) (lf 61030076801067) (lf 12885934144)) (node (node (lf 1319065) (lf 1026919677798596660) (lf 1319065) (lf 1319065)) (node (lf 15369543875) (lf 1035953267077333092) (lf 15369543875) (lf 15369543875)) (lf 8523800663) (lf 9150449835259330035736)) (node (node (lf 15235113123) (lf 8486511180285328752694) (lf 15235113123) (lf 15235113123)) (node (lf 15101206673) (lf 1130496975964553252) (lf 15101206673) (lf 15101206673)) (lf 3424567) (lf 8412535038512355262492)) (node (node (lf 8707709976289488486540) (lf 8456585274) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510338129) (lf 720658413683736596) (lf 6510338129) (lf 6510338129)) (lf 3539327) (lf 85770363551772))) (node (node (node (lf 11879456905) (lf 94566456573996) (lf 11879456905) (lf 11879456905)) (node (lf 12953559197) (lf 8855446079352376918102) (lf 12953559197) (lf 12953559197)) (lf 69826438324327) (lf 15301853284)) (node (node (lf 88521223397525) (lf 1035926878798266420) (lf 88521223397525) (lf 88521223397525)) (node (lf 22012305476) (lf 137998105640972) (lf 22012305476) (lf 22012305476)) (lf 2040041) (lf 8486511163792654336024)) (node (node (lf 125906229502117) (lf 100064014712886) (lf 125906229502117) (lf 125906229502117)) (node (lf 1540295950055694418) (lf 138004279984176) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3162443) (lf 85770363158556)) (node (node (lf 167133284016172) (lf 9150548936441364922432) (lf 167133284016172) (lf 167133284016172)) (node (lf 15369789603) (lf 127556100735038) (lf 15369789603) (lf 15369789603)) (lf 1008892087766876188) (lf 7084369473998944649260)))) (node (node (node (node (lf 1335443) (lf 7896071249239915102252) (lf 1335443) (lf 1335443)) (node (lf 12148170915) (lf 9150620994035402981440) (lf 12148170915) (lf 12148170915)) (node (lf 131407277777123) (lf 1044957171152568368) (lf 131407277777123) (lf 131407277777123)) (lf 109963242962996)) (node (node (lf 12147925139) (lf 1026919677798334516) (lf 12147925139) (lf 12147925139)) (node (lf 12953575613) (lf 1080989262411497562) (lf 12953575613) (lf 12953575613)) (lf 9445818464107210014928) (lf 9150359763266782461976)) (node (node (lf 14966841503) (lf 8486367065097252634678) (lf 14966841503) (lf 14966841503)) (node (lf 13624713357) (lf 1130500272888872972) (lf 13624713357) (lf 13624713357)) (lf 3187075) (lf 7084324429206577840156)) (node (node (lf 11879620745) (lf 1080973869248479290) (lf 11879620745) (lf 11879620745)) (node (lf 1646745) (lf 792723703497883684) (lf 1646745) (lf 1646745)) (lf 3457387) (lf 8412679153700431380508))) (node (node (node (lf 1155211) (lf 963864884297777196) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 8412724213885960978504) (lf 1499191) (lf 1499191)) (lf 136904835916005) (lf 13422362682)) (node (node (lf 1253401) (lf 8486403092794760036404) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 1026943868799320160) (lf 15235326147) (lf 15235326147)) (lf 2056403) (lf 900803493190123544)) (node (node (lf 7084274890716363292816) (lf 8486466144289054965814) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14966972619) (lf 1130491477735243802) (lf 14966972619) (lf 14966972619)) (lf 3440941) (lf 8264952078723155656732)) (node (node (lf 1417261) (lf 123153758814266) (lf 1417261) (lf 1417261)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (lf 3473785) (lf 9150593952646429409308))) (node (node (node (lf 1302667) (lf 8855446056262632734764) (lf 1302667) (lf 1302667)) (node (lf 2039989) (lf 9150666034429723279432) (lf 2039989) (lf 2039989)) (lf 1630363545428901930) (lf 13422805064)) (node (node (lf 87421711769747) (lf 98964502954036) (lf 87421711769747) (lf 87421711769747)) (node (lf 1876165) (lf 9150666049822886068324) (lf 1876165) (lf 1876165)) (lf 7986667575) (lf 9150485864056349065240)) (node (node (lf 11611185315) (lf 1008906380545622070) (lf 11611185315) (lf 11611185315)) (node (lf 1728595) (lf 138000119152682) (lf 1728595) (lf 1728595)) (lf 3391803) (lf 9150404801462079504412)) (node (node (lf 11879702695) (lf 900825484630753344) (lf 11879702695) (lf 11879702695)) (node (lf 17248821471) (lf 6272586620770541846548) (lf 17248821471) (lf 17248821471)) (lf 83572212318232) (lf 6715425585324827770924))) (node (node (node (lf 14027202705) (lf 7084369478396991160372) (lf 14027202705) (lf 14027202705)) (node (lf 864795044384964764) (lf 8855464093750886432854) (lf 864795044384964764) (lf 864795044384964764)) (lf 131957436039342) (lf 136348771008632)) (node (node (lf 103914654638221) (lf 1080962875072053300) (lf 103914654638221) (lf 103914654638221)) (node (lf 15638012103) (lf 137999716253732) (lf 15638012103) (lf 15638012103)) (lf 2105581) (lf 1026904285038542872)) (node (node (lf 12282290339) (lf 900825483422728250) (lf 12282290339) (lf 12282290339)) (node (lf 14967038151) (lf 1130534361105285182) (lf 14967038151) (lf 14967038151)) (lf 3424599) (lf 8265006121918684200988)) (node (node (lf 12953460911) (lf 105560230543424) (lf 12953460911) (lf 12953460911)) (node (lf 1876069) (lf 6272613645666841002010) (lf 1876069) (lf 1876069)) (lf 1116978478823964700) (lf 8412535047308448284716)))) (node (node (node (node (lf 9463472261) (lf 864785693569187884) (lf 9463472261) (lf 9463472261)) (node (lf 819754100241744018) (lf 105561572851776) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 131407277777095) (lf 130857454583918) (lf 131407277777095) (lf 131407277777095)) (lf 125356405981236)) (node (node (lf 10537312389) (lf 7379562419573154644020) (lf 10537312389) (lf 10537312389)) (node (lf 106115691323553) (lf 1117019159478976602) (lf 106115691323553) (lf 106115691323553)) (lf 9445818464106941382832) (lf 7084369463003828371480)) (node (node (lf 53328528777241) (lf 864791192469504054) (lf 53328528777241) (lf 53328528777241)) (node (lf 15906513037) (lf 1130534358286712852) (lf 15906513037) (lf 15906513037)) (lf 3514795) (lf 8264916049926136627228)) (node (node (lf 1450121) (lf 1026938369496236090) (lf 1450121) (lf 1450121)) (node (lf 6376087635) (lf 127554758443050) (lf 6376087635) (lf 6376087635)) (lf 3441009) (lf 9150548916650155622428))) (node (node (node (lf 1155085) (lf 963864885371519020) (lf 1155085) (lf 1155085)) (node (lf 12819292327) (lf 9150593976835685220424) (lf 12819292327) (lf 12819292327)) (lf 15638257865) (lf 16643981370)) (node (node (lf 153933775577108) (lf 963869282344288308) (lf 153933775577108) (lf 153933775577108)) (node (lf 14161633475) (lf 1117015860944126048) (lf 14161633475) (lf 14161633475)) (lf 1728691) (lf 83569997725720)) (node (node (lf 8265006124671490523280) (lf 1008906378532306998) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16040845519) (lf 1130500273828397082) (lf 16040845519) (lf 16040845519)) (lf 3309873) (lf 9150395794262824747036)) (node (node (lf 26941055082509) (lf 1117018059967332410) (lf 26941055082509) (lf 26941055082509)) (node (lf 69825364451415) (lf 6051225687487578062860) (lf 69825364451415) (lf 69825364451415)) (lf 3219847) (lf 9150611967044938924060))) (node (node (node (lf 1695903) (lf 8855464070661142249516) (lf 1695903) (lf 1695903)) (node (lf 1116998272919437464) (lf 1026938369496268886) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 16175177901) (lf 9329000538)) (node (node (lf 1286173) (lf 9150593965840568942644) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 1117019159479009382) (lf 127008023044291) (lf 127008023044291)) (lf 16577650871) (lf 9150548914451132366872)) (node (node (lf 125906229436579) (lf 9150611981338590085174) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728659) (lf 138002669289552) (lf 1728659) (lf 1728659)) (lf 3375425) (lf 963856087936090140)) (node (node (lf 12819226795) (lf 8855337980866691924032) (lf 12819226795) (lf 12819226795)) (node (lf 17248821409) (lf 7010483405318030360596) (lf 17248821409) (lf 17248821409)) (lf 1116976279800709144) (lf 7896017206044386557996))) (node (node (node (lf 14161191059) (lf 8264961099116549947444) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 8855473100950141190230) (lf 69823350956087) (lf 69823350956087)) (lf 202317723713616) (lf 7895909108658213191704)) (node (node (lf 846764701413228684) (lf 963870381587251254) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495625) (lf 138001461084222) (lf 13490495625) (lf 13490495625)) (lf 69826438225983) (lf 1035911484293300248)) (node (node (lf 15503646887) (lf 1026926274868150330) (lf 15503646887) (lf 15503646887)) (node (lf 122609976533143) (lf 138004280361054) (lf 122609976533143) (lf 122609976533143)) (lf 3318163) (lf 8855301932278463594524)) (node (node (lf 16174686381) (lf 8412724209487914467392) (lf 16174686381) (lf 16174686381)) (node (lf 1603336999258325028) (lf 6493992588950267789338) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 819749699509993516) (lf 819749698637578284)))) (node (node (node (node (lf 11074117765) (lf 900814489514475564) (lf 11074117765) (lf 11074117765)) (node (lf 169328347856916) (lf 9150548940839411433544) (lf 169328347856916) (lf 169328347856916)) (lf 135805726941383) (lf 12080627764)) (node (node (lf 118208171548823) (lf 8412580087702768582708) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953460897) (lf 8456585306) (lf 12953460897) (lf 12953460897)) (lf 811059) (lf 8264961083723387158552)) (node (node (lf 123705863954589) (lf 8412616117599299239990) (lf 123705863954589) (lf 123705863954589)) (node (lf 129756332376204) (lf 138000119021610) (lf 129756332376204) (lf 129756332376204)) (lf 3490073) (lf 9150359765465805717532)) (node (node (lf 1400875) (lf 125351037190202) (lf 1400875) (lf 1400875)) (node (lf 6107521051) (lf 122059079352414) (lf 6107521051) (lf 6107521051)) (lf 3359091) (lf 85769021243420))) (node (node (node (lf 10537246853) (lf 1026915279752085548) (lf 10537246853) (lf 10537246853)) (node (lf 1499317) (lf 9150611991234194735176) (lf 1499317) (lf 1499317)) (lf 15638241481) (lf 12885639232)) (node (node (lf 10268876937) (lf 8855401024664405458996) (lf 10268876937) (lf 10268876937)) (node (lf 21743861829) (lf 1117015861346893920) (lf 21743861829) (lf 21743861829)) (lf 8121147495) (lf 864774697379168280)) (node (node (lf 11476983971) (lf 1080963973643976758) (lf 11476983971) (lf 11476983971)) (node (lf 16174948559) (lf 137999850668064) (lf 16174948559) (lf 16174948559)) (lf 3473717) (lf 7379517370382741323804)) (node (node (lf 103915460059277) (lf 1117019159478976570) (lf 103915460059277) (lf 103915460059277)) (node (lf 123160269340830) (lf 6272613637970259607564) (lf 123160269340830) (lf 123160269340830)) (lf 3408255) (lf 9150620974244193681436))) (node (node (node (lf 10805715085) (lf 8855473077860397006892) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629402) (lf 117656200626262) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1957999) (lf 1117015862219309152)) (node (node (lf 15944730714125) (lf 9150611980239078457396) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575462789314) (lf 1117024657037197418) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 25233924214) (lf 1080947480969560088)) (node (node (lf 12148056197) (lf 9150620988537844842550) (lf 12148056197) (lf 12148056197)) (node (lf 1613973) (lf 138004279935018) (lf 1613973) (lf 1613973)) (lf 3522881) (lf 1035913683047759900)) (node (node (lf 16040583343) (lf 8265105220901695832128) (lf 16040583343) (lf 16040583343)) (node (lf 7181475939) (lf 765702106673135652) (lf 7181475939) (lf 7181475939)) (lf 85771235573788) (lf 8855247897879028072492))) (node (node (node (lf 14161240211) (lf 8855256909476329340980) (lf 14161240211) (lf 14161240211)) (node (lf 105565935485086) (lf 9150666042126304673878) (lf 105565935485086) (lf 105565935485086)) (lf 132507192074417) (lf 8486204919017992585240)) (node (node (lf 10805829783) (lf 1035927976698921014) (lf 10805829783) (lf 10805829783)) (node (lf 15638012041) (lf 138003608567902) (lf 15638012041) (lf 15638012041)) (lf 1720444884026638398) (lf 1116976278525526040)) (node (node (lf 1368229) (lf 1116998268757737530) (lf 1368229) (lf 1368229)) (node (lf 2040023) (lf 765688911594078220) (lf 2040023) (lf 2040023)) (lf 3424613) (lf 8265042150715703230492)) (node (node (lf 16174817457) (lf 1008911878103760960) (lf 16174817457) (lf 16174817457)) (node (lf 125909316706469) (lf 8781442900588476366880) (lf 125909316706469) (lf 125909316706469)) (lf 94567328858156) (lf 1008900880973905964))))))
set_option maxRecDepth 524288 in
private def p22823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9641388cb719122c1a58dcb1b0482092450b8c6d14292c6e4b3891104a631b44b248a1996609c412c8263041608245838c89196e09d465788a1047e2442583c1af166a00cc43ec1ab027e2cca12cc25910fa2c1c13a8b27166206c459b84ad09d606642018b1b1222254c0a68cae9637090411f88a1029a280a583c271095a13ac4b38cb7160e2cc40d88b37033208fc4758403029a2b32583c4e909d6064c0c68241048e2cdc50b81b303c60a1c5838ae1165e017c24c80ff068a04d243ec25904f209cc50b8b27095a13ac598824b036223ac59b814d159a0664201425984b209c427684ad09d213ac43e827904e6285c65d824b11d62c6c07e82a70332100c566814d16952c6e12588eb191213b425684e909d632f4153819908062b340a68b1a997b067c14f80e90caa2c3c0da8b489977052c129824b15c623ac10e8cb98a8215842d98c2490fb322412c82710962129465b827510fa052c0bf823b122232bc1298965043a32d625e8b4290fb21f411f824b122121f66448cb709da12b427484eb196a21f4488825312ca12f45a681b1029a06d44a9840303320a9c58780fd01d132d625884ad094a13ac11d82410492062c0bb88a1142a100c50584bd196a280a65bc4b1095a129427589670476092411f817f031605dc57188eb08062b6425f8acd196b05341ee8c32996709846588cad15d6065c0c88b3703622cc2658cb39164632260828c88995f0904125887c995b32a4655c107193532a60ef81d10a1d329e105827904bd2c8602f8b208a37082412f851b0a990efe1df8aea994b0cac02d4c9183c2143c0ef810b163a0624574410b82163242651c05d164932560398c96968f07842874b0d8412325232acb470caa2c325a3c1b703662d1a64ecc4d15f1325610e814304bd32162de854c96cf0aac1914b5f80ae0a0a5a6c21d168731cc26f4b0983362d0a32ac1b1161102f600c80bc8a6f259c4b1846512b5143e0be850f16390c3618684948a1f05f429b850f169d14de58a817d0a6e042c11b8c4d19122d542248b590caa0e945994237866608da593c19316752c96017801700892c1623187c09437270423189ba8b6f13b400b801901f114de0be8b528a1f042c0eb8c9086ef066c5b3423786ee0f0a0edc06d07aa04d20becb150a6e05f464c8c8b03b608dc0c4827b05060a140858af5160a06cc287453782fa32646458b2c8a6b16dc29a417d82fe05f2299ca1b1426119c50645118a2214da0c1c1831675149e0c18b008a1f0794299850f163e2c942938c4d164d2ca6162840082fb076c0be8c9c964300bc0768c8482fb042c58d810b16422c540ed802f193e2ca4596810b095a12940d8823704f605f4142818b03ca10842998c4d0a1e149c593c1a508922c9a596c18b16bd2ca60078c97002613b427581db005e327c0e18b1502de0a0c02b810f02160c1c58f8b2116362c645938b29036211241d28840962b13b42758b15165a00bc64a8b5b03b62d340e18c9f827e06b2148c291193d3286148827a993f08dc13d4c9d846e0a0a074c0e916c1326e141824104fd2cb658a8c9903a2326c13f810b1659326e58a8291193313b427581c7039600cc0eb8b68988f072c5b4c13903590a5e08081d1052e09fa5b0c03101a12c5658a8b69169b0a446234b1599162d8458a81b1192a2d3264bc107185532560c88b02992701c40524b15962a17f2646c01701892c5658a860a991700cc6454b15965a2c546468c9184720a0a646c1db16b5311e6468b2c968b00d46234b3d82520f6258ac4ed09d212bc2528049009e043c085810702022de459e8b45076e0ecc1d28b1516ea31341bc8713106203dc18683d8991f16fc2c5c5b90b15323611c827a9917075c0d44c89806201e406a4c8788022c5e0c98406962b035c06c80db162e2c54642c01d00891666024804b0505145628a859899070b3c2004c5f86720c6a615c03101a909f625e8c2a84f709f402a827a8a97077c238805704fd146628c854a8287317c2a641418282050c25c4c818b76319a63fc4bd18f216ee28d85ba98fb00ec1914c7b897e137263cc4bd09f9317662e854c98ef082463ac4e1043e31ce2d4853b8b7214ea289c5ab0a26156c144451b8a36169c2704c7189960d92637c083043d31b625e84e098d704ec00a4c698a36155a633c4c909f9319608d828a98c7146c2ab828a98c3155c2a1c5bd0a8514f629e828b0a26156a62fc5bd0a71147e103821e8a2f145c28f4c5d8b7a169a62dc5130a8e08ca2b5c5bd0ad508062d6853c83e308040f8805a98b3003c00883ec98af133c1b341a783aa069a62ac459059e0c6a629c4f908ee16ec2de859298a31324627c2770461313601a832d05620c1a625c26509e902f603280bd005904f6208841b097104ee09d813d0971312619682da988f0cbc18340c580da0314622c2fd0059310e19b805a9883019406282f7005915d61e883be826f16d42ba4131826e012409843bf95f60e9457f43bb877e015c1dd43d182060f4419483c0987f01a4179c2f3005930f619382ed05b530ee13684f4987312bc61bc26709e930d60ec81a89867137c1fa8c318b5215f62dc857c985f12bc616c45d09e930ae26f84fb0b4e30a62de85ba984f13042704c2589861382611c35506ae0052610c1e308f5307e105827304b9307609f81d502f9) (q (ReplayFast.packedGroup 6 0x2c9406080f4818b027c0c384e909da0a9c0c4863515ea327c06281dd066e0a44237847d1601061e04f8533013e0f2c0e7809f030e18d45818af30892096c5a541cf813e073c11b833708de11fc0c38b00846f027c11b8533830e2bda11bc09f046e0f2e0c38afa846f027c11b8187167108de04f86350b56061c579825b079504460198c34813f027c575810383362cea06ac01b187d027e06a8111013e040c11b44f795e62bf412d84491959106657983bf16de2bfa04fc09f15f6066c5b9409f9962027c20c84ad094a13a42758af1033612442118b77074a13dc54a8a9f08c22a6220ccb0303362dea1c2c1b10ff904465aa81111962106408684b1094a08ec27484ed054e0e1220cccb108322d42088cb5509d213b465882a7013e2d4420c853302222cfa1c2c39f0aed04461438af1002e01740888384846f2d4c11b8b1c82232d6c25684a509d213ac1948333092a2d5c21581108a6713b407b8b3f050e2c2c06d85e0883313a42768cb1054e027c20c8b09050e2d641d2863e88332c0c57683bf15fe0a1c27b89f486ef00cc27684eb188e06a2088c4750a6503165818af315da112412d8418813f04442758cb106ee00cc0ec81ad013e0014274805708e211bc0628af0822313ac2768cb106ee00cc0ec81a9035a04e40e5809f00be18b204fc4e9196213ac1bb803303b206b400984ad094a195402b847108de027c57884350932109c1b78c3c813f01242748013000a12b425284eb02222bc421a8499084e0bb461e809f0059195627584ed006607640d481ad0272072c578805d0c5b32bc02d437796aa18b402b805508de11c465884e909d60ddc081865515e2005c062c435018a126232accb1169e19545878cbc86ef18b41bb810d16390dde27484ed19620a9c64f8b4f04b60ddc5ac83a5196d18b63168b54870725cc4c08afb16e20edc1d98971070625d2573cb5d16c613b42758b108c5b32c4589862d07a22d3c5878655191a2bc232ac25b196213b427581c715ce19540d985f895cf0efc5998ae6961f096c1e884ed09d62bd45b283a50322070c5a487fd036a3234587462d996213b427482a7169e2d4459f825b050e18b265bc4e909da0a9c4b982871611327e5798af515da0efc12d8c9e96272bc465b8b4f04b632c45a88af109da13a41538cbd167e017400b828712e60e9465f8b588cab13b427581c7161e2c4c1d287fd0322195265fc337070b0f041e18383870a0e0c0164b3989da2c0c1df8aff15da2dbc57981bd01ee2ce457343cb89d20f641df8aff15fa2bb41e5899c997b13ac18f4cbb8e7609dc3a94cb789d60c7c18d8017188132ce0f7805a9963065c5784caf866a2d4a655c3370521328654c83b514b116ae19585aa8b3b16742b0855f0519327e1438972966706cc3fe45778aee2cca634cc4d08550a4627484eb05212a565518a9b08ce2a525b7c25b09ee26a25b4c02f006a0c7a2d5c1d30b552ce606d8b68860f00d41834a1b9436271c23289c29437286c4de429183ba0a442374419850e25ea148c471083212620dec1cd037905f6148817c962b2c545b74b119622071c0d98b3898c700cc0ec81ad00260cc418341d5865612b4252803303aa0764237847108fa109a5b4c4f7074a1e925a5c39f13452ce6143825b0ff12cde0ff82a6966b066459545b981320d822d0c5b90b42128a2bbc57704e609dc4d44b33921227d413c89728aef250c13a88f88a5b15dc2964b2780662da22d2c2391941158e2d28562964704e40e341bd805e06f40d448eb83a6123a31ac03303a907460e8827e8c0f09d414445918b7e153e2dc854e8a57164429545c584b2156a0eac13f03aa06b22d5c48308dd15361db8b6a8a6f318c2a642598b5a16aa0c1c5710af21712085c209043d034612c810b166a060c64480d11645035606a8af681d3062c5b640d583362db2068cc890c0e13b425684a509d213ac31a8b27166e31a4153824b01fa035406880e9001e04a40e381cb035a05fc0c9805903b2108c1e08491166614dc4758967041232ea29bcb3304f224f44a485370766306a599c9c7134626b41d98b76964f181c27684b1094a13ac11d8173193e05fc12081c3167118d630384ed096212942758285167218d411d8173164d18d61428b4b0c6a271a0c1c259166a32bc085818319562cca0c1c18303aa2cca657c18302e62cca656c47513852ce6402886704ea205a0c1cb35021609645998b390c0e327c6558183100a219c13a8241102d060e27684eb030532ae59c84ed09d62cdc0c1c183038531a65a5897a966f31a4402460789da13ac019802f038e181a59ac10b195a324459b4b27993e05fc0e1410b84b2042c6548cab164d042e593810b09621294644818504762cd45a581f318d3219c13c87f296972d2c1398279142d2d2e4b3827512212cd60cc8b6c96630a24597cc690a99042e40281f303d225ec0858b271912271c25884a5030a066411d890104ee2db2593c1991675042e13f81071952042a31ac2771201096612c8634963f31cc10e4b1b89d213ac58cc3450929042e0858b189143131c1da84fc84b309646548c9b0216041c58c425984b232c243ec209043919ae083828284b306bc12c88a104f219ac58d887d16692c6e33581af19122c7c0d581a9001e2c1e02a8c2a914322842a685bd0b4e2c1c13a8b1a960f) (ReplayFast.packedGroup 6 0xbc01981fb17790f2e1038085043d0ef6017803101f102b612985d7015a036e06d8620874b099c01780311755036e128824b0b9e183410380db0bbe038e0428cb9043d036e3068207005e00c41338c250b5214ec32f821e815b094c2eb8bb7015a036c125826716c60a7c14980e3005e00cc1d28be1036e2ed21d2c24b04ce2d8c14f829301c600cc5ef81af0002002c13383cb16c5038e01781a1074a096c5df80e2874b06845d780e38c520ef430d40db849609440d78bb7015a000400580db053e0a4c14d80e30ba60e945d783cb0c550e960048001013a00bc065825b074a2ec40d98bd88ba70024000809d005e00cc0188bdb019618741d2c5d3010a1842071c02f006600c42ee85db0416038c32b826317722fe42a881b7073f080443e40e3806a00cc2f885e504f217ac0d0839f1815036e12880ad01b6038c1d28657834217aa1deccb910f90e96029804f008e00d400080330bca2f8c5c183a5005a2f941be83870779038e01980310bd606845ed40db80120944000824b013a02b4017803101b6195c5d680e31765195e128824b0012000404e80db0342195a071c1b3036a038c5f8818d17d92eb60178031175a06cc0da8bd1031a2f325e0c27904f92efe0da81b117852eee2d4853b10f92ebe0178031036a06c45dd4b77806a00bc1a2831e81bf0f7c1fa40db80662ddc5d780db01be2f525d7cb77005e00cc5d780d9177d2ede028804f006a0a0c04f46578cae17aa5d5c12901ed197e04180f88c3b187432f82931795197e5e28bab01b62f1a30ecbc904b62f122f7c4cf0465175e31c85d70c3a17bc06586588c3b099c5b181290cbe0e9c32c45d7805e00c42eb85ef04ce18745e78609178200bc01980310c5619a40d08bb9036e2fe2315c02f006600c45db8bf503662fda30ec24b0c3a18ac105814b10fa14e4642826316ea18240d08668979f099c0178033006207045e0c29f01ed175e5e08bd301ae00bc0048001006600c4128824b0bae027430e8085175a2f340da8bce97a7035c0178009000200cc0188251031a092c2eb809d0c3a02145d68bd103662f3a5e0c609005e00cc5e0860904ca00bc019818d08ba071a5e0c1f30381103e20784b896bb09a45ae4b7588ba0994017803316e92ef622b81c696f714d42a94b77805e00cc0188bb917de038c5e746578196195a5bac1f3038d2d760ac81c896b72d6c5ae4b6f89862dba5adcb5b17ae037c5e04b738a9e15125b8cc5b0b812d765ae8bf296cf2d9c1194b6f846613845b3c5190b652d961a6831e8aeb130c105821f0aea08ca5b1c02f006203da056c009009e02941c080ac96bb2f4c0718bbc96b7036406d8bb0828b05140a384b896b3131427d4b5787be30ca5aac3fb16a730c426f4b5187be0fe25a7c479169714542d74b49824e30925a0c3dd07c2254a143c4590801079601380148347079414381a2967f06c40d24b0f865a2c3a59dc49b09f12ce6100855a966b06842318c0c966709e46404b2d808603ea592c3dd07e92c7628284f49627118c27d4b118a021622587c2b105b916361f985670b192c2e28084f49613150410e4b03893e0fca573c2cf06c12a6626b8378952b141c27a4981840e313a4bec2cf080d19ae2a882010215113e231844e8cab13cc278848e8c7f16a4270462d8a1213d22f0c09706c116f61f383e5002916d608f83d8824f1714145411f824e047c02d45ad813208b22d5c20904c5169626e825984b216322d1c25909c1167e1ef84508b37075c33542e985520ba416d458f96ce0c1a20fc45d06411076026804b08dd01de02180f680eb004403a807705c60ad620e841f09710ace1f684b8854b0ad415984b8853b0a9414e84f4891b0c9c16e4299853213d205dc0bb0139121e246848709e9162622a84f48b0f043c0ef8c4281d303a40664585841209722c0c32705b5122610e853b0ab20a22242c489090a13d214ac29509e90716080827e8383071427981c08aff0d0c24c457983be09fa2bbc0ef00890abe2af828a855b0abc15684b88aeb150c29c451b8986146a2b9c019188915c62d685848adf16b42b745478b5a151a2b3c5ad0afd15862da85668abf15842af45558ac215522a0c5610a8115962bc85708a6b166c2c745338b36161a298c59b0ac914ae2cd85808a4f16f429345298b7a1622251c5a30945149e2cf84a2875b15cc1d645239952326a0d3c033034d06b601981ac835300cc0d441ab806606aa022c02f0089034e01880d2818b0c0c06245218562312227bc01b188111f622c84f4817303fc05c8c928833166c29843cb854613d422c824b02d90efe13281c2870b142c625438384d20a4622e81c2850f14d429442378a16099461641cf88ba0c6a0c3c52b0a4506061a1831a81d316d429040c5813e169459a409f813e32240628189163903166448ae8813f027c062818915d5031604f80e9013e06240c3825b0302031404f8635039e08dc2938af509da13ac57781c3070908de1df85751955073e57a8afb09d213ac581841907a2125427b4187813e18d45964181830a027a062c0c501d2027a062c4e909da061c153809f0c6a13ac0628afb16c62d045ae8ae7050e096c00b805d130225ec1c1818116ea118c233897d12f210d42484181802e18d427684eb03ba0cdc148846f039e06040e141cf80d20d0c016806909da))) (q (ReplayFast.packedGroup 6 0x233c1d888c29af30ed41d988b69aef06341534d75820203d26b9c047009e04d45b14d7181ea03e402f813499cb33941904d6f83c60a226b6c2bb00292efe2318bbe9ad704941534d6989aa05dc1f18433084531be1a784a118dd359e2298b0a96ef2ddc27d4b4f969e31b26b2c42708460cd416d443188b210c25edcbdb18d9358e1db84f898df31bc1b04bd988b20b3c5ec4d6199460c026afc62b10b935762628465076a314a619c14d097a30ca6adc4bd0986259a244c1e3029a1222639cc73044530ce6368c330b52127c5d94d59814a0de23cfcd5907561e7a6acca8507521eaa6abc7f307961a326aac3ab0e95354e3e38d5187562ae2671c3b319c5353e13b88a09a9b0eac4104cc9810a04546644d4b81220e526a4c4d507d612e26a3ca91074e2ab26a2c01d00c201126a1c3b7076629a26a0cd3f15120ea43d74d3f874e0eac3d14d3d919e0e9c46c4d3b807e0b441914d39918e0e9c4684d2b9a561cbc1d488c49a570e9c1d5872c8edf25141d389388edb0e9c3d245678eda0e9c3b743f9876e2982100c2010ace088469583f89a6f0af41b04d358106147a699c3e702a6100a216c45307c610b42004d3187c2345a697c4d3097134b60b883eb029134ae15e808306c134a62ed82229a4f1c9c1d5889c9a4b0cc42494d2384ee309466e85a7079230a46334d21823217da68fc02306c1175e28485d68a27144c26f4b5396a61872682c1e11a0933ee67d8c8f1a391e7e1d3879e9a3b119c26284f89797081c5e54d1b80be011268cc3b509f1345e27085af0a66103268ac3dd097e30ca689c207099a149a688c3e108ce1032669c45f19a61252687c5d3044523ae47584989a1b10ec24c4d0b96ee3342684c14d163f2c7c61241a783fe069a683c34507b13416089828c9a070d142474693823204543494d01829a1faa67fc14d092f081c10e42b7856e125a67ec14d044533ee1f08467089533e60898cb899ef07dc0e14cf583c2070a664c277199133ce26089e899e30f8c216840299df0c94198849499db0cc423842af855e171a58fc207163d33ae192834c99d3042c10f820711f9339e08c81150dc929261328a4898e731cc2714ce5860e0c9419146c38d861dc2340c1190d01338e1da8a5699c30b442f045a3897a168a66fc2731691337613b8b4899b70b241b0838f013933660078011035a01641834cd7820e09fa66ac0c90b55334e0f0828c8a5314a42c94cd1899209dc27d4ccf8106032407c42b985720c1a65fc3450a0e32fa0a1c1430b0932d613a8c6d18ba1612301ccb50215169625f85a50c0510c61658430999b01b41a64ccb963e138a664c53d0a3d2f662178bd8998f162c662c59508ed330e262846509f12916231846714892ac6231846715613306231846711c532fe0fb849497ef2fdc1464cbd96720a3265cc50707b132de02a81349963118c2dd4caf84ea26da524c1f30395290e5218a48995b10cc2014cab88c609f264fc5350b8613ea64dc46516b12c3613a8b0c992705742044c8d897a30ca640cb2703951b0e08b86c28ce3046c33841f583ea072a63cc463178116462c884fa966713245994bd3898a2f4a03ac33500e915ce03485728aff11542bf4c5b84ee319a5b0c0d300222d8402b8307020e027a2f8c2690be1313e0cb819b09250dbe221830085d30ccc1b782e898970784153457780be15da624c4b5084d311e23d8b4b09c5311626584c1098e2b72621c4d709aa0b7a620ca43148e11845264a4388ca118c5214c3f89720ab461ac3eb002916ee25e85ba981b0aa42c041a78a12125209fc13f034d01fe03f8c2a87830cbc1e04bcd84da11b62838bcc88d711ac02c846c9817008402242f980360be4016462b897e0f7431584de97f30c1c18f45bb8b7613e25f8c19917e12fde2e284e297eb0e6c0664bf383c60a325f8c18d08052fbe07784f497db0f4c27a4be5859e10045f1c4b306c12f861ca8bdf86a60d825edcb4b08ed2f661f1840097af16bc271429985420a625eac1a1183d2f4e232840c97a3119413b8b58979f174c1fd4bcd88ae13d25a1c4c315f72d0c28f40c5818a2bea5e5c4dd0a4e169a5e4c3e3080510a629d8222884b10a42538424978f0f7c3154365894212741b24bc58c56138a5e1c35315cd2efe25e84f8977311740218322976f09d463c4bb5833212525d9c53b04392ec61ee83f281b7036c2714baf829a0fea5d6c53d02152eae22d84f48913081c24445838b062c925c1c4c508ca314a5bbc289165b157c2e3456584da2cb22a4c5650a912dd61f184268ad331841454563896612dc0a4405d802e017401642bf860a0afc2b1856896130cd416e4b03809a012c2384497857212e2249c49309de125a32fc11b024f049c271412d825a0d1c1ec46578606112a315c5a90c5315f41f9462186a6135c25c461d87be0fca218c3e30861186e581821e8b1b118c1ef858d08951836108808f0459180e23083e1089517fe136845d0086071a2fbc277051517d61ef83f50b072c242c145f1805e00cc22d8167039110c621884008bd730a427d45d9829a21f22ebc1ff0931172622f84fa81c7058420140db8b5214ec08540ad84a6175c05680db16ea17dc2ff80e3074a0e9c30140e3849617d412885c90416038c2ec45df88aa2dda2edc3f50ba714ac29f40db84a6036c2eb45cf84ca) (q (ReplayFast.packedGroup 6 0x78472c4e998b52169c5a982bd1cb93a5e04180da9d2b05346e84e9388663a461f18c8388b2320a201c15d08b6100a747c4f301ed3a3670982ab013d3a2e13c820b04b93a26231844c9d0f116420441d9868a0c6a036c03303b201b24bcca1112f209e44874e8583b206b2741c32705c12cc660f827316613a0659685f69cff077c2374e7d801e027273dc26701ed39e65b08aea817701c405d425f8416097a102c20504bd35c63ef810b100d02ae08680aa8f5306c40d146ed8f5219fc08d877281ff35c407f80f485c70cb415882e28cef1bb408d81190ced1bb635e81170ed51a1634289ff0d92045c3bd46858d0a1ec408a86ec8d0b046c08c8684995b0f8c65643bf88ae0efa678c5b3184d009e013816c8b87118c66280de85e714cc2e141dd83fe1424678843b09321244204832b08e22c0c0ee819d04a2006c1794e5987be14ac29a8e5907e939de13281fb0a120a9a663ccc7089534960138d2496e313245b88c669ceb246c1d3891c9cd339a42ac4e73898231da738c4c716e22282737c0c91ccd39b65968e0c9cd7136c12b4e698a9e399e104825e9ccb0b241b04e63878e11da730c5090b112d2e23c8b4b09bd397e10485269cbb14ec1048c6f0a4d396e1058273046139666d0814b033e070a72bc4570a1207ec2484e5589720d741164e2f828a06b220fc043083d0b5621b82d48baf110c2eb4d8188a6360259ec50b167925f622c897c997b116c71741f9989a027a0f5ccbd0215016e0fc81eb00b5394e00c802c9ca309a46164ca584d213d2036c06d1949393e1368c2c87f7052c1fd4e4d8412392e0428c749b2f365c70640e387c6038a724c3b318cd391e02a805708dd23ae16788ea99db09d45bb48eb88a6141c1a288eb091e10b4676831a9c8b38f4229843b1a660b3c594840109660d8404680151c8700bc01a8320891b2c3c246831a9c830e9c51b40f3806200bc023804f01e538fe10482750a79359626a81771ac92ca61f28b289c7b114c1698d809c7705bc0a44dd9897a376271cc267025203ea71bc2750d2938d6087827e9c6713542134dfd85a637f2718c3bd012235ca717c3e702aa100a716c469035932de0258cb69bf303f46154d439a8637e45444e1b866e11c2707ce0f143937861ac82ba988b31146f041ed8392072c0f681ac811709ac07d80f70116386a0dcc1a1037109860cf80c904c138ae0d882889c530b1c1aa83609c4f06c42c24e1b80620052692c0351c350cfe19f8d249c4b09dc13a87e49c4709d412f4e2195ea324404f4e1f884a376c2904105839a06a203cc10500f2029270ec0f701f600c464b8073192a009404f8e1b8556005270cc1fb0395385e0eb81ac9c2b23a43f04c978026003c6158c9700ae384e183809e8a7b14f410e4dbd809236f21d1c54f0b420e8c12f4dd9988a3762708c1df08e1033e06780f501fe0202701ce0310d9260626489809c1f2734139896c9c1b09d41454b09891a2c242494e0b897a2d9c6364e09834237a26fdc4d51bfe12e26f6cded1bf5381e13a88f49c0b09cc4e3407d80fa12e2474c895034223a2701cae303422732700c20f042200526fec26b058e37f26ffc213042a00522a5c54b013d37f604c8df69bf725fc13c89149bf30ed452e4df78c1a08b410780149beb271423389be98e30d441db8c709be7010c18f4df184ea09726f7c2730d7537b613b827512092a660518a989bd7151c2e04dc3897a370a6f4c87d04ea050a6f3c209040e23ea079c13501e537965dd8c6c9bc709d464d4039807203da6f0c4bf14f534a60a68d288b1f163c18f4ddf84ee09f26eec57d0c39376e2698422979f2f3c10e496b897a130c4b54dd7833e375a6ecc4c514f1375e18184508503012c02482809bab21840a688e485530aa416f4dd387be112a6dac4c71b69312e6558d8f04e2312a6e8cccb093e36ba6e7c2770511373615e862a9b9711842064dc990d205344764cc58afa33126e3c4c904ee371a0c1c4c7030613e26e3c4631b8b078c5bb4dc3898e1324499458f865e163a6e0cb2d09f50abe13b82af19a136fe0a688ee9b7b01341e14cf9875e33e26ddc347067a016a6dcc4d3097230d61f48c348303115416481809b6f0d546d44db58ad636ce1a883b706cd36c62638c5b0307060c1b34daf97ae0fd22ebc4550686175a2d1c8a10b4617026d6c1e318420f341464dab984636a616183609b4f05440af801485ab13540bb83e905aa109a6d2c45506452f5e2958bd6986330c42714bcb89862f2a618cc3101bd17ae26484cf14d5164e2f585929a1709dc2318d0a957b24dc13b8a8a956b00fc07d4ab195622ad455e4d93829a364a6d1c0c901e9323e6d08c8f09fd2cee59d844c8b3b0cec2ce4201829a080264fcc9f1b430f7c2264d9f829a17d22cec59d08f536760f18c210aba0a226cdc3a7113536666328d979672087a6cac331056e0c1a6c9c2070b05157628a855c9b23046c3444c5f8606317a6c7c463169d363618182bd0635330e1da8cc29b170d441d88c569b13078c23c4ab588c22ad26c3c46508f110161f1840499e3114c6784d8588a610226c1c46308ed360621d8163081135fe10384c304612d960178035008e014c5b246e1874e1b826bec4bd098612fc4b04d7b87c211842264d4b8986130443944219a960d820bac427084205d42374d799af2) (ReplayFast.packedGroup 6 0x12f452f4eef9a862a92776c0890126005270cc11b024d2e062208b809a1b114c6864d19898e34626b5c2671ad50cae037832a85971174165416584d205920ecc45503b10efe0fd83be988b136c62242fd88ae3862060c2fd018139fe25284ad08d6109c19a8c4d1cfe027a0f6c45703d93bae2608d169c3b13b470e4db3898e36ca622c4bd188938661328e189a93084c6a4412d8a1604b2606c521181a0c7a635c02318d53b1e25384b5095a3b1a362c097011a30d2340c681022e046c3ba46818d021b122e2c5c518d911ee0f0833908f53ba622b8c3a979309cc6d14b7586a60de2268c1391d0910662688bc902fe2dd20ddc41903753b9e13c820b1ce13b960bc81489b47082c2f74b2d898e09d43038b2d09f9324e0418da287c70f8c4be42cb859610fc6494ee3822a3832093c275024d309e08a8c270b8a3832770c355002236a2683c5071a0d10361ee840c8b0712fc31582bd18f616a472e85a687eb05342c1422187ea174c1104edf9dbe2b6c2338ade9dbf118c2328ad689072b74572846115c50cae19584829a9b0fac0d641c19d0a0702662c463198a18722c9c59308ed01ae0358134844308241104d0f9a1e2c92388c71107123532630cc6104613b7613c88089db7082c2d04ed98a2a14fa76bc7eb049220e2750c14d0afa14ec75083f4879309d46368c7f0b660f242af8e0c9dab09d445041f183e2142461e4e358282085a13fc1df021e09fc71a82671da7325407d4d6d812e0d7c6b64e3583be38d213fce7b04fd0dc61b880aa98b300441f68c59000a02725c0c50117012f3e1048bce9da30b2c7434b4d897e2d32197c32f1c6d0a9615282da9d9f118c6d04ecd930e046c4b74ecb84e609e44ed46318bfa06843184133808e013c0994b7b834235ea359c44d16f609720b3c5bd02ce1aca764c26902ce37da763c2a505bd3b161d388ce9d87350c55f4b7d802606aa060c0c116f93b0622a8a949d7f09cc08a8b489d7b0d4c1aa8d649d77142422b81fb09313ae61348df69d6f0b441b04eb5822a049a759c26d01e93ac627180b10a2e16c2757c4bd1c962a2a739c3450931392e25e84c106f6297a71bc2ab060d00460088007013930663e4808511d9303e60c8475181d382e16483949bcf39941ca4109821230aa678c2c9064500a61668028995320841d3881e98930d8415e8b5295cf081c7254ab988c211da4cecca904fd1ace22d8406830f2b9c55c84d3030e2ff44ca45ad84162dba0d2c26b0b59061e2548187133a1acc61385b10a2e31240d289ac98930d8404180b2834b061c15e81a4933b061c26984d109520e3c21082bd135a06964ce82cf1355061e5738bfd157103367458ca7034a061c0664bff857a0c0c20f4bfd84f2082c7054b5183423a2a1fdc2bd07f52b9e26a84d3125612a457382bd17f92b9e26a8ae7128a12ec5a84bfd86c2020c04c88771ce623ea5a8cb5312912b9e26a84bb09522b9c041809910ee379c63a4ab995722d4446c4ab99572116426a894f040e12ec55c84e10b5214ec624821c95732abc25d84a90956134c26a894f157223641358099045a052c1b082bd16a92ae65358bfd06c20af461385a90afa187455c4bfd840e29ac041821f0a8233c25a8cbfd0b52026413584ab045a052c2be84a906c20af41678aaf16a22ae25fec4d3184e29aa0b2c165013608b25fdc11503c62ff45ff844917f536ae6d580149be70c6c1908d9780c60112656c45d1be51b2622d815d195918b6133862c8d5b365c364827704f21ab261ec267054d08de11b834c8907120c1a6407d854a0b7203dc07b00f919ae1588c3c83cb0ab40f2410d821a029a0f3c1b103cd10563358e66881f10542074e258f720ea45494caf88ae07dc7534979995e281a4b0c979138209cc4b04e0f92b2282413989b891ff23fc486827912ed23fe13b827511f90dce4bc827704ea23fa1b6c37306da12e26f7cdef0fce1fe413c881c9bdf38943fb827310151b266cb8def0d91365e6cb86aa9bdb37b47074e07984a25624bac90b04f225d26cbce370d2d34be43b87ed029a251262ec27504ee23ea5bec0691ca52d7613b8e068ca7046c0ee461586a634ba308c14d1c110006000800b02da2e3c5be40e388b2038a2f3c4591b2d17966128c5d183d022e017803316b90036017800d0002002c3298611011617941d385e68c2318441d385df0c29179e2ef85e68ca70eac1d485df0ca53a0601780311cf5365e1678e429893052c6564b8f8002002c5c74b7d84da2df21dec26b01320ef25dece8118b52e3e0fb816c970307dc2484b7d805e00cc5de41dd8412365a0dbc45303b906d61678408836706dc0d98b7d03622e020d9c1b3036a2e3a5cac189084d2e362558c4896ff00d4017831c836f2dfc5c681b717293ab60098011042d38b60bb81f708ae10d40ce824700ba072c0e084f1093212440348e2d000a00b25f1c2cf17c625f24cec4c116a51d6e3ad899d07561d623adc3a9074e1d6a755c7a507562a2a2c6c323063e0af4181858c8acf159c1d583a913d5048609080910ac905561f3815512f93aa60ae897c9d4f09a40ac81c29b8309d46e08e0c9d4b09d47348e0c9d470c0c6e94bb38afa2ecc24f83f69d43127c10e457f888607dc2bf4e9f89aa08ea74ec2090342098a67ac273183e0a240cf8cf49d330f7c74c84de9d37)))) (q (q (ReplayFast.packedGroup 6 0x2d9c48e8e190b461a641c0891896cf0dec7074a1f875e341a367c787075228aa2a4c1a1193d146e1c586ce81ff03fc4c889250416294c13c8a2b0766287c1bd8e4087670edc5b8425f9322294c515825f074e0e2c51b425f93b224943678205143e0dec51b811b07662ef2102c2791b6615246d140ff81fe081412f851b04162d9c2618789116a31d41d5808514720e2c368451b84be249c438873f0c063d9c042838b0d31097e47a88870986081c63a8755071638da07fc20501fe097c28d8f711e9a2d9e13c820b09862d9c7b94f4d916a3a546e88f4d10593dc64938871186637447a687e88a37099c520891f115a09e428d86030192020c07a81291449097e4c48887132630cc6e88f4d0ff503fe1028ecb01fe3dcc2d3854304be3dc4261820b04653ace0898eb29ee33dcc2d4854f124e21c47b88c330c06399c08987e901060324759425f9ee6169c2a18ecb11ea35fc44342059ef608147ba825f04f2273e3c483a91459097e7bf89cf0f0a31b42d4854f1efa097a4e7c4c309ba31fc65585a90a9e273c12f4f7f8f123dcc1d585a71472150c6d18a2186f628827bec0cb14513dee1028f509d9f06847674205849608124e7c39b144d0fee1b083fb1bed08161028f75013209ac76584c309ba16a42a7825f019203d40898cdf13b631fc1cd89ce840b3dd4491824b1d96249c63685b30abe16a42a78907013209ac7b886070226078c07a87e9019208147954f75931e092c4c98ecb1ee93de60f98f778a1604a461e4e9b88c63a6a7baccab13192cce1cd8b329ee7137c63684c3124d3dc649389250b8a241a765ce69120e39a4765896e9c1f249c492890711ea246c48c83b71c1d39a6734827316ba249a3bec3ab0ef90ba617484249edf0eac455458387ba160a7b6c3531b713dae08a8bf29ed30eac51b47698ed20eac4e84f678e7e0eac48e47558eaa0eac4c34f6586063d8e0d0859e9ea31cfc1d4891a844b1d541d4898483cb3d4451b4081844a057c0a88c23169602040f24f61897236541ad831a825f013402b812e9ebf08246cf4df99bf203e27aecc2b1cf53d6e1d389ce9eb30b0c00a447b88f62ee27abc4970a3e052c0418d049eab0af45e5cc6f17953d4e2d9814b0106157c6824d7b829a2f3a294c1a108c235ec2948d888ad309cc08d85691b453d266708daa9a0b15946828f1c9e7730c430c4f1184da3cea07fc989147e28f44e9891f1e9222b203cc07901fd3af62598ebc9aeb12cc25b8f10820f13dc02e80fa8203013c02a8057020e04042da83171d1d32ce0838d74944b28bc1d38a2483fb07f46594f5187561e1a5d6c115010a2eb2110c14d04413d3e144819f03c217fa7a6c14b1e793d2e22f8dd296df082c1398b6e9d47117c7514e6f8a9e39bc07a4f4984e6130c1048c750a36144c5a480830192078c0898eb310453d1e0a58a489e8b09243f44f43849223d27a0c455186d3cfe18181d89e7b07cc78e4021804215da091c1230ac93cee22e804303913a6e28a8e9b08f13ce602180f89703115c5c04f378b2a36222aecbf30aba36226fccdf901f507b6021856501f207b40078df880e301c4053407b80f6029a79ac3e11b952d361048b4c9e67052c78e4f2d9e5a08b2797c0991e5d3cc62308d889e5f0694796c4b706c13cae0ac81a49c5709cc7158c1e9e5304547584f2784da070a792c1f71e393c8e22f8d889e43020c5f14f1f83c23c76136804308ba072a6bcc457194900e60928038982b120c60a4be588b22f9263dc635038523166bc8c7b11893c6e3e687a3076e1e5a78cc9e7143a0edc4f94935898224d25a5cc2306c1113626f85a90b162d2c0d8844c84b312fc23082591a2a1ea45a54f179e2e275a1a5c34b09293c5e5278a51116232d44c74efb8092015c1a64cbb99763bec3b34c7b91b20edc45c43f987f22aba5ddcbbb09b9096663d82591af501be037834c89073b7c2414da78a0e0d1424c831f00c2302a1aac4b706aa0d5c6d381a49e2b12ac25a842298170c7c605831a9e27010c22e8ce49e230a94215476d81921db2630cc6105153c3e1d488ca9e1b0ea4463467b8cf60dec136837f1a81343613985371df91eae1398c648cf719ec3d58d0d1e1a0eac63b83a91d5d3c363d5867b1a1a0dec1368f0d0c061ec2786c7ab0cf6343408585410b660dec1368c6d074e3aaa3bec3a70ef93c2e1d48a8294471dfc1d48a229cd32d744c947ab86f609b41348d2a8cf70dec134826d1a560994136837b0ace0e0433d476d9cd20a2a33dcd0d04da19ec3d58f0b1c321db2785c26d0f5619ec1d386788f570eac33dc37b04da1eac36c83a90cf51eae1bd826d010602141a983610f560b3c3d347ab84da0dec041808506a60d8415e84e30b5215f430e87aa9c6f1d5404286ae9b0b0eac4464d0d84da0dec3ad4cbd866238da0e0c15d03ee36142488cbd1a1a0c540e045c58b8a0a2a781cf030e713c264d483a90ecd3c1e1d4875099773bec65d4f05829e056c00a4efb9df61dec13c873c9e070ea44674f0187561cf277fc08501b5306660c87029dfb09cc12f4efb84ea09cc3a846e998522d62340c68113f61eac08a86e8961b052c5864ef988763be206cc0d91c193be60ae8d849c1f09d463f48ff91fe383a77bc2751ccd3bd613c88a098cf09e46334935898612f449a4ef39b86133c4b64ef18982) (q (ReplayFast.packedGroup 6 0x328c626836e801b011c02781350019185630a86ac8bbb0b3447f86b4810308fc125808112d6137c2d4857d1f1617741de809906aa0d8415e861d041f083c4b145dd92d6137c2d4854f19c60ea42ee420f95c22ff44e141a5877a02640d283550c1a083c7a445dd953627c449f89a50bca210a160cf2f05820692040c23f01010fa637a8a091d6a1ee2040c24d01020fa2228c27708ea308438d8eb50d190fa62ee824b126a13742d9855f08a20fa449a84dd0b66157c5fe897b1b9e20122eec24b126a13742d9855f059a17744b386ab0fee245c5a98b5703c60af40a5828917e63cbc30ac1151975177626e85b30abe169c2a1881d0bba2d4c5ab82bd02963cbc32385e517e61d9c08a86ba8bbb285c2d9855f0b4e150c6e7881c88a331b42d4858b097a32ac2318d8f11fe37bc6d08b5703c606843d4408186f602021f4c90110761fca040c3810101023e75583a707521ec2040c24b00f301e41de85671f46177203cc4e30b52153c2be824b04f60d4c26983e904d602641b080790102027c626832f06f1020604c824b06a6134c6d48e010102023c30a43e989c616a42c5857d04f60d4c7c38fa5011e185404f879f0ace1d6c18183df1f463814228408f87b60fa41f583f3011e34da7d2cf7b1f362ff41664fa3898613742d385431cb61d6a7d0c747075224e27cfc70d07521ff27cec4c309ba16bc28a85e518420cec4d54e0583421fb638583ab0fd902061de8e0101320ef40d2808101921dbc7ce820b1c093e764d583a7133d3806107808f1d6e38026aacd5512913e1e1078211044e3adc6d480149c0b098c77e8f86907724440f18606903b20744058bc91075373e0f182891b9e3812732c275195526b64fd8a65179226b26efc4c309ba16a42c58b5707be32ac6c78e8904f21ea223acdcf08ea377a5cac437172a0c02313c3bd1cc917762ee83ab0c4d03762f28efd04e6337c06e8da30e2501ce0948e3900e639ea68cc4631a313c2e78587a7074e1e72785c3ab1e153e6e3ae83ab13553e662318dde9f2f13bc27881c29ccb02641aa8e6482d70264797815786c205ac0ab4ed182c23b427c7c3a9127d252e4a583ab0e99338e3a687c30e3a1ddc5ea8762994b1cc41d588d098f70eac3ce47ad8f5a0ea4543496188c62b1a0bac4a9096605d2240c20712050fe605986ac85db338c1fc41d588ae07dc0ac8caf10e618d4176842503aa1204652488990fa125c47e487398f606721b9c37312c11f5e30c889911121f5c5ea88729ea312fc7c74d6188aa0d0c1be82c903020c8c1718d60859b3d444ac42c1859a0b0470041f1963e2272024c04b00920134092828303e13e566e98a168d3f045434f47e78fce05344864f93859e3a1a7c8c26908ae32bc0ac81f7183a072c0ce824d00b93e3e26084c3125d251e3a483ab128d070622b81c082af055c6114f8d82e2308a2bac4db0ae93e2e564895510ae26d42f28a049f1336f41ec4f858c321f7c4498b5111dd35e66bc8caf18c7318c04f4e1980ba067235ac6b51f092d26486894512b21a8470c88fc8d6b2d245fe811b0d693e1e40a8a03034225da7c2cbfd13553e0e2a78f8194123dfe40a8a0316a225da691c7710f4e348c3dc4f7d875627da7bdc747075625127bace4705053dce18a8e1d1c4d3dc622f8a249ea32824566885b137217960d085e49e9b2d0c4ac4ecd88b605740da42c587ca0b141434e7387562352373c3ab0dcd39be1ab8e0e9c6f0e2c2104e278a1630da707c16302a6005214ac3e507ce023a147c28f0529342609783d888d309ac54a417b89aa11a40bd84228ddb1bb408a81190dcd195e51284550cae369a681cc6d0b66157c2d4854f04ea379471386068caf117c32b4cf787561cc2624c3ab0f210fe61fc8a8298770b245a54b7180320d8259cc67b0391023e04d808e944b141c22a8d029443141c3574a1f8b0e341a4c3c3ab0ed526164fb83ab0ee1260e19382a4924b0edc5db491b933a384a2f0c4b71bfe0b342f0408f811e005248cc8e10dea39344dc48ab8ee20ea44f6481f90fa2ce4303417982f238ca368c08d169518fe13a827c8b4728242d189e084bf052c78f40ff8aea1b3c2ba85ad04be03fc2848575124a26445298279147e092c4598a4b03fe3ddc31f882b19fe06840a1463f88ae30ec0218c988b5b28dc1d38a2a84bf097c2bac575103e18fc2d646af88aa39ca31fcbfd044916b640f85ad0aea1e24357878909860e2c368863f0a760f2c12588b4903f15d47a846af875628e22bac5ad01fe15d43578c6d0b4e30a473a891904f228944558e49123609e463685a90a9e22a46f28d090b0a052c5b8881e923709e463685a7185239242d484bd144e0f7c48d8eda915731b425e85a914660f7c76d891b19ee22aa48dc34f0132312248cc987074e2612357ca39074e28b22bac5ad01fe24642ba8983143d15d64c986af04e2099c094824b116a288410585ef0aea15140418e6e923316b407f89270d5e09c463f837b12320edc48d4b71833e0efa50fc129143e31fa4c1c2710d5f07fc7bb4699877a0d522d6c6990d5e3b2c5fe85ac8d5f03fc76586990b5a25bc5b889870b46260c1c086af1d9a2d225b8cb7112dd16b62d6899299ef14ec2a78cff10fa3a2c410814b033e115c1368cf696e3337463f8113143d2d9e13680768d333b2c49388f5120e) (ReplayFast.packedGroup 6 0x13742d785330b66157c1d4825905c224fa12cc7f10d463dac4ae41378e9a1d043d48748824f1d2c3528911022a259c093890080c302a41aa845104b20da409b8f5109ba16a47c18f5109ba16a42be861d057a0f7c2c583a912e63b6c1a783610136115400b81d9008a0c0c0308f4b06950da67a884dd0b52169c2a185b10a2e04dc2a783a901ba19dc35841379ea204dc3b8877307be345c233877a826f3d4426e85a9081a13742d3856b0a8616a41f083c50a9e03743ab8eeb06d60da42338397077204dc1d6440d8a9e1c645ea875e84b33d4426e85af0a6609642f4867d081a13742d7853305c2191233eca0d1402377c50845e99ea213742d78515075217a433e86b70d163cc437846b789ba16bc29982e10dbd19f67a884dd0b62145c33bc115016917a67a884dd0b4e150c2d4854f01ba0ea44d042599ea213742d4858b0bd21c3c3b887730eee2dec12c45e99ea213742d785e90cee145429984610f523624389467789ba16a42a78ce28bd31ef47cc87c088a302a41aa8f5109ba169c2b584510bd227945058a030c560dac1b482bd075e0d3c00b8d0716420d822f4cf5109ba17a42d9855f0b52153c33b86f70d1a1bbc68a8e2b0d6d19de7a884dd0b4e15ac75f8115137626cc4cd862b1d620af41b48083069e0d822f4c5a70a861dd43c98bc90ec1114605483551ea213742d9855f0b5e14542f4867708a23afc08a880517e6270a228c6fd08a21c0233bc5af0a66282c5018a1307ba2f4c50b40a989b602a412b460d8e6610cc3d940a98152136c1868394890b121418d45f18f1a1e6433b8cdc861b115c0ac81f704d2072c2838a9504f6027c6bc830c8153136c12b80a902cf05740b382c705a60d7c2f8416784d218340b3809b1e5902a626d80a904ad04d658f82bd07e22f2a054c35509b63d4426e85af0a6602a433181350729198e4aa895112a61ea4496413589b611147a884dd0b5e14cc2d4857d026a0f4e4ad896307ba2f4c4b340a989b602a41ca432d8cfa339c36189f681530d540548f5109ba16bc299832d07a62804206ca050f5227821e9cf5109ba169c61485af0a660f4c3318f990f522b1a1e9ca6d14de2f44539432d8f6a1bbc5018ebf136502a60ac835509b611147a884dd0b5215f405481358c3a0af40ac82691e5a026c01e845d005a2c0409a42e188c21032054c2690c1a02a426d84451ea213741e98a0b0c562fa415e82e1065a3a0c0e743d384d20f4c56a86fd0f8618ac08a82bd1d6211d60418f2c87a7169c61483d30dee2f4438043d38b66157c5958e5107ae0f4c5ee8beb022a11d43e347e5896e38020e0c43b038107b613681ec8697141c1a5403984ca00e22dbc4c11de507d60fa816b877a05aa00bc3451b49000e2db800316c213b400b80191bf110be1ae8d6c883310bc20c45f18be23b223d8c4c315cd059e2f881668f53132c79a47678afa3a541ef861d0fd61f9415e873989823972398c35706c11a7e27185a70a863a5434f88168e5f16a42c5857d07be187435dc0df0d6b0af40a586aa8d5f34140a588888d5b150c10382348d573c446eb841e8d3f1fcc41b8bc9100919f63b8867d02361e9a349c6730d2e1cf408b890a8ce719cc1d5869e8ce71d1408d86728ce3349c34986710e5d191e1ef86568867138c2d4853b0afa0f7c7aa861c880b1c9c39a8f990e710fe66ab871a86ab0034735420f9e1a1cc20fcc433080907d61de8dfc82cb12a46ba400d849a003201ec45d007a07d2003c007004b01040128ce4801b092c0064079839601e40e4408b9e223c7403cc1e9035900360068079041e08fc13d835309a609a40ac860d08ba022c1fc81990c2a0e0c0b28c351eda07e41aa420f80f210d4006823f08ba022c364843702b20fe40cc861504d2183422e81cb008230d41c18f1d04d208b4041893509b6137c2d4858b033e09ec22e839506be191c2528bed06360c0c35686ab041e167c33146ad8d5a167c47f83e88d5b1c043e38967142e3afc4e346ab889e1aac5fe87610d6e3ca44bd46ab8d4a24c43a58901184e2442323c22d06ba0d5472a8521013d185625b8f8686ab12e4631842a83ab0c1c18d40e39d0a109203cc24b001a01e4071413586f62fb418d85211741038e1fc845d011609a40ac80e3047e136c306827b03aa3cb404d8227186a0d541a981351b710d561ae839506aa387c04f8bed06350fe60ac8635030a0e0a1aac41d005a2c0415a8ba083ab1174045815905860b441af8eb8826b39fc6ed40e388ae07dc040c87300ba072a03cc24b001a08fc134815906fa136c13d893505923cb47978083070e04c403c850d03ee0754249845f09ba16c428b83f904fa1a14600407984d20564306845d01160b24796809b186a3944252809f160231340608b94809f09ec2868e5116da159c027808e801b003421980e2801b08fc126800c809f31741d58cba801b092c0068081086a0dec1c3804f04d60ef404c835506c2041c5808ec0809f24d426e85a90b1610d40278455144a369c22f830300f209f447f8cbb1ba60ea449e4079859a374c4b3404f926a13742d9855f0b52162c2a7850708aa28946d386af08be0c0c0f0804f00f209f47bf82791ba625ea03ccf950599013e14686150511003603c80810432003426d804f01320d546f3404f80f2136c1ca808108aa0b241a181810646))) (q (ReplayFast.packedGroup 6 0x1841fd84e30b5216cc2be858b0d26157c7bd87ed08aa187406f8353051a0af40d883610b3e026c181832106360d2402240b39ef61fb474a85e8801b39ac0b380b31cd6056400680610cf6013c09b84db07f6138c2d9855f0ce6117414681e11d4e072c60e837d088a3862059c4e3009e04dc0308e6b07f6003405981310b52162c2be8caf033e19ec22b815903ee072c7bd867306fa18742cf8f9100ba0af41818aed09090fee780890a826f01841bd813682c306842338da0826f013c735816107a60af42718bc7169102661bd8060809f01841bd804f07f614c41fd804f098613742d4857d00c204dc04c83fb009e130c26e85b30abe16a42a7853b00c2186424b851f0106177204cc3fb009e130c26e85a90a9e114400681610132103477e8cdf01923aca228c3fb009e130c26e85b30abe16a429d845087f7013c030837b13f60e9c4f7413786a605841bd83fb0dde2aa409b89b287f70f4c1de809904d6338416183fa8bbb0dec2ee8cff1c562f0c4d945dd909a1a343d588048a631a0466e8d52881b0f4c15e89b30c5626ea027c04f024e39aa059c2cb01650ee644e8cff102502de08d8f1f0519013e030837b1cd6013c05b875a846b0eac38640b7984a169c2a184c3041608d2027c0b7184a16a42be804f00c20f4c1bd82bd0c3a177205bc061016e0dec2b340b78986013c26e85a90a9e15f41e982bd0c3a3e02027c4c300c213742d9855f0772013c20680b70a620dec00684db088a0564134832d051a078422e83830396307470c4531861a0cb466e87b907562aba027c4c309ba16a42be8061001a136c30e82bd07a60dec1be804f00c20ee426184dd0b5215f430e82bd06f60f4c2d9855f0a9e0564134845719ea1d6a1dcc4c300c214c41bd89850c820ee2298c4dd00c20dec298404f888a013a298c5a90afa187415e83d30acd0d56287809e83eb337c44740dd898616e205bc37d00c102ce21d8f9080c3018406e80b300c202dc0fa874b07560e1c4a441f5816602dc4a9835512b607d40308f5109ba16cc2af85a90afa17c430c83870a6117c66e683d28a632524352811b12a61a7c14681e11e662c9205bc0b300c214c405b83871ef502de2988e6b03ea02cc0308355070e3d4426e85a90afa037c2d9855f0b5e14542c58947016e1fb43398f31051a06c42cf83030302252a05bc2691ea213742d4857d0c3a0af406f814b0b66157c2d885170b1616bc3398f2d08ba0a3404181e1070639640cf84610b3e0c0c05b81810d4d17a639183ab10ed16e639784dc85cf0f7c17341f5816601841aa8f5109ba16a42be8697121e24444868b410c3a07d42dc8387121516e615e83d31e0107d626e85a90afa243406f814b0c3a162c43787e703ea1cf472688f2816702cc298c06109b6189c12b44758d16187434a82bd07a71a642dc413784e6197a059c0610166037621f84db1da2095a059c06101660e1c2b340b3826e02cc06e806106aa3d442f484dd0b5e14541c38475075620c479883d314cd11d63898f310f2a0f4e2218d60826f0f4c3cf40b389b60d54030813704ae14c40598771070e3df2059c15904d23d4426e85a90afa187415e8387016619d41d586c0816713742d8851708ea02ca298c5310bd33d4426e85a70a860e1c5e4875a8a630e1c2f883ab16de265209bc06106aa3d4426e85a70ad604dc29883d313f6362c4f7453186aa018409b8f5109ba169c2b5854307a61a0466f89ad1b16268a1e9c38700c104de3c983ab070e299206ec06106aa3d4426e85a70a8604dc29883d301ba1dcc1d585e881bb13742d385430b52153c06e83870eb514c67a884dd0b4e14c4306843307560e1c46943d386aa0f4c32145e9870e27e21e9c3551ea213742d4857d0b4e150c09b815904d201842f4861d057a3cb404183870dda3ac4373867e86e70eac531413786e6282a030c13709b6018412b42e78d6a18720fac2bd0d55018603083551ea213742d785330b5215f426d8699013209ac0b08361057a0aa41ca810705ce18740fa866285cf16bc299895303ea0f4a09bc06105ce1a8409b889713aa2c7c5a184330296020c5f189d2826f0d54030867705ce1a847a884dd0cfa1a8c2ba8e4507c216bc28a81370faa3cc445846a39ea213742d4853b104e186474a8b1f0a3e0a5451d46a182c215d234ac4330fad1a2e4198bd5132d1a1e24b82950a3d14c635688da85cf01841aa8f5109ba16bc29884db04ae1a6404c8361057a0b9a0facaf91d8105860b081f48cfb1914457467780c2136c2068256811705740aa808a8c8b1ab42d345e994da2f244d844519eae1862206c3bd07731854795437394ea2f244dd406189b6018412b436b859e0da621d8e8685c32c7c5a1829582963c8209bc2cf026d096621d88ea826f16a429d85a718de344a030c061024f0584054c97d0bce0a545f1406189b60e5405483551ea213742d4858b00c2049c09b850704b2243448783df1a2e117c1a28455176a195a12ccf5109ba049c12c85b30abe16a42c5857d05c20f8428383690d4224b41a28455022a334c77543698c3a0af41b4868703b23d9434a43698a0e045414681e1068a11540ec8ea309290b8635183731d6909667a884dd0b52162c38587490e8e18ac1a28455057a1cec7b2831a826f3d4426e85af0a66198c09b8259121e0b8448942599ea2) (q (ReplayFast.packedGroup 6 0x34e125824f08de034c0af8151045630ec02f40d38496093c02f846f0582092c006824f00be02961c38d4080bf093c125832f0496093c126805f033606440c4800d01a637b413d80d5045a084478a8e47014a2f9a06ac24d077a017c0cd818909e205d400d80d5005a0194174417580be034c12683bd03360dec279805d06420c8c335832502ea0d82069c24b049e093402f819b031200640168281001a37b4604405f849e092c02f800d01a5017e02f826b03260692097cc4d083d017e30a805f049e092c069c27b1bda2e7202fc3bd049a093c12581990326062c113827b0c2a37b457b812f06b6017c2078db707061f9202fc12f06b60af413d8ded15ee0dec6db838305a2017c3f28eb91b2e0ce41ea830908660eb4069800f03560aac3e6886d15ca2fec50e42ab875a37b46e18609198a168a069cded04f630fc06984bb16b617c43d1405f86f636dc1c182d11bee3ae427984f10556302c18f805f1f1104be13d8ded15ee0dec1b08f2d09e204bc20b8b9a825f12cc2548d7508560ccc097832707b108a622e8078844f064c125824f044e08a413d800d1bda2bdc5cd8411083639522f8c00d0f2e1a0c3e487cd076e17c2304cacf081a2b2a1c1c033070611ba2f8cc5308c628543e28965022a2ef228ec5f10d050f4e00d8360877b093c125860904f618340068ded04d60ef41e9851d02fe3022306c24f04961832304c24f049606640c9860d04d63cbc78e846f0a391076006886d001a2b8c4e68a1d17aa25b2197c46b001a09ec30442e987b2107417442ab85560c241978d09060d11be006805100a611ba219c4330dfd189e4db81a110b1185e67583208c1337b430b45498dfe1ae437987070a921a3a237c46f006609ec33486090c7219bc3368ded166918966fa89cc8c3726bc4ff8273129d185e2228c148c2b092c0064117822e04544fe42ed85da2a4c1d38aae8c1b00346a045f18dd6046436345e995ba2acc1da8a788bcb00346f6418f831e2c022eec46b0906306a2dec46112c110ce21987028b730e9c55d45a38f920ea455045939a863b0c77783b1150115861d38a968a633ddc57a8475168d14761af8615045912161878cd9038d1016264840c8203043c08043ad875a1f120aac40502a911ee193806e88eb077c7ba440598821012224cba5172e11245d4445194e22a441db8ad2889b29fc55083b715c910ce36b87070b6e10362318592880b291452843fb88c22c121dcc05916bd0eb61d48a9c82ab290c526406397c6179c16784591c52339400f8b4b02aa01140268063060e3152182c57d0b1618746c68dd283eb12f4231844c82af0eb42b08304815f115c05741359e3a3c44074c1cd1c5d037615f859e81b3130469840b39e3a17fc5dc8cad0272336469240af83ee05dc21a8e190395025677b80d9021500360ab80dd001a25241d3893c810f118c663400d82ae021c0068095010e037427185a90a760034057809381261d141d4893681270eac1d387428113179c5f1897d0112024c2de40af81222f8c0a580af074e21dc43e88fa815f21d4054c87d11f1021e006824d0152037400684e30b52169c05980e901ae02bc1c0808681d30e9c3b78d2f1861021e2a7853b026a21e43f788fd19d23a740748086826b1d9c43a40a981ba003431283ab0152138c2d9855f026a13040fa83810e8107d62608381012234146a5892d0296374209ac3a7075602a427185b30abe16a429d8743012216e435788788153138c2d4858b0afa242c48683ab07be36bc30e86b50e7902562f380950151037609a80dd081a18620b5c279193505a65f182cf02aa05a45a54167806600bc0e4415987be1aec5a940dd81ba0e0400640dd81ba04d6126800c81bb00341c5813501ba003469582cf0bce136c048838f08422f8c6db8e6e826b0b8406e41238122048a06ec15701b90396787873481bb04d40b580e501ba130c26f85a70a8600347c5838f0aea3e7472d8800826b05ac072800d086605641c783fa81bb03940b5800d01ba04d44688cf70122159408981f4826b05ac07280dd02ce2dbc7cd40dd8986137c2d4853b16a604d406e815982b23e6446c83ab080907c62c586aa81cb00341c581f102d60ee465284c309be16a429d851f08a21e9c0728cdd155d11461d58d22877310cc69542cd9ede1ca20f8c16b001a0e2c26181f10772137c2d4854f0afa11d41fd82cd0bca10343ee42cd8986137c2d38c291356353c166440d8986191426f43fb8986137c2d484db07be2d4c21982bd1c6e0d3c76d888d074e222a1dcc0910772052c0f643b989862c7c5ab861682d705ac0abc38b001902a61678157015105ae0b58566851b13742d4853b0d0d07c61c7800c82d700341c5816a81d303a428e416b801a0a3404883b9059e2f8c0b5814b03e10ee604882cf17c605ac0a58b1f1b350a3626184dd0b52162c29d857d051a27dc1ef861d01be0af40a58f2f0d560ee2146c28d11fe168a146c4c308662d5c5a9814b057a0e9c797889a82cf130c26f85b30abe16a429d8f5682b339cc39a413797c625f404dc097011a16f204ccbe312fa025c04685e70b79018623d8f1c809f0af4041861a801b0184027800d122202641bd89488133259c1e48900801b02647358127009e04dc00683fb09c616cc2af869301361fb45f9894a813739ac006804f026e) (ReplayFast.packedGroup 6 0x168c1b08b4b00aa12dc0d48d2c88371864750884d100a20dc3f98ef50515103e27185a900fe24d404183f18af603741eac5a90a76038413381f51ae2118c23c418789c616a42be85a7126a0f540be82bd07e2061c7508e5d0bf1061e2f981f51a7905f65d8861d081e07d442e40dd8256106c5a18ec480ff136c070826700fe05f4041893509ba16a42be80dd0af61154284861d18720af42eb842082fb32cc70585a281bb136c49a84dd0b5215f4041857b0c3a0af40708e810bca2d5c0a5817d095210841728187126a13742d4857b0afa18742c583a70c6203720bec6c5012e023423a8c8b0ac605f47c68e350971158e211842b0bda158c61145ed85de10822f2c3b901c2099c70885e50a1216240ff850e8bcb03841338271126a13742d2862b057a17940418cb30b45179649a841709b9168e2d180f480ff24d40708267012232cc07a827100fe0d8415e84dd0b5214ec2a78b530c323a8428f88048ba70c7407683608b6f05c4215441787ba3d442d785330b5215ec6e585a70a8616a429d8d711d4221fc20b88be8b4b169c2a185a90b4a21ec45e8da3112116962a7853b1d42147c40145a380fe0d822bdc6191d4231dc402406d83263aec0368e5685eb0bd417d8bb88a93010c73d81fb1cee166c2ff44798b5215f430e82bd0b5e14542c58dd308ee11e4181833903c20c6c27782a680d301a463e4537894a13d21eac0df0c323a541ea427f8252341c1a28455074a07fc0d38f770b0e00ec13f451f8216324c73344cd98da169c2a182791afd106e20d88d8825704ac44141a5886a2c020bac5a909c50386006805f01c2147c0d284c302e9069628f80e1034a13341ef8b53057a137c2d4853b18de1684103817582ea253a28fc1a501c23c0c7848e9909863c1c72544cd81c23c0a1aac45f0609069607081a508ba1f1c4e38d51070a03440658a9e834b0d540d2861886ab18640708e950fee1c842618afb010a0e2c348428b9d2a219a0d2c0e11d2a214c1d5872082573a543fb40e180be12f40708b53057a04ac1328c6d0b5e117474d8355051609942858c2f06c2020c0d28b4301c90d5663685a90afa038406f814b0256099422e858b0b5e14240fd83bf1cb2067c22f859f06060d542c440e180be03843cf44bb874e268a070c619097604ac1328c6d0b5214ec28583a9127a147c07080d1185912ee63685a70a861d2c30c8207097a1d841fcc279046104ae02f83f902560a1463685a7185216a42a7853b097a0ea40fa884107be2d4c15e81a3097609e46538b1301c235c225dce5d0f9d068e63685a907be162c4038d8f03463a220facc6d0b52153c2be8c330c320f7c06f81f51f0a21fa1fcc12b00be31b42d38c29097a12ec266827907f21c6c589871c8257017c095857b0a6e1524267457b825613341fc84ce8a9331b42d4854f18660eac30c8b5110ed14de29b83ab0ffd14de6198d8487f331b42d4854f186618645a88722825711541a2812b08be069a095c34508aa31b42d4853b0b760c141d786191a0e3a5409583f8899f133c1d383a90e2d133e41e83ab0e2913363868c330e4912ee3858c330e45120659286e90af511be104848088d316a42d9853b0a9e157c04a443382ee0fb2217c4bd0f31107646886e50f4e0f2c4a2441b9d2a214a20bcda311250d9e1b388be85830fac160436386c616da208c08d085d041e17b8106820313bc080440f8c3a2ec456c43d5900a2d3442e43bd963e25221c1c45f17810d462e98bae83bf077c153434b8c32036c4e3432f91de1c1472689ca861b0d4472f409b8966026c1b040a78e62029a174c50b07b20dec6de42c184263b92039c12900e63d72033c067039506ee0dd853e85730adc20f42b3855a0aca086c10d04750ace09d82b2855f020c03142ab855624cc265895e855713342678a7885171eb41d583a70f410a065bc84f4838b335c0e280f684d725e4569404d8c4e2b2a022cce5003a365c022831b009a0ae206ccacd158e03645394269933a027a127c4c1097e29b211fcab918be1692116c4651b11089e23b821186720c120d2cf8f0e99017e11f805e824f0d145da8a2480bf049c125805f049e179202fc1a50496017c1868615044e017c0d2824b04f60844116824f049a1c1c12587cd022a14dc20e4211834a092c13d805f042208b622a850708d22bdc1a2819b0457065c24c4211849e1854108874f07522502108c22b044e093c30a805f034a08442f68115051634342ad80cb0a8e368c1bd8a5c84231d9408a82af08be0844312422b849a093c30a81a500be1aa426486ff0a92117c2338a25086a1be2113c1a500be092c186824b049e1854503881b122a25fc1058a1d034a017c50a83df03421acc22f8467141e084621a8a24834b092c127800d1bda017c1268211044e2afc0d2819f195e380a113c24b049e003432e82270422092c127800d1bda08ac11683a7128108b608d828b0ab6151c2648e5a8457092c127824d001a1b82113c24b049e00341d389a68423092c127800d13fa0e9c4f941a5939a1c1c4b6811b0a6e307a0bac3ab0ea1057e30d8c5d12e9045e55e89ea81ab045c06a811b0f5d0546581834a81ab1b1c08b877881a711541a18cf080bf049c02f83870496093c0068ded04f60354069850d02a1038e31a80e282a309a461683bb0b262daa06ac37d00bd))))) (q (q (q (ReplayFast.packedGroup 6 0xe2451a8a51048a275c08d8355865e0cd61bf8648865f39b476a432580be22c2191ca3d14a222c461988290646052c6f2898e8647010c22e84db1e22067c5248f16863b094c18dc24101fd0c467508f3686170ddc2ff42f996a209e42c842f790e205343f442f58abe15042aa809485e722d443e899285af137c63682d685e3294c4ec827513210b5e25f8a4685770ed4596422b9dba1fd20f6c7650f2e1f345968778838b28bc08d89d2800301cc26a800082f7374479d40c1818208aa000c07307de136c22a8001096605ec72186c506c105ee15e84db07de01cc00083db1789000621a824102ee05ec0f68e3308460b2416882c3066a359475e8381000237ec2768b011d1a01740e2400180be115402385df16d20004016832b033907b621a817703da12bc25b8ebd05e606020f6c43502ee38cc22a8ce106c202440f68b0105e201a20f6cce1086a05dc71984551c8612e46fd81ed0562076416182bb05ae1082179cd9518d10afe0a682be85df0d14283845506aa1252174c50b08f9069623b81a508950afe02f8880854b0a944c182be81fb03ec07e80f885c70bdc5a542db805a0be45b842bf86660f6215ac3591bc20f041bc40fd81fa01aa154c32f0f950a861718e8305520c6a14ec4dd0b5e145411f427d84fa0f9c641428b898e34741798d10803f007c68d427d858a3bb45f2422787fa026a0b6c16d004e347a110c4651599085e6628bff198d084603880fa83eb376427e41ed85aa17820e7c3dd0441069619c8303039d068e2df85c8831f20b40a688b482fb1484606832082e3008c0b6416587362eda0a7c4bd19e504e6660861882573b040c78a20824300cc01781c68223353431a8e328203052c04181ec81c7118c113405780aa015c23840dd8a76153c28f40d186be03ea03fc14f02b61b447824073801a012602f804880df10ac177842280b7118c589840d042216fa025c2bf1ba50126070826700920484021845d00b6012c0948385030e0e1c70e807e80b7010c0fd82fd0a9217fc08e806c8097138c2d4804b00b60af42be861d01c2012422e804304ce356c03780f90192034414e8f1d02962d52037c08300dd016e070804b023a012427185a90b1614ec22e841f1772390c181832500b617fc78e819f0296167c30c83bd10fa12ea025c0e10092138c2d4857d0aca020c02582bd0c3a01be22e80430c323d1c214404b81c2012426d8bb9083e0c94039837d00de0d342ff8f1d00962c9a039cbb90aca107c060835d011a3a0421082f505d62c04727807309b20a842ff8f1d0272038a039c135027631ac10b82b68093038413384db009204a403984550a12162429b8c3901ba0a4c14f809f19de3a3206ec45506c203b405c80d31b4a0c8421083d1189a2dd2039c0e1009204a403982bd09c616a42be861d0c323a84056c84d074e2102039c0e1009204a427185a70ad630a42d48285015a2f7c1b0834f126a15f4039841b07be037c2d0821b118a0d9c658812b18ae230a056c04901c203b4041812909c6169c61485a9050a01cc1be80ad06460c841928ccc815b038414280490252138c2d485a71852020c039835306fa02f405c80ed012e0234056812509d603746dc8ead170a0b641a683070639037607080490252136c14284e30b52169c614808300e60df41f78353088a037458785d3064e333206ec0bd174101ce29d857d0836037406f81f50346059463c86030f9d01260708267009209fc03982bd06f60d7c49a8e3901ea137418c80c90b52389c6ee80d080fb0c4c7b9407380920dec070838b04ce0e1c0c38e8100fa01fc0398db706c2168c5a58111095212cc72385b680ff389c034807f033214c2039c07d00920dec49a80e1070e3a042758073020214840888b7d1d5a012428580e10716020c1338387030e0d7426e85a90af60ad4224802d032e16646b541659ae207d46df411185b616041998b3c82033a0436280830716099c1c3818709ba16a42be857b01be052c080841106162e84174802c820305c45c68425022234b2039c4eb06f60e1c0c5819903263ddc64583b908ea04040b28073027a3ab416d40738d8a10ac2558d2d08220c44039407d80920dec070838b04ce0e1c1f7818709b6111403f807d1b6e38e416f805d174101fe7138069160101f626d804901c213ac041807f07de0e1c222837b09b20d7425c8ead05be01f203fc3ef09b601240708387088a0dec2598ec706c2020c03ec07d04e23ddc0cb8ba080fb0384133893509ba105c2d2406980d200b2024c07f01c201f4024817d09c60af42d4857d0c3a1864750828b100a13343f9404986fa0e0413381871d0214240248589005a06920bec07f17be020c27185a902fa03742d484bd07aa15ea0bec27101ba14ec25e81f504fa15ec2318d7080fb038403f837d0702099c0c38e8100fa0af40be8509009216240168e1d160206641878e2082fb2f5c0be407d81c201fc1be838104ce061c740807d0a1201242c4802d03fe0a9c16ecc9115e901f603f80e106fa0fbc1c08267030e136c22283f10772166403e802d16022e841b68ead05b90fc66be807f09ba2f7c04183f10b5101f625384b5095a0ee42cc802d00fa2e820c3c097156901fe03f80e104ce061c2848b36830f0384740826709c616a42d3857d1852061c2078ab50836037c30e814b057a) (q (ReplayFast.packedGroup 6 0x14e46148e93006e09046f189d8863b021428d41e58b5a071419182410a1a02ec0f28a3913b620b40f181ea83cb07141918c6d0b5e169c28a8c291d2605542dd8477078e28c43198de313a1071612c82491c8a0b3c21683690296079416b85a90a7621f43aa406984ce2c72001c98909760714520831d13a609d40018a3f097a137c6f28cb50a2611a40a5819f03c206c43c083771045000e520831d13a609d40e28249123e09ec26484d106aa1104280845500060d1403443558492247c2558a2e80d319541ce84988007115422085011616095457b809f032e000c1ff8068838b0d5448f81c50482274a1aac22f0aea28fc2668a41131209e41178575147e07144e9824b115a081c1aa8a408957017c4568207148209dc1aac37f1ce219220e2c9890956262448f80ff09b228bc0e284fb0c910716517828514820e0436581c506a913ee2b483910d9513661c480fe89a31e041d584cd871228ba25dc05f115912ae51d8a410646118c31f8249147d126e13c805a892b140405d447987ba1704227c57117a50ffe1848498869709dc6e241618c3218cc0b088d70fb609241298877113a0d2c1bf88b882c3113c46984bf0fb6058446a84df0b52162c1ff41619a56236422788d3097e137c2d4858b1c8a0584468444f9d262344695844f11b111d613c825c82c318cc3ed81610c31113e63685a90b16113c3ed863300022354238cecf0c31113e63685a90b1615f425e81590c3108e65c382391739070628481c080c3091c1ca404f80c2013c682444988ca2d3a21fcae504ea2862215c43f07f9108646687a30796250215fc2bf0fe9106e1208048882f092c30c441187521e1a207c05f1165103630c846711e10f961f2840680a70144029847083db3c6c0f64403901221b413a881a857f0afc4ab421788c6117410b43ff8c322dec44643fd99060b3c2f3809a87e307fc51040e581ca0fc44774347868e31f21f8cc6d0b52162c2be84bd0c32035c1f888dd00e605643ef88930342167c1fe88d50792090445143fd8b4e0f141bd81571b6a22fa1f8cc6d0b5e14cc25e86191a223a4c47143e788c62f6a1eac2e51d820dec0ec80170a42017457c43d184ea06921dec4b307fe0d8207cc26d008603e4788439f897e345a1cec1e108be2dda1ccc0cb194d0d2e5e48b7317a90b2e02f809c842f0f7c021858d0672085a12ec1a108c6097435985550936171c58941b983720e7c29742a988c6398c5df40f981f2067c66a42638412138c06d8f53199507ae62383cd17ed01de0858539190a08241368f111e3a067c0f0826303d60324089807684e709cc0fa41f98b7e044c06e41a587be327c24e86b282733c7426885fe817705747c981c101763aa421e86c908b60f941fe82cb091a06942418138834b070475483fd02ba07e209cc19b174502ee22d80bb0cf60e6205dcea907fa0f9425384b507b610f4165815d01160704364829508b602245f18395070a009602f84e30b4e30a42d785150b52162c0068083188a04e401281a50695009602f84fb04e2062c11d8025017506960d282a8827331141ce813905520a741fd86fb13823bfc473413988ce118c09c860313790e7630c80db14350e6627a829588b612bc25284ad096213b436481c102ba100c23583bd04b6027c187825f8332072a12dc1990a1d00de01b89be83eb07d4041810b0a7214ec64285591e9e16120fac04304da159407c81130ed900de01b8adc8377042c14a887c806f06ec01b8a0f0432096c0f0825f1bd2067c0fa85ff10c2068456b425f84b6086401b8a0f0732097c4308dd503c62b147228ada84bf097c12d4399843207d212dc219006e283c13a8289103e156429d854f02161614041819f029607d47888dd517c62b120fac037141e09d447287bf175a0bd437c85c7070207d41c585e8837b09d402181bd0ab214ec2a7810b199e399a0dece0d0c0e044c0f080771e3a032458641518a123ba201bc9bf006e096c3df403795ba0544722824112be09e401b815108b63b7c2358b151c4e0e620a8cac502a22b5c1ef824112be082c56e8483099209e427d85bf0b1616846e9839d152d054601b845703f61424132824112be30b42578add04f215845598387071628840a88b1b05b6015c2918af6806f00dc3df81bd00be239401b87bf10c209044af8ad7137e0e2c37c83cb0a7232145a88adc806f0e6401b88608733158455942f989920be212dc3a9152d06f61d58ab28377017c4724037806e092c472403795ae26fc0d08a9715ba00dc2a985550a6a171c13f8adb0906113c1cc8b3a806f08240d08e9d04ba03241388f770252099c07a8197010603dc01b81e10a163de443081bd158a05340dd8222837b11f44df8aeb037a096c57943c1898e118c6b143bd880e13ac25c41f983f211aa1bcc05f0c310dde22b8f26864b001473e432394a20ddc3c28325149e0de44eb824b06460de44eb824b11620c945278c6d0b5214ec1e0814b07790f061bc89d7049622c41928a4f131e3c843014379864a293c63685a90a76017c4588379077b21f44c74379850a0c945278c6d0b66157c1bb87850296263c78b8607033e06c4788882886ef0ea451443598342050e0a1810a864b0c941c886cc864b0c941ac898e86db081c13b8d9886b30e2451a820914a20d641bf89230c920d9e13c8e7086b3) (ReplayFast.packedGroup 6 0x392c27085a90a76233c09a8a930132052c09dc87d135104d60998aa51c9613842d4805f119e3a844238263135104ce129837f04920e2454589f50dc6297c4a18569135104be0398aa4824b017c467402b872a00ac171412188de04d208ec9c907160dec5728b3d0252099c285812d0682092c14a8187005a047407d8e7b01060324120841504f225a208ec317186e113457f4111808638e2084c26502aa0ba2079c457177232b465e848e81db06f42e640eb810603e2074c1f91b81039e0ae819301ab0b3c22c828707fa0b1402240c789e60c6406840c5818e0f5c09840b982361672057c05f1131028674a80a100be187a050c41b0141028e154861881430284619805f1b36184a050c05f1866184c1d383c9111501fe02f8e950c2501b62848f408073115458c40318b96042c2e64023873a184a00ac0251165002633d80091e72008c22e837d06f600540a8835f001200e4021803080470e041bf800504ad00561bf8009070200141bd835f04ae12b4252812f16ce3c4c08e80b9056900261bf8381000a095c0f985ff0702001412b801501d607cc073808d0cf6166c15384ef0012008a018c6171771008e58381ac802b36dc01181f30046159408e835319c2010c22e8031000a19ec2ff8f1d0012166c00a806d00fe336404f407f86fa19ec021845d001217fc09281ad19b2016411b8cac80470e041bd867b08ba010c2b280fd196e32042ff40099646072a003c00b00121102002c37d0482001c00281090046135c1a98193014600140c9801b0102135c01180050326028433d8b63057201fa050c007000a042401184d706a60284051c01b056502860408381000a008c26b867b06a60dec1b08e31196e03b403f818d083e0c2c15b4081800e0e0400281090046135c1a9806b0c420acc02f8c5906c101ae0c9801b83222c02003c00502b605dc1a98023000e135c002813b08ba01ac050819104760a3c04084d70046028411d845d051e0e041bd8131000a042431083db02960dfc00d8b88810311741c08023011a03ca035c0070cf611740118f6d16d20484243837b16c9006e06a832d191a1a12003c005000e12b426b817f0326109a003c00506ea0644574400587020df4120845d06a600141b0867b0036020433d800700ba0c3c03580c509e901ae1bd837f0879001e1a9801b000e0dec59c806b09ae03a2035cb39039a12b431a81111bb63134195831e8037001c002867b06a6006c275836104be01ac187809f133a096c7168e4680d713ac0f981c3039618d402e8af08037117433d801b0332070a00dc67b02ce001c011862108260d4c6a4800500363adc7b6401b89ae028470b823a800f19ec011800502120dfc1a98007088a115c0fb81c30396006c1b08241061e027c2a5825a8037135c1a98621028a0fb41568360800f00141bd810906fe008c26b867b06a611746db80070c4230b41f6814503860a6421e4007800a19ec1a984eb16020d8400d8066800b117400380050cf6007403c40078212008c26b835300d618840518007028210ca003c0a3004601ac310867b00ce0d7c084800702660fb405780230c4204241f682d906a604f41bd81d508f60672099c007004601ac31080a306be0fac2464007800e135c011823b00d61884051867b06f604241bf835316ea043c27a828f0a1a04cc0a281d11f2d04ce05783ec814701ac01184d7056e0d7c02f841f002101ae003867b00ce2ba2003c00706f6010c051867b0396322407b829f00d5001e00380a1059504265e1815506f619ec0ae837f06be2eac12083690a19008e1068213042a076c084845d1c86008c1c08bdf002a0274158841e82130e040ed8133042a084c106835300462f7c04e810916cd076e0ed8213042a07940178f5883cb0dec10981db041a19ec1be835f045211745e18db71bfe2d945c7812083b7084c0114133842604cc011c67b06a611740208eb7004601e2099c4b10cf604cc6164135843a0a52099c37b042a084c25884d70cf60d4c1518133002a0e040ed8135026104ce718813283b7076c16182a30702107c09841db83220ac40c98ba0821308540848a991855019e02e8067005903ce1a9836106f619ec02180f30aca36ac06781db00d6079418f4441802a35cc04e443d83ee143206ac0d50a390d8e6e1836315010d461a88cfe885b0ea43c743ff80be22f21e9ca73132e09d44f040bd93720c344704065817a01941e9802c878f06645d041f1829607c21cec10b0c650dde770804486ab21f4319431d81be1862179c43d07f9095e02f8256855707dc177412788aa049a0bcc3eb02f105a62f3816884fb179c13e429d9ea20aaa14ac0e511d9079622e8484824f141c09341c59ce212846d8415589d20a52012c0030c4609240f2831d004a07141918a4d02aa09041bb84e282ab1b2422d8a47059e12fc14e4025838a0c740aa821905e60574364845b0176142c1bd897d01123e4c5f182cf1dc20f6c25a84a700490bce636824106ed05560e283230432022c12081551ad20f8c22f814b05e631b46f285af0a2a0d52179c9db105a0bcc76c8d8882ab071419182d70b5e14541aa864f02aa18fc31d4377838a0c8c2d485af0a7614540dd8355932625bc3fd81e31b12112422f8d6913150c760e2864d14a6264418e878708b20ff41678227162d0c76191831d0216))) (q (ReplayFast.packedGroup 6 0x54006824b0c46130c26f85a90b5e169c29d85151852061c722832305c2184c05188b4830f0b3469a806282c72c7c0a581b681c7005427185b30abe16bc28a85a90a7615f402f81c10646061c22e816301c605ec519861902960eac3c18043009e29244ea418789c6169c61485af0a2a0fbc0508827030e0aa441041c1802a0284654801500e6138c2d385a900be001432484c102f6052c0e08a3307563c943c141c18b1615f40ac861d07be0b3415e8e5d0ea9058e03980050c92130427185a90b1615f451c8a4d075605643c4415381d6042a07dc05d1ca603ea08cc38b0b9500562078991002a294a07fc97d059e058c0a986d11c1d005610481190f0e005407f89d9064609d40fa882b04ba292a08ccf69132203fc4ec82f1175a0e2c2ea40ff8d9e264400a8323049622cc10480ff105604641f78a4b004a11d4529411990560054191800314a6053443e853f0a6a3b3c52540ff81160c6a00ac239002a20ac4c88a2b00be22cc07f8259038228dc4ec82370f0e032c08c8ea514a508de72280ff945639044c8805f116600544158a2b01fe276417881f5082103fe00a882b04ca07ec12185d10a0e000c525805f116600544158457132200e422f81390f0e3964042853f021500565158015048203fa00ac05f116626444ec80150006294c0a68236802b08e4117805f07de005211cca2b01ff03fc12c8e40846f382452542299b7616d41ec833117de0c7a113c1930471085612885d4841b0f741f08aca839f2ab431981cf0c2507e64db814d1129077e22c897d01122f8c167837680a7136c02941d384ce3b4c73d41b583a6077a090c87d163e23f2029c12101c900d62298439006a06340da403588a610e42808499006a0bac1628e91161100d6029803508a610e428084990612114c21c8d33092a38f461180d506c1014e229850108320b3c6c084390802124424a8053013637ca0f5c3550c25076e30983a7119107561ff81d514da02e40ed85410b6607e47c981eb017507e60ea8a6d02ba02e20f5c4e509c600da0edc0b903aa29b40b48083021626620eac1db0daa075401b84e30b5214ec0fc89e300be22f405c899910fa042c0a58083010a04943c841db83aa00dc27185a90a76017c45e80b903d607dc10681db1e3908363c8838b06e507ae53b81eb0716298a0f5c05f117a07e44f181d5006e37440a580b903d60eac0f08f1d0f2107561248a7b125e07e44f1805f117a02e40ea8a6300e600dc4cc82730f2233241c986d483cb081c28c8c5083ab24bc0fc89e304ee017c45e81d518b6392465041d583f2278c05c85bf0b8e14ec2af8f571a421e4205cc3ff0172083453640b9906a075410a86d5106a0e2411381f913c6017c45e8a6303ca02e4497422780be22f40fc89e304b2092453181e5125d085641a839103ab00dc0ea83fe841b20d453a8f5f133107e6129803703f2106c53641f9806e017c45e81d5106a07e40848a6283f300dc0fc8a6d041a24bc14e828d07fd08360fc8a6d006e083441a81d5047a22f2106c08b189107e601b83ff078a028441a826503e629ec4cc83c509c616a42a780a1106a37940a582911e3a067c3c885ab019629620f2c20703ca087410f8cff0296020c5f18a6c83cb046c29d85590bee29ea05cc0b9048a278a05cca7714c6078c1c8838d0daa02e432441d58ca2075427185a90a7604dc0edc14b03b507560ea82e1125d07563c8837309c616a429d825914ee07540edc87d1331075627185b30abe19440a580891f2625f436a822704821e447b589e283a311941ee839e839b184c55b8851037218ca0e5c2c707c9007e22c86190a160f9c5df8339075e2cf41ec801f059e33920e1cf031d2a38920c3c003014220b20bfcaaf0142214a0b3c7fb00be264400189931866221a06fc16702fe037c02f88b518da16a42c5861907be10d471680010cad037e0bf80df02ce053421a8e2d105a31b42d4858b104e0004323417f85ae169c614805f02fe22d430c88af1a3a0dec32483b7115105fe16b85a901be053402f8455068a05fc0e18241030d070e413882508ce0c120c3c45503ee32fc177845f131a18fc4ea417f831e0aac52641678296037e02f81750afa14ec18e80df10fa26320adc5d51e32045478d41559a0e161c01c41419d260b3c12c843b1df209f41fe8d61072904f64088d91107904ee0a685db092d04d646588431d2a2a3a054c497015104be1578222824b03e45978d04816f023c55280b7071a28b2047c125025e02dc5168387011d04be0978a93016e28b404c837d02963bc409a412f825e3a54423412f82762a4c05b8a2d070e2a2c045812e827702dc51683871516374420d89f50296023c78e81e103ee07ac551412f87561e9205bc12f154a0e4405b412f816e091c097413382ba0222097c05f119e136c05b8943025e2c7c549814b011102de02f88cf0dc604cc55280b70f4a021427185a90a76042c4d44135977626a205bc0b713ea04cc552805f119e04d40a5809915263a5479e8846826b04cc552805f119e138c2d4853b027502de0998aa500be1b8c46782e5026a2a2c04780b70296138c6398ccb0b52020c24f857d17c20af41fb82cf152502de04c8a931d2a138c42385b30abe02da09ac05f119e04cc55286e31c9613842d88517026a1e9408a8085016104d60998aa500be) (q (ReplayFast.packedGroup 6 0x13d402182fd03f6326409c8af7032a395a074c241134e02dc4f98275011e03a442281f500ed03a603b89a7016e27cc0a68e091539024e0498a91059e023c0498a910cb2026c0498a9108b2321a049c0b7011e024c4d38845016b017c46682090275024e10b8a9c80ef017c4664025804a01da047c0e9071602d404780e907121752047c4e30b66024c05a811902d61afc33c808f0b9905ae1c580e8823303a402f80b50231059e1c585cc811f0bd40474115927200d449f40b58bc6059c04980b513e604540b58085134e077405b40b581d20f1475785e302d6021404984e318ee16c428b80b5022a25ca0b5c05f1116017c2f18093113603a41e28167119a3abc27085b30abe3b8c0474167871203a20b1ca57014220ba0a1ce9717c503a6049856702860eac3ac81630f4603a43a1837f0f1615a412a867881d3050c1d580e902c7050c1d58759079202da0a1c05f0c26024c31989eb0f3602dc13a8469175a138c36c8391151103a612487a281c321046198a8c8127090404980e104a603a4548805f016e050c1328a9d08ba3a6c29f84210429050e12980e101d22a44422805f02c62332092c545046103a604980e104a6017c4a080e90baa108429c8c291d2600dc05b816b134d03a6070825301d20e2c54440e981c2094c69f40e181c2017c074812505c234aa092c743075624da074c0e100be03a439682e10e8503a605b84bd00be03a443a88f91c9a0e2c34e40e981c2017c17080b717fa222a070c0e100be231c49c879d1686021436d83ab07162a0a049c253012603a455080e1151d03a6049812501c203a463d8a8281d303a4092809301c224e43ce8b43010a0e2c36d4125812603a412987a312822a440b3812504a202dc2ea89a7010a09e40a1819f077e064c1f8416784a621140b1c941040e04ee6cf8a9c824b094c6a0409384a6024c55082591a81024e074809305c224fa049c0e904b2058c04940e980be094c46588cd01c2231c02f82591a55038e52b803514b5037e68189b4819b2a9c050884a814727344e484631389012e025846708c22b42034cac10b7a2b0a025c2211591005626383f8800700541c481870005009604181248007005412980031eb62742001c05f009622d44938a39002a000c24b853b0ab20e442e88e6918c9000e0258a39116a0eac3c480250006249c0c78273132500960128bd90029012e3258e750382174408d8bbd076a03343244025804a28c44908a47019a1924773898a804b009400a80b7074e012a012c069004a017c0c3887080d301a4012805f110d01a613c820b004a028c262801500d2017c3ea8b8108be08cc6f58b58819b0dfc00a402581460054012862f0722174419a8279040e368c1d985450a3214ec2a785c707962d6423380cc80d309e4191816b0b82151c00a837f1b461922012c0151e86028c012832300d2005426282490722094c5c085d1120e3b2c22f8dc116b22eb408985bf0e7e09b406e40699e8a0052012c0a3002a04ec3fd87e9004a203438880df002a03a40344025814604ec3fd827501c60092074c01509da03a4122880c82771194239840b01be005409d816704da13d42358b15049200541298eca82cf059c1c4801482cf1df4511413b802a140c282813b1ece001432487550ed2119426281671b821dfc1e68d5c8277005428284f1027503a623284c501d104ee0458003042e27540de898c81c7119423c8b588147038c0518015004a0fd41048f4281c7017c09d832308ca131400a888703620dfc32480e3198606de1c4861281c716fc2c58b7b01c506c60f18cec8277028c00a805f049221c409d820911e904ee00a824900be094c48381af006a000c17b8871043a14e4614837f0712192448e8b5d1141028e09d80a30006017c00a82531b26225a09dc05f0146000c1ee813b0362119c30c41b18146000c1ee813b00be09dc2628cd116ee12042df81b10a9e3a2c44340a3898a005401a832308ca0d2c00a8035064606dc28c85c702d6028c4b741b7802a06dc0518335040e08bc76585ee83830e4400a41b7802a017c129889681c7105c4ea40df88ba038c00180a301be017c44b88870faa22d413a81b70646078c14485590b1611c2071c4f3002a13ac6b383230146037c02f8897110e1f5430c81a103c62cc4124887081bf037c22e80e3105a028c4ed8187124e06dc1918ecb091106de27984eb16220052071c45d0146038c40689d51b3e08244b740e389d6005427980e316220c8a071c45d01c617ea0c3c2490029059e6f182f50b8d03a613a80e91bc5038e188814d03c6207c231898c81bf116400140a384a60052025c3891471005600a805f0146038c001807302ce22d430c84e30b5215f42d38c290b160dec324804b01be0c8a0b3c01501c6000c03984e30b66157c2d38c290b5e14542d4858b0a7615f40518dd10296061c0db81670012192406f824106460704025c61d08c60f040254167802a038c0018187097a3a5427185a90afa169c413861d07be0af472e81668383013c4ea41b7897a138c2d4857d0b4e07040db8782838312f427185a90afa169c1d48a27036f18741ef82bd1cba08920c3c9cf0006138c2d4857d149a187415e83df00be37440f8818e81c7005407183ef05c20092071c05f0c1d028e07180a3045e009402f8613074e22a2051c0e30006) (ReplayFast.packedGroup 6 0x30a402982230c3208fc0ed801f11cd030e02480c90186018a064c04907fa064c05cc0490132012426d80a900be000c05c829502860b8448140b9801a032405c83e301aa0fec1d58ab081ab03a430c40c987c635f426e85af0a2a16a429d8be30192035423b40e985c2355206ac0830676008a064c00d017304240ef40a9809210ec7668049087603545f24049801a03a412880ed017202a402489b910b6038c07e8f4d0b52099c09480830a9e03d40648e9d159903a6076804918da0dec2d3856b00ee0ea40748db30f1d03a605480b901da012463685a901d22d0c04180770b4e15ac1bd854f04ce04a407a80c9194e36cc4cb40e980921fbc7d082670252254c07488fc81db01243b7804900ee038c2d483a70a9e2abc3198b33194d038e6368e06818f389c09480c68173038c02480b90152092c07680fd18da023c2d4853b083903f64ac87b90f621bd2076c0490172023c4a28aaf18da169c61483810c660bb463340e3815201240f98f1d0296038c63685a90a760482071c049163e2562070c009072902e605c80cb8252142c132845d0222393c0218b67192e32546bb8078817302a402480b912b21ee410384c318ea02141c586f4817302a405c8077019631b45a185a9010a153c1cc8166819702a405c845d00ee0e145b0804911fa032c0818e78817301243a387b5040e31b42d485a71852153c25e875d00ee2f0463382791d16111c1d140a98092092c00180a911ba238405c861306760f9c30c40b9849602a402488dd11c2142c05c82670252312c30c40b98496012410740b7875201da054c24b009202a443c87dd11c2186463685a90a9e2d4444740a9849602a4059c08f0c2502a612585090092238443c81fb00720e0c447408f874e01de05b80e10152023c059890913ba017c44d820700ee0e24054808f016624244f5836712e502ce1298076811f017c03b808f036e023c07080a910ea0f1405940b581ee09840e340b3816e09dc04788b7118a0712049c4630c31023e047839100ed023e04780b50126046c05b8207099209dc630408f811e02cc03b8bd901d9023e05a8093023602e404740b3811e02d40598093023602e605b814d1c7e045c03b824911f102ce05a80930236023c0d780b700ee02cc10382770bee39c42ab837f185202e464d80e2816702d405480930236023c05b8077022a24ec232855c812701dc0548093071224da049c0b7011e024c03b80b3150600d454381e31a162a12049c0b3011e02dc0a6821900ee18cc0f582090a72150c1248093126d03b60548938811f03b40478009015202d4080811b016e03f40a5811712520cbc47c4117840e09dc29e40fd811e02cc08080ed04da02dc05a8285022e24a41b6808301f9045e08080b5023602dc1da832f177a23e2080c0ed01660a140478a55015224dc08b82070bde15142a3853b0ab63d5a07ec04301fa3c72076c0b3016e0a1441e813d01c220bc19787fc81c30dfc03b40b5816e02d434486dd01c2053470485cc81c31b7405a868900ee02a436d869d006a371c36f40b5811e09b407680b681670e2403b40a9849201de05b8077016a02a461980b300be222a059c077016a02a405080e109c616a42be861d057a162c0598f3f1ec502a6059808f1c8a02d40708101034201dc05489ed00be32d446341018166023c722899e816b023c2fe8101016a022c4cf40b5811e17f403b84e30b5214ec05980b50202017c03b80b30152231c44d82590792184a080c08f0bfa038403b84e30b52162c2be84bd02b1038609a810100ee03841bc41358166391404741018152017c4f7808f04da268c0de8618816b21f4080810a8167023c05a808b016602d403b84e30b52162c2be808f00be186409d82e7118d02ce04780b500ee138c2d4858b0afa02dc25e80b31536056454740b380ee02a404780b509c616cc2af85af0a2a16a429d857d026a25cc0598a8d1ba2052c02740b380ee138c04780b5016e16bc28a8d8f1b06078419c80b2826b01dc04780b509c616a408cc54f0a7603ae43e810b029603aa05ac135030e02d408c884100ee138c2d4857d107e187415e83df0a76169c63787fd0216397c04184c11c962f7c0b1411980ee02a474a89ed02d62a3205ac0b5016e04d403b84e30b5214ec0c3887d1346363c03b84e30b5214ec0c3887d043204d43fe81e3023102d605a808e830f04d403b80a900be226c30c87d902d7078c6c780b682770c744634135826a017c465413580ee086409a808f016a01dc27185a90a7621f44d241198152226c43e8972815302dc02f80a90232231c4cf813b00ee023c63686031bca16a4041814b0a9e03e209dc0a9023220fc0548119133e01dc05b8a8d18da16a42a78b51048224e208cc41b00ed03a663685a90a9e180c6498e9c815303a403b808f016e31b42d4853b0132052c12080a881d3023c074805f1c8a232a074c077016e31b42d38c290b5e1454047805f01d202640a581191bca18641548612823318cc15489a281d301dc05b808f00be099c2858129189618644d18de5016b052c04c409389920fe203bc08f01262a8403b8e45152101de4d3808f01d2250408c89f3016a21141398076816b02d44d34119816e269c074894104f2082c0498aa108aa023c2848c39153a0f7c08c884516a21544125820111990466284845504ce)))) (q (q (ReplayFast.packedGroup 6 0x49a000c0070006115400081750afa02241c583451a76025415e801703b20f542bb80f11a0e36dc5a2408980be000405287d101121f4a052c3ef00ee0e9c31985830199025630e8d5e81131f8c1e4816080eb09d403a407f80fe138c2d485a718520254044814d0137153c03b8f9f07520824387872102ca388a04ac05f09c6169c61483ef012a01dc1d4837b0e4a1c2439589250385025605b872681231c94492872a8113017c0bd407f87de138c2d4853b01421c5c40986330b66157c2a7805f0c2602540bf40758b8a33e463f4063800e0032024c0491e7901362758079192e03da024c1910092327404f40498526010c0e94015936e2b4c6a3804d00ea018c4ab8279140e04a41338049041203742a2801506f629c203ac0b70f6d01360248077050a2b4c4db826b041201d45388451098e13f42df854f009a37c203ac37b1a8d01c6003839480c70904503404d809a281c13a83a90f6e07d4024c05f11bd010600380e0807f25944e2827915c500a603b8029074e00fa015c02b13c2017c44c8041101e05344b882090bea2792020c041005627844ef83ab0ed627a410b89e480830e24014402b805200ac01fc38913bd00ae4c382f30053017c44c89e713d200a401589e1007e0f7c4f2403f93ce053c02f889909c616a401589e10a7615f401f821b0b4231bc15e861d13c900fe4f3805f1132138c2d4853b008100ae4f384e30b5214ec02f8899007e00ac35e8089029604ba01fc9e700561af431e803f0092278201fc9e713d200fc2d4854f0a76017c44c8c33101e03ac4b84049812236dc04483bd01fd00fe27189e6805700ac4f084db007d00ae27185a90a7600ac31e805f113204dc0a58223059e020c04d8e2901fd00fe01f80ae808321f44b8403f93ce00ac74a84e3101e16a40a789711776017c44c814b0a9e14ec0a9402b8ed6017c4f48899010a00a63018970800f0e34003401f9a0224b2003c00706fa01dc01483870056017c00f8431053a13742d4853b00fe018a00fc007070e007a015c0a500530e1c2158007003f0df403b801f074e18cc4a68a69040a2afa00fc07301c6169c2b583a714c236cc557401d939a23c4569886d1ebe2b8a00cc14d1a1d001e1c783870032020c00384e30b5214ec02f801f00ed0066164836106ae12dc25984af00be0064770804919ca01dc721800704820e1c031801d09c616a429d838d0a1a13d41d3807100523c140df8e3a803b0b2402483430302110c01f802b05920124221803f00be0064069834306fa0c941ae801d19b601042bf81f709263a1403a8f9703220dba020c44306fa0e340a080d300be35846518d4502e205dc0ce403f895e13a458080c106c100ae1b08c4d095212dc1b78d95189d00661c3837d0592012400384e30b52153c29d808f1c86017c309802303d618cc041814b06c236dc07c84a9096612dc672803f169605bc0a481a91916015400c823a8053017c164837d004607ac041814b169600ac020802880ff020c00f407180ee0e9c785807f099d01be02f83a7039e2142029c8c1010a1e5a003c38f000e0e1c1c68d40800f0e34164837d070e090400383430886060462683010b2601dc1818443032e0cfc18382d5006e0e9c55b8cfb157d001e1c3838d0a1a0b240248e4306fa01dc1dd859300a600fc03885e1000e0d845a5834f095212bc259816f00de11ac7b0843705d605e2037c06f09060e9c5348183157d001e1c3838d0a1a0df41dd8593009201dc02980f109ea2bfc2b985b905fe065c0038c0f16f101c6024838d05aa36dc235848301e20a02029c38d06fa164c1dd8049059233c467282d505f61772024c38d070e012422c8d4700920e3403b805f08ba0e1c22a85b9074e2144309814d048207340f189fc8093012422c838708aa0b2427185af0a2a014c26a8177048201c405080a706c201dc25983a708462aac79189f6814f0e1c03880a100be138c2d4853b08b2020c03b8d39074e0e72038c45d070e017c27185a70b521164164837d015a01dc1d38613109220c431983df0e71014e22e805f08b201c422e838708aa11641c6805f05920df4120805280930904024845508ba0e1c1be8437071a017c22c82c900a601c6038861910ba21542c1880480e30df422c845d08aa0e1c27185a7185201c40ea80cd10be3464431407189c6169c614837d00e220cc42488571986216a038c08f109e07440bf405389c6169c2d480a1049e014c500889f14060f8472e897680a7028412784e30b66157c2d785150b4e16a40298071019a36b4561407187c23cc414a8e5d1369014e05084e30b66157c2d78515159236b45544049886e115422c838d00be00dc038824100a6012405386190a520a52053c209014e0fd456540a7841214a46cf8ace809311544e289c908c20122029ca0700a62852038c45d071a01c4120881a80e311741c68437006e08bc1be8ed709960e1c428805f0fc2116410682c9050a01c41c785d5101231942ac8e5d0aad01c622e838d0805014e4528d9f041225fa024c459070e3cc42ae85950092046c1c785d480932ab47508612803301c405340079c8e11ac05f801900e2017c0c482d5000e37fc2bc8e9e803f0e9c0114011802238a2006c0c3019202e4054805f00923b840318083001a0b3c22c814b02ba3a4c6be84dd0b5216bc2d3853b0a2a) (q (ReplayFast.packedGroup 6 0x15ac61485a90a76002c02f83a7075201cc011837b004e3c0c3998c710e55009e03b83a90a76003400580a10376026c3a980911e11008e01084e30b5214ec02f86330376184a010c4e30b4e30a42d4854f0016028402f800100ee22ac1d4820f0eba0294712400d801a05740c980070016018c040802100be3b8401380231ac9009e000824f004e064403184e30b4e0284000822701860f4a010c38b0041009e000800b00be00c2006c063000e00ac02f800b001a02840008081004e0f4c260802f006324643dc402f80c6001c015800b010202840068001004e0f4c27180c30b4d009e27185a70016009c03b8db5009d008e1ed8022804f002c050800107d1008e03b800b009e138c2d3805f000213046da80bc8043018c005800701020122007c445182d0036031800b000e020422e81330d9202ec0b481cb1f260b7c278835d007a0b6c0c58b928017002c136845d008600342ff818d03910036025800b04da1174091800f05a2001c006806b1e3a019c0cc8b00801b002c018800f1c9e00340d6835b02890036003800d001e0b4416180331bfe012c0058123008609b4004803100aa05cc0eb823b07ae0842005c04b0062003c16182d1000e00340058dff071600840d5813f0352322c0a3805500b23a3411d862100f50086007804b06f60e2c011805501420b0c02c891b004e115454a812707860082011c007001a003c16882c3001637fc030804b006202b427185a90a7602840008027068a00bc43e810b0296020c0238dab1846013425c8023102a01d442d404d8096141c22a800f0586028427680cf020e09a448d8b01033233ba011c04b00c2138c1bd8001015a169c1ed804d004601da023c50708aa05bc1608149095a049c02b8e1b045100be1a280ad0142017c000889f00ea2382013c061015a0284000802710aa205442b8e6510b5009e05680a700c202b4050805f0002009c44f804d1411009e05684e30b66157c00081e30c0e199a005c04b001e0b4405680070142017c000800b006600bc02380510c0a0e2c2ef8027040600b40d94061815a000440089b9015a000402f888f009b02b4025807709c6169c050837b1b6a01e2025c0ad000201dc1d3865a8063012c0188127006211542528a95000202b4003800d09aa135c00782c308be015c01083af0b760362010c3450a0e2f342ef84551a0e08a4010805917f1012e003800d09ae012626d80608063001c006800f0586310c26a80ad0002136c222846b182e012c034402b800e091c0064023812a29ca007c4e30b5214ec007838100be2f7c041837b0062008c05080ad000216c428b802b01b625dc08d80b0805702b4050805f0002227c47083c9111d003e0078077015a000405084e30b4e30a42d4854f015e0e9c31989f7014a2aba007c02b001e09b422e80431e3a2ee472181e9067a047c0268bec801f0e2c003800d000602e4024850708aa0d1400b81d907aa0d1c69d805d01e203bc2908b4b078e0d840aa8d07001e05bc10984a9021901260568001017e030405680010142205402f80490fb90306056800109c6169c05080c100522824061cdb500ed0306056800109c616cc2af8d6f018209d433340c189c616bc28a8d89015a00044dc846313650126400804910b502fe42b80ad014d02e605684e30b5e1454050800116fe190430285df06723084332402b829600ac03b80ad06f6000427185a70b5214ec057887d132e36d44dc40af815a138c2d38c290142017c000889f11762384492888e8057052c003800d09c616a429d805f09b601dc01582230106091c5f040ad813202a60c983fc814f028402f800101ca281406f8ad081430904031409198da16bc28a822d03c6363c3dd407f8a0e00e2024c4e30b5214ec2d9855f0b4e30a42a7804880f300044f08d03132d01ce07281bb0ec5013e000842c8093028443e401380920542000c07f00e6138c2d4853b0026153c00080eb00ee169c1d4804f012a01cc27185a90afa0fcc15e807f0a9e14ec00080eb0b4e00142178e5c809f01dc1d484e30b4e30a42d4854f07be09043e380a50ee9004e03f800100e6138c2d485af0a2a16cc2af80130b4e001403b83a90eae36d4784401388ba09b402180131b6e37e4672800f057a01e40a58bb28027010c136853b0afa11740418429029601e40098ce5057a18740a58f1d03ee07cc4e1804f12f501fe03984e30b5215f402f831d0296162c30c800107be187415e86ab083601dc27185a718520ea40028f0301221c9a015c3a70c25000620d805f00fe00ac0008e9501ca078c0538d8f0c31029e74a861e814b3bdc5db8089873601da03fc07f09c616a42c580010056017c072888508e2229a03fce95005701fc015808f102500ae03f805f0fa61fe427180010b4e206403b837b005602541ef881680ff017c00084e30b4e30a403f87d10fc6039413a84bd1626186203fc60b1ba2138c2d9855f0b4e30a42d4854f01120f1403f85f90143035c13a8cb51cce2edc3038bf50a4a14b42888b3f1cca079a04ac4c10619022600084e30b4e30a404485af0a2a0254319880b0552201204ac095011e214a04ac3c90c010226427886b0792201a000c00100fe02241e280a1012a1c3c1e48720812b00041d5807e8113000403f83c5014208d2000c17508aa017c00080a11d420d1430c830508be) (ReplayFast.packedGroup 6 0x9e40264065800a018e1bf825680bb184c031807a80b30024008402f80ba02a41bf8099002100161bf802f000a025c0084005805e00141698bde805f00145e1802f011a0042017c381000a017c056809c800b017c1bf837b000200bc041801507be0014120838101de02cc694807b00f201643298072807b005401e80a5014e033402680e507a100be017837f06a60d8415e837b011e00043098d7b0c6500be1bf800506f601ec1a98361057a0e040778001002a0f7c017824100f23194314855880bb0dfc0084053852a03545e78054808f0154075805f017207d414a4019810234a414a400b80ca00647bb827100162cf419c824104ce04a4023805f0712142c00a827f01ea04b41a080fb0a6211f4000801d080a03a42e140478712032c008400b84820ebc00c805f0712011c285806504ce032c7bb801504e2043c2918e6108fa000400e8053001a002c1ac80a280a7005464784ff01b216fc29d8033043d00661bd8389002200640f981ff03c2017c1c48047078a035c13380151c8e04141208199032e03b458082e9000200741ef805317320364019821f0a7e14e429a8c290a4e112c27c83a102ad014e005800d029a014a00cc1ef071201746dd806b00320e2402e81fd066e0ccc0c28199084900c6018803c80bb0e940084019803211641c4805d1c4e004202ec4ad17e100661c4803703fe078402f800107ba0064026829500ba113c2cb401983e607fc0f0805f0712011c00c80750a7e33f4085805880eb14ac28a8b251b0e0352035cb3d0021006600c807280bb01346c3829480a70054005800d0372028a023c04704fe0192023c06b0a1601741ec83390712020c12880ef070e017c1bd807506c212a425784b3096e01dc4c1807d01a6011c0298b9f033606242138b83006d01f61b0850b07b212bc71c8317186d01d602e850b07120f6401c801080a7014c1db804680bb09441bd805d048202aa02ec50b01060e1c1bd805d06c212a425784b7054a2e142858387010601741b084af06f612dc25482a503362fa202ec08304a20e241c3807500ba38e4008407580ca2ba4063406b825201961c48010808f013404280468097134c1a98329064e0e046ac404981b601ca001c33b000500d601a8140808b001c0324039825201f2015c049052a004c053804d014a09d4022845f08ae004401584e900ee0e9c3098009068a010c01c80c10b1e32e414b854c808b012414a8013014e0114000804d011e184c28380a504ea00445e68b15002a06940cf83450bfe11fc079402b835e00ac0084049802a01340228001042e0042022c08b002100c6005804d002a029417c80a1014a00540268295006209040534031836209d424e825c805f0904071402b807a2f340104011816e00440588075008a032421a83f11442078407040118022000405b804900ea00bc00a805f006208246cf80af08ba011c263806b00b600ac13a8241009501d61bd80c8808b03241bd8037008a0052007c0cf08d6003a022c0770752011c06f828b005d004622c80c9000e0b3c1bd8e9305420e2c02f801100ea064c2038be3095a066c022845901920dec1c280bb079e03145c580f1173d01d616784590812039c5f2406b8992126a031c35100d501461d3807a80670824103805080270904009824b04ca173c0fd850908ae00cc236825100c616642878293143d018e04f8cef1dc2384a019c0130191008622b80210066018604786328067010c004826d0066013430980c104ea0aec1978ed503c2044c2df854f016900ce13681bd0047023c03140218026023c05e401580660054010826d0046026c02f8619037a018200ac007000601d4011809b002a0254019809101260cec03082751b3902461bd809100ea008c04d8015012a078c019806101f32cb41db8076802b008403a8023013600cc722800100ee018413a83a701260dec04884c7076e13f42df805f0a76176430c40018002005200ec001003901be000806e8147000405140538002014a07bc00103f103d6000811c81e300040ad40ef80021752076c00106c503ae000843e81d3000415f40e580021032071c0010805038600081ec81bf000478d40db800208aa01bc001006d03660008e1481ab00046e440d380023062067c0010905033600088e8819300046a040c18002230205fc00112fd02f600089fc8173000450c40b180021f22057c0010e3d029e00088a4814b000444a40a18002220204dc001142902560008ade8127000455b4091800229f2040c00110d101ee000885080f3000440d407580022192039c00110d901ae000894c80d3000450e406780022732031c001157d018600089c480b30004404405580022722028c0011209013e0008636809b0004478404b80021de2024c0010ec9011e00087cc807f000441c403d80021f82019c00115c500c60008736805f00043cb402b80021d3a011c001138a017c30c8021004604a41208965007e2b8c26482670412037409240279b6601da011c001011e2ada010c00107590036000886910ca118c436400b800223c404982948003008c000836b004100060c9800100be0034011800b014209bc09540018002009c0058f0a804f138c2d4853b0046114c21d8b290296002c050805f000e3a4c167827d17ca123409880831806088c338402380ee008474984e30b4e))) (q (ReplayFast.packedGroup 5 0x265a00dc0170016006c1ef82070992316c0f284a3072e01da00dc0031262299413b80171c9201da00cc54f01123bda00bc5c10a8e260200ac3b1076e1982003c00702bd00065c080008027001c0144011800e09ea007c4e7000100361c8800080170e24000400984920002003c2530001001600180348003004405680110002001c0024001802a0034003800b00020024001805f009a030401e80d90062131c01b800f193d0036003800d00be0024001804d014e0304052861301b23b541da85bf0b82153c2b783651be10036015824d0081001e0068009000e006c10c8001002a004c0108217008d004e000806100ee1844028400d8046001e003800d04320072006c04f000e006c000800304ea004c01f84c701f2078400a8017010200345898dc100b616fc08984f301b9005e03f82ef0345004e000814d0025001e003800100061174021817d004a019c00b80270031005e03380430002005c00c4025803600041048025029601ca013cbcd15f213dc70e401b8012000c0148069017e006c00480bf041201a40018029000201e40a6821d018614e200dc1190ada009a00cc055042e0052009ce090029003e21a8f708017002402f804d014e09d40524009801609440018070800b017c015400386fe01641bd838106fe0044004837f000a064c00d800300da095a001c05f07020dfc004802f0002001c002835302da003c15e8bdf064a004c001802d0066367c00a4013857a002400c819103262e9a007c02f06fe0004002808f00b900261bf805906fe001c004800f000a00bc02f80630016000c016800106a6004c15e8361010634a41ef801480070204001807a805b184c001829480170e2c005401380ba000c029400f87020dfc02f802f00ca14240048339000a0d4c0ff8455034e126400784350022099c61e8057036a0a0a007c50900260a6c1498589008a003c0248af6801f16240228aee8013017c1bf801100d60dfc0178007000a0d4c004838119c200b4031800f003200e418a8309007633341dc809f054630da01dc26701a10066017837f001e0024003800506f62f7c77d8083011a006401d834d00ee012c0378036803300041908303002a00741ef80870031003e017800706fe0014189831706f62f7c77d808d00ea3334193804b001d01d60038efb18563a3a031c0050702018a016c455069200b403a862d04ad01d65808aef0916012416e8af680d70e041bf801106fe017c017800900ca001c002835300d630140cd8b9080e717d400a406b99c20124035804901d2099c0008599005a2bf400a8e6101aa101400e406b9822062c603404981d20004024814d01ee) (q (ReplayFast.packedGroup 2 0x24ac2f5805f0c26299c00b8b1314c9001600580050022003c03b801518250016008800f001a0dc45f34001800a002c000845f0032005c668401983ee0004001892b075604e43a04005801a002c002800300321a6c495801f023638fc47b401980160034002800304ee006c3698a61002e319462d85590032) (ReplayFast.packedGroup 1 0x4808f0002002c00340018002002c00640018006017c0028013001629ac0008612801b000c002801314d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22823 : (runProg 6 (evenMask 217) (s22823,get4 s22823 0) p22823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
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
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h46 h52 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s22823 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5229 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1228,Z5638,Z1228,Z1228⟩,⟨(R Z2607 u122 122),(R Z7459 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,(R u3 Z4225 3)⟩,⟨⟨Z436,Z5325,Z436,Z436⟩,⟨(R Z1604 u127 127),(R Z5816 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2912,(R Z4747 u117 117)⟩,⟨⟨(R u71 Z739 71),(R (R Z5427 u93 93) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1867,(R (R Z6024 u4 4) u52 52),Z1867,Z1867⟩,(R u126 Z3301 126),(R (R Z4900 u117 117) u127 127)⟩,⟨⟨(R u84 Z999 84),(R (R Z5520 u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6720 u4 4),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3780,Z4996⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5251,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5679 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2660,(R Z4316 u93 93)⟩,⟨⟨Z535,(R Z5348 u117 117),Z535,Z535⟩,⟨(R u92 Z1650 92),(R Z5835 u109 109),(R u92 Z1650 92),(R u92 Z1650 92)⟩,(R u57 Z2947 57),Z4807⟩,⟨⟨Z796,Z5449,Z796,Z796⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6192 u11 11),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3441,(R Z4936 u127 127)⟩,⟨⟨Z1032,(R (R Z5561 u93 93) u109 109),Z1032,Z1032⟩,⟨Z2306,(R (R (R Z6867 u4 4) u35 35) u52 52),Z2306,Z2306⟩,Z3835,(R Z5033 u109 109)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5288 u109 109) u117 117),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5697 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u84 Z2710 84),Z4448⟩,⟨⟨(R u108 Z587 108),Z5388,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u106 Z1740 106),(R Z5853 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u57 Z3021 57),Z4831⟩,⟨⟨(R u65 Z851 65),(R Z5486 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z2067 102),Z6328,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3570,Z4957⟩,⟨⟨Z1123,(R (R Z5580 u93 93) u127 127),Z1123,Z1123⟩,⟨(R (R Z2451 u109 109) u127 127),Z6937,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3883,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5305,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5796,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2826,(R (R u3 Z4669 3) u127 127)⟩,⟨⟨(R u46 Z659 46),(R Z5407 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1816 u67 67),(R (R Z5870 u117 117) u127 127),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4881 u109 109)⟩,⟨⟨(R u84 Z905 84),(R Z5502 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6492,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3620,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z1182,Z5619,Z1182,Z1182⟩,⟨(R u57 Z2518 57),(R Z7227 u11 11),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R u3 Z4069 3),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5233 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R Z5642 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2612 u122 122),(R (R Z7603 u19 19) u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z4248⟩,⟨⟨(R u106 Z470 106),(R Z5331 u93 93),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5821 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2921,(R Z4776 u109 109)⟩,⟨⟨(R u71 Z746 71),(R Z5435 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1951 102),Z6048,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u126 Z3305 126),Z4921⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z5526 u93 93),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6780 u4 4) u19 19),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3801,(R Z5001 u127 127)⟩⟩,⟨⟨⟨Z87,Z5255,Z87,Z87⟩,⟨(R u92 Z1326 92),(R Z5684 u109 109),(R u92 Z1326 92),(R u92 Z1326 92)⟩,Z2664,(R Z4356 u117 117)⟩,⟨⟨(R Z543 u67 67),(R Z5355 u109 109),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u65 Z1689 65),(R Z5839 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2956 121),Z4811⟩,⟨⟨Z800,(R Z5473 u109 109),Z800,Z800⟩,⟨(R u71 Z2012 71),(R Z6224 u11 11),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3519,Z4940⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6883 u4 4) u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3859,Z5037⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5292,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5702 u117 117),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,Z2735,(R u3 Z4477 3)⟩,⟨⟨Z599,(R Z5392 u109 109),Z599,Z599⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5857 u117 117),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u57 Z3031 57),(R Z4837 u127 127)⟩,⟨⟨Z859,(R Z5490 u117 117),Z859,Z859⟩,⟨(R u102 Z2072 102),Z6360,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3578,Z4961⟩,⟨⟨Z1127,(R Z5584 u93 93),Z1127,Z1127⟩,⟨(R u46 Z2458 46),(R Z7041 u11 11),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3984,Z5054⟩⟩,⟨⟨⟨(R u71 Z367 71),Z5310,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1544 126),Z5800,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2858,(R Z4716 u117 117)⟩,⟨⟨Z680,(R Z5413 u117 117),Z680,Z680⟩,⟨(R u108 Z1846 108),(R (R Z5964 u4 4) u11 11),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u126 Z3195 126),(R Z4885 u117 117)⟩,⟨⟨Z909,Z5506,Z909,Z909⟩,⟨(R (R (R Z2213 u11 11) u35 35) u44 44),Z6532,(R (R (R Z2213 u11 11) u35 35) u44 44),(R (R (R Z2213 u11 11) u35 35) u44 44)⟩,Z3665,Z4979⟩,⟨⟨(R u84 Z1209 84),(R Z5624 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2547 121),(R (R (R Z7276 u11 11) u35 35) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R u3 Z4105 3) u117 117),Z5210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5239 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1271 121),(R Z5646 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2642,(R Z7789 u52 52),Z2642,Z2642⟩,(R Z4284 u109 109)⟩,⟨⟨(R u106 Z479 106),(R Z5335 u93 93),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u92 Z1637 92),(R Z5826 u109 109),(R u92 Z1637 92),(R u92 Z1637 92)⟩,Z2926,(R Z4783 u127 127)⟩,⟨⟨Z754,(R Z5439 u117 117),Z754,Z754⟩,⟨(R u102 Z1960 102),Z6080,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3326,Z4925⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z5530 u93 93),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6801 u4 4),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3823,Z5024⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5278,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1363 u19 19) u28 28),Z5688,(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,Z2695,(R (R (R u3 Z4389 3) u93 93) u109 109)⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z5360,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z5844,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2960 121),(R (R Z4818 u93 93) u109 109)⟩,⟨⟨Z807,(R Z5477 u117 117),Z807,Z807⟩,⟨(R u71 Z2019 71),Z6240,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3531,Z4946⟩,⟨⟨Z1077,(R Z5572 u93 93),Z1077,Z1077⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,Z3863,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5296,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5706 u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R (R Z2744 u54 54) u61 61),Z4604⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5397,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5861 u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u121 Z3046 121),(R Z4848 u127 127)⟩,⟨⟨(R u84 Z892 84),Z5494,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u57 Z2095 57),(R Z6408 u19 19),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3593,(R Z4965 u127 127)⟩,⟨⟨(R u71 Z1163 71),Z5591,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2489,Z7057,Z2489,Z2489⟩,(R u3 Z4001 3),(R Z5194 u93 93)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5315,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z5805,Z1553,Z1553⟩,(R (R Z2877 u117 117) u127 127),Z4735⟩,⟨⟨Z695,(R Z5417 u127 127),Z695,Z695⟩,⟨(R u108 Z1853 108),(R (R Z5980 u4 4) u19 19),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u126 Z3203 126),Z4891⟩,⟨⟨(R u84 Z947 84),(R Z5512 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z2222 108),Z6664,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3722,Z4985⟩,⟨⟨Z1217,(R Z5629 u109 109),Z1217,Z1217⟩,⟨Z2570,Z7296,Z2570,Z2570⟩,(R Z4120 u127 127),Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5244,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1288,Z5650,Z1288,Z1288⟩,⟨Z2646,(R Z7846 u52 52),Z2646,Z2646⟩,(R (R u3 Z4297 3) u117 117)⟩,⟨⟨(R u106 Z485 106),Z5343,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u92 Z1643 92),(R (R Z5831 u109 109) u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,Z2930,Z4801⟩,⟨⟨Z774,Z5445,Z774,Z774⟩,⟨(R u102 Z1969 102),(R Z6172 u11 11),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3339,Z4932⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R Z5554 u93 93),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u46 Z2297 46),(R Z6828 u4 4),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3829,(R Z5028 u127 127)⟩⟩,⟨⟨⟨Z287,Z5283,Z287,Z287⟩,⟨(R u92 Z1373 92),(R Z5692 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,Z2703,(R Z4416 u93 93)⟩,⟨⟨Z573,Z5383,Z573,Z573⟩,⟨(R u65 Z1704 65),(R (R Z5849 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u121 Z2964 121) u122 122),(R Z4824 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5482 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2030,Z6260,Z2030,Z2030⟩,Z3563,(R Z4951 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z5576 u93 93) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2425 u15 15) u39 39),Z6920,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3875,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5301,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1458,(R Z5791 u109 109),Z1458,Z1458⟩,(R u126 (R u102 Z2815 102) 126),(R Z4644 u109 109)⟩,⟨⟨Z653,(R Z5402 u127 127),Z653,Z653⟩,⟨Z1808,(R (R Z5865 u117 117) u127 127),Z1808,Z1808⟩,(R Z3069 u127 127),(R Z4876 u109 109)⟩,⟨⟨(R u84 Z901 84),(R Z5498 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2123 121),(R Z6440 u19 19),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3615,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u71 Z1171 71),Z5596,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2504 u110 110),Z7119,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z4056,(R Z5200 u109 109)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5321,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,Z5809,Z1566,Z1566⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4743 u109 109)⟩,⟨⟨(R Z703 u110 110),(R (R Z5423 u93 93) u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1860,(R (R Z6004 u4 4) u35 35),Z1860,Z1860⟩,(R (R Z3232 u61 61) u64 64),Z4896⟩,⟨⟨Z958,(R Z5516 u93 93),Z958,Z958⟩,⟨Z2241,Z6708,Z2241,Z2241⟩,Z3763,Z4989⟩,⟨⟨Z1222,Z5633,Z1222,Z1222⟩,⟨(R (R Z2585 u54 54) u58 58),Z7332,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R u3 Z4197 3) u93 93),(R Z5222 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5230 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1232,(R Z5639 u117 117),Z1232,Z1232⟩,⟨(R Z2608 u122 122),(R (R Z7472 u35 35) u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z4228⟩,⟨⟨Z440,(R Z5326 u127 127),Z440,Z440⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5817 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2914,Z4749⟩,⟨⟨(R u71 Z740 71),(R Z5428 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,(R Z6028 u4 4),Z1871,Z1871⟩,(R u126 Z3302 126),Z4901⟩,⟨⟨(R u84 Z1000 84),(R Z5523 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z2273 108),(R (R Z6752 u4 4) u11 11),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3783,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5252,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5680 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2661,(R u3 Z4321 3)⟩,⟨⟨Z538,Z5349,Z538,Z538⟩,⟨(R u92 Z1651 92),(R (R Z5836 u109 109) u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4808⟩,⟨⟨Z797,Z5451,Z797,Z797⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6200 u11 11),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z3446,Z4937⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨Z2308,(R (R Z6868 u4 4) u35 35),Z2308,Z2308⟩,Z3841,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5289 u109 109),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u92 Z1426 92),(R Z5698 u117 117),(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R u84 Z2711 84),(R u3 Z4449 3)⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z5389 u127 127),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5854,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u57 Z3022 57),Z4832⟩,⟨⟨(R u65 Z853 65),(R (R Z5487 u109 109) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z2068 102),(R Z6344 u52 52),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3572,(R Z4958 u109 109)⟩,⟨⟨Z1124,(R (R Z5581 u93 93) u117 117),Z1124,Z1124⟩,⟨(R (R Z2453 u109 109) u127 127),Z6983,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3884,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5306 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5797,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2827,(R u3 Z4681 3)⟩,⟨⟨Z663,Z5409,Z663,Z663⟩,⟨(R Z1817 u67 67),(R (R Z5871 u117 117) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4882 u109 109) u127 127)⟩,⟨⟨(R u84 Z906 84),(R Z5503 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2189,Z6512,Z2189,Z2189⟩,Z3635,(R Z4976 u93 93)⟩,⟨⟨Z1197,Z5620,Z1197,Z1197⟩,⟨(R u121 Z2535 121),(R Z7232 u11 11),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R u3 Z4089 3) u109 109),(R Z5207 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5234 u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),(R Z5643 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2613,Z7654,Z2613,Z2613⟩,(R (R u3 Z4249 3) u127 127)⟩,⟨⟨Z472,(R (R Z5332 u93 93) u109 109),Z472,Z472⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5822 u109 109) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2923,Z4778⟩,⟨⟨(R u71 Z748 71),Z5436,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1953 102),(R Z6052 u19 19),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u126 Z3306 126),Z4922⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z5527 u93 93),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6786 u4 4) u35 35),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3803,(R Z5021 u109 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5256,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u92 Z1328 92),(R Z5685 u109 109),(R u92 Z1328 92),(R u92 Z1328 92)⟩,Z2665,Z4364⟩,⟨⟨(R Z544 u67 67),Z5356,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u65 Z1692 65),Z5840,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2957 121),(R Z4812 u127 127)⟩,⟨⟨Z803,Z5474,Z803,Z803⟩,⟨(R u71 Z2013 71),(R (R Z6228 u11 11) u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3522,Z4943⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5566 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6884 u11 11),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3860,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5293,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5703 u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R (R Z2740 u54 54) u61 61),(R u3 Z4485 3)⟩,⟨⟨Z609,(R Z5394 u109 109),Z609,Z609⟩,⟨(R u102 Z1750 102),(R Z5858 u117 117),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u57 Z3032 57),Z4843⟩,⟨⟨Z864,Z5491,Z864,Z864⟩,⟨Z2076,(R Z6396 u52 52),Z2076,Z2076⟩,Z3579,(R Z4962 u117 117)⟩,⟨⟨Z1128,(R (R Z5585 u93 93) u127 127),Z1128,Z1128⟩,⟨Z2463,(R Z7044 u11 11),Z2463,Z2463⟩,(R u3 Z3985 3),(R Z5055 u127 127)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z5311 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1545 126),(R Z5801 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z683,(R (R Z5414 u117 117) u127 127),Z683,Z683⟩,⟨(R u108 Z1849 108),(R Z5968 u4 4),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u126 Z3197 126),Z4887⟩,⟨⟨Z910,(R Z5507 u127 127),Z910,Z910⟩,⟨(R (R (R Z2214 u11 11) u35 35) u44 44),Z6592,(R (R (R Z2214 u11 11) u35 35) u44 44),(R (R (R Z2214 u11 11) u35 35) u44 44)⟩,Z3716,Z4982⟩,⟨⟨Z1210,(R Z5625 u109 109),Z1210,Z1210⟩,⟨(R u121 Z2548 121),(R (R Z7285 u11 11) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4108 u117 117),Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5240,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),(R Z5647 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2643,(R Z7794 u52 52),Z2643,Z2643⟩,(R u3 Z4285 3)⟩,⟨⟨(R u106 Z481 106),(R Z5337 u93 93),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u92 Z1638 92),(R (R Z5827 u109 109) u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,Z2927,Z4792⟩,⟨⟨Z758,Z5440,Z758,Z758⟩,⟨(R u102 Z1962 102),Z6092,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3333,Z4928⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5531 u93 93) u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u108 Z2287 108),(R (R (R Z6811 u4 4) u19 19) u35 35),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3826,(R Z5025 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5279,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5689 u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u84 Z2696 84),(R (R u3 Z4393 3) u93 93)⟩,⟨⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44),Z5361,(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44),(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44)⟩,⟨(R u65 Z1700 65),Z5845,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2961 121),(R Z4819 u93 93)⟩,⟨⟨Z808,Z5479,Z808,Z808⟩,⟨(R u71 Z2021 71),(R Z6244 u19 19),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3545,Z4947⟩,⟨⟨Z1079,(R (R Z5573 u93 93) u117 117),Z1079,Z1079⟩,⟨Z2404,(R Z6901 u11 11),Z2404,Z2404⟩,Z3864,Z5042⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5297 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5707 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u126 Z2809 126),(R Z4624 u109 109)⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5398,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u106 Z1758 106),(R Z5862 u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u121 Z3058 121),Z4870⟩,⟨⟨(R u84 Z894 84),(R Z5495 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6424 u19 19) u35 35),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3594,(R Z4966 u93 93)⟩,⟨⟨(R u71 Z1165 71),Z5592,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2497 108),Z7059,(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R Z4020 u109 109),Z5195⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5318,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z5806 u127 127),Z1554,Z1554⟩,Z2878,Z4736⟩,⟨⟨(R Z700 u110 110),(R Z5418 u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1857,(R Z5984 u4 4),Z1857,Z1857⟩,(R u126 Z3208 126),Z4892⟩,⟨⟨(R u84 Z948 84),(R (R Z5513 u93 93) u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z2223 108),(R Z6668 u52 52),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3742,Z4986⟩,⟨⟨(R u84 Z1219 84),(R Z5630 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7298,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R u3 Z4189 3),(R Z5218 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5245,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1296,(R Z5651 u127 127),Z1296,Z1296⟩,⟨Z2647,(R Z7852 u52 52),Z2647,Z2647⟩,(R Z4300 u117 117)⟩,⟨⟨(R u106 Z486 106),(R Z5344 u109 109),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u92 Z1644 92),(R (R Z5832 u109 109) u117 117),(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R u57 Z2939 57),Z4804⟩,⟨⟨Z777,(R Z5446 u109 109),Z777,Z777⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6180 u11 11),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3341,(R Z4933 u117 117)⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5555 u93 93) u117 117),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u46 Z2299 46),(R (R Z6849 u4 4) u35 35),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3830,(R Z5029 u109 109)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z5284 u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1393,(R Z5694 u117 117),Z1393,Z1393⟩,(R u84 Z2705 84),(R u3 Z4421 3)⟩,⟨⟨(R u92 Z575 92),Z5384,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1706,Z5850,Z1706,Z1706⟩,Z3018,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5483 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2047,(R Z6288 u52 52),Z2047,Z2047⟩,Z3564,(R Z4952 u93 93)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z5577 u93 93) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6921,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3880,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5302 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1461,(R Z5793 u109 109),Z1461,Z1461⟩,(R u126 Z2816 126),(R u3 Z4649 3)⟩,⟨⟨Z654,Z5403,Z654,Z654⟩,⟨(R Z1813 u67 67),Z5866,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z3071,(R Z4877 u109 109)⟩,⟨⟨(R u84 Z902 84),(R Z5499 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6448 u19 19),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3616,(R Z4972 u93 93)⟩,⟨⟨(R u71 Z1172 71),(R Z5597 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2507,(R Z7176 u11 11),Z2507,Z2507⟩,Z4060,Z5201⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5322,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5810 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4744⟩,⟨⟨(R Z704 u110 110),(R Z5424 u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u108 Z1861 108),(R Z6008 u4 4),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z3233 u61 61) u64 64),(R Z4897 u127 127)⟩,⟨⟨Z961,(R (R Z5517 u93 93) u117 117),Z961,Z961⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6712 u52 52),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3775,(R Z4990 u127 127)⟩,⟨⟨Z1223,(R Z5634 u117 117),Z1223,Z1223⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7423,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R u3 Z4205 3),(R Z5223 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5231 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,Z5640,Z1235,Z1235⟩,⟨(R Z2610 u122 122),(R Z7559 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z4232⟩,⟨⟨Z452,(R Z5327 u93 93),Z452,Z452⟩,⟨Z1606,(R (R Z5819 u109 109) u117 117),Z1606,Z1606⟩,Z2916,(R Z4750 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5429 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1893 u5 5) u33 33) u38 38) u39 39),(R Z6036 u11 11),(R (R (R (R Z1893 u5 5) u33 33) u38 38) u39 39),(R (R (R (R Z1893 u5 5) u33 33) u38 38) u39 39)⟩,(R u126 Z3303 126),(R Z4902 u127 127)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5524 u93 93) u109 109),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u108 Z2275 108),(R (R (R Z6757 u4 4) u11 11) u35 35),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3787,Z4999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5253,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1316 92),(R Z5681 u109 109),(R u92 Z1316 92),(R u92 Z1316 92)⟩,Z2662,(R u3 Z4341 3)⟩,⟨⟨(R Z540 u67 67),Z5350,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1652,(R (R Z5837 u109 109) u127 127),Z1652,Z1652⟩,(R u121 Z2954 121),(R Z4809 u117 117)⟩,⟨⟨Z798,Z5452,Z798,Z798⟩,⟨(R u71 Z2007 71),(R (R Z6208 u11 11) u35 35),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3447,(R Z4938 u93 93)⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R Z5563 u93 93) u109 109),(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨Z2310,(R (R Z6872 u4 4) u52 52),Z2310,Z2310⟩,Z3854,(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨Z294,(R Z5290 u109 109),Z294,Z294⟩,⟨(R u92 Z1427 92),Z5699,(R u92 Z1427 92),(R u92 Z1427 92)⟩,Z2713,(R u3 Z4457 3)⟩,⟨⟨(R u108 Z590 108),(R Z5390 u109 109),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u102 Z1744 102),Z5855,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u57 Z3029 57),(R Z4834 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5488,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z2070 102),Z6348,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3574,Z4959⟩,⟨⟨Z1125,(R (R Z5582 u93 93) u117 117),Z1125,Z1125⟩,⟨Z2454,(R Z7037 u11 11),Z2454,Z2454⟩,Z3885,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z5308 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1541 126),(R Z5798 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2830,Z4684⟩,⟨⟨(R u46 Z665 46),Z5410,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1818,(R Z5872 u127 127),Z1818,Z1818⟩,(R u108 Z3114 108),Z4883⟩,⟨⟨Z907,(R Z5504 u117 117),Z907,Z907⟩,⟨(R (R Z2210 u35 35) u44 44),Z6524,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3656,(R Z4977 u93 93)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5621 u117 117),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u121 Z2541 121),(R Z7235 u11 11),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4092 u109 109),(R Z5208 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5235,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1265 121),Z5644,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2634 u35 35) u52 52),Z7659,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,(R Z4260 u93 93)⟩,⟨⟨(R u106 Z473 106),(R Z5333 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5824 u109 109) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2924,(R Z4780 u117 117)⟩,⟨⟨(R u71 Z749 71),Z5437,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1954 102),Z6056,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R Z3315 u127 127),(R Z4923 u93 93)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5528 u93 93) u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6794 u4 4),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3805,Z5022⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5257 u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1339 u122 122),(R (R Z5686 u109 109) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2693,(R (R u3 Z4369 3) u93 93)⟩,⟨⟨(R Z545 u67 67),Z5357,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u65 Z1694 65),Z5841,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2958 121),(R Z4813 u93 93)⟩,⟨⟨Z804,Z5475,Z804,Z804⟩,⟨(R u71 Z2016 71),(R Z6232 u11 11),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3524,(R Z4944 u109 109)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5568 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6885,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3861,Z5039⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5294 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5704 u117 117) u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R (R Z2741 u54 54) u61 61),Z4508⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u15 15),(R Z5395 u109 109),(R (R (R Z621 u5 5) u9 9) u15 15),(R (R (R Z621 u5 5) u9 9) u15 15)⟩,⟨(R u106 Z1753 106),(R (R Z5859 u117 117) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u57 Z3033 57),Z4846⟩,⟨⟨Z882,Z5492,Z882,Z882⟩,⟨Z2081,Z6400,Z2081,Z2081⟩,Z3589,Z4963⟩,⟨⟨(R u71 Z1158 71),(R (R Z5586 u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2469 46),Z7054,(R u46 Z2469 46),(R u46 Z2469 46)⟩,(R (R u3 Z3993 3) u93 93),(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5312 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1546 126),Z5802,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2873 u117 117) u127 127),Z4724⟩,⟨⟨Z689,Z5415,Z689,Z689⟩,⟨Z1851,(R Z5972 u4 4),Z1851,Z1851⟩,(R u126 Z3199 126),(R Z4888 u127 127)⟩,⟨⟨Z915,(R Z5508 u127 127),Z915,Z915⟩,⟨(R u108 Z2217 108),(R Z6596 u52 52),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3718,(R Z4983 u109 109)⟩,⟨⟨Z1212,(R Z5626 u109 109),Z1212,Z1212⟩,⟨(R Z2556 u117 117),Z7293,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R u3 Z4113 3),Z5215⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5241,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u121 Z1277 121),(R Z5648 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2644,(R Z7796 u52 52),Z2644,Z2644⟩,Z4288⟩,⟨⟨(R u106 Z482 106),(R Z5338 u93 93),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u92 Z1639 92),(R Z5829 u109 109),(R u92 Z1639 92),(R u92 Z1639 92)⟩,Z2928,(R Z4799 u93 93)⟩,⟨⟨Z770,Z5441,Z770,Z770⟩,⟨(R u102 Z1963 102),Z6100,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3335,(R Z4929 u109 109)⟩,⟨⟨(R u84 Z1012 84),(R Z5552 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 Z2293 108),(R Z6818 u4 4),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3827,Z5026⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5280,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1365 u11 11) u19 19) u28 28),Z5690,(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,(R u84 Z2699 84),(R (R (R u3 Z4405 3) u93 93) u117 117)⟩,⟨⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44),(R Z5362 u127 127),(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44),(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R Z5846 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2962 121),(R Z4820 u93 93)⟩,⟨⟨Z809,(R Z5480 u127 127),Z809,Z809⟩,⟨(R u71 Z2022 71),Z6248,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3546,Z4949⟩,⟨⟨Z1082,(R Z5574 u93 93),Z1082,Z1082⟩,⟨Z2407,(R Z6905 u11 11),Z2407,Z2407⟩,Z3866,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5299 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5789 u109 109),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u126 (R u102 Z2812 102) 126),(R (R (R u3 Z4633 3) u109 109) u117 117)⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5400,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1794,(R Z5863 u117 117),Z1794,Z1794⟩,(R u121 Z3059 121),Z4871⟩,⟨⟨Z897,Z5496,Z897,Z897⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6428 u19 19),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3596,(R Z4967 u93 93)⟩,⟨⟨(R u71 Z1167 71),(R Z5594 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2498 108),Z7070,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u3 Z4041 3),Z5196⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5319 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,(R Z5807 u117 117),Z1557,Z1557⟩,Z2888,Z4738⟩,⟨⟨(R Z701 u110 110),(R Z5419 u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u108 Z1858 108),(R Z5988 u4 4),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z4893 u127 127)⟩,⟨⟨(R u84 Z950 84),(R Z5514 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2224 108),Z6672,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3750,(R Z4987 u117 117)⟩,⟨⟨(R u84 Z1220 84),(R (R Z5631 u109 109) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7308,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4192,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5246 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5652 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2651,Z4308⟩,⟨⟨Z487,Z5345,Z487,Z487⟩,⟨Z1646,(R (R Z5833 u109 109) u117 117),Z1646,Z1646⟩,(R u57 Z2941 57),(R Z4805 u109 109)⟩,⟨⟨Z787,Z5447,Z787,Z787⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z6184 u11 11) u19 19),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3412,Z4934⟩,⟨⟨(R u84 Z1019 84),(R (R Z5559 u93 93) u109 109),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u46 Z2300 46),(R (R Z6854 u4 4) u52 52),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3832,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5285 u109 109),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u92 Z1421 92),Z5695,(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R u84 Z2707 84),Z4436⟩,⟨⟨Z583,Z5385,Z583,Z583⟩,⟨Z1712,(R Z5851 u127 127),Z1712,Z1712⟩,(R u57 Z3019 57),Z4829⟩,⟨⟨(R u65 Z847 65),(R (R Z5484 u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z2058 102),Z6292,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3566,Z4953⟩,⟨⟨Z1105,(R Z5578 u93 93),Z1105,Z1105⟩,⟨(R Z2449 u109 109),Z6923,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3881,Z5048⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5303 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5794 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 (R u102 Z2818 102) 126),(R u3 Z4665 3)⟩,⟨⟨(R u46 Z656 46),Z5405,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1814 u67 67),(R Z5868 u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4879 u109 109) u117 117)⟩,⟨⟨(R u84 Z903 84),Z5500,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6472,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3617,(R Z4973 u93 93)⟩,⟨⟨(R u71 Z1174 71),(R Z5617 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2509 57),(R (R Z7200 u11 11) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4064,Z5202⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5323 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5812 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2910,Z4745⟩,⟨⟨(R u71 Z733 71),(R Z5425 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 Z1862 108),(R Z6012 u4 4),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z3234 u61 61) u64 64),(R Z4898 u117 117)⟩,⟨⟨(R Z969 u67 67),(R Z5518 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6717 u4 4),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3776,(R Z4994 u109 109)⟩,⟨⟨(R u84 Z1225 84),Z5636,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2589,Z7438,Z2589,Z2589⟩,(R (R u3 Z4221 3) u109 109),(R (R Z5227 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5232 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1239 57),Z5641,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2611 u122 122),(R Z7600 u19 19),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),(R Z5328 u93 93),(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨Z1614,(R Z5820 u109 109),Z1614,Z1614⟩,Z2920,Z4769⟩,⟨⟨(R u71 Z745 71),Z5431,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6040,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 Z3304 126),(R Z4903 u127 127)⟩,⟨⟨(R u84 Z1002 84),(R Z5525 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R (R Z6762 u4 4) u11 11) u52 52),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3789,Z5000⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5254 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1317 92),(R (R Z5683 u109 109) u117 117),(R u92 Z1317 92),(R u92 Z1317 92)⟩,Z2663,Z4344⟩,⟨⟨(R Z541 u67 67),(R Z5351 u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1656,Z5838,Z1656,Z1656⟩,(R u121 Z2955 121),Z4810⟩,⟨⟨Z799,(R Z5453 u127 127),Z799,Z799⟩,⟨(R u71 Z2010 71),(R Z6212 u11 11),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3517,Z4939⟩,⟨⟨(R Z1072 u117 117),(R (R Z5564 u93 93) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6876 u4 4) u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3858,Z5036⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5291 u109 109) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5701 u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,Z2732,(R (R u3 Z4465 3) u127 127)⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R Z5391 u109 109),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u106 Z1746 106),(R Z5856 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z3030 57),Z4836⟩,⟨⟨(R u65 Z856 65),Z5489,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z2071 102),Z6356,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3575,Z4960⟩,⟨⟨Z1126,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1126,Z1126⟩,⟨(R u46 Z2456 46),(R Z7038 u11 11),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3886,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z5309 u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1542 126),Z5799,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2836,(R (R u3 Z4689 3) u127 127)⟩,⟨⟨Z679,(R Z5411 u127 127),Z679,Z679⟩,⟨(R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52),(R Z5956 u4 4),(R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52),(R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52)⟩,(R u108 (R u92 Z3117 92) 108),Z4884⟩,⟨⟨Z908,(R (R Z5505 u117 117) u127 127),Z908,Z908⟩,⟨(R (R Z2212 u11 11) u44 44),(R Z6528 u52 52),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,Z3661,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5623,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u121 Z2542 121),(R (R Z7263 u11 11) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4096,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5238,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1270 121),Z5645,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2640,(R Z7730 u52 52),Z2640,Z2640⟩,(R u3 Z4265 3)⟩,⟨⟨(R u106 Z476 106),(R Z5334 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u92 Z1633 92),(R Z5825 u109 109),(R u92 Z1633 92),(R u92 Z1633 92)⟩,Z2925,Z4782⟩,⟨⟨(R u71 Z751 71),Z5438,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1957 102),Z6060,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3318,Z4924⟩,⟨⟨(R u84 Z1008 84),(R Z5529 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6795 u4 4),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3806,Z5023⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5277 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,Z5687,Z1341,Z1341⟩,Z2694,(R (R u3 Z4373 3) u93 93)⟩,⟨⟨Z546,Z5358,Z546,Z546⟩,⟨(R u65 Z1695 65),(R Z5842 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2959 121),(R Z4814 u93 93)⟩,⟨⟨Z805,Z5476,Z805,Z805⟩,⟨(R u71 Z2018 71),Z6236,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3530,Z4945⟩,⟨⟨Z1076,(R (R Z5571 u93 93) u127 127),Z1076,Z1076⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,Z3862,Z5040⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5295,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5705,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R (R Z2743 u54 54) u61 61),(R (R u3 Z4509 3) u127 127)⟩,⟨⟨Z626,(R (R Z5396 u109 109) u127 127),Z626,Z626⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5860,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u57 Z3034 57),Z4847⟩,⟨⟨(R u84 Z891 84),(R Z5493 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2083,(R Z6404 u19 19),Z2083,Z2083⟩,Z3591,Z4964⟩,⟨⟨(R u71 Z1161 71),(R Z5590 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2486 108),Z7056,(R u108 Z2486 108),(R u108 Z2486 108)⟩,(R Z3996 u93 93),Z5193⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5314,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1547 u93 93),Z5804,(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R (R Z2875 u117 117) u127 127),(R Z4732 u127 127)⟩,⟨⟨Z692,(R Z5416 u127 127),Z692,Z692⟩,⟨(R u108 Z1852 108),(R Z5976 u4 4),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u126 Z3201 126),(R Z4890 u117 117)⟩,⟨⟨(R u84 Z945 84),(R Z5509 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z2220 108),Z6600,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3719,Z4984⟩,⟨⟨(R u84 Z1213 84),(R (R Z5628 u109 109) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2560,Z7295,Z2560,Z2560⟩,Z4116,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5243 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1282 u93 93),(R (R Z5649 u117 117) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2645,(R (R Z7832 u35 35) u52 52),Z2645,Z2645⟩,(R u3 Z4289 3)⟩,⟨⟨(R u106 Z484 106),Z5340,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1640,(R Z5830 u109 109),Z1640,Z1640⟩,Z2929,Z4800⟩,⟨⟨Z771,(R Z5442 u127 127),Z771,Z771⟩,⟨(R u102 Z1966 102),Z6168,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3337,Z4930⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5553 u93 93),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u46 Z2296 46),(R (R Z6827 u4 4) u52 52),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3828,Z5027⟩⟩,⟨⟨⟨Z247,(R Z5281 u117 117),Z247,Z247⟩,⟨(R u92 Z1372 92),Z5691,(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R u84 Z2702 84),(R (R u3 Z4413 3) u93 93)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z5382 u109 109),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z5848 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2963 121),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z810,(R Z5481 u109 109),Z810,Z810⟩,⟨(R u71 Z2023 71),Z6252,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3550,Z4950⟩,⟨⟨Z1088,(R Z5575 u93 93),Z1088,Z1088⟩,⟨Z2413,Z6918,Z2413,Z2413⟩,Z3868,Z5045⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5300,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1443 92),(R Z5790 u109 109),(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u126 Z2813 126),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z652,Z5401,Z652,Z652⟩,⟨Z1805,(R Z5864 u117 117),Z1805,Z1805⟩,(R u121 Z3060 121),Z4874⟩,⟨⟨Z899,Z5497,Z899,Z899⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6432 u19 19),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3614,(R Z4970 u93 93)⟩,⟨⟨(R u71 Z1169 71),Z5595,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2499 108),Z7073,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z4044,Z5199⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5320,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,Z5808,Z1560,Z1560⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4742⟩,⟨⟨(R Z702 u110 110),(R Z5422 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u108 Z1859 108),(R Z5996 u4 4),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3231,(R Z4894 u117 117)⟩,⟨⟨(R u84 Z952 84),(R Z5515 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2233,(R Z6704 u52 52),Z2233,Z2233⟩,Z3756,Z4988⟩,⟨⟨(R u84 Z1221 84),Z5632,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7309,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4196,(R Z5221 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z5250 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5678,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2656,(R (R u3 Z4309 3) u127 127)⟩,⟨⟨Z526,Z5346,Z526,Z526⟩,⟨(R u92 Z1649 92),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u57 Z2946 57),Z4806⟩,⟨⟨Z788,Z5448,Z788,Z788⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6188 u11 11),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3437,Z4935⟩,⟨⟨Z1023,(R (R Z5560 u93 93) u109 109),Z1023,Z1023⟩,⟨(R u46 Z2304 46),(R (R Z6866 u4 4) u35 35),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3833,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5286 u109 109),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5696,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u84 Z2708 84),(R (R u3 Z4437 3) u109 109)⟩,⟨⟨(R u92 Z586 92),Z5387,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R (R (R Z1734 u2 2) u33 33) u38 38) u42 42),(R Z5852 u127 127),(R (R (R (R Z1734 u2 2) u33 33) u38 38) u42 42),(R (R (R (R Z1734 u2 2) u33 33) u38 38) u42 42)⟩,(R u57 Z3020 57),(R Z4830 u109 109)⟩,⟨⟨(R u65 Z849 65),(R Z5485 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z2059 102),(R Z6300 u19 19),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3568,Z4954⟩,⟨⟨Z1110,(R Z5579 u93 93),Z1110,Z1110⟩,⟨(R (R Z2450 u109 109) u127 127),Z6934,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3882,Z5049⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5304,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5795 u109 109) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2825,Z4668⟩,⟨⟨Z657,Z5406,Z657,Z657⟩,⟨(R Z1815 u67 67),(R Z5869 u117 117),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4880 u109 109)⟩,⟨⟨(R u84 Z904 84),Z5501,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6488 u52 52),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3619,(R Z4974 u93 93)⟩,⟨⟨(R u71 Z1175 71),Z5618,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2512 57),(R Z7203 u11 11),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4068 u93 93),Z5205⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5324,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5814,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2911,Z4746⟩,⟨⟨(R u71 Z736 71),(R Z5426 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u108 Z1864 108),(R Z6020 u4 4),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R (R Z3235 u61 61) u64 64),(R Z4899 u117 117)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5519 u93 93),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6719 u4 4),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3778,Z4995⟩,⟨⟨(R u84 Z1226 84),(R Z5637 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2596,Z7443,Z2596,Z2596⟩,(R Z4224 u109 109),(R Z5228 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22823 ok22823)
