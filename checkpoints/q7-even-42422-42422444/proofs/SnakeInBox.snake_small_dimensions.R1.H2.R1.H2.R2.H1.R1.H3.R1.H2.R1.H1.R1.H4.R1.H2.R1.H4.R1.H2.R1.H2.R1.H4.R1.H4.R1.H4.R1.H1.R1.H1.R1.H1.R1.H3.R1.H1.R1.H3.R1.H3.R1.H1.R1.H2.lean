import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s33148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 12886311068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 131956025983066) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 8560226075896518934540) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9195012228) (lf 1105960) (lf 9195012228) (lf 9195012228)) (node (lf 7449600047) (lf 100067101294632) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568620961942) (lf 9150639026026098540640) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 8121147447) (lf 7674638250666331865110) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1106020) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 12886311012) (lf 12886417590) (lf 12886417590)) (node (lf 1843297) (lf 134703329247300) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 8781442902787499622436) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 136349911810072) (lf 121506572230805) (lf 121506572230805)) (node (lf 14228693186) (lf 136351656640566) (lf 14228693186) (lf 14228693186)) (node (lf 1908841) (lf 1044936277747367944) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 8560226106682844512324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 1080963976596946998) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107586627) (lf 136354877866086) (lf 6107586627) (lf 6107586627)) (node (lf 9372022478413690945710) (lf 1044916484389994516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 95118293082253) (lf 12886310923) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155862660497424) (lf 128655746220072) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1558297154224275530) (lf 134702523547656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 206716307161192) (lf 765696601867157530) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1677893651) (lf 17046790270) (lf 1677893651) (lf 1677893651)) (node (lf 69823216672815) (lf 119858310889548) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 7674476113383164837896) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 8191327236412815376420) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 12214255640) (lf 4228112407) (lf 4228112407)) (node (lf 58829979639883) (lf 16644571256) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880550) (lf 6124985642184786214924) (lf 136355549880550) (lf 136355549880550)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 11543830552) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 1278052) (lf 11611234467) (lf 11611234467)) (node (lf 1531272257522515988) (lf 128649974808652) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507057856721) (lf 7674593213570546450452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187975) (lf 136350985551883) (lf 1187975) (lf 1187975)) (node (lf 1499315) (lf 139646433067048) (lf 1499315) (lf 1499315)) (node (lf 14832853205) (lf 1103472078725873686) (lf 14832853205) (lf 14832853205)) (node (lf 1720444884026638398) (lf 972868784883023904) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84022336846697872777953286) (lf 1008926169741606923) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292319) (lf 1053962171115716698) (lf 12819292319) (lf 12819292319)) (node (lf 1603336999258325028) (lf 7969669054559328321544) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408169) (lf 8781695105466144456742) (lf 3408169) (lf 3408169))) (node (node (lf 2617548835) (lf 116553870311448) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 1117015865776078944) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 6493929530858903093260) (lf 131407411962027) (lf 131407411962027)) (lf 3490139))) (node (node (node (lf 188423) (lf 139647037456408) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 1053958871507091540) (lf 130303739076749) (lf 130303739076749)) (node (lf 16577716441) (lf 1053958868151599188) (lf 16577716441) (lf 16577716441)) (node (lf 2023669) (lf 101165136347158) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 119859653066763) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 105565331488822) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 1103475378200330276) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260675) (lf 7010510435711887654948) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233365) (lf 1117019160485757030) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161584323) (lf 1117021361992040554) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 8781388844198808289288) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473717) (lf 1044949475108126800) (lf 3473717) (lf 3473717))) (node (node (lf 6778331173) (lf 139646433263640) (lf 6778331173) (lf 6778331173)) (node (lf 14027448523) (lf 15704342604) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929839) (lf 8781388846397831544844) (lf 62129856929839) (lf 62129856929839)) (lf 3359079)))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 119858311430234) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396716473473078771728) (lf 126458870415456) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203907735727) (lf 6124994653782087483412) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 106507) (lf 5100601355) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 116559775957032) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 1080992560946430052) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114800375) (lf 891813891356016662) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570224147) (lf 15435874315) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261814) (lf 136352328155256) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 134704671424600) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 7674701308757696561188) (lf 3162383) (lf 3162383))) (node (node (lf 120956816408724) (lf 136347495235608) (lf 120956816408724) (lf 120956816408724)) (node (lf 14228693124) (lf 9371900852629469298742) (lf 14228693124) (lf 14228693124)) (node (lf 66528037642343) (lf 7453367386077380771848) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 8781695125257353756746) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 116561118724180) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916739) (lf 139653681234026) (lf 14295916739) (lf 14295916739)) (node (lf 62129856716849) (lf 7010501419716539875348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 774704907479523466) (lf 11543347211) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 132504104607919) (lf 14227767336) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610379350219) (lf 134699569905676) (lf 122610379350219) (lf 122610379350219)) (node (lf 1121531563521933528) (lf 8781695098869074690074) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5704458261) (lf 131948912148491) (lf 5704458261) (lf 5704458261)) (node (lf 11732696719070564040734) (lf 136350985551948) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6778806307) (lf 6051198663690790535176) (lf 6778806307) (lf 6778806307)) (node (lf 3326235) (lf 8781695104366632828964) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 128655746220056) (lf 12819095707) (lf 12819095707)) (node (lf 120410416439491) (lf 139650862661708) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 7010429357724455305228) (lf 61030076604459) (lf 61030076604459)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 1105944) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 16644276344) (lf 15772016811) (lf 15772016811)) (node (lf 121510599237829) (lf 1080992560946430028) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367919587536) (lf 7969786154746709934100) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1302667) (lf 12214255623) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 1080980466318344232) (lf 1466515) (lf 1466515)) (node (lf 14832803997) (lf 1103489670912180246) (lf 14832803997) (lf 14832803997)) (node (lf 140204310257855) (lf 882802288551657504) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256632915856606773254) (lf 1117012562409111563) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9371810785588483047582) (lf 123156845854816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029942616103) (lf 101164196823048) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195179) (lf 7969849220534656024624) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 136347495530520) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920055308) (lf 136352327729252) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458690218) (lf 7674521151578461880332) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3375457))) (node (node (node (lf 1237127) (lf 1277963) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 1053962170041974874) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16577667223) (lf 9371999948313946046548) (lf 16577667223) (lf 16577667223)) (node (lf 2023651) (lf 6272631657866327261206) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 128655746220043) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 1008906383632629814) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114603743) (lf 1103490771363348516) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 7969741127546529169444) (lf 3350935) (lf 3350935))) (node (node (lf 1270031589404983306) (lf 1117024657037197323) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15235342531) (lf 12886392886) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 7969741112153366380552) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424567) (lf 7674728344649111994430) (lf 3424567) (lf 3424567))) (node (node (lf 11544076450) (lf 1144050653250650136) (lf 11544076450) (lf 11544076450)) (node (lf 13893198023) (lf 119860995244116) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 855785093665898508) (lf 69826438324327) (lf 69826438324327)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 136350985846904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123159329751184) (lf 139653010145376) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773485263) (lf 8559964871516177481748) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1155211) (lf 126453166161960) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 128654404042792) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 9150639029324633423974) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 7969849206241004863510) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 16107233392) (lf 14161191059) (lf 14161191059)) (node (lf 12819194011) (lf 14631141466) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401054597152) (lf 1103509465208782916) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293455) (lf 8781505953182282924068) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 1409048) (lf 1302559) (lf 1302559)) (node (lf 1468229558381068294) (lf 1572940) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 62129454227497) (lf 8560226073697495678984) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244363) (lf 8781695136252470034526) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 126456723374182) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 116554944118860) (lf 1728659) (lf 1728659)) (node (lf 1657386792661942320) (lf 8560027921910960783380) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647185) (lf 119858311258202) (lf 647185) (lf 647185)) (node (lf 132504104607889) (lf 15435874344) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 1103492968776024076) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007261) (lf 855774093314916384) (lf 2007261) (lf 2007261))) (node (node (lf 85771907383428) (lf 1008922871206674439) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575583) (lf 116559776088148) (lf 12953575583) (lf 12953575583)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 8560081975002093977638) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 14630469656) (lf 14966841503) (lf 14966841503)) (node (lf 981897982089117834) (lf 1144030866470584404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630363545428901930) (lf 7674512144379207122956) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 116557292929048) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 10469802060) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406036) (lf 8634058127770183745620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085497268139327664) (lf 7969849205141493235732) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1433735) (lf 1116992772206690358) (lf 1433735) (lf 1433735)) (node (lf 169328146415636) (lf 131948912345128) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825498701903) (lf 1103492969715548186) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204243140798) (lf 104465953177632) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 819742003734659206) (lf 1053965465221333003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953567408) (lf 1144037462198173792) (lf 12953567408) (lf 12953567408)) (node (lf 108203214782563847118798886) (lf 6125057697579801018376) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178801) (lf 882809992917844030) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 1053958868151468056) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 1117021363334217834) (lf 6376005711) (lf 6376005711)) (node (lf 16175177963) (lf 792710503452639244) (lf 16175177963) (lf 16175177963)) (lf 3490145))) (node (node (node (lf 22541666164741) (lf 119857237147659) (lf 22541666164741) (lf 22541666164741)) (node (lf 3288719399) (lf 128653330301028) (lf 3288719399) (lf 3288719399)) (node (lf 16577716423) (lf 1053962166686482522) (lf 16577716423) (lf 16577716423)) (node (lf 1859763) (lf 8191093041535610290198) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 622599) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 1080963977670688822) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070927) (lf 1103512761596231716) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 7231889378995314442276) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 11544002584) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 12214435894) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 828759097586614280) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244351) (lf 8560181067388035842110) (lf 3244351) (lf 3244351))) (node (node (lf 1368103) (lf 10469605416) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 128657088397396) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 7231979437793722482700) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506539)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 954863187030343734) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429430928) (lf 16643981412) (lf 131956429430928) (lf 131956429430928)) (node (lf 9372026984762366017710) (lf 792714901499150356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1155085) (lf 136347495235595) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 12214255656) (lf 62125695688745) (lf 62125695688745)) (node (lf 136354476007636) (lf 9372026982006338224234) (lf 136354476007636) (lf 136354476007636)) (node (lf 16577781943) (lf 7674755344256643710998) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 16644104312) (lf 12013756563) (lf 12013756563)) (node (lf 12752076954) (lf 15704883306) (lf 12752076954) (lf 12752076954)) (node (lf 123709958095064) (lf 1103512766159634536) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227927) (lf 8191264186018032074788) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 11543543832) (lf 6375612447) (lf 6375612447)) (node (lf 15503843527) (lf 1572964) (lf 15503843527) (lf 15503843527)) (node (lf 136355549880550) (lf 5534689831825006821388) (lf 136355549880550) (lf 136355549880550)) (lf 3391821))) (node (node (node (lf 872488965) (lf 10470088728) (lf 872488965) (lf 872488965)) (node (lf 1342130965958639626) (lf 1278028) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 48933972369429) (lf 119853479051340) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192107185) (lf 7010510426915794632724) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 647199) (lf 11543543819) (lf 647199) (lf 647199)) (node (lf 1080969475564880016) (lf 17046683688) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 999920078253867162) (lf 1103464382010146836) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 69826438225983) (lf 999889283538255904) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558702747780) (lf 1117009264881107028) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117047) (lf 1117009267364134996) (lf 140200686117047) (lf 140200686117047)) (node (lf 1053968771877191842) (lf 6124994647185017716744) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3227943) (lf 7969849215037097885734) (lf 3227943) (lf 3227943))) (node (node (lf 1297054836638023696) (lf 15704342552) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8634058124478159274122) (lf 1117012567241195610) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245323) (lf 8781316788803793485836) (lf 131407546245323) (lf 131407546245323)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 126452897726488) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 136349911810124) (lf 130303739125901) (lf 130303739125901)) (node (lf 14967054547) (lf 8634085149367948017748) (lf 14967054547) (lf 14967054547)) (node (lf 811091) (lf 8191246162823429537812) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 1572875) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1117019159478976552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756454942) (lf 134703328296992) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3187075) (lf 1044939574134423584) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 136347495727115) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 139649520484452) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 7674584199774221926408) (lf 128108608643239) (lf 128108608643239)) (node (lf 3326257) (lf 909834889216999492) (lf 3326257) (lf 3326257))) (node (node (lf 8338730055520019054755) (lf 1035951066443415576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 14630469708) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 7010501415318493364236) (lf 1957999) (lf 1957999)) (lf 3424613))) (node (node (node (lf 9740061028098951421958) (lf 136349911810059) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 4228243499) (lf 1080992563899269226) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568621060294) (lf 1053965465221365856) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2007253) (lf 7969741119849947774998) (lf 2007253) (lf 2007253))) (node (node (lf 11879456905) (lf 14630838362) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 12886310988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699612319) (lf 1103512761730449446) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227913) (lf 7010555471708161441828) (lf 3227913) (lf 3227913))) (node (node (lf 14698143899) (lf 10469802008) (lf 14698143899) (lf 14698143899)) (node (lf 46734412128261) (lf 12214632502) (lf 46734412128261) (lf 46734412128261)) (node (lf 8781695141208057757862) (lf 882806691161735176) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 8560262132181328658494) (lf 3350935) (lf 3350935))) (node (node (lf 56628003282983) (lf 128653330300968) (lf 56628003282983) (lf 56628003282983)) (node (lf 62127843434573) (lf 123159932829786) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090855) (lf 7674755338759085572108) (lf 132507192090855) (lf 132507192090855)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1409180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396644407632502292496) (lf 136354072559706) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192058063) (lf 8781695091172493295628) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9664798854) (lf 327691) (lf 9664798854) (lf 9664798854)) (node (lf 11879702699) (lf 12886310952) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568218308758) (lf 9371999954911015813216) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8523800679) (lf 7969786155846221561878) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 819211) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 126456723505254) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018385) (lf 134703463465030) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 936849888569327652) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 139648446742552) (lf 121506572230797) (lf 121506572230797)) (node (lf 116561454579844) (lf 139650191573046) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243941) (lf 1071957875511640072) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162439) (lf 8560262135479863541828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 1144014371380248630) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107586579) (lf 139653412798566) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 6125057704176870785044) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049477) (lf 1409031) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795094032) (lf 136352327729192) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558297154224275482) (lf 1103463281961631756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 206716307161176) (lf 7453250302382673575962) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46730922074131) (lf 119852807847947) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823216672799) (lf 123156845822028) (lf 69823216672799) (lf 69823216672799)) (node (lf 6913040483) (lf 7969624018563054534664) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 8781623046772594769956) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 1572888) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 17047224446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644964585) (lf 6272559594774731063308) (lf 16644964585) (lf 16644964585)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 11542921227) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 15436316774) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531270608053633044) (lf 131948912345164) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507057856689) (lf 7969741118750436147220) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302673) (lf 136350985707640) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 981901273039798312) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 1103473178237517846) (lf 14832853149) (lf 14832853149)) (node (lf 14093884494345342271550) (lf 1044926379994693664) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10256524826167014998022) (lf 119853479051275) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325175) (lf 1080983768879988826) (lf 17114325175) (lf 17114325175)) (node (lf 1603338648727093284) (lf 738665108095631368) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457321) (lf 8560226092389193351210) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 123151745384472) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104516) (lf 1144037463540351072) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411765419) (lf 828744804203675660) (lf 131407411765419) (lf 131407411765419)) (lf 3277151))) (node (node (node (lf 319495) (lf 11544002571) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1080980469271363668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967054487) (lf 1080980466318475348) (lf 14967054487) (lf 14967054487)) (node (lf 2007267) (lf 855766396733489174) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 123158187999243) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 12215222326) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862875) (lf 134702523777060) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293443) (lf 7231871364596804927524) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 1117021358502264843) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235326147) (lf 1144042959756312682) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288167) (lf 6494001586253917896712) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506485) (lf 1071971072872398928) (lf 3506485) (lf 3506485))) (node (node (lf 6778298373) (lf 1117021358502264856) (lf 6778298373) (lf 6778298373)) (node (lf 14027448519) (lf 16107044940) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574823) (lf 7453250294686092181516) (lf 69826572574823) (lf 69826572574823)) (lf 3408231)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 11544002660) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353743) (lf 128657893703776) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485287) (lf 828744804740546580) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 221195) (lf 116557292929064) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 119858310889512) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 1144042956669141092) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 972878684648833046) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 15704580202) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 139650863038590) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457315920) (lf 134705745166440) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 7969849213937586257956) (lf 3211535) (lf 3211535))) (node (node (lf 120956816408716) (lf 139646432772120) (lf 120956816408716) (lf 120956816408716)) (node (lf 1630279) (lf 9371954895824997842998) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 7674728314962298044424) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293511) (lf 8560262142076933308496) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 10920940892388331929636) (lf 119859653607514) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14295916691) (lf 136355548954736) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 7453223277486374420500) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774704907278172292) (lf 116559775956999) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751766673) (lf 14630469672) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350171) (lf 1103472078054785036) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531563521933496) (lf 747687700647411744) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5704425477) (lf 136347495530507) (lf 5704425477) (lf 5704425477)) (node (lf 11732696719070564040734) (lf 139649520484428) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 6124985639985762959368) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 6494019617145101828134) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 139650862661656) (lf 14966579355) (lf 14966579355)) (node (lf 129206509461699) (lf 116561118265428) (lf 129206509461699) (lf 129206509461699)) (node (lf 58830516477995) (lf 7231790286609372577804) (lf 58830516477995) (lf 58830516477995)) (lf 3375445))) (node (node (node (lf 10000343173) (lf 196619) (lf 10000343173) (lf 10000343173)) (node (lf 15771984035) (lf 17046929534) (lf 15771984035) (lf 15771984035)) (node (lf 121510599237781) (lf 1144042956669141068) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085498367919587504) (lf 855785094202769428) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1433739) (lf 12214919222) (lf 1433739) (lf 1433739)) (node (lf 417829) (lf 1144030862041055272) (lf 417829) (lf 417829)) (node (lf 1008927827197329564) (lf 1103490770423824406) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140203773386943) (lf 891809487940616224) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 100615985488019) (lf 1144034160575987723) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691389105) (lf 1035951071141085280) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 855758700152094728) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244331) (lf 8560145030894435418160) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 139646433067032) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 139650862661732) (lf 1695823) (lf 1695823)) (node (lf 1071986469458493610) (lf 6272586616372495335436) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3408225))) (node (node (node (lf 1368199) (lf 1278091) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 123155772112992) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14967005383) (lf 9372026969911710318676) (lf 14967005383) (lf 14967005383)) (node (lf 2023635) (lf 828752501456273430) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 131954281152523) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 100067101671478) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 1103492970386636836) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 8191102056431446442020) (lf 3449251) (lf 3449251))) (node (node (lf 10404368998033136959498) (lf 1144050653854679160) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 105565330898998) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 8191102041038283653128) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522871) (lf 7969876249829001691198) (lf 3522871) (lf 3522871))) (node (node (lf 11074289796) (lf 11544002600) (lf 11074289796) (lf 11074289796)) (node (lf 14966972619) (lf 123159530176596) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324303) (lf 882806691430170636) (lf 69826438324303) (lf 69826438324303)) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 139649520730238) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131955422773392) (lf 15435874404) (lf 131955422773392) (lf 131955422773392)) (node (lf 140203773485231) (lf 6125012668180596998164) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269899) (lf 128652189450280) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 136350985551912) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 9150666050922397696102) (lf 16711885013) (lf 16711885013)) (node (lf 2089207) (lf 8560145016600784257046) (lf 2089207) (lf 2089207))) (node (node (lf 10403111059) (lf 16107044875) (lf 10403111059) (lf 10403111059)) (node (lf 12013887643) (lf 15033794656) (lf 12013887643) (lf 12013887643)) (node (lf 123710025212113) (lf 1103512763743715396) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326223) (lf 7969876235535350530084) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 116559775957016) (lf 2214846491) (lf 2214846491)) (node (lf 1468229558850871302) (lf 14228652116) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 66527500738601) (lf 8560262102494514708488) (lf 66527500738601) (lf 66527500738601)) (lf 3293515))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 1342097980609806346) (lf 128655746629738) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698569923) (lf 1053958868151468108) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792259289136) (lf 8781388850795878055956) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 385035) (lf 119858310889483) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 15704342568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 1103496267310956556) (lf 122610245001371) (lf 122610245001371)) (node (lf 1941725) (lf 882795691481792544) (lf 1941725) (lf 1941725))) (node (node (lf 116558702747794) (lf 1008922871206674443) (lf 116558702747794) (lf 116558702747794)) (node (lf 17114341567) (lf 1035944474071318612) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 7969660047360073564168) (lf 15504007331) (lf 15504007331)) (node (lf 3195173) (lf 936849888703545382) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459926) (lf 15033171992) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1053955576127045770) (lf 1008926176184107098) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1630361895557480490) (lf 7969660049559096819724) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 119852807421963) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 126454307012684) (lf 130304007577771) (lf 130304007577771)) (node (lf 9002984002601856041108) (lf 9371927890719907987540) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974947) (lf 8560145015501272629268) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 1116992771199516683) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 136347495727144) (lf 1499191) (lf 1499191)) (node (lf 69825498701855) (lf 134701180551200) (lf 69825498701855) (lf 69825498701855)) (node (lf 140203706269886) (lf 118759604551712) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143619768341) (lf 1117015860944044043) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953518256) (lf 126455380754532) (lf 12953518256) (lf 12953518256)) (node (lf 108203214755541699262988326) (lf 6272631650169745866760) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211569) (lf 891817192172601406) (lf 3211569) (lf 3211569))) (node (node (lf 15235080355) (lf 1144030862041055256) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 1144042961098489962) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 882782497342226444) (lf 15906726061) (lf 15906726061)) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 10469801995) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 131951865233508) (lf 4228259887) (lf 4228259887)) (node (lf 14966907031) (lf 1080983764853358682) (lf 14966907031) (lf 14966907031)) (node (lf 1728691) (lf 8560027923010472411158) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 1105996) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1116992774689718326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587355) (lf 134702523793446) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 7453250307880231714852) (lf 3383707) (lf 3383707))) (node (node (lf 10537361555) (lf 100066027552792) (lf 10537361555) (lf 10537361555)) (node (lf 46734412128323) (lf 116560447045686) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805189808295) (lf 7969786148149640167432) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277119) (lf 7969930293024530235454) (lf 3277119) (lf 3277119))) (node (node (lf 30239321546787) (lf 116558702215208) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040845519) (lf 131955623329876) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567638062) (lf 7453340366678639755276) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1008906382558887990) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 17046683748) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 101165002129428) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206973497100812292) (lf 139646432772103) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695639569) (lf 1572904) (lf 62125695639569) (lf 62125695639569)) (node (lf 1794139) (lf 9372063010803357253738) (lf 1794139) (lf 1794139)) (node (lf 2023607) (lf 7969930271034297679894) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 11946770586) (lf 16107536496) (lf 11946770586) (lf 11946770586)) (node (lf 123709958095056) (lf 5460866824533992112136) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277079) (lf 8781559996377811468324) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 126455380754456) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 15436611686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 5682263784414951669772) (lf 136355549880550) (lf 136355549880550)) (lf 3440973))) (node (node (node (lf 1409359877) (lf 10469179403) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 14228357204) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 46734814781461) (lf 1053962166686400588) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 7231871355800711905300) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 647215) (lf 128654404042759) (lf 647215) (lf 647215)) (node (lf 1080969475564863632) (lf 119852807847976) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999920078253801626) (lf 134702523645972) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1720444884563640414) (lf 1044925280483049504) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 1117009263874179083) (lf 1237015) (lf 1237015)) (node (lf 140200686117039) (lf 1144030865128407124) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731139018789) (lf 6272568599774962565128) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 8560145025396877279270) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884619280) (lf 16107044888) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921925) (lf 1144034165005467738) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900334251) (lf 6051207673089068548108) (lf 130307900334251) (lf 130307900334251)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 128649974185995) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 139648446742604) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564352199) (lf 8855446078252865290324) (lf 14564352199) (lf 14564352199)) (node (lf 811059) (lf 7674755343157132083220) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 1573003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 1144042956669141032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357932668928030) (lf 134703730999328) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195139) (lf 1071984262045827104) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233367) (lf 139646433263623) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 1053968768185483366) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 7969732104954111623176) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375413) (lf 1044942878038360132) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 1144037459110920216) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 15033172044) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 7305649320498383061004) (lf 62129856929895) (lf 62129856929895)) (lf 3457381))) (node (node (node (lf 79174032212100) (lf 100059182333963) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 1117021360918298730) (lf 7449468971) (lf 7449468971)) (node (lf 999917878626533526) (lf 1080987063388242016) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2023543) (lf 828759098526138390) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 14630469643) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 116561118855252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587343) (lf 1103509463463952426) (lf 17114587343) (lf 17114587343)) (node (lf 3260681) (lf 7969786163542802956324) (lf 3260681) (lf 3260681))) (node (node (lf 14698111123) (lf 126454307012632) (lf 14698111123) (lf 14698111123)) (node (lf 55530505150469) (lf 126456051843126) (lf 55530505150469) (lf 55530505150469)) (node (lf 9076843046387410583718) (lf 891813890416492552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 8560289153779092930622) (lf 3547567) (lf 3547567))) (node (node (lf 56628540153895) (lf 131951865233448) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192783) (lf 14630551642) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 7969903243938975268876) (lf 140203907735787) (lf 140203907735787)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 11544002636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396716465226540220432) (lf 139652607492186) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192058031) (lf 675621310113693716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9664798852) (lf 1138728) (lf 9664798852) (lf 9664798852)) (node (lf 11879702695) (lf 1409064) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1080990361923141732) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 855785094336987158) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 1138788) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 128655746760810) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 134703731900490) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 1044936279626416164) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 327704) (lf 121506572181645) (lf 121506572181645)) (node (lf 13222035588) (lf 1144014369366573110) (lf 13222035588) (lf 13222035588)) (node (lf 66527500755045) (lf 7969849198544423469064) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 8781695121958818873412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 1573020) (lf 57727649128485) (lf 57727649128485)) (node (lf 1745107) (lf 131957099724906) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 6493992585651732906004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 702640716170477700) (lf 1409159) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 106114751783085) (lf 139650862661672) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224209946) (lf 1103464381473275916) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 206716307046488) (lf 7674611231267590848538) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5704425491) (lf 6711509003) (lf 5704425491) (lf 5704425491)) (node (lf 1432179319744348190) (lf 11543543884) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 7181475939) (lf 5534689829625983565832) (lf 7181475939) (lf 7181475939)) (node (lf 3277083) (lf 8560289139485441769508) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 123158187999256) (lf 6375858207) (lf 6375858207)) (node (lf 99740291179273090748661770) (lf 119859653066828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 100064618266648) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 15704752234) (lf 15772000427) (lf 15772000427)) (node (lf 1531272257522401300) (lf 139646433263692) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507057660081) (lf 8191102047635353419796) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433745) (lf 139649520484363) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1008922871206674472) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 1103478675795738646) (lf 15101305045) (lf 15101305045)) (node (lf 140204310388959) (lf 882798990016725024) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256632912558071889926) (lf 1053962166686400523) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 17114325167) (lf 1117012565899018330) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 747672307484590088) (lf 1892455) (lf 1892455)) (node (lf 3522857) (lf 972878686393663536) (lf 3522857) (lf 3522857))) (node (node (lf 2886000675) (lf 6711509016) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 126456722931812) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207851638955) (lf 7231799293808627335180) (lf 129207851638955) (lf 129207851638955)) (lf 3318163))) (node (node (node (lf 581639) (lf 12886179851) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1117009266290393172) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16577667271) (lf 1144030862041186388) (lf 16577667271) (lf 16577667271)) (node (lf 2007251) (lf 972859988789952534) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 12885721095) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 954863188104085558) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 1103486373316771876) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 7453232293481722200100) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 1144042956669140999) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624729795) (lf 1117024660526923888) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 828753600028393480) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 1044953873154637912) (lf 3522869) (lf 3522869))) (node (node (lf 10773348921001831055364) (lf 1144042956669141016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14966989007) (lf 16643981388) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897103) (lf 7674611223571009454092) (lf 62129856897103) (lf 62129856897103)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 126455381196902) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132506252353681) (lf 131956428636256) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411994831) (lf 7010438369321756573716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 352267) (lf 119852807553035) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 123156845821992) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 1117024657037197412) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 1071957876451164182) (lf 2040055) (lf 2040055))) (node (node (lf 10403094675) (lf 15704342539) (lf 10403094675) (lf 10403094675)) (node (lf 12819259563) (lf 1409100) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457315872) (lf 134706147819630) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244303) (lf 8191210142822503530532) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 100067101294616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1468216364241534982) (lf 1144014369366769718) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 66527500754985) (lf 7674755336560062316552) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342663) (lf 8781695128555888640080) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 10920940888539839889416) (lf 123158188490848) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1794259) (lf 139654083887216) (lf 1794259) (lf 1794259)) (node (lf 1657386792662138960) (lf 7969732111551181389844) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 253969) (lf 116559776374868) (lf 253969) (lf 253969)) (node (lf 132504104607917) (lf 15033172008) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510733373595) (lf 134702523580428) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521802424) (lf 765702099425329184) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670547) (lf 139646433067019) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575607) (lf 981901278542774356) (lf 12953575607) (lf 12953575607)) (node (lf 7181459491) (lf 6493920521460625080328) (lf 7181459491) (lf 7181459491)) (node (lf 3211553) (lf 828759099599880230) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 622616) (lf 12819095703) (lf 12819095703)) (node (lf 129207314800843) (lf 1053958873923010644) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 7305577262904345001996) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 1138712) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 116558702215244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307415701) (lf 1144046255204073548) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919390896) (lf 7231979442191768993812) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695883) (lf 12214255627) (lf 1695883) (lf 1695883)) (node (lf 417813) (lf 1144037459110920232) (lf 417813) (lf 417813)) (node (lf 1826911) (lf 1103496267982045206) (lf 1826911) (lf 1826911)) (node (lf 140204243271902) (lf 936845484885409824) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12282159251) (lf 123152013983751) (lf 12282159251) (lf 12282159251)) (node (lf 106115624272048) (lf 1053965469650600032) (lf 106115624272048) (lf 106115624272048)) (node (lf 56631493189671) (lf 972852292208558088) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309867) (lf 8560226095687728234544) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 116554944118808) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 1117019164310962278) (lf 5436465227) (lf 5436465227)) (node (lf 1062978719843958954) (lf 7453178237092054122508) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3440993))) (node (node (node (lf 1630343) (lf 10469605387) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1053965468576858208) (lf 1433647) (lf 1433647)) (node (lf 14967005335) (lf 1008926170010091610) (lf 14967005335) (lf 14967005335)) (node (lf 2023603) (lf 7010501420816051503126) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 136352327729163) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 1035927981396901942) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862863) (lf 1103503965503078436) (lf 140202833862863) (lf 140202833862863)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023))) (node (node (lf 87421711769747) (lf 1144050653250650123) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 1053947878135644214) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 8560036922513145774088) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162431) (lf 8560172060188781084734) (lf 3162431) (lf 3162431))) (node (node (lf 94569074278532) (lf 12886179880) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 14227898452) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324271) (lf 909828289194442764) (lf 69826438324271) (lf 69826438324271)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 12215091254) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898670224) (lf 15704342628) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203773452495) (lf 738671705165398036) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1400971) (lf 131948911853575) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 139649520484392) (lf 16040583343) (lf 16040583343)) (node (lf 16711950553) (lf 9372063008604333998182) (lf 16711950553) (lf 16711950553)) (node (lf 17114783927) (lf 7453367393773962166294) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013723795) (lf 16107266160) (lf 12013723795) (lf 12013723795)) (node (lf 12752142506) (lf 1409124) (lf 12752142506) (lf 12752142506)) (node (lf 123710025179345) (lf 1103509465343000646) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162391) (lf 7453376408669798318116) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 119858310889496) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 14631305306) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642281) (lf 8560289124092278980616) (lf 66528037642281) (lf 66528037642281)) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 9060024331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 136352328024184) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569875) (lf 1144030862041055308) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107241) (lf 6494001592850987663380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 385031) (lf 123156845821963) (lf 385031) (lf 385031)) (node (lf 1080969475564880044) (lf 16107044904) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 120410684874907) (lf 1103503963892465676) (lf 120410684874907) (lf 120410684874907)) (node (lf 16376496348) (lf 891802890870751264) (lf 16376496348) (lf 16376496348))) (node (node (lf 116558232961156) (lf 1053958868151468039) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372719) (lf 1053958872580833364) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442819) (lf 8191020976244990836744) (lf 15772442819) (lf 15772442819)) (node (lf 3162407) (lf 1044936279760633894) (lf 3162407) (lf 3162407))) (node (node (lf 53328528793625) (lf 819224) (lf 53328528793625) (lf 53328528793625)) (node (lf 1053962173398212746) (lf 119859653148762) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13355938164155175485482) (lf 8191020978444014092300) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 123151744958475) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 128653330301004) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 1008922871475208276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974931) (lf 7453367392674450538516) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 1572871) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 139646433263656) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 134701583253536) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148553160883421374) (lf 130854232637472) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 13745439023113) (lf 1144037459110920203) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 128654404042852) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 6493992579054663139336) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244337) (lf 936853188446388286) (lf 3244337) (lf 3244337))) (node (node (lf 12013887651) (lf 119853479051288) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 1144050657679884408) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 909804095509102604) (lf 16175177901) (lf 16175177901)) (lf 3375461))) (node (node (node (lf 9739988966106397196292) (lf 128653330300939) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 139648446742628) (lf 7449485359) (lf 7449485359)) (node (lf 16577716375) (lf 1144034160576069722) (lf 16577716375) (lf 16577716375)) (node (lf 1108019663920054450) (lf 6272640665065582018582) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456909) (lf 14228185172) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 1144014372453990454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070879) (lf 1103490771497566246) (lf 14967070879) (lf 14967070879)) (node (lf 3178761) (lf 7969759141945038684196) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 1277976) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 119858981978166) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 8560081958509419560968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309887) (lf 8560226103384309628990) (lf 3309887) (lf 3309887))) (node (node (lf 56627600613411) (lf 123155772080168) (lf 56627600613411) (lf 56627600613411)) (node (lf 8781650092566125297862) (lf 136353669906516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332299202606) (lf 7969849200743446724620) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1035927980323160118) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 128658296356966) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762365821102) (lf 855765297221861396) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9887797105876965343236) (lf 139646432772107) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369121227842846736) (lf 116561118134312) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 52232909905995) (lf 9372063014101892137072) (lf 52232909905995) (lf 52232909905995)) (node (lf 2039929) (lf 8560226081394077073430) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465551409306) (lf 16644407416) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709958062288) (lf 7231754255613330292744) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293463) (lf 8560226089090658467876) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 136350985551896) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 15705047146) (lf 1663051) (lf 1663051)) (node (lf 16108036326) (lf 666609712812425228) (lf 16108036326) (lf 16108036326)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 9060024344) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 14631010394) (lf 11745468587) (lf 11745468587)) (node (lf 48933972254741) (lf 123152013983820) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 7305658332095684329492) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81605370723245044590002182) (lf 128654404042763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 128649974612008) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 1103509461987557396) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1720444884563640382) (lf 1071946878649925664) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 30238247673875) (lf 1144030862645379156) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200686117023) (lf 1008926174841929818) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603338648727339076) (lf 828744803935240200) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309863) (lf 8560226090190170095654) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884619280) (lf 16643981336) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921869) (lf 123158188032096) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900137643) (lf 6124994649384040972300) (lf 130307900137643) (lf 130307900137643)) (lf 3440987))) (node (node (node (lf 1105927) (lf 136348502523928) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 116558702346324) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564352151) (lf 9150593983432754987092) (lf 14564352151) (lf 14564352151)) (node (lf 679987) (lf 7969930269934786052116) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 12885524491) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1117024657037197352) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913288357382577569822) (lf 134706147213344) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227907) (lf 6494001601647080685604) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 139646433263627) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 1117019162968784998) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 8191093033839028895752) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391797) (lf 972886383511928902) (lf 3391797) (lf 3391797))) (node (node (lf 2751766563) (lf 128649974808600) (lf 2751766563) (lf 2751766563)) (node (lf 7449731143) (lf 819276) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574827) (lf 7674584201973245181964) (lf 69826572574827) (lf 69826572574827)) (lf 3506533))) (node (node (node (lf 79174032212100) (lf 12886007848) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 1144042958682570858) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621060246) (lf 1144037459110953056) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 8523817079) (lf 7231916392896497319958) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 15033491552) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 119859653738586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587295) (lf 1103512761998884906) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 8191147092427720228900) (lf 3293449) (lf 3293449))) (node (node (lf 8043492070650799079562) (lf 128653330300952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021381) (lf 128655075131446) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266164902) (lf 936849886690279432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 8781695118660283990078) (lf 3178821) (lf 3178821))) (node (node (lf 56628540203047) (lf 139648446742568) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192781) (lf 126458467762266) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 8191264172823892541452) (lf 132507192090831) (lf 132507192090831)) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 116559776546900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901350691461298487312) (lf 15033204832) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203907735759) (lf 6051207677487115059220) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1138699) (lf 5100601351) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 11543347240) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 1117019159478976612) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 882806692101259286) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 131954281644144) (lf 16644513974) (lf 16644513974)) (node (lf 53332689952801) (lf 134704134553680) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293453) (lf 7453340379872779288612) (lf 3293453) (lf 3293453))) (node (node (lf 86321998758028) (lf 6711214104) (lf 86321998758028) (lf 86321998758028)) (node (lf 116561454579844) (lf 8265096208204882935862) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731273498665) (lf 8560145008904202862600) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227975) (lf 8781695123058330501190) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 12886179916) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698586323) (lf 136355146301546) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913457) (lf 828752501322055700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774698310208405636) (lf 1409035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 622632) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558295504352788506) (lf 1103466580496564236) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136904835801273) (lf 8191120065332397817882) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1677893637) (lf 128649974611979) (lf 1677893637) (lf 1677893637)) (node (lf 1432213954964602910) (lf 126455380754508) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 6778806339) (lf 666607513789169672) (lf 6778806339) (lf 6778806339)) (node (lf 3293467) (lf 8781650068370359042084) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 12885721112) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 136352327729228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 828743704692031500) (lf 61030076801099) (lf 61030076801099)) (lf 3293521))) (node (node (node (lf 4630814725) (lf 12885098507) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 16107405424) (lf 11745452195) (lf 11745452195)) (node (lf 119311307530389) (lf 1144040757645852748) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506789224625) (lf 7010555462912068419604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695889) (lf 105565330522123) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 1053958868151468072) (lf 1466531) (lf 1466531)) (node (lf 15101304989) (lf 134702523662358) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388927) (lf 855780690384781344) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256632915856673923078) (lf 1117012563415990362) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17114325151) (lf 1144034163663290458) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 792708304429383688) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162411) (lf 7231979457584931782704) (lf 3162411) (lf 3162411))) (node (node (lf 11208532131) (lf 128649974611992) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 128655746220132) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458690250) (lf 7453160222693544607756) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3342687))) (node (node (node (lf 1122439) (lf 1278087) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 1144030864054665300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564253847) (lf 8855491114249139077204) (lf 14564253847) (lf 14564253847)) (node (lf 2007219) (lf 6125057705276382412822) (lf 2007219) (lf 2007219))) (node (node (lf 2214731785) (lf 12885721099) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 981884785868357686) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321423) (lf 1103489671851704356) (lf 15101321423) (lf 15101321423)) (node (lf 3326211) (lf 7674593222366639472676) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 1144042956669141003) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1144050656337707128) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 7674593206973476683784) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359031) (lf 1071984267011932264) (lf 3359031) (lf 3359031))) (node (node (lf 94569074278532) (lf 1117024657037197336) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 17046683724) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574799) (lf 8191120057635816423436) (lf 69826572574799) (lf 69826572574799)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 128654404452458) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131956429430990) (lf 136354475212896) (lf 131956429430990) (lf 131956429430990)) (node (lf 131407411994799) (lf 7969669061156398088212) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 614411) (lf 123151745089547) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 11543543848) (lf 16040452267) (lf 16040452267)) (node (lf 1549291054346960920) (lf 1144046255204073572) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 16712130743) (lf 7231979443291280621590) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 15704612970) (lf 12013707411) (lf 12013707411)) (node (lf 12819259547) (lf 14228488276) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401457250336) (lf 1103512763341062206) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260687) (lf 8560145024297365651492) (lf 3260687) (lf 3260687))) (node (node (lf 120956816359564) (lf 12886310936) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027736546106338197510) (lf 9371999931821271629878) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 7969930263337716285448) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195211) (lf 8781695132953935151192) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331913224) (lf 12886179940) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1728707) (lf 139654620758136) (lf 1728707) (lf 1728707)) (node (lf 1657386792662138928) (lf 8191093040436098662420) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 385041) (lf 116559775957003) (lf 385041) (lf 385041)) (node (lf 132503030833297) (lf 819240) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 1103489670241091596) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007277) (lf 792723697592205344) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670533) (lf 139647305891916) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575599) (lf 1008922876307046484) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 828743704423596040) (lf 15772475619) (lf 15772475619)) (node (lf 3244321) (lf 7969786164642314584102) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 14227767320) (lf 14966579351) (lf 14966579351)) (node (lf 129207314768067) (lf 1117009268706312276) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 7453151215494289850380) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 5100470283) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 123155772080204) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 981901273710936148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367650955440) (lf 7674701299961603538964) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1302663) (lf 100064618643510) (lf 1302663) (lf 1302663)) (node (lf 303125) (lf 126450683117608) (lf 303125) (lf 303125)) (node (lf 69825498701915) (lf 1103512760656707606) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204243271870) (lf 972874282441244704) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12282224791) (lf 123152013983755) (lf 12282224791) (lf 12282224791)) (node (lf 12953567416) (lf 1117015864433901664) (lf 12953567416) (lf 12953567416)) (node (lf 61029808136231) (lf 1044909887320227848) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326251) (lf 8781695110963702595632) (lf 3326251) (lf 3326251))) (node (node (lf 11476983971) (lf 1035944469373550616) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 1080992566315188330) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 765688905285763084) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3473761))) (node (node (node (lf 1122313) (lf 116558702215179) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1144037461124431968) (lf 3288719403) (lf 3288719403)) (node (lf 14161600663) (lf 9371954915616207143002) (lf 14161600663) (lf 14161600663)) (node (lf 1859795) (lf 7969732112650693017622) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 139650862661643) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 1053942379906416694) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862815) (lf 1103509463061299236) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 8781397866791225835556) (lf 3514795) (lf 3514795))) (node (node (lf 10671595675) (lf 10469310488) (lf 10671595675) (lf 10671595675)) (node (lf 8338874188302428700867) (lf 1144019870683217974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 7969759126551875895304) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211583) (lf 7969885257028256448574) (lf 3211583) (lf 3211583))) (node (node (lf 11544076420) (lf 1277992) (lf 11544076420) (lf 11544076420)) (node (lf 14966972615) (lf 126458065109076) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291535) (lf 972878683977744396) (lf 69826438291535) (lf 69826438291535)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 100066027733046) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080987069898670224) (lf 16107044964) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762366017742) (lf 747678904554356756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1663115) (lf 131948911853579) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 105565330522152) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 9150666053121420951658) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023655) (lf 7674728322658879438870) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 16643981319) (lf 14161207443) (lf 14161207443)) (node (lf 12752142490) (lf 15436447846) (lf 12752142490) (lf 12752142490)) (node (lf 1013431976714764496) (lf 1103512763877933126) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211543) (lf 8191246171619522560036) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 123156845821976) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 15033958496) (lf 15503777987) (lf 15503777987)) (node (lf 136905372803303) (lf 8781695088973470040072) (lf 136905372803303) (lf 136905372803303)) (lf 3375437))) (node (node (node (lf 1089541) (lf 1105931) (lf 1089541) (lf 1089541)) (node (lf 1342130966160039946) (lf 139650862907518) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1744981) (lf 1008926169741606988) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 828753600833699860) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 385055) (lf 11543543815) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 16643981352) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253867210) (lf 1103512759985618956) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2089087) (lf 972867685371379744) (lf 2089087) (lf 2089087))) (node (node (lf 954848892909928580) (lf 1053958868151468043) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 1080980470345105492) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442787) (lf 675614713043927048) (lf 15772442787) (lf 15772442787)) (node (lf 3211559) (lf 7231979452087373643814) (lf 3211559) (lf 3211559))) (node (node (lf 53328528744465) (lf 15435874328) (lf 53328528744465) (lf 53328528744465)) (node (lf 1053962173196812426) (lf 1053962172457893978) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407546245347) (lf 8559955859918876213260) (lf 131407546245347) (lf 131407546245347)) (lf 3178841))) (node (node (node (lf 11074183301) (lf 9060515864) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 131951865233484) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834291348) (lf 8486511196778003169364) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974899) (lf 7674728321559367811092) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 1572999) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 1080990361923141672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451359) (lf 16443179040) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162371) (lf 972881979022753824) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 128649974808587) (lf 48929945346069) (lf 48929945346069)) (node (lf 4765294659) (lf 136350985551972) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 828752500516749320) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309873) (lf 972881985465417790) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 123152013983768) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 14227767372) (lf 6375989323) (lf 6375989323)) (node (lf 131957302050988) (lf 6125057699778824273932) (lf 131957302050988) (lf 131957302050988)) (lf 3391845))) (node (node (node (lf 9740061023700435124228) (lf 136349911933048) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 1053968767111741542) (lf 3154468903) (lf 3154468903)) (node (lf 16577519767) (lf 9150666044325327929434) (lf 16577519767) (lf 16577519767)) (node (lf 2040053) (lf 828753600967917590) (lf 2040053) (lf 2040053))) (node (node (lf 14026940557) (lf 14227767307) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 1573036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612367) (lf 1103509463195516966) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211529) (lf 828759099465662500) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 10469605400) (lf 14698127515) (lf 14698127515)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 8781442887394336833544) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326271) (lf 8191327250706466537534) (lf 3326271) (lf 3326271))) (node (node (lf 30239724216359) (lf 10469802024) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 139652204838996) (lf 1712209) (lf 1712209)) (node (lf 110621361574202983892762670) (lf 8560145011103226118156) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3260783)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 1053942378832674870) (lf 57727649128487) (lf 57727649128487)) (node (lf 5704933395) (lf 131956831289446) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762097385646) (lf 972858889278324756) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 86321394720901) (lf 100067101294603) (lf 86321394720901) (lf 86321394720901)) (node (lf 11216124826914795094032) (lf 119859653066792) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232909840411) (lf 134699301470216) (lf 52232909840411) (lf 52232909840411)) (node (lf 1693419988264484952) (lf 8781695096670051434518) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1220629) (lf 17046683659) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 17047060606) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 7453115184498247565320) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326231) (lf 8781587017975575740452) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 139649520484376) (lf 6375596059) (lf 6375596059)) (node (lf 58829979623499) (lf 16107700336) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644907238) (lf 6051198665889813790732) (lf 16644907238) (lf 16644907238)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 2684551179) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 15033663584) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531272257522516036) (lf 1144037459110920268) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507191877809) (lf 7453232284685629177876) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187979) (lf 136350985674872) (lf 1187979) (lf 1187979)) (node (lf 450611) (lf 131948912148520) (lf 450611) (lf 450611)) (node (lf 15101305051) (lf 134700240994326) (lf 15101305051) (lf 15101305051)) (node (lf 1720444884563509310) (lf 792724797103849504) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 30238650343447) (lf 1144030862041055243) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 119858310971482) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727339044) (lf 7010438362724686807048) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3326247) (lf 8560289140584953397286) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 17046683672) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1053965470992777312) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 6272568601973985820684) (lf 131407411962059) (lf 131407411962059)) (lf 3473755))) (node (node (node (lf 73735) (lf 136347495104523) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 1035944472997576788) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967054535) (lf 9371954912317672259668) (lf 14967054535) (lf 14967054535)) (node (lf 1666396739890462770) (lf 8560226080294565445652) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 116561118134283) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 1144046255204073512) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321435) (lf 1103473179177041956) (lf 15101321435) (lf 15101321435)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619))) (node (node (lf 18143619751945) (lf 139647305891940) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 1144040760733057126) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 8560027915313891016712) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 972888582535184458) (lf 3424565) (lf 3424565))) (node (node (lf 6778298403) (lf 136347495727128) (lf 6778298403) (lf 6778298403)) (node (lf 7449862223) (lf 15435874380) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929871) (lf 8560027917512914272268) (lf 62129856929871) (lf 62129856929871)) (lf 3539301))) (node (node (node (lf 79174032212100) (lf 12885229579) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 1144046257217454192) (lf 7449468967) (lf 7449468967)) (node (lf 1108004269683425430) (lf 8855491120846208843872) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8121147495) (lf 7305703369191469744150) (lf 8121147495) (lf 8121147495))) (node (node (lf 936845489248239752) (lf 15033171979) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 136902151184567) (lf 123158188621920) (lf 136902151184567) (lf 136902151184567)) (node (lf 9371954918371161129118) (lf 134702926594110) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326217) (lf 8560081973902582349860) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 131951865233432) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953868503918561476612) (lf 131953610063926) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870067985174806694) (lf 972878683709308936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 7969930296323065118788) (lf 3195205) (lf 3195205))) (node (node (lf 88858040197222780681601030) (lf 100067102130230) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843418129) (lf 128657491050586) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090799) (lf 8781559983183671934988) (lf 132507192090799) (lf 132507192090799)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p33148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f205ec70f017903ce024806701e543960268fbc8107030c0678082a1c703f4870c3e301b5437e07e90dd87ca036a03dc025003a01ea859c0f90e33019c0414085809e0212386c05f017a017c38688130e3242cc0a050db811a41b286cc7830de9435e02f808f0dd2430a86ac7210f09422e84581bca16b0d6c85a5047a08e02f2812c2772049434e07e90cea1a31e143c7c8250f1d433e04a828301b50ed604b83b48e13017c05e870910461bd403b800503dd433615780daa09302f482481428f0f02f4384870d1046204c37a878700ea001c1c643b9812e0ee2865c06b050a036a864c2d50e79431e16a906ca17b42f41dc50c58df21d2a857c0e907aa42ba861c3cd00be416a1c7c05f071d430607483db0a9642ba85cd0b9017942fe3d084048e6b1cd404d50bd804e036a85dc63b0af542e638686f900ed1c4e38980bca16f017c0ac8142a16b16a41d350b385a608327dbc5071f6d42c637c87a4a15f08a436fc05f0dbd42b638480bc83df07bc100480d904e203432f50ab8c8e0ae2854c05f043200f403950a78df21d52852c15901ce0874138873ca147017c01f8074a143141c20450338322427a39ec05f20b21f1439e81ff001e0014819505980be1bf438e9058a08f411c102509f8d720ca23b9c7f90ee5427632382b6a137412c3915037802a02f481b86da8e9b1f143a6478190261e0284cc1c904cd425e08590268f1b1de43c647358e6a02f212ac05304aa42560e481e68e171c2c05e4fb7817a10247db8708a07b071c81e5093821601a40d68150a123017c06f809b00ea423e37c8704a03701ac80d508d883a10fa119c08d0465422e825872e8e0f1d343e28706a11303d412d82b28dcb1b943d4508792fa04a45305085850a08323a1c8070e85414606180cf20a11bbe20e848b0ddd406e142901aa10719f435047bb904e1eea840d04b0e95206640d88188e231c4405e47ad904e1eb283fc5851f4120a64158829201d41f600c8fdea0f70f9c06d507987e613fa813c069035a409a2f7c0630e1e1cec05e85ef040d41de05e90370e911d1e4118746a0eb01347ef507380ce03ec0415071838a153c103473990261ce2837c72f0df3204c37c408180ce012c040506d80c202f48248148a0d71d24829829e8e0720943815021a0420a7a82ecf950fa940b632f902d0fa908d60468063038a417411a873720d320943a45047a08e1ce2820c06320b91cd638488230e011ba63c686e5817a1ba438946d98e6a1cf436c86e50dea1e2c82050678e1a02f236fc0bd0e121c3436c86df0dea1e1c820d04100ed41961ab9063817a0e3c386906190261e1a82fc73d0f8a1e2a82ec1c50401416e1ad8394a0b301cc0018140a0af01347dd5043a08602f282ac70320a720943a95051809601ea827c09707c2036a826d0490179411682280bca097204c38c50498e32411e409870ca08b1c3c7e78140a0871c4415087578dca1d5a820c007071d1c564118714a07f018401e80e702b2407e03980bd203e1bd281ec29100d60b8410647258ff21c92817d02f0e6940ee0cd8140a073208c39a4721904a1c823c1c8230f0540de412870a837303b40dc80bd203e1caa81ac10b02a11c6e38d87f90e7540ce0a0807320631c54817c8230de940b6415880a9f8b025c7e2502b8dca1cf2814c82d0fd7209c3f5502785c605420f7c73d017a1b9438841e983d200740f75025838a07fa811c29d204302f43a8901f90461c2280ec06b0522406e0e3820c900b20c431786ed8dda201280cc67d0d7a3e5e7cb869ea02f013c03e40f381e601fa80ac47d08fe0fbc7d54f998cfa3e623b5c6010d9d1bc6378876aa02719e424986aca02307440e986748ddf11043d986a30dde207a379c6f31051403e33e86bea01b205c3aec8270eb91bce37988150d45402e347867705fe1ab2375c6770dd540267e38034a00f1ebc22050058d0a1afa3b3c82b0ecd400e20e8440a0030afc0fd82d6901f203c32f47af90361eba7ffc6890d9d3ff62768fec9ff71a9c28f4ff98f561ee641587b89fef1ee441588148dd7165c35442d98dd61da416c4ff589463fce32f87bd1036203a7f8c31706320b1c126475f90361d7a7f7c3511fdb0ac415480da9fd700bc01885389fd3075c147824c8daf0a2c1264423883a108c1bf80150efa208c36b4fe78d7618b43e6c82910561ffa20cc50b1032206c3e6440f881e031c20c41cb8396072418d4fe5862e0c6c04a81c9051a09327f1c333062d3f86239846b02393f7e03380809f630d947d84fdd812e0fa41b283b89fb7042c0984fd98aae19d27ebc131005e07aa7eac73510461d423b6c8230ed93f4e036869707353f463c48fcf8ff21c6a7e6c39b1f97155c2b086749f93033406980349f8f072c0e6867488f71a5c23d806d07d20e6a7e2c3eb07713f0e34686a89f830fcc06d4fbf8cd219bc23e4fbd80ce03e403f4fbb80ce01fa7dcc7831f6f208c3d04fb58d121a442cc4fb38512187a7d8c09707d20ec2240c4810cd611ea7d7c5130d693e9604b835f1f493eb61f18fab80da0d741cd4fa987ca13fa7d3c06707c60e6a03ec06701f601f27d2c3e107613e8e1cf85b09f431a8429f8f9f902e1f5e41387d69f3b0e7c2534f9b8ae23e4a7ccc6a10d7a3e5e40a8f95905620a2215c11b02f910a6214842b00693e4e0e7828b0429) (ReplayFast.packedGroup 6 0x1af28f3c28d0691138627083b2a3cb109c22751e38ba21ad28f0c0f70829477e1b2839aa3bb14f48edc7d90fd947662e986b4871301641c243818702007c1c451d78f3a0f1a8eac4c1084e11428e9c7ad0fae14f432c843ea3a3109c22a51cf8d36120a8e6c69b05ed46f68de91c0a397109422951c98fde16ca8e3c42508a14716122831aa387121428b51c18bba16c28dfc6670d6946f63f48796a3771f2c28551b9899e12928dbc08b011e462c20e9007a00e1ef28dac8170d4546ce26191b182ee12e28d7c427096d46b6047808d0b61433615390cca357198435a51a98c12181c8d3c0db081a146a8d2c60901b5468e34986d0a3430ab41a8519f848a17228cec2450629466e156864ca333023c0449194a32f023c046918ca32b0ff41e246c98d920c5a8c9c7bd23232064351518f87ca103406d518d8a4a16ca8c5c41d094d4626031878b20c240ac833800b0401461e04783d90fa5461600d81e6a3070154052518180ae07aa8bfc7030f0945f61ad917b872a436686c8076902301844088fd1029145e61398324a2ef00fc074822900ed45d629785c6a2e709cc8b8c7110eea0c928b7c4c7031d45b601f839522d7436403a5169850e0d2c78c516789e210b425b44b1896210aa883c0c7018a441c297861c8a2712ac28984ff0e5b1a4c36741bb81361cb40dd516581f202128b1c45d096d45860d38150a2bf068416a8140a2bb10b425f84df096d42d613b81c5216944560728043222941ae0e1906aa0e309dc0e282d520e143e629b90f8a2b7159c2b68674a2b314e433a51578cf21ad28aac4c90d690d9e1b483670ce9454e3c6838ca0ef023413c9076a05f40bc100515187c60e6a840d081047541c6838823aa29f181c366514781ea451a855c1c1215240bc0ff4f1981fa42aa78acf1907de3c528a6c3d10fa5452e03481ad01b5452634984e90da1423e03a908f0139451e12d8053014d45160d78150a287006c7dd51418ba217ec2e5513f851218f415b46458c8a1ad289ec25d0d6944ee06c8410a2730d24160831aa26f0ae489ac5d504d144ce19880daa2630a1c0d890de9f8306c47e0512f8c3e1874896c52f0b9944ae1ab838ca253174c13451278ef21cfa892c05b0705448e2a2839a8e5b1c0c39651218402447e0098394a2330fcc88c4fc1852a3f0288ec71b0409446e2e885cca16342c4201506fa0de06ea88cc6cb220d445e311859ca22b0f0404e5113806607aa888cfc703d5443e1f184108c83190435a510d80660e12885c7d30e261bd43c68077000e0e32884c6770d6942fe3e990bea20f0a5430f5105804a079a130c2610d6907b67e381eca2071be403b5071a0e21d2a880c357072943fe34986cca1fb0fc406d506b84de41ac11d50fb8d960a541a450e38f72128281dc7152075435e1ae8384a18303dc05350b786ba0e1a85ac09b0e0e08ea1b0c36306c219d2857c073206240ea856c69309d21b32852c04b1f7542863e8850aa12304d4264818aa0e31ce4812505f82b240ea82dc6a70b410bee834876e85e70bcc33682faa08f417c1ca470d80d61c320f7c06303dd17be0319046884709fc2f744218842108a7e6c06d1f9940fe04790ae9faf09c48604fc387aa435a36cc0650db120ae0ca903e88f711ec23e482781d6100a412c3d12141208e13982a29037023c85a481380ca41c2408c3d720b5203e0449090901719dc7e1480780ae3f5a03fc06d00fd1ff603690e28ff7065485b47f9832a42921c7c3cf071d08d613b823480ef017c03b407380be01ca03ac05f00e901e602f807882d3022c0b441ff80c607fa11cc08d047105ae045816a872301941c8409b8112026a1d2c08f07490e36032838c872b01941ca439380ca0e4a101c0630405081e03182068403018c100420580c608120a4c0610291050e0308142828b01840a2414780c2051a0a0c06102810e8e04783a2813b022404e423b811a08ea1d3c08f074d08de04682368fe7206c40747e590361f923b4c81b0ed11f6640d87d88f33209c3cc46dd90261b723e9c82321591dee41187f28ecb1dec3b247458ef61d123e8c7d30fa11f063e987c08f671f4c3d9479f8fa61e7a3f7c8070fdd1f9e40387e68f3b201c3ce47db900e1f6a373c82b0dcd1fa641587e88fc320ac3f047798ef21ff23e3c7790f8d1ea63bc87a88f8b1f143fd47c38ff21f0a398c7f90e611b6e41286da8eff20943bf4733904a1cca32fc8110cbd1b9e405865e802b1b9c00a46e38dc60052370c6e100291b7636e80148db71b6c00a502580c6409281dc10700c240ea842c06b2109404e34690129fd302547f446d7812a1b5a1d8c097076102ae04880aa814f02440534f9b80d63e6a106c06b04190ece04b83b2876f025c1db421580d60852108c06b0421083e035820e842701ac109424d812a0932354c6770d51114633c8450873701b41cd415180d20542054c0910151115e33c845688a719e4229444f8cf2113a22ac67908a91aae33b86aa8d5b19dc356442b812610aa0bec09302f91bae34586ea9f2701ac7c9503580d240d287cc5350069029604880a4a0a709cc076829c8e93414c3a450f7804600c41cd50f589fe43ce21684bca1e3174c13350efa0b21dd63e287748f2b1de43ca50ed812606ac86f50eb83c23e8283bd077047543a61478620a1cf0fbc2bf470f809a)) (q (ReplayFast.packedGroup 6 0x940f58e7910b24cdc99c8d8f10fa086c10b8d931e3235ca99cc21910f94cde03480671cdf39bc6ad81591d6d216642c8ec18d1a397273cc0170046215c99c8d3890af01ac03480671ad239e40ac8ec0908b1a34993806b00d2019c0118017108a4cdc6b48e7910ae055472193399cba04d242bc83d00d6005c01281eb10ae078477453378046005c72e8135109234e6035806900ce4cdc69c81631c114cde035806702ba055c6954e9b8a4647d4343902c908b4c9c34688451afb35f472ec06d00d2109423f4d7d9092216647a848911f921166be932700ce39746c7806900ce350417f806d0046005c346847f084a04d46998859108a054c6a6485981a6030442c4e5da64e01b40348023002e4c6474d868d08fe109409a8e5d02aa212299ac159108921663758416908b20f442c8844a66735fc0ad8d3c9c37382c70d8d2f00d2019c998c1531a79386e0348e0b00ce3522705ce1b02b2057c7054e1b9c360554730532f840e1c6c0a4532d8046005c09a444b88961ad2850c6bf214220ca6bac2171ae94cae261817703114ca6036806b0c0215f2993c8811afa1a9c00b8025263207ac799485983f62162992c24f05654c8e1998350a643130c35a531f80d601a41a1931b85820bf2799c06b00ce3ccc98d931d9dce08846ac531b80d6019c10d82271acd3cce03580671b223cf410c8f1c9afb01ac0338017004a07ac98c8f331afa3c0c10c8880a633034c06084109def087410c8ef6a62f220498ac8cb03f6241a989c2191b214c4600b802503d54c3e25683b0a61b3eec00e820ca6171bec3c4838d000e01d2984c5c30b8a15d28bcc19722f14c1e13881eea60b1b6410041d98cde19cc0ec530385820c5a980c4c3031d4bfe0e092fd84fe080297dc4c9089d440e88187a4a5f3013c7ef52f787e20e6a97ac56524b14bce306852f0ae94bc614581cf04a61b5c2e882b6a5df031c06286cb0c414bb61af83b0a5d71a5436752e9a02208323c9c3a50be21f143c952e7893e05aa972c1a50502427a971c19b020e0522970c06103461c4296fc42f06da19d296ec01d02614b6e13b8206a5b306840a4528ba51617c296bc3ed0b7e0db41d952d5892249ba52ec7ef0f7d25e64bc812914b94b4e035820f0056036a968c8170fae14f2967c6891ffe18d435452cd8c024b2e34886cca59319fc34f52c7884a4b1634d8674a587167435452c18cb60b4295fc5250a794af6263851aa5771a5419c86d0a57310b425b91df090540362c792b90fb614fc329865b0d42403416852b98ec2207416886570d4147fe26791ff0cb2195495bc5ad20521aea8ffc4cf23fe4aaa95ac1e105a21d843b187db0f6614fc32c8440a56719f434f443b8cb210ec2a052b18d66062c0c48051014d4abe3cf87dca55b1a6c23c51dd8a4a47742d652ab899e1282954c5250faa1fa42d6512d812e025489652a7869a4a9614b862ea05f1f644014e97a05e01da3b5c6910ed5372604b8093098612ea6e2ce971b920eec6e24e97877a0efc74b52a380560832950c4950d594a7e7ca86bca53b197c94dc7b3087d4a6609a818ca52f1ecc32f52958b9a173c2e8861ea527176435e52918fb61d8293ac091012a0ab493a528f8d66099a943c09101264a1a946c4c50922471a945c7c50e213cae1118f2aa513149429f5287898e062a942c39f0b594a0e2c8853ea5030e7c2504e1d8912400a70cce171a4e381416a821d1c3a0d2c70c527f873e16ca93ec7650f69424604880290032024c8488186a4f7109c25e52798d66062a2aac5550ce949de0f58268a4eb17541335273807245f61ea917ca4e309a4410c019005607aa378c6f10d410b6616c882e8de31bc4410526f89d21462936c4cf094543ce04b809321e51ab634686aca4d71fcc4174631852e18c2934c6e90719499e14581cf041d4996113853b155d498e8519261a062050292fc28524b107560ea81d70ce9497633a81d7063514363e5850ca4b702341378710a4b3071c10750d187aa0d6c1ca90d1074d495e1ec835b0a9e0e5292ac54f0725494e0839048a4a3023c1eb87d2a49f09f40d29066a4930144924524d82ba051a925c50309b5492607a8251014d491e34186bca48b0a0c12682b7248717442e352418c8e0f8c209523f8e02445291ec5e3185520a64148814a477107425152398b1e48de2a192359f3e1a8290fc069243d48ce21691b0a46314942a0522fa42a036c049831aa45b0ef41dd8daaa45718bc914c6ed103945ae8b5838ca44f36cc0ae8d98a44b0ec42e752238e0e08da910c3010d59487e0368480a43b0f3c86cd0d90725486e2d4906a9ccf070c733474f8ef21d3a90cc0570269485e2b88214a42b025414680daa4273e946d7521185220832081c103020e366a824c061209143168628232a41f016c0f5520d80b600d2905c5310d3219d2904c0c7018a1b2c30e474984de0a743a48232a40f09bc0e1823aa0ab415414f520581b2031c03d820ea40718a415151df87d2477a826c195209a051a900c31f04620c528ffc7c110661efc3f785dd0b5a47f632986ba8577097c07a80a6856b0aec06282b4a3f70cb48fcc2c10629135626a85eb0d7547de1a991310a3d47d6291853ea3e715443f087d4a3e31f4441951ef8f5e20ba8f6c4c50d6947ae262844e827310b425c41338272006c09951e98bba) (ReplayFast.packedGroup 6 0xddc45743c5811e022445483c507ee16c48cc88730d662436248851e8c6318c43cd48b58b6224323cdc79b0ba622823cdc5b111d118c62d888a9116a21cc8cc879b0f2e20643dc89250c62253c4a8892906664e6436849518d6648ca4a7c6b30116023c2e98937231648cc4a246318b6222a48cc89250f3e20243cb87b907fa1acc045808f0c624d9c49485d312ce46e44a249298116023c46291b9116524962d88862920719b418a463186661b4c1a885d90c6121d614b835090c721d42e98862916b1acc28c85b1092222d448f8902911f223c45c491f890a22a4047808906ee0f1c3cd87d90f5e111421f82cf087522d649b85d3115d223e2e9895690e725442e988b48b6322a4359808b011e02242d8891f0fda1fc440c879f0f8246641e383c506e20fdc447887306ee24a44aa8933124a113c20d8427094e2502492c485124a254c2c792b2911f16c4447891f811e02348cb91c112b9223e26688a90b62022c04780890fda1fc43f787d90f3e1f044189199078e0f1425283f7111e177448f488fa736253c2929283111d4e6e26686b3123e21149cd89250a3d4e6e26f8948a73319ec3488689121223042c486a0911b206435045b19152023c044808d0b6216cc3f687f10fb21e7c3e09199078a0fdc446892911c6468e19991a290e721cc95e894ea6cf05dc9b349298d66146a446c08b011e133425289292506223c271888c8b63022c047808d0cb214ac292890911ce1a4419986cf0da217642d887f10f3e1f048cc84a7125324a44a75397838e0832492c8ff092e240c1bb88f6915322a4492492989c6250a454d3971152175449453979152174c49391970a4a1fb43ec928311114e5616082f4a507078494152eb86724baa9c9c28504254e46017801b03d51e1e3c38001001a45aa9c7c01b00620e129c6c2dd04214e2e0e38210a7131f4c006838ca70f07cc101538582b215f29c1c63324521a929c0c0e926094dfe8188074a6fb0fb414785c30c354c160f99304a6f70fcc0d886cb09fd4b6e0e292daa6f3015c09b523186ee48c29bbc0fd0a394dd660e8c230bb630a260ec5e30bba30727f2c31b049e3f929b9cc190b2a2aba553c377154d4dc62848408a6df1c6c0a3536d838209f40ff536b940a282c1bb8a06a6d32d241bb8b2ea12b093c84a5367884e12e29b2c67506c24d8e29980349f2f19f47cb86ba87470d641dd83a2a6c3157497b535f8b860eca36bc1cf0dad4d762af8212a6b70fac25984fea6b3044c813535793d6078450553558566175415c5353898e3a1a9a8c10b05be054230cc1ad0691185e30b80d90c314d3e12282648ed3178c35e882f0ed21f9416b865b0aa147ce29191f50bc647ca84dc6690cc619bc8088285041d1dfe84d816a81cb0f0402180e5079e0d5c895878520c21dfc3d2837f0912100a968c67f0a464b4435052fd8a9e4bf29a6c0d301a218d430e534b823e4a32379c6f30d7539ee0e08e7aa6931a9c2d15347896605f29a1c19526854d16119874d24b54d0e0769048a683068c0a143838706104299fc6f50e2a050a99cc4c926714cf635a8643056d441600b9104813b038404e533b8d360bf299cc42508a94cde036806b0d2e15ea994c2d50ff14c9e0ac906f00e54c7e34b8482a637207435244078dca101a98ac713260f1f1c26c525380da01a43378669090548fe074821d04e21f4c82486f5000601ca8b6c647082542ae0e281eea08309dc8204e9b843242aa744c82921053a1e2ea86b49cf7085c9834e798d121aa273bc60b0d9d39ae06880c1057138de2ea85a29b1b008c00b8679026934866c683bf1a41386e34a931e9c3341bc8544dc38d364c6a1c1d28d070535f63c490611f9e419c00481429af71d843a1822c9aeb19bc334847e9adb35d46b64d798d6a190c2d1457d84fa43222bcc57d0cd215e269ecd9d119f06546cc48578e2a0502422c67d0d7520de348932886eb034c01383748dd3066c929450d89821ad21fdc027002e0e121bac5d107650bce374925480bb017446b41f3802600148bd413f8d121aaa02ec05d109104f6156835280bb215c0358069119e1a9c02e832d05e501c603480671c35017642b8493119e35f40388857108a1a9c44093150a8a232c0138017070e01b4034806700ba07cc69e8d791af604f41e78357072620dc47a89010f0a0df436d4071908a233c6be88570d4e12140138017070e23f447a8901119620dc075858101a20304036806900ba22040fd81f703e601c410e8219120e165c48883fb0a1a0dd409f8e891cf639ac1c982b70f06096c91f8dc2827f04fc09e90368a1b3a1c8e981590a1935f642b88cf0d4e35f403580690046005c73b8155026a38da6bec06b00ce3592467c8cf1ae71a3c17f86aa919f215c4658d7300d601a40118017092623d409a8129119e38226b9c06b00d2019c01180170d1a124c35588f5110204d409488cf1a56056470c48cf9102019c00b8025120207ac0f08d29044238c2445c1290889215e4458d7d1102212400b802510ae08640f59336911735f4356868d11ae019c0118017119e20f472e8135111604a469948cfa01601ac0338d6900d2350400b802503d6356c10b8d730696361416a81e1119d35f63468d7c9b27190c35a4d8f857e3a6a43ec35722d9216610b82191ae5211642488450d1a4c9c0688067002e))) (q (q (ReplayFast.packedGroup 6 0xc6c18c89ff105a19c418f86850d7a17642f493d51419444e3cd8a051416284c9b5867d25a2283487f881728661a8a87fc7d714511e6e261879a918b14ac2f485ac8f3f1e7c44f88c521fd28b60138a2d2752281a87fc177253128b60138231073a4ea450793a9141646343f687d9140a28a69ab9230911f199425c479f805e00c44474027812e4ea43cf8a29221212b418c831b058e0b0451690ff27920ecc013801f219a07ac13250ffa882444c1a44a2d8186035c1d9801f014a49da514ca2d27521e7c8898a28954707845514a2da7524f1c9cf8a330f3e4ea4a2093c712060d1c8d3939f259a0e7451a8a2d1462121c295867f0d46205c3f585ad0bb243fa8d3c097097e4f141d98027234d4b262c292c8a78f4f1c9d4879f222628ca9e3d43b27521e7c889943f284628dc51a8a27145a4f5c3308a2f0a4a0ddc9e3940f287150ee3cf91132875510606280d9054e0ecc133801f0149444e15693b104ca099c1d98053222550fe33984b5063550ee9d48a33275228d49d48487287550f62ec83f70b021922a1dca2f146e289c2928377278e50e629e8f9f256550c63d98444a8530db429c53d7897e1ad29d8c3e1276142ee21a817b097125de0f091f48f3f1e7c9d48a3a8f3f4f5ca14939f055a090411e823127520e744bb9109095a4f9c85d8a45231a1fb43f887ef0fb21e7c418943114b6285c52986850bd21af4a1bc31f06a125de9eb9429273e0ab4118942327520e744bb8a5506ee29ec53e867d25a229dca1986a3102e1eb422282cf14b31a8c40b87d70f5a10ec21f4977a31a1fb43f887d90f3e50c440c8a5914b619f4351848b12ed42eea1190baa7af4ea4520539f86664e7c36884ad1fc719b47f150bb8b2e1a2c85d93d6a86b0f841d95433890a10b49ff543186ee48c41e381db013209aaa17c5850d4142ee32883ed25ae083485d542d86ee4b42a15c3430d2a1b42a14d3a9145208c49d4839d146628bc513918d0fda1f6491881e113d94f562cb93d4a84f1a5c2ba54258582482aa11c36507d20ecaa10c673062d4f3e9e78a2ea753130c0bb93a8a83f05f489c490392061b427f9cff32555507618a81a902f9506e3498674a8331a2c2bf5417812e10a4227845106be04b401a48b3812e00d409888b2a82b301ca09c48d1369504606b8150a3771eec8dd540f890a11e2608c4871821503615f82d0a807009ca015405883a5012a05c1290ddd50261858ce2a80f00c400f8134a80b1a8c40b87ad0f7611048c5811f02ce0632a01c0d307714fee1a193faa8034aac26787c110661aea9ffc69708f14ff63468478a7f71a5436a53f98f661f729fbca5d094d4fd633e848727e7464c95553f18b124f749d1d3a3105d4fbe2438c0ca7db0bdc9f5c1a7022605f29f4c58f0c5d4f9e1969302a7cb205c350488d911a1fb29f1c8190d494f8640b86a4a7bf0c7c0b38316a7bb1a0c2f186baa7af35cc9eb53db8a4a4a0a9eccec10c5e085c2a853d7841a15e29eac68b0ae9307e2ee85e9183d4f4e0948982a7a30dac01886770d1a120c96f82c102a14f3e29285b30fda4e8c51a52ab883a4aaa9dac41d255619f49da53cd806a0b249e5c4310ce94f26344914e9ff310747fc918aa78f164c4f64ff99ff210fa9e2d1ab229d4f0e2f48f98a7830c5c18f8e88a77f10c40a691cea77b474c40b53bb8a4a4ee62c990eaa76f007c0f553b59fee1a829d9c7b9231547268e487bea7630fb432653af890e11129d6c2ab04d543a641486a28b6b14ac2f485b49f2f17742c78f96a17742ec87453ab983a30929d4c4b90cca1ad280cc5dd20314e9e8e085dd274b1fbc41886bca747206484153a18bc6491a9cfd1ab0da14136030904ca73b19f47d0539b902e1a7a9ccc307069d4e3634486d0a6cf0a3c30e532781ce4c9a3c9c3d90f254d7e02d8384837703840dd5077833a41da9aec0eb26e14d6e1f6935ea3e7160c8f952d18b0a4b429a7c6af24ed4c2e075930aa68f03c4901524f80c6493a925c3d124954876075921c8a2706ac2894811834620427e1c0eb1f854b9e2e9934ea3ff17748ff52c7833e4b9a958c679258d49561ee9254a48303f4920509d81fa4272919c0410135485e13c8232904b03bc412482381da208a40dc3d51035204e13d8812901f00e440748438986210a8d8c4c126cd45860e8938ca12b016c84a43a3879a0e8a87dc28526b9426e0d5935a9fd306ac9a3409d80820272760c58323e9255e149921692a306c487d494f898648ca4a1c11322c124a607c807e924b156484d491f89263b02258c1ab0961244e2e08fe8815716f412c88c4815317542e888c50156031c05480a70f9e007c1db40ab8baa174446283b507661f3c00f80aa918b18c444f80a6916b0ed41d9842711670d7c22a48a9876a0ecc1b591b0913f007400f888f849a03641d948738a9e4c12431c08b011e02343dc87e9232e16cc4a18659094d210e0bb84ba8f9f1acc3cdc177097219cc18d4631818a031c126803307650f161e288a70baa244a1e2c3c5116916c61fe850a878b18c42e9879b099a16c4359808b011e218c1e287970f3a3e543dc87cf094a22cc0bb8843115e109c25e85bd23f60c6444f831f0666401446248438b62223c454891f124a21cc1fe850b0912210a492c6b30a3e062c07b92b0878b16c444785d31152023c04483c7078a) (ReplayFast.packedGroup 6 0x2d2c54e8b31167622345994b4b8d2e28aa54ec5d523351e7e3cf8a9c953f133c52c4a9d804e02a454f8bb1175e19f429284b5076a0fb457d85d50c9216048758a9c911b19f42c2888d11892c9e160831c954748d495f4a9f81522eaa52cc8c520522e92504d29b0fb9239601383330da60fb41da486383c22a0a304c3330da6240c1f6860926ae0ee2054c0a90f3f009c1da865f8d26453a2dac18304d104ae128831a8153009c09583b507c21acc28d812b0baa2c64013812b076e0db41da83ed1fba02a49ea85d501b200cc126839d0cbe1e7c2928863287a2c4420e85b515da2d2c15f86851fe5218e57e85b516051e7e5fd85b516a5197e2ea8b1e8153009c09585d5073a02a45b188e5168102a61ce80270256175405483b507da0edc01980d9049a1acc43180d70d5e28243cf91fb0cbe19f454f841d177614945918ae906ee0afc3738a590f56110a54fcb3d090e19f45908ae706ee0afc3518a59102e1eb49d7479f806609341b6836b1fba1e7c53dd42506920c543368a2b841a15fa504cbc316ad218e1ce83b501b20edc019824d161647ec5a38b5116ce284c2438af50d025012095c027025620ce7ee83b5076e035c9e842cd86ee2f82095c12b059a009c4198862934b04a42204863896a4af45074833804e04ac16684b51066218c01384b5134a4af453d49a5804e19f4a0584b5076a0fb48cd89a890c74af45344833a57a29f2166c12b004e0b341ce8b63168220cc4318c8090672d3433e92ab099e121c9da87c10f76160441987cb0d764dac28548e5969a218e9fa8b60859b009c09583b507c20fb48cd839d176e2efc5e993f517a104ae0958027059a3f741ce83b5076e03641f083ed00660db49ea8649049a16044318525163e23941bb853d0faa1fa44628b1691cb2c842da8b2690c7306c5fd8c130b6b107429585e90d0623142da87ed105a1fcc55186bc859b04ac33b80270d6a0ed41f083ed23360b3428bc4c714490b367ee839d076a0edc1f083ed06da466c9ea86490b022e8c166852517220ddc29e87d50fd223145cd42cd97f62ef495587bf0fde23145e2412b804e269425a82cd025512d61f083b482573f741ce83b5076e036406b83ed276200cc018835506da0934324886302564af4508412b8b02239409591fb210a4af40be831b063219b418f857f222504ae09584850a2e131c25a48e5a57a2822431d2bd14250b364d28027059a2ea221fc52503c214fa166c39d076a0edc06c80d707c20fb401883550c9216048cd82cd177210745e48ba7146a10fc26391c2859b28ac09584850a2e131c25a8231279d04ae20e867d2566464440b88150f7a1eb443184a12316110426b812b024a0b340b4880d0e4a14b429288e50dc128ae54f84850a2e131c5154ba9804e0ed41f083ed23362e8a3cfc39d0f3e2ee45d48bc08f3f0e749e18bb30cfa2d2c2da88172106163454645b58a5610743dd87eb101a462c3cf85b4a7ff08c418d53c3a7ea2bf25d4d2ab099e1f044198bcd174b17a434186ba934b009c1ce89a5174a2ea49e18b570cbf2d1420e889f0a4a1efc3e087ef231a08c48fd8af3057e1a1432f53c3873a19f45e18b1117764f0a9f9c2bf279320348da53c38a4a0ed41f083ed0c9216048758a8c97970ddc8e94bc3967e4fd45a44bbb883a149433e92ab099e1ef43df87c10fe61fbc41982bd231a48048074ba9968e2d9c20e839d16b22d445958487087f0ddc9e187b1087d2e964d28027073a2c2c57e8aff27ea2c224d2c027134a0ab49d883b4934b009c4d28ba895470c7c15e8314934b0e744d28bc117922ee495587bd0fb22e9c5519230934b19f45d28bb3281626925d2c67d090e4fcc54fcbb50a4a2e941bb94390b262a7a5d4c027073a2f545e18bcb090e2eec5d4841d06ee10fc3d887db0f3a1fbc91883c7231a076c04c823104d14d5e019824c8f3f08c43cf50bb803e3eea44fcb4525562d3a3cfc167057a0c6a25ac17d283e0c62013c0270baa1e7c25a85d5140d12d601384b50d66503c1ba83330d5e227c2ea8b09259a175485d8af9285a2c0a85dc5d5160118c60a8848286eb0dd42ea80970da6240c1f686090c62036a44fc689271a4f2436683b325ae0dac25c830f0ce91f3e118918c896b009c2ea879f141e009c2ea879f0f9e227ca198a1306ee009c2ea84b514221bac242935712e248c40948a29a8621f7225ac0270baa1abc1ba86b32176280425a89ff0d0a0afc1bb85252846296451487d50fba1b9c3d9841b088a12149ff4a29804e17545144a5986ee14941678a59246210e48165433804e17543cf8a04913f009c2ea879f14151f3e2ea839d113e50cc50687cf142550f616091fb065a1a3c17f86d705e950ee0f08a94a8671754502489f8baa282a3e7c8c50fda1f6451444b58d32025c9f391fb096a227c0ea942500691e7e359879f0f9d50be34782ff05e9503e0bc8347097219ac368507f8a4619fc83f53c7857e1a1c373539f896a19d2516c12912e922a634486cc804f009c516939f1402130c9e288a8a78714943ed879d0fde4afc1e1943d0b594dae1fb85d90c914a6636692778bb216b287fc67f285d28b6516879b004e43fc50351a787ee176432650ff945a1e6c01390ff141d444e50993c3141943fe0138a2d0f36508c8899423140a282c5088a132212280425691fb21fe)) (q (ReplayFast.packedGroup 6 0x149409482cb1c3a1ec43ed9231161923162c892b4859704a40f082cb15162a0420e8e1d0d0a4a5a1bac68d0992109424988c508a201641c2812d06ba0dd48a2847e9ff33fe458f54698926471aa16c1510d1a508c1d9847f003e124ca165467a0ba4a228fed1fd0b5d4e969d294658a4a16baa31c67702ee130c346894f085a13c425e925d07660b2400f835f0312231409a525da4ba078aa30c1fb0aa1517e7ff83f3271951768c58a5d0b5943f603690fc9ff31a2457b8bb906662dbc0b38177099a4b3c7fc8b3528ba2d04a2f82cd18293fe658a8ff9161d4b3e33b84c909261ad496785d6a8bf50fc91d4ff9961a2c441bb839f28be3fe293dc4c902ee49ea1e1c39f0785517e2448990a8bb12244dc47cf873e0ddc8468ff90f62059c3f787cf0635516e1b08384a8b30ddc84693f90a85515e23e847f07de13faa2ac01d005e50b28ebd1d70f7d514e0c4818b28a3014409a544f81ae1042a26c5d9099a22a2a25c36b076d5126147872ca37746ec250544787d60ed2a22c42f0ce9510e2ee8a0ea8830ff458d543f8f7a1ebc8465439891226eaa19c3fd173d50c61fe8bf2831b01540c6542d826a06228f3c31b23ce0c5aa12c5dd0d0a1aea5dcc3331771507e1a48ff0a8230fac1d95405899a253aa01c81d0fce15429fec1291c3949de0e48bba894f0ccc3dd87eb094e1cb432c9276a05313348d144a7894240a425346e182de3fba0b4c1690e4a1b8220cc4190d454fee09489bca7bf10747ce53cf87fa177431653c5873e4fd2936c41d24d94f0e279894ea75f4ebc4de53b59fba11e29d7c489181d4dae62f848d13a54d5e34b84ff08d60fcc2bf47698d0a1da232fc0c90cbd0086049802121d54a6e5e983148057024c01581e2a46b0fac5a951c3876a46d61f583ed115140a60b39028a33713244625191862a0d44889c28301ea0ada875c317063202545e95029899a2f027f9c093012a0c627f1cbd3006a2f560b981e297a70b1c164803497730c6418b80950cda2ee25e8c0d9018e0ada5e6cfdd076a50442414bc19fc62dba5dfc333069d2be61cf8af897770a0c1264bb986663fc418c828f0d9d17b616083430d2a17b417e4bb785824fec1a18695171f0c54489867496df0ccc3684b5386be0eca5a5c5dd10892cce1cf91fe954b0ff46124a9f891a26e253dc1671f39283e9159082918b1094249844e9167178c2c4862c8cbf03540d88ff08a5b08c44f544d58bba1a148418f99102e207440a832106461fac3768f95238216b4317862d09aa14b407893448c630b041a183168c130b041a1831486eb10941ba41098cfa1a045c74027804e197c304865f076a0fb41f08109004e22cc2ea8a9d0c62283c4629108941f0ed41f683e1153a2f42318c65f076a0fb41f088b3153a17540848027177e18c49e288c5899228ca318c1090cbe0ed41f683e1153a2edc084865f076a0fb41f08a9d17a6197c1da83ed07c22a741db836b003e00c401980d728063f740848027073a19f451984c9282e121435188190f3e19b416086309167042458c465f804e042433c84c10d6a17548d88a0e82130424013865f1fba0edc1b583748cbf009c213810928460dd624993fc8213009c1ba81090c13131425a851a82130dd41da865f06ea04241db836d06d600cc1da83ed07c203647ee80270cf20e744598a9d14f62f5430488c494f72a745dc48c597822a7c5e648b386ea04241db8033076a0364126836d07da3f741ce8b0923f64e6418f8b4b16ce2ccc5ae488d83c22a4a304d425169517b636b831483c70c6c18b828d049904261ba9403004e29ec1da83b707c20fb40198031003e0dac54e81e30c1204220f1c4c5257a22ca084c3b700660ed406c83e107da2a7412691fb06be0db41b58355003e500c7ee8679073a2a94264941708aa1ad4242811f078a2a744628525153a2d4c33e888d0d464ee440b881510321d743f58767231a16b42f68b6f057e203416881df03c608cc3a5873920820b6c03081090db92dbe5768ae715d228ac336879e96a72a745e248c596b219f4351881710322cfc5a487eb0f3e23143368a2b16a52a961da83e107da2a741db803301b209341b6836b003e00c406b94031fba025c0be8ff127ce0c6c18f866d14560f841f68a9d11661acc3248581222529ee1ba83b50cbe0dd41db836d06d6007c01983b507da035c06c94031fba009c33c839d1fe614945dd84c9282e1214552867d111a46d401986790fd646341188a7b17352a96552867b0d0219d41608b6e954b4ee45524ff3804e19e451784c91d0e2c025ddc525177628da640c2c1256127ae18f83188a1b19c418a437586ea009c26086790d6a17548d88a1086eb1434013867909821ad42ea91b106ea19f45058525277227aa1bac427098212e40bc86790d6a0dd42ea91b114252f269dc8a80978b2bd434093b915290dd6199837497871a5c33a450d8a1a009c8d88a00977719f49dc89ec97673e548024baf8d324d92286c0270cf217542864ba98982109c5d3c05b00ae11523cfc4cf0f7a20bc8dc80a9a7be403a013c0a90f3e2cd401380a90f3e0ed41f683e10baa466c5d64b338bd2231481492468f3f009c1da879f01ae23961db8fdd27a11e7e3cf88e50152009c7ee83b5076e03641f083ed00660db454e824d16662a7459c4b3387c20fb48fd80d9073a) (q (ReplayFast.packedGroup 6 0x3e5c24e84d480570b2c296802b153e309a015c02b0a5a05a40ef837d05820b2c45d8109160a2d0457c8b62917700ac29682c105962edc582437d858219cc0bb91b3099a0b2c1be81090d46244c5498b6286fb2ee458241df8a5a0b2c5b041698a5a077c0b48487166905a601582c103be14b4023810915c22d045b188bd11762cd4577841d099e4a7c35185270a52205c40a87ad0f763e54846844124da403c1be8125033a05a2296c02b05820b2c4ca8a830a5a2f1470dc48d13212f165db8bc50cfa1a8c44f8b10978b14945e24ae7a7722a224c6cae715ca502c4c64bcd85962ede19993989767511c5e6452d932a00ac163866d0ce605dc261894f097a13c457088b5025e14b4585c4851cba505a296c177098612f41ce894f099a4f0c58f867d0a5a1a8a570c8b1005514b640b88150fd63e548c6852d201d2a0e4ca802b05822b84292868127722a0a52ec99d1675266e20e93c8894b16b452e84a4932b0b2c58e49938c564082489d09109920b048d88177278613d40c4941f025e0314053818a916b132445a402b80562c4a461c6970cea210629893628bdb05dc18b402b922617b4243848d090a00aa3cfc58f27462d2a015cbd5005621044c98679099210948e3844f025e0dc4968899b0d2e4d922f6c995122617b43cf84cf0cfa1a8c054865927722a423cfc5ed118619e42128b0516062d8a2f6c995122614942f6867d277219f435188190f3e0e7c5434af98d46227e2678a928bdb244c4618679084a17b4581889e8bdb2c2c46184250cf2265448986930bda49740b38ae10a4a1a0494f86a3102e1eec3f58bb315f212925d9c6930a4a133424e929896cb1074054c817102a1eec7ca80a909452d767fb923a969b133c59ec67d160f2a4c3514af58bae1ad2549c8151f2a403c18f939888432a2c18f831702ce1082545c67d21d126564898afd151612344ca4a8b95fa2d0457e89130a4a2a2c25385931555129e253853e94b309cc07890228bdb386c9588425099219e434d802b0c1217b457a8bb703ae118c097844f06c23f8a489c2cb03be19e4583849b084a244c5818a5923f64f9c34d81e90dae05bc0ea824d018a036414184ff167a133c54981e11dd63bf410e87191ab92cf61658b6694b319e42128b0316ce133c59e8167099e2d8457985250d0a2d341188315063e1afc41687bb14b246e25a6cb29073e47248dc4b3d862e0c6c92e831f046219ec34b86bf105a1fac5b08b5d0bd25192583c2cb15fa2d12581c3330d262e3c3964af5899217b421291c708c62eda461c1df008e230c5b18487113f227ca1d8f9e933b2d1c20e929f15e9230e0238b3a913f164c54a41df83be0b2c5a782cb21c6011c4898b6716c214944ce86730cda19c41608af311862d1420e87f30f7a227c52cc39f1651230e1658b6111862d9c0bb84c3236612f4266839d14b22d745818ff106320a3c36b94230afd2c0e18f9005105a1e64594818b06ee02641e3499d85962d9c57e8b45083a133c581816724da1ef43d793fd13391fce15f86850fe52c0e9f3831715e60c7c15f868524d6401257ec17703c605dc01984c3129e10b4578c4f1076612f2540c1771502078a489c2cb161122c626181770592514a457c42f241522b62678bb30f5518c620d91b2808f011c5a48631008e22b45dc816702ee22bc4898aeb0d0240a44584913922622b2574c6071fdd22c62438421167d22be0238b30915b011c5804631808e077e1658b56808f1a4c9e181df115e011c3188bb916de059c2668913169a2cf45748525083a1a0415f8ff48c632bfc0efd3c30d26011c457848716ca18c45dc8b6f12261cb4049816702de133427d81df24761ef440c92c90d461a94340858f1159077e2ec8b4111622b9c2928fef0d022d0c9dc86a30b1e205c40e8ff90fd61bb40ef94650c5a18bc07887488c63121c3498b0515fa2bc420e86310c12263c0b3823128164d1433f881716061a943b5858f160d2d96243833306862bc65828afd15c22bb6292841d253d22be02382cb115e2c245b08525118622fc9e18b450d262ee45b7816702de133427d923b1fde1ef45b287d925062a4a457c2cb06662c22300c601259a192c8988648915b2bc43b58aec8b5f059c91d44a78fb64c6a210d1932475011e9e1869321c62bec5dc833316de024c0b3816f09f6244c5728b35115e22b44558b2d0d0214947f78b370b1e1a845518fa1102e011c0ef84a70b5e0e7c21049138d262dbc27d83330d9e2ee40b78173012647ec70d82c10bda51244898fef08da0934a0d801d0d6204d48c8818e9f3f3e7c35253458f761fac2519465099a176436a52cf84de4d1295ac0f10c5209d4810529f8d024fca2d7c7bb0fd6203425182bd099a0c5436982310bb216ba871c2cb16713fe634f8f9f9f3e4a22355c68b0b2e1aaa70ed02d24612cbe1bb8be286eb438c3ea42cb85960dd45a44997a53e1ffa1bac2cb169a0b2c2928ff91c3a50f495a837516a22cf45919369165e265c574841d02521a1415f929708854ad670e8ff90a4a0b2c5dc833302ce3ffc96785d9167a2c8c597839f28b92f560178bd4a17b025c85e4ff9929e19dc21681770d1a497416482c109e24f0c26184f5285a43d270ec2cb15fd0dd6a1e8374951707845454a8189865152165cb1528c62bdca1e8ff906ea2c4458c8b0f1322) (ReplayFast.packedGroup 6 0x45ca70cc0e71c3135f60308d7ca53b1cec37d8073000a08028b5c15926163f3c3fd8011000645aa94cc08b0dd149ce2fc83b2855722fc01542a585560a9406d525d892a1aa291fc7d70a85469630391a486770cf419d80da905320a4959523b899e4012917c0a12759488606280c70c3947f606a80d70c3947260498097097946a61618b62a27319b4a2b40218126025406480cb22720082576c4c315d9464e39086f6a1e7130c87951918ade19d2791c41d08852bb657684bd22ce06ac06d4a839e162a0c7915185831e062c0869218a1e743cc5788034a26710bc1b750f58d365112054c4cf0151382ea1f92aa8bff17fc2e44d2f9c1635249988d2ea1d317e42e450e38d2e4f2a814c093012a0c6a80ccb2d0c9d383e04b8e0e9ffb13fc84d8f2183620c5a541c6b91e4105d60ba8a829fef10b49624ff5a1ea12ea7cbc0d91f2d3f8e061944e968f2cb45a34fc9863e3e627cbc0c705653d7e01791849ebb0cb41834e1f8f7246e2707c35f006934ce6a08e1f1a6605647074f45958a07ec62b4f2d8be61de43bb4efd82863bde00487d29ccb0ab41354d419a9a35040af8e649a9b054c0aa8d4c9cbb0c1c09e4def8b5208ea6bfc36b076122ae3398671115535c6148820e98df0a543104c1187de0e6a0b6c16d03112bc62618af097ab10c408e4af1886a05d457884c315da12e41d981751f9105c60b884b8979b2be44404b47968e19425e4c699058619d257ccaf91aae3bdc76f4b638d364f2a161c2c316c52f1616f8674976f035c1cd4b6788ba19d2596c0c5018e1882182c30516792be65968af896c70b1401a4b6187ca10425aac293041d2d365a689af091a2faa5a6c48b090e26ca5a3c41107ce192a379c67d0de52d0e031923e968305442404b3da75e2fd259acc3f073e31ba596c223042e3592585c69b08620b1433a4b09985e30449b54b0397422bf65c98487172d2be67968ef71ae11e1e032878695eb016409a4af3898e4422088c10f022219d2577c5d322112bb626184b695cf04340c54ae58142062a541c43509712a0614482b88a9b15343734a5da74621124cec32f2265266e0b783189227174c45fc4c70d6922d605082ab04cd12d68d9884308660eca213d3b915910c16587848b132105a634b8576804b00ac26380250cf205a435a85d70056131c33c9287084a124428f8519089e102c206864509aa0fec45a416982d2009401584c70ce6109c228812f0582113c164866d070a0d740f1c47f228a11e20b4c427004a22fc21380250cf200ac48981e302d21a74263928d084a04bc22783051da6147c1b88385096a1914320901721824b441ae8f5f1e8a3d946bf8def1eba03b42c99272884f109c01248bf8cf200ac263928d084a1a6c097945b089d109e248802a82d3009401584c702d2109c339866d058e0b04228812f24420c1445f8b29282e3d7c2708b61073e2d12270c1770979109e012867900564a3409784c702d210942278b090d1a516a0f1c02b084e05dc0f18033098e46c427084bc931b03140618348922700ac26380250cf22bd2455c36f17a5197e205840d245d16ae29285ac82d300ac0128497161104262c9858f1569009658c852500562bdc2d584c7004a0af4333866d05920b0435a810912262a0c0b48a5d0cfa266c588416985821494572868115cd042601584c7004a199c57a40258a4a2bdc2d58a81021200940b48a5d0cfa197c5888aed1791197e33e852515cd05a65ea802b098e47ec196835105520ac4126801d026a029c0c7402580564a1c1998aef062a0d4433082a902d20094126410995ee2a0429285ab15e62be4084899d0cbe19f420e929f131904262928b2d166e22ac572810914b92be65ea802b23f60cb41a88283049a464400e813522dd2bce01588b115ed2bbe0159287098e0df4199831506a20aa4322824d257a00947fe465f96862d1c2c790190cbe2ba618f887495c30a1c1a448bb8686452232fc5dd24564aca2d5c02b098e197c15e86670cda0b2416085ab11761ad4584891316722a0c5b08525168a1074549929d16ce1a145794a9386ee2f92541c4c7132b05dca29491386660d4431c86ce917b13a496648bb8cbe199c01584c715e916ae01584c72212175c24a866d0cce16aa3e7c4e90b4d197e32f87cf16c122d606d832f06a122c619991488f9f00ac32f880d11622d143e78b289163197c5fa480d89be253a32fc02b098e19dc88484950d1a175c2d5c6a90c82147a2d3c4c70a5b125428c44d582de197a210c78f0f450df61a3816f062d0b2e1bb8bd883bf13b436941d7898e46a4366404789921142015c02b169200ac5aa89950056504c02381df03ae0b044ca802b05962cfc2108b59099e0df2210c1d705822f340ef4047808e13240ef81d705820b1c3368673132a00ac1658177129e4f0c25e84cd09e222d40978b0b06fb2cf45ac404783ae0af44ca802b008e2d6426a837d167e2cc4267841d0841135645881d6884319f435193f5102e20543f5880d1f2a16ac2d391fc83af10840ef84d5065a47ec95881d7049a0a0c1a844d5932a00ac26a802b132a077c2108afd167e19e42128b0316b20b2c5a6442195fa011c4ca802b16b20df459f84cf0cfa108459844d5891a26621bec4871661077e0158b0082d30ccc5dc86cf02de2ba2015c02b16250426292929f0b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b74a4a8d6d1ac63b746aa5499841e0bf2a4bc0fb21494eb634693ac9ac735b411282270436358aa4ac21f1aa112a625492ec978710945e1451187fa1442435d09110d54a5693a809520523fcc01583330ce2321494a51358122025489a474981e21d227fac0cd0192025c0498ff4a9271a2c354512d8ba644b2a48c66d0ce215d2a47d12f0b953b761108229044e3b72a46cd9f0a7636aa94ac0cd0196025c04a9294a9171094248847ea55f41841ca50d5a1aa4b1a6bdcd7b05a133362ea910899970944143831b0352036a662c24525ce029613480f5014932fe65f8ccb199203ac43e4cbf999a191c6624203838208641014c9f94ea07844fe43c987924abc2a144398cee10e40ab816102c6335c65f8c9f06160c1c17193e5a1660d424c4c17727cd10e621c8677137910e633c8439135d10f61528350887310e421e89b513124f942428679169a522c4df53e58cfa25849f2548b8d6249baa44c24523f5521e816853ca90b09c410054838a0210529fdc7830ef9453e29193c68bff198c35785fe94cb13ec8a749cf98ae12344e749d9890e122c4ec49df825229924c4d48313be262424589849313277ca418677025226224efd48313be164c33b93fa93bf520c33b94850252277aa42d483091626d2a41c67929062fb433b86790b262fd2a41c67915514fde291867f27713e8e34c82fc894b12941cf8fa30cb24fda252c39f0949519ea3391e8a903174c29785c8a8c31a1ca304313862612c45c7547f814209aa85cc2972171455633c9154a8fb0a44974547b86d612bc1dc539ba3a64e6aa3cc241063546a678e86a71e05443600e910c9e6346a401a4f218d2613f43684eff83563c82776c42d1afd35b67768d6d1abd3bb6776821d04323bfa776ceed04463cc2a3bc45d25d151d6a2a8223214d51ce2678844a73f12fc263817c86eb107429283770a7a0e7c1ba5333a51a1314248922980b2113a874d39f063532362e9824506320c5433881191fd21732643c3f32665321629790e895bb18f49be429d8e721d5414e4ad98992115256bc5f922e92b4e3588188840b09f4102487387ba21ca568c3bf16192b3e06f80768b1316246438ad315ba160c56c4595a45218ca2c4c59515ae2b442c48ace95af16142c78ad68b2b16342c985951909321ea398c8d0b16321aa39c5870b22324a487c5a9121d4a8e95180daa8ab00f4a2a5471845201e2a37c03d00e94cce14a861c9d174ccc0b281591d1551b610e929ca8d7084c10782e7202100e601c809aa8c713148ab52ed87d64bb2a2ec1cf0abe083aa2dc0590261429e853829ca8af156433a52f1a5e21ad2a2ac22300e5513e07e8412a893030c06b8412a88b0f845a9543f811a022c6e5474983861d22838cda91b3236848388da2a87b06548458140a877054c6d3542d811a09bc811542183820802a0fc04d03d5506e2e98af2947b292c51f84cf14793ea60d78fa8a82f073c145820ca0a3042c8288150a827012c7ed53f5809604d29f9d189072a003400981eea7b3109423e53cb87be0f4c28553c987be17da9dac06100c60b6a9d8c5d504c9179e2f384d10d7512e6149821286bf12e425e83eb06be267487553af879a10129d6c4930d5114c629883970af549ae93586bea747130c884538187d60ec2953c5e323ea41743eb831f10024a9a9b5c62d205e14f296acf9925aa283a9b4c5dd154616ac1dd862ca5ab0c7c96a53678a5e15da9b2c1a507a245c29b1d3b10bfa171a52cc3d1034a29629a3c7e710614cb62c49082a63710c423f505da742417476042fb85f608ca86ec0f107a2408a85cc5250fb61fbc98d853e9f9317747e48351052e283a7e2cfc52769423e02d8e0e9cb313cc4214b0780d243ac089803492d709c49c049618fae1eb42a182cf08850b6634282d92009251e0bf817c927b017c85c41058aca3eaa01dc03b020a039c0b5919300e924e61e7912a91f303ec03381b121b9234604a828b01b5227e1ea835b071921de1df908e90c3068c0a4485d8b864d9a428c5fb0b9120e607480768d9314bc8cf46a382ee508233dc21926d9153613e832488c319b433581770d9246ca038c07111ad0fee743802a864f1dcc19341378d2a0c1a038c0710d1a2462038c0710d1a1a6c349866b11fa24741fd867b0046005c09b8455089e121423086a30262253c44f88f8826f1324433407180e223f409b854d243e1334349869b0d1a19ec4288861090e2c1a2a6c8fd026e01c403480670046005c24681351a6504de038868d11fa01a40338939265a21742448d3280e31a4c34b869b0d1a19ec230807112c2234415f88fd12d624e4036806b0046005c42e8135026e251c4a78876826f04a426793fd083a391472c854d0f5501c633d848511fa1a8c34686930d3601c409b88f9102e1eb444f893d27fa218209bc461129d01c60118017026e20e41838070a45348a435042f98ce219a417c4e1180d2019c70882211a494d16160919ca6631f5c3f591f5263751940ed823104c94c2e2ea82ad0c954b5614b834ca59b148c416882f10621f5c3f286ed27b14b268cf82450a19467e2e9919ea58b15c45aa51f38d0647ca959c275268d144e1f28512a4bb1a3492e50e98ba243a2270c4c309c148ce070923282eb130c0ba51e58982479294fc4c525a940ce1409032a08b01848225173832e) (ReplayFast.packedGroup 6 0x4e5c6cf474f84f608ec3a785f09a0f0a0c15c82b3048a009c1f5947a9a0b505c681c2e11b4d340604690aa99ff118c6cc4cfd842e08746cf8d1b0e1f33ec3878db099f733d483a8d1a99f3153c1ee90610e7233de1ca801325f933d6078827f043a21ca679d4451b5533c60768199199d33ae10b823499d3019c07d8ce790d63f02670cdb70c76104a66eccdd199e337e0768d9c99bb189c2a4821f04e2336c6cd819b1981336e1888da320821cfc3bc85f10b4a16a46d78cd989663f72667c627043e333c66bc08d011633566d18cd38622366a667c27100c64082157c549198e0aba664c5f10b4a0eca663c00100163a5a661c08f079a1c22660c4731b3132fe6cc9227219132ee65186b4833b0f3c0ce87f520c20e541aa801306ae32ec6d5419d832209d431480f1079e17c42fa85a50d6e32fc1ca90610f4a10242809411213600c46cd819d033636a46cc82ed02a132fe1aa9410997709d431483cf25da504425985a51b364d7c0ce819b1b3e36a46cc8cbb1b42153c10b85f1224e080265dc2ed196132e61118d9e854332e431480f104ea0a8265cc547079e1d5465bd061072501f603e8d1a996b0f742a7808d04fe018c1ca878b20c240ac40982d3196632c48334cb381ce3672658c943195f366c656c1931b3932ae00f807c99530a041e9839b08e6119c2a28db51b661ae40d285f524961f0c3fb4ca790d618943138db11b4a0a1c3fe4ca58a9e0d5c1ee83948ab7070c11945558ab6155259ecb4d16793286245848d18a91196232845b0ce92b3e2358471202128ae7698d4902ba39824bcc15d02c605947024171898605c24b7d22d1cad20a64148e5b077e36c2414c3c1077636ba407c0eb22062b4a3d1c159028d10e62cf8648807700eca5142a7879e4dc2095c01f073500ee33b82ad061610e43d1803b02561ac433c82a7055a514466b94af02be25bc407851f0a322124876480f8cf204ac3d19451055a335ca57803b087214043588a2b0a36118c663819502be039c837946e88731e8c09586770cf20ab4a2894af0872126468442cf859e32ea3d1c7a301d60fdc2ea803b03b609a401e8677055a0c2c332809b0e0a418437c8077044e08646858cf30c7a52b40e788291a1a151468183d307251e8e01d803d0cee0ab418586651a0e037c3238d0b044e2b3c37b870301351dee1ef87d28aeb19dc2ba46658cee0c2c65645758616340212dc677061634120b6c3bb15a616a43d1878f074900ee15382ad0076039c06f8cd3211232a201dc03b02560ab412d816d0aea33643bd8cae8aeb093c9a78679224900ee01d825b855a096c0b6c677281100ee156816d0aea00fc09586b10cf21754311880f196632ac1278665269e01d437f87a9104a32d44bc83f315a632c41d8849b0966329c0c5819300764de46514ad387764eba4bcc663196e17241e99411080a0eec658480f82560ab433b94090ef7203c332c67902be4864a5745758cee52920b6c663054e0ab42ea863f26ce05b46698cd919ba42241278ca9269e33542e4943519b60efc2d48be082db4d9c323863f0cc6198415382ad0baa188c33285450aee15d403583e30ef605b23c9c6b917cd1dee0c8877b2112071c80d81eb05a6053c01b8057294e01d437a8715028e332485186f50dee1c543818147197248cc652477b8322339c3bd941705a6053c6608159028e40c4851477b99e2198c33c8ce10b9209eca118ceb06b216a460a8bf106ee1e4a332c6470c7e19dc153866524be083c6778cf10066454467485470ef519969b386470c7e0a9c15686652112093c9a7915112f23444a548d1919ee33ec68a82d306ae0f74409854f208d25e633b8cf50ef730845588593182519966778cf119be15241108ab0855f09fc110870882db0abc2ea90cd219e0244938412b82da043435886670cf204cc095818a82db008c014802f0d62198433386770cca0abc15382ad061632fc4bc811d198e1dec06d816d03520bdc67f820d12e60b54679477b8cce19944bc811d197e32841568677061652bc9c88ce3296228ac68380eb020200c400d802f0cf20a9c1c3877b1a0249946854979997e19dc156830b2722338ca57811312df19e4569897903c225ba65fcca1055a19dc79a4a2b855a19dc18586471a16089c4c2815f19ad20a696285650c911dee1e58677052e18f42cf8cbf0ef61bd4a37477b8cee167c2a2858107961c543bd8cc3199e0e642a286630cc2188c51582d3028202dc0d181a10bea20a433b8c1903c22ada667c5451a2633e443e85651a2d330e81c87150432457c97f90411a1e0c4467e4cbf8a8a333c6648cbf2146159437a8cc32072086497f54b1855a10e4a57c677061632ea650c01b055e0ab46504cf599ea15242a58d1699eb33e42a38cf499433eec65054ada4ce497c13454ab87be20aaa51c2ad2946328633b830b194152a633b83031a154d3e019801f269d529e33b94a70616331aa53c67702b252961858cd6a9470abc38c53678cf20e0279ac30b19ae057c65d4edf8d1617e49b34d81a09235f46b2c0110719355e6ab8f051e6a08646c04d579aca088410d8d569acb3b7c1138d64a9430c6c0d48314a93f41cc6b1549d9d5608846a1549b844e086c6a254958ce2170418d50078cea0c342e64ff583b64b9a76ec41d200e12826b6c4ff1fea036a6b1cd6d1ac6)) (q (ReplayFast.packedGroup 6 0x43be073822921de0ca25b1c0d50ae24962386c0e70322030c06a83db0f0e45ac140827304f236c46dc8da51b4618fc0d9c24f056d041ea5f81911a36022c0838dad0a8e0f7436f870d044e071c6cf41078276059c0d98ca3159e041ca5f80d51a361c341e983d91b6236bc5b194bca983189c1514b6386ca064406a80cf10d6346c651939705a6498c6d5805b1f5a383c161856b16c51c36083808b0322035438654bf81aa346c057827b050209d46d18da91b4a073c0d681a91b3a36646cd8159295652f66cf803d044e42bca5dc2d3041952ae1a0901a81d709fc11083cb07de0f8c1f485f51b6a36c46d780eb1986134c20454a783623674a558db483cb09ec6dc826f1b4a0794a534e619cc2151425c4e61815e52ec6d2901b1cc2367aa5dc26f296d341643594b91b5252ec6828da2a97309cc14094b8a97709bc13d94b99b4a36e407e83e721954e1e110854b270d52dea0b8da2a96b0fac6da54b3850a497c10992651b3d52c668b82271b3e369c172901aa95f0074107542180120502997d0731b61447688e814699bb0e6c1ae8daa995336e431483d301e2151413680d91952366403081a1251636841458da324b61f142f885f50b521ae46d78db519ba3ec2945c1a100c20b54912906720da1ce40078206a44b0024005932e9a1f18a4078826d05220a346d08da319f633f46cf90411faa343a654c397195133761cb823119b236e42a2808d04da031423984df096636646cd8061033633746d28b61282236c42d2862901e24a2a66ec26d050a0a1c6d08da9038a0b54103871b25c533666dc80d9018a0f4c1ee83df07b236c46d68db51b5e0e5ca11852f190a489426f841683db36640d18db50336366c05c8545038a36cca108da9050e369414a8db90d2e036406880cb194611fc1cb81ed19b236bc2d48ceb1b3e3f1c01a81191f9a33746db542184da03140d082d5040e1cec7e7924d243b3eec68d41ed8a8a08c465185a50c1e520467581ed1b3d013e2a2826d009e016c68d8d9f244e03aca3786f5207248746d1828b1b420864a10521d9b3e151411894af1b420a146d2920784c6088c5424fb7a94606f25a9c7110eea0b4c8bc4733832a065c37bcd9905da36a20f2c08d0ae236b4032855f1b6e037406380c3018a02fc0f28d1b01f64d3c6d88d9d1b4a0f3c315826f044a408414f81990eb236d43d490fb054e36ca0f2c1c303b615c46d6855f1b6e151406e80c7007a089c03b917d0dea1bdc6d787471f6e1ccc6d2920703ca16945a9948c9f6f03f46d88fb7079e0f4c6d685711b713ede07e8db1007a15147db921d1b593ede6ce80dd00be02342b88db904f620ac3e98d9903323edaa57c1c304ee086410054a981fa36c41e783d11f6e36b2a53c0f91a36367407e8db101ba0314a538da1295e52a410754af81ba03e468d80fd1b623674a538da1018a52c46d694af041d52c66ce80f91a3603f46d880dd22d552be01980c7073552a665183cf07a236b45678db4a94f02340ac819504ee086474d882b0afa0b4c1e883d31b4e36a46da8db9294b0d2c4a854a382b251760a88d98846709bc1195409833236729d7c54507253ede2398db48ab70f447db438384fe03ec1c18dad07c6156c9d785451f4f32ac7d3455b80ce1cdc39d90691f9e051c0a182d5020636a482b81a9242a367c2ad8da2a75f4bfc9bed0571b3d0e0e07d827f0a9e0f749be9257194a0e546d78dab06aa0f840278382a6fb1e243c58fcf2056050c9bcc00f04014dc607d8fbb009a367c10b8d489dfb1e943d0904b1df94d9e2b2920507354d3e03380f901b54bb60cb82730fa549c6046827920cd434e13882771b4a434c6d152658432492e6d382e51b4148361b0920ca2cf01ac651945500e6367c01b81c7007e00d41b08daaa26f369c1728d98a20703c403283cd011e1e948338ad3219218ac6db50fb832a33fa3c8c0ef06b601941e6808f00ce42cc6d290c921f61e443d29067032e06640ca81931b5236d46cc8d9b22060a9c893c4631b65440e04983cd0c4618a46dc8fc1241216941d3849b27d645bc9bd50fba0c2227a874d2f924594326136826f04e209d46d18da128ba36e2855d2f91b55422613883cf00ca03c406383f307da36d46d7808f1b3a066428387d30f420f3c837c403208f02149164f359b4a03c4111803d00ee1bf43ab86f50f063a5c6dc83ed113e36ba74bcda504464aca72dc1cf038e09a42e986b303a20c6c1318209041600cc017806b031e05f472d8db101fa50d48b392a29cb707440e7831b005e071c13486b3031e05f46ce8da30a8a06fc1e780ef1cb636e413d8e969cb7073c0e382631946367c105854503a2074c87d856f1b6e396c8748d1b1b5e3986113803d22f9396e0e781c704c6396c7308ed38696369a74bc233196e1d2a730c1cf03a20c5272dc1cf038e098c07c8285226d395e0e38d9f151a01ea702cd9f1b4a098c7024a8d9946074c0e88465039e076c06380fb01f236941318a8c9c0b08945474a8d9b6636c46ce85090066328c1cd8acf0aca14746db8225151935268598da49a2f03ac03b4d1581e218ac2044d13851e0fb42e1937d07660ed401984ad1d0e0932687c217053d1fd667d8da1038e03c43fa90610f8a0f740328d0b0a8a499c92c8da30522496c6d481a11b320844686c2e51b4d342e1ee83929a13) (q (ReplayFast.packedGroup 6 0x1ec6d0822103220c0c6d6854b27e6041e13e8da928ee261c083430380f6368411083031b6a20ac0c885771b5e023c939942728ee36a49278739295652fe2338d98a95709f416a81ff001e41b2a3bc1ad270b36740ac8d98a4e715dc6d7808f105601ec6d08221060636d403c86f50df21c5492781071b511c36a13807b1b42018c0c8901f0116366c0d381a90e1915de1b2807b1b4208842c080d723be3f4c2a292731b5600fc03b86f5207241046d183b30a5e170c2bb52739fc64a341c0482b80f6368411080d7018602c44158db9060636d41ed83d71b5a36bc1b291df24e6104a181c07b1b4206440d781b11b320c0c6d4482b816202ec03d8da103220f7ca538db5035e06c4386ccbf1b510c0e9c28d9c82970f5c0a1d1df1b5d041e0c881ad0352050c6cc40cf84ea5302064c1ad03523674a5f8d9880f7041c0648d1b1a1a01ea064c10701aa328c06482f3284e36e46d382e5042615bca3b40c98192041c6ce80e7035a36a418180d500e61bd43a394d11a1a041a064c10701aa033c0648ca3007a00fc6cf8dab038e083c106869905d6052c9064107860636643868db90106346c08382f310563672986cd031b5149362b2820e820f1c346dc8d990606064468d82f31b3a039c0838db3249a261e7e786fb00f11c366cc830301861c344c38719225351bc68d470d818600747dd8d9d1a3636640ac8107225236ca083cd1b0606039c0ac870d1b72261c0e38d9f007a01cc37a86fd0e2a1d5c9868da9020e414ca64530d832206a40a1c10302851c3668d815901ce0c0c0c894a710564c340008003007a41146cf82750e1a52ac6d2530d82b20c0c41580e703224c34039800924c14c36179805f06060644073882b215e407c6cd8281035236a203dc0d5041a030c03d430381860354a658303261a533c89b54cba99e366406180d52996346c7dd801d1a1a0832a65d4cf1b3203541798db91b4e532c1729396a99f020c68d946f06054b16112937ca4270f746dc430381aa346c18192590426367c9328d991b4e0b849094303a58a36dc68d805f032203542a2855f0aca158c6dc8dad07ba0c0c6cc81ad034e36a46cd8d9d0502022c073887d0e1636ac83494cf29a30834a0b81bf242e368aa67c0cf0192328c105926505d6052c9068d9e86074b146db855f1b7215946d683dd299e4b146db8d1b0186035410681c71b3e088c6d28da729a20ae42cb8302a9a3346c6d382231b4a0d2c909d2131b39533e6d6854503220b4ca6854cd8f1a0e4a962cd1b01aa089c6cf8da7272e0b9417094cc930f0354107855f1b6e4b146d6820d05a615140c880c3130e533c6da83db1a1a3664a68c3931fa2051aa67c1af036253366cc81071b39261e6db8fbb25f20134a468986a253346c0c881c71b3e00f4a6591291b5206b40d48d9d1b32040c073933f00e544a66ce831f1a36071ca658d9f007a039c03986fb0dfa1cc43ab90531b4a53348948db51b6e06bc0838d98a99b0644282c5050379532e6cf8227044653266db91291b49531e0418d1aa987030c6ce816528eb1c6468d42f385e6509e6d981651b390bce6ce94271b6e035465181591b32369c1798da105ca084c106856308ba4042179d47502b236642338dad01ce064402f81ad1b520a040d38d9b01160bcaa13cd9d02ca369ca138db2a8eb0f7ca538db5035e489aa13d4a70b02176406a94751b4251bc6cc82e5041a084c0e98467284d529e1ee83df1b5a117c6da5475844209fc0c88d9d01ce0abaa37c1591b3920ae16980c301aa0834a0b81c71b46367c046827b1056529c03d8d1a90570b4ca0b8da304f6023406a820d038e367c00e821301863eec68d8107105636dc1ee85651b59484e0838db71a36039c6d4819101aa017c90982d3272e505c1098d9f1b4615942af8dad1b720f74931d2710df251ba909c1071b6e346c0738da901aa328c3868d9f044636948948db90502484c6d68565041e499c6d18acf011a36d41ef904ca253035c06180d50c7a157c89f861b24ce44a2909c19105020f746be904d011a2d8e0068da3072a1514933470d820e36dc68d80e701aa071c97a92591b5a15142af8db907ba21f49078daa820f346c0738da90322035406780c91946041c6dc94752986089c6cf8da7038e4e5c92f8b6305ce0b7416985450ad236b433a870d1b6a06ac6cd810320be498c38f8fcf1b561e3437d920d00ea10d4003838f072a36c41ea9212a98751d40838db91a36039c6d4819101ae035402f8ca329860b4c80d8d9f007a12e4106941700e615142b78571037e368c37a86f9202236b413c92710e8e45f41ed8daf1b6a51ec2d2823aa987346c07381912986367c01e8073298b1bd438a87a2a987041c6dc8d1b01ce36a45b18dad0e1a01e46da86f503561c54a5fd05f1b3551d668d80e71b52064406a8da5045251d416990590eea45e2a3acd1b1b5209cc0738ef7a72e51d46cf41079a36039c6d4819101aa52fc0838d9b035636d435c8ef71b4a189c11490ef10460b4c3aa93970df240cea2a8d9e9def346c07381071b3606ac6da83df297e36a40c880d5019e032402f8ca32066089c6cf8da7038e4e5c386925f05a60b9c16e8dad0ad619d408d920d1b56428c9318ef70de940ce6da83df20660b4c80d8d9f105652f6a0b808d1b4540ce6d48db501ce064482c87752065) (ReplayFast.packedGroup 6 0x368c04686f50fa6369c67fcda90342366465882df062915de14185769073087441c4ce9879e07f443e815919fd33560fe83f71b5e20a41e6840292530fc403d8289269e006449444d9893613620d3c1fd00c636742a2854b1b6e1a9c2d08623034e36d4441855a8c0f0a54033807b01f20d2c83e82b90692181c06d4cab81fa1c625a1c28920f5261e1ab83dd0a8a0e543c686ff007e20ae6ce877b81ce059403a472ba81207f41ee806504f6023405e87d30e263f3c37a878d0e561dec2a78da124be4e4c6cf82d3007a01dca598d991aca21823bdc08d04f60f7403281fd299a1c4a395c06503fa1c4c3c693ae846f0a1415b82b907d60e0c6d790c30f0a41a43958da304f616a411b472b87d636bc861878d0dfe07f412794171b3e00f419680771b5249941408d9903423f0a386cda3037e1ba613d8dee870715141c18da1050a4e4c15c859b05fe369a1c1c3831a3615141e781fd00ca01ec2a78db907e60a2430d8fb32232169435b8da90d8a433c06d8da30126071483b8d9a8d8b09f40348d9903420b546ce815906521dc43b9904b284202f21c1c07b1b3a41f43c88daf07d6432c9a78da105120e0a0d3cd9d0f2236bc1f5809700f6069c6d280f9219618f46d083838a9e36e20d3c545034e41d46cf82171b421c647ef80c5295d069e6ce90fb034e432414b86230a8a36743c88daf079e07f403280671946076c37483831b461b146dc854f24ce3682362c0c507d618d42e18b2d28f61b140ea826b04991ba61f58097079e07f4032807b01b61ba46d0854f1b720a3ca168da28dd301ec46882931b4636e404692b48707023481042f39afa0e320d3d0751b3d041e083836506ba36ac0d388291359069e655810787de3674608845f08e636cc6cc81071b4215c42b28db91b6e21ac18181a705e636c20d3c3d3034d0c0e03d826d04ea0c0a179cdb710d6019c03d80fb202e415c46890cb291a38120d3c19500c207f428486251dfa1022083c3ef08e636642358c110a8a328c0838db105e607f40d38db70aba3f346dc827f25324a2c6cd830f1b51069e17981071b620fbc6ce807b10d606440d3826d04e20c0e9a78da4834f30442a284731b3206540d38da903fa340494c8cd485e7041c6d88d9d08e636640ca845f1822151405d83d31b724d846db8191223a0b4c6d3880b060d069e16a936f0409064610d821f1b3e43946d241079b3a0fbc2398d99032a30442a2806700f603ec0838db919d236a443582d501b6051c147871d1b46052e81592da820f36746cc819526e20e0a064d3611b6d020e22f8db280f7052c6d8807b07a236d40418dad079a36bc27a8fb080f7531c6ce814b1b6207f403d8da10192022c00080091b36069c0d48d991b5205649bf915e8193052c6d881fd019201ec6d0819105e636dc11081070e110bce6ce814b1b6207f40418dad00f6368406b82f31b7215747d58dab060609f413b82711b52368c6d281b128ee2b746da90a31052141c858430381ae020c6d682f31b7215747d58dab029636c40fe80c900f63684031819120ce1c2437c821d214636946d394270c7a416a179c14b1b6207f40418dad00f63684031819105e609fc83386f9214601d46d5803721ad07f60778d9c819315140648d1b010636b406b80c321760e6a064c545010636b40a58db100f63684031819101ae03241cd91df06ba36bc6d5808f245a00fc18190bf127a188c3bd40c980f6368413e81fd03f236a4a3b898701910c0ea13807b1b42018c0c8803f21461c3437a81fb0e2a1f4c04580091b3605040d38d98810701ec6d083031b3206b46d4827d0322069c6cd808b029636c46ce80ef035e36d403180831a36156c31183cf0dd220ac2a7872b1b7120ae982877b8442369c9a48db68e57052c6d883031b32367407781a71b36022c0c8807b1b42018c0d68da904fa06bc6da855b0c46035c06a85450a96187c6db938d0b411ba60a58db1060636646ce81af1b6a141c28e89b3298636ca181c14b1b6236741e780ef22d6531a0a5d4c7029636a40d681a91b3a3664081830308473f3c3fd4303860636dc0a58da9036236d4a3b81a91b3a039c2118dad0e56366c045807b1b42018c0c886fb2152367c37480bc8e570f7c1eb8db90ef636ba374c07b1b42035413b82711055108e0a58da90352366c0458d9d01ce06c46da81ad1b32040ca3b83031b6e01ec6d0819101aa0f6c9a08b430dd23f3c6d282770df6368c85485771b3d052e1818db700f636840c880d7018609f42118d99034e06bc6cd8db51b3a022c073909d0296369432392730e56520c0de527380f63684031819124a21f4c6d783df07b636e46d6877b86ca4d820a5d09d084636646ce80e7034e366c04581af1b6a0c0c6db807b1b42064406b80c3043a052c0de8501082e01ec6d0827d00c60644311863b104636e43bd8750829742742118d991b3a039c0d38d9b011606bc6da807b1b4209f403181910e561cc43e9929d07b615140a58daca13b0c0c6db82f31b7218eca244423a8de01ec6d082d50322051c03d8da105aa09f41818db70322035c06a871d1f9e1dd48159273043208746cf8da5213a191c1278d9d1b460ca4073808d038a4b6c35b84230a8a3ecc6dc527380f6368416a83031b6e064406a857d26da40940748d9f1057368c6d28577849e4272181ccb31056)))) (q (q (ReplayFast.packedGroup 6 0x36841778dad0ae6053410842ef80fe368466f82ef1a3600bc08a811708ca369c0898d9b022a045c057802f05ca3f441084465994608a46db8da705ca08442b1945685df02d4062914280ff02d4062801b05de087467e8d1b00fe36b2177ccdf05de02d406c81131b36022c01884651b6a0f7c2df8d1b0d8e36b48918cdf018a39ec9be46c799be153c73d870f1b3d16fe17780630226366c04580af20ce4184388902b0b7e36b42a78cf68b7f0bbc0898d9b011602bc05a80d909bb1c2449e854508ef00fc66e446588ee0f74232447799be0bbc03181131b36022c057906708e633e46d6446588e636b2177c113195d02d66ce82ef1b7241ec0898d9b03261b9426e8dad0062448c05a8da100c6044c6cd808b015e00a4011807b0dca036c06e80bd0e4a13746d684651b5e16fc08b8115020200c46518d011b4605ac24d83b90b8a11dc33a44dd85de36e42df8029004601ec37280db01ba02d46d081131b36022c057854f07ba36740c99189223e07ba23ac0bd0f861372232c2ef1b720f64014802300f61b9406d80dd016a368403181131b36022c08a80af020211946d68fe121ae36d2232c2ef1b7202d46d0854f0d8d0bbe0898117022a328c4c682ef292a19d2177c4650dca435430f862300f6044c08a907d1b5226346568daf0b7e00a401180db01ba366c057810105de0d247f68da505461d4c39092c708ea36d286acca30226045408b898d195a36bc2a2915b0d8e36b2656c5c30635263623286e520fa36a408b81150062328c637854522b636b436383b31b5d1b1e2df8029004601ec37280db01ba02d46d081131b3602bc1ea8cad27e51196014802300f61b9406d80dd20fa36a405a8da100c6044c6cd808b022e045405781010062328c36386cb0cea36d40cf84651b5e0f5c86a45bf80521b9405a8da1022e04540188ca3215236dc2df8fcd1b5916fe014802300f61b9406d80dd20fa36a405a8da100c6044c6cd808b015e040401885bf1b72153c67e83dd1b4a4d3c07e8d1b1b3a36c40c98da7017a1c447e182e306961c943e28daf131a05ac35b849b0bee16941dc45bf805202d46d086e5215236dc83e8da9022e0454651855521de368c2df861f0c4218f431d85c31b4a36c46d7821d1a361e446ce45bf822a045c2aa8031005e1b1c2df9158a1df044c08a93fea1c30b8c6d346e599561b9286bc19f21ab02f439292c6a1a70fac6d74cab995642fe6598d1a995707f46d88d9d01da32ac6d250bb8442369c8b48db68dcb41f46d486e51b4e42c61718cb08dcb0f2c063907d1b5202d46d080630226366c04580af003602f438890670e4a40ac3e290610dca36e485883e907c236b46d8854f2176004c97e8cfd1b4a42fc2d285f10c463b4c15c50bf820200c40b5849b076d42ee063838f243942c60898d9b011602bc1e580b51b42018c05e87250dca36e48339061018e040400d8daf258e36d41f783e51b5a36c42a790c324391b9608083f307da1b946da50a980f6087c1108da5269e346a84ec023005201ec06e81fd01b60f9c6d8507d82260c7c08a8316a0f7045408983df07ba36d47f08dac816b343405a45738ad615cc33a4fd1994602cc6dc83dd0a8a022c65886de8f2b00bc1074729804600a407d90e0816b00bc10640af815e09b401780b504191b969638dae816b02bc05a8db905024c3230dc1491fa2227a2e0c8111b3102d6014826d004602bc018801b005e328c5e98431041e02ce2b49190815f02bc13681010062006c0118029005e01ec6d0827f04fa09c413b8db91b5236946d180b301b64d3c6ce8d1b17a60c446cd80b5049a3f948668d9f2412187430d803d043236d436385c1022e10d46cc83b902b236bc8549193258d17062a280af194619d48ad8dad22fa4b5c6d740b59b4209dc6d1827d1b520c4401880290046006c5e9827f1b7200bc65185c1016a36d421893cd08ea047205acda104ee368c13f8db90b8636bc13e8da90622366c0118d9d0c3236c405d80b70202141c24f92c7260e1ca2059cda104fe36e41f68daf07e236b41ad83f31b6a008c30c8db104ee368c1388da504fa36a405d80b501660404018801b00522f4c1888d9b093e4b1c39187290f2a0e9c1d185a51b563f946cf81c10dba00f48b28d1a8c3309fc6dc807b07ce434a2dfc6c70b8219d213dc4cd19464d648138d9b02020454218846708d236b433a827b1b5e435444f427ba04e00c4171826d04f636941a586190b7e0c2645483088b7f0fb4232c5bf076509ee13a826f1b724d6c6d141d3834a32c41718da883a3328c5678db503a2074c2328db3039e00cc00e839b1b72368c13d808d03fa031c1f48daf0b9e16a490e84d78a060f4c02f8c0b215a45749ba8c2917fe102426b86e4a0b706642ad40eb8a9209fc11082010e7e1ea43bc80eaa067166c2c48db6a0430f4c1ee83d91b6236b46d780970ff9405e14491a501b60ae41f992ba86531adc6ce819505a6037405f8da5052601ec037815901fe369c1708da9297243bc1948db70ee2157c37c9259206500460d086f900c207f49388da30dea1e0c00480110fa609f41398da11b4a42cc68d92670a8a15c41c78dac9f6706840ac8e05298a3bf60fe80749c0b068403081fd0002001c001803d0282367c38f904b24be1e342a2838f1b5a15c46dc8d7d87a60a048334d6580c6) (ReplayFast.packedGroup 6 0x1c7c3c6904b02d636840d185ef1b36046403080af005e41b4938800d1b460e541458545239a085208dc0051b5a040403f8d990612218438f878d209605ac6d081a300c202bc08d906d24e22d8a08dc5ef1b36046c6518cdf1b4a0a14a3585450acd0c260b58da105a601fc00284cd0bde366c08d802f263e08420b5c07f1b3205ac16a83091b5105ae2fb8da5000a36b43038db90a9e05ac03f8d99034602bc0808567244a41b2184c5f71b4a00146d686071b72153c0b584cd00f60b4c6d3834b06120d220b5c07f1b32040414182871b4636a416a816b10c1181e1dc86071b390ee62f78d9b00620ee2303c5f71b4a0a2484e807f1b32068c0578101209241b40ac943b05a60b5468d86071b5117de00d85f70bd518862a78cfd27e517de66f807f1b32068c0028dad0bde366c0578031043a4fcc2a78db90bee0ee6046808f1b4636bc1f685c302f60ee22fbc07f1b3202bc0d1810128de41222f7c029004601fc0b3803100362f4c5ea456da18636ba2b3c0051b5a01fc6cc8101004600a403d80dd03fa036c6d883e507c236d44088dae8ac30a4418ecd03041902d61f18db0800b01fc6cc800500fb06546ce400580fe366400280b51b42369c16a8da90bde346c18e807d0a8a0b4c03080af0062006c011802900f6328c31085611b4a1ff41a58db1069207f435b869117a6159c11082191b6e367c2ab855d0cea36e408d8d9b01161c443e285f70b4a3f922b3c0310052008c00d807f1b32001416a8da9015e01f42a2831d0bde346c310807b0ac236945e987fd1b6207f46808da306222f522b0c07d0ac2159c2b686c68ac3337c18e807f1b32001416a8da91b72333c6db807d0ac2155c363c0310036008c014802f19464f32310c287051a36946d18cdf043a340205ac00505a600bc8429417041a36946d1829119be02d46d445ef80363f7a18ec01b063a17ae7ef8d1a863b01f403f80310036008c014802f194617ac18e9227294e36e42b68567279917ae1e5807d000a0b4c03f8d99005200bc03d85eb018a17bc6db8229044236948658da08bdf15942ae8da11b720b5410e83d31b52369485d8db08bd701ec1068da1044208746db8da50aba40846dc431d863a02c403c431d820202e403f933f1b31081e03f8d99004600a403d820680fb00c403e839a840f44c407e8da921960b546d041458c4618a488c8db8822f0c446d1407d80fe366405781010036031c1e583ef07d20f8c6da8daf1b62068c04781fd20923eec894400580fe36640578101000a0f2c1f783e907c636d46d78db10346023c0fe906c800b006c0028db100fa045c6d2803108620e6c03f8d990202051422f8db5034605247e7946f19be151403f8d99015e328ca368da10ae615c408c8db91b360f7c94c4145822e369466f8031073615142188fd300fe02bc23e9227028a3f3c37d946d1b421594a388db6822f00146d880310736008c014807b022e03f43fe8b43219e3362002c0310736151403f8d99015e07f42f58db508be36cc0838d1b0bde05149138da50e3a3f3c18e902b0df6368403a8005040d041e083815b1b3917be2f58db508be01fc05781450e3a3f3c913902b0df616fc1d08da08bd707f4018839b0a8a10c403f8d99015e040465181a307a241b404592251b36368408c85728b7f337c85194711b5604146db431d805e01ec08b828506390e8610e8839000a07fa0a2c07f1b32040422f922702890bbe1108cc70bdd045e03f8d99020200c408b8285050e0a0c6d08da91b460e6c2a292d902d71c6c96d411780fe36640578101004600a403d80db269e037468d8d9d02b206540a090451f9e000437d8074816b023403f8d99015e0404014802f00f6068405a8da5022e3684142816b269e346c6ce815905de411418ed0211b7215c410742ef850a00bca5d416b816a369408b8da1050a01fc6cc81a1011a0184057802f07960fbc1f483f1017a1c446da8daf1b721dcc3e285a925ca1ae416985f70a8a085208bc07f1b3206840468061015e0b5408b83cb07de0fc405e8db51b721dcc972411780fe366416a81c5016a36940d0808d00c202bc0808029022e1d2c3b8906704760cac2d286b70bd636e414489290c42346c2ae8d9d1b6e0564854873c816b01fc6cc81a1020202d46d082d5022e1dc48bc8d9c816b02d46cd811b023201fc6cc81a100c200bc651857302d603641e583ef07e2085492d8db51b720b4c3ba92e482d7328c05a8d9b0232046c2b990f6822f412c0a440b580fe36640d0831f046201840808031016a05ac24d81171b42071418e8daf1fba16948389077043e0324177431d820201fc6cc81a1016a05ac057808d0936045c6d082d5038a41b497183a12101045e04680af00fe36640d0806102ce0c7405e8fcf24b61f1401781171b7216fc2a285651f6236dc6d786270b5217c22dfc07f1b320684232c0af020200bc83682d30421045e1498571022d0c7603f802f05de255c1628bd485df36e41ec8fb11b5d02d603f8d99034208c40468061015e00c43918725209602f41e580b51b420bbc1cd829319b10bbe03f8d99020200bc03d81170ae236e41e98db10e5236743fd8d1a822f085416992e2816b1c9c3a681c5242d01fe05a807f1b720a3c0898295022d01fe05a807f1b4a044c1438283022f045418e407f822e04540178ca300fe)) (q (ReplayFast.packedGroup 6 0x41cc6d88ca30aca4d9c8b081d106d243d4108438d871a4cba38bc3ed05124d3a1c6cd49000a01ec651838d1b5a369c38c81511fbe031c23782df003e3f321c6c38d21551c3e6ce85070a12449c6da438d86ae0f3c6d38d9d000a01ec0a8902705a636a41c687890ee645e2384c19505e51bde1e791008dcb36743c88daf079e42cc38c8fdf0c7e369406280c7003a007c3c582750c52083c3e2854519911b1e6d686c71b4233ec2a78d9f25fe1ce43aa92b28d8f4acc3aa90610c7f0f3c38c92f91fbe03146d5801d06ae083c2a283948c7736741e783ed07e636bc6da87910a0e34546db46079b5a031c6d0863b1b3e181c6dc8cf528e918ee138806503fa0f2c67d8db907da0fcc6d78db5011e0d6ca0492688c0f0a5c8448f351a3517de6dc83f31b6a06fc03281fd0796073c6d19409259d17be6d2862b19be0fc41f48db91b5e083c0e381cf1b3e368c112921a8b7f068c0d286f6881316dc6da83d103fa328c92f8d9f007a16fc1f88db90bd636dc113862500ee1bfc3d484090a0636cc22d946b1b4d17ae0e8924c8b7f126c03d92d28b6f01ec1f785b7050a126c96945b788be0fbc6518da508e62b3c6cc92270b7e1bd438a8211041e0b4c1488147034236a2178c07b0936432a13ccda705e2369413c808d0966039c16982e508ca36646d8904d01fa01ec1e5886b21950bc613c8231011a12cc39980e705a6017c14b82f10452088c6db8d9f16a6071c2db8075079601ac0028037007e36ac70781051b5e0f546d645b78dea1db48bc42f19b4a340c6d482f101262c9a178c4b30e660b4c66f8005058245e43b887750df241648b382f11b3112ce0ac91368937126c9c944aba28a36d224dcd9d01fa36c4238cda708cb0b4c17282e11b323ecc6d44415807a20aa1dcc485000a489c1d0d0271b4d0ca610e827119be001403d86f90e7201e41d0922705a6054218ec35d19be34542048db70c524d846dc41459b5600fc10e8145101e050a103cd99034232fa0decfad1b5505ae0a8845d08d22f1208dcdb70c76369c08d93491b65046e6db816b01f6346c08d8da507ce18ec6d381bd1b4208741388d9d19be05948538078837b03142af82130c3e0b941948d9882d70f9c670414b8526157c969411b9b6e18ec1f3944e82330b4c176909f1b51040e002807b02a211cc16992e51b690406142831c816301ec03586fd0eae21ac06d90cb052636946dc8cdf0452033a057c0fd168502b66ce8d1b02b202c405c80bb015e01ac0568da11b4a18fc6d381011b5242eca5282d30e79040605880bb00d6368406880c10796328c16a8e9b1b3e0adc12e8faf082902be435807b015e0a2486f40ad82b202c405c800500f601ac0368da11b5a1fe4994821d07aa0b4c6d48daf00f21b2c37d80ad0e62040c6cd8fb70a020402057cd9d1a36369403f8159016202e41e5807b01b602bc6d0811b05a60ca408c85010a2a50f40de8db300061cbc37c877a82330b4c6ce8d1b00fe02e41e5807b09fe046424d81031b361dfc3d1414985ba369a08dcd1b00fe056405880bb1ded0466651909b1b5e0f546d68571159e083a057c07f02b202c405c80bb000a01ec3fc932905a636a405781031b360404280918f1f6e4464398854528d9040605c937b09361dfc3fd40af8d960f2c03d80db000a328c18780ad1b5e0f546d680af26f611ac23884ab22b619d435a85b725dd02be8c7916f223212c48ad40ada13645bc7f4407f85260a546d093291b51001601880051b5a17bc6cd807f07960f6c1ea814b1b6901fe2f78d9b00fe36640578101004600a403d81191b6a02b40a48db907720fcc06d811b1b6243b407d8d9d1b4a346c0ac93428237046c6ce414b82d636ba08dc0ad023236d408d80051b5a01fc6cc801b22d617aa0a4c1191b6a02b408d85ef1b3600146d6807f1b32006c01181491b4a43b46d88d9d22d63ef468d4149800a36b42328da10a9e04646da80ad023601fc6cc80af19fa01f49f940ad88ca36840028dad00fe366405784b3015a17dc6dc854f251636a4143828d1b4a368c67e8d0f208236c439f878d24ae32946d78fa51b5502b606c84651b4204646da80051b5a01fc6cc8101015a07f466f8db11b4a081c1448283029236e46d1871d0a9e052a2fbc4651b4201fc6cc80af02020a541478da91b46068416a90da896711946d081191b6a17bc6cd807f1b3202bc08084b31b5e023c2fb86071b720a546d481a1218d181e2fb85ef1b3604646da84b31b5e126c2328da1000a36b403f8d99015e153c94590d11b5216a41468da28bef036408c8db500fe366408080ad03fa337c6d88da5040e0a2414181491b72368c38b878f0c0d1196232854500fe366403085f7050a369466f80af0516368c04682911b5206848339061000a0e4c6d646078bde366c0028dad093612cc40d8dae88cb17dc1428da519be01fc6cc82911b5206841458da3011a11922fbc0051b5a01fc6cc8101005e1e542a283930f123f3c10682d325b24c322b3cdb721660a846d2430987d605ae25983b08237008c014807b01ba07f406d83e51b610466017816b1b42046414894bb02d6368408c829100fe36640d185ef1b3602bc080811b20da023408b411b805e046a08cc16b1b4200bc184811919be3694142811b8ace151410741199b52046c0028dad020201fc6cc830910c2) (q (ReplayFast.packedGroup 6 0x1ec05782891b62036c0fe83cb07e20fb46d68daf21861e2c3c6902b0dfe02140c9917d007a367c92f80831b41064e0068d1b0442089c6d0925f1b3d021603d886b015e36c40068d1b07da36bc1f88dad21861e3437f878b20560fcc6da83cb03fa020c6d0856f010a52c49c28074810b003468d80051946000c01f803d1b56367c80d81c7241a0b4c17585c08107003468d800500f608849c3807900cb0b4c030d4a31b3900360d38545001a01840df8da480c34cbc00681a70a8a064c6d680851b7201846db886b00ce01ec1e7862b043e0a4c06d83ed0c7636bc3d2835b255d00360d38545032636b40428db900c236dc4358d9d00ce001465180c501f203ec6d28db1079e020c6d0856f001a08946cf8da7009a4e5c0e382dd0e6600d4059920d06aa0dac6d583951b5e4184881400d834e01846db80f91b4a03ec6d881931b5a0f3c2a2800d1b321c3c032400d80c236dc07c8da501f636c40c98dad079e069c2a2800d00cb345465b87a4801b069c0428db9010636842b480fb1b6203e46d280dd0a8a064c6d680611b6e367465185010a0e36d4006826f04e6368c6d4941726f60ba47fb400d832a0f3c03281d10f061f4c006839483a318ac3a882a28107064c6d680611b6e03ec6d883cf01f2369406e80c7018a069c2a2886b1b3a42a413882f30105069e0c98dad00c236dc4358d9d034e36842a581d1018a031c06e80f901f642a46d28db1010609c41e782f38e1e233c9f941d1832636b40308db7034e36842a580851b7221ac6ce806700f6074410f8da5015e0a2438b8db101b636bc1e783f306b636d41ca8fb91049087e6d08193010a36e4435806700f6087c06d83e70c0e36c210fc0611b6e087c0c98dad0a9602146dc8d9d051e0a546d18da920823f5441141d1832636b40308db7034e36842a581bf1b4a18ac99741bf832636b40428db910d63674033807b015e0a2438b8db101b636bc0fe83cf07e60d6c6da83950a0e41843d2906e834f02146dc8d9d052612e49338b5524b21ccc6d1801d1b3e3eec04681931b5a01940308db701ba03e407d8da51b6209bc11283cf1325064e0428db90326069c83a8d9f037e36845468b54837f01846db80851b7224a46d2819301f636c431590751b3e08940df87a70eae337c13882a2837f069c0308db7010a36e44948da5032603ec6d8862b19be0fc40e8839a834f01846db80851b7224a46d2819301f636c43158cdf10d6019c00285450ae23684138821f034e1d543ac87390f5208040df81c11b3e013401a81d186ba0d946d58ad31b5d069e0428db9125236940308db70ae2368410f8271032603ec6d8862b19be0a7a0c9c0851b7224a46d283f100c236dc4358d9d00ce01ec06d826d05260a3c14a8da11b4636a410f81c50326151410087390eaa414a0c9cd9d010a36e414a8da9032e0a3c6d1808d125236940308db70526368410f806304da337c7d38db10c56208c3aa87510e721f4c81283d105aa06466608db4810b01846db80850a8a15242a38da11b5a064c6cf9259018a06420c9c0611b6e02142a38dad0a9236842a28193018a2a34107419380c236dc04285450a8e36b42a48da103233eec902812a810b4cbc0428dad00c2159a083d4b51b5d02160308db7020e031c1f183e91b6236bc0c88da521ca0214916948d17b9064608383e91b5e023c6ce83ef1b6a06641f18db10a0e01846db862503fa0f2c06385d9052e09d43278191112a411c2034191818e01849628db6820f01846db81070322369410f82251b42367c0e3941e8323041c0308db710d601ec07c90cb03223682083c86b00f6041c6d081931b4a03e48654193820e368472b8d9d0ac236a40cb90731b620f4c0308db70c4e0a5c2ec8db10c9e225c44a92b4820f01846db886b060636740838db50332064c6d481a71b4a337c31382f31045069e0838db5032636a435c8d9d03320f7c435830300ce01ec07c90cf1b464104680873b0e7e07f43e187791b6217d431184170a02136a0c9c3df00c236dc4358d9d00f633c46d28287269d041e0308db710d60c0c6ce807b020e02e40cb81931b52366c6538cda820f01846db886b060636740e88da519be189c1798823034e36a46cc8ccf294e041c6d942f380c621ac03380050eaa1d4439c918704024bfc6d781bf1b3e0d94026803483a321ac181806700f603e4867934f1b460a1c8208da90e761dcc0e882d5020636620e8d0410e761dcc19241a79b3a001441183a11b51020e13883cf0a9634543d290610e724482030c0831b7201846d69361003e3f7a030c0831b7242cc6d290c920e636c40fe8d9d071a36640ca8061079e07446d982f328764be483a8dab1b3e136483390610c7e1bdc6d08217034d136604688831b46085c6d0855f24cd0bce6ce838d1b3241cc6d881fd2166369486483cf032a36048598da521920e346cc90731b620f3c6ce819503fa084600682f283a30f3c0ca815b03a200346c04083a16636940418dad20e636c43728da119fa1b1a0e8c15b0e11020e8398db107a617648598da5219207f41c68d991b4e07446d08083011a023c0458da31b5e366c8ef854525160c446d44083871a36641088db5020e020a108d0731b6207f41e9838d1b3201848598da5219236740ca87130f8e18a42838407042236bc26c8fb0842341cc8748db083a3) (ReplayFast.packedGroup 6 0x3f0c0a5c2d3196236620a4c1030462021403d806b050a47ec95141038462034c6d78dad1b6202140418db700f6040c6d089250296432c2e7890f1b71040e032800d1a36430c3c29069010636dc0e280bd0dd236e2069cdad1b620f3c0068d1b03fa0214032805f01a6040c08c8da30572369c1438da919fe32dc938411980f639ac8674103810a01ec04b90cb1b4236b41e781fd00ca003468d805f020636e414480db00d236640838da310ba1adc19986c51b51041e1e7800d1a3607f402f82311b4e0d2c6d48cff05aa49c439c92da82070f3c0068d1b03fa019402f800500f609fc0df82191b3e369c1a58d9d1b52065c0738da31aca49c48308739072a204c00382d3294601d2073c2830365034e042807b012e432c6d08db11b5a020c6db800d1a3618f46dc827f037e08646cf80d3055a44147f640d3810636dc31e8db91b62190c65186b5001a346c13f81bf0432367c05a8da30e5636d41e781fd00ca12a46d5835710fa32d49138ce91b3902d61419324810b36b403280831b6e003468d8ca301b20214359810301a602f478c82b91b7236c431180b51b422494a5681930ac6039c6d783eb1b6a1cac6d18d07029219d2073c00d1a3607f486190610f4a2b4c6d58381089236cc1538d9c816b0f2c0068d1b04fe06fc10c8d9f049e368c39581c50169034e08183cb00ca020c0068d1b023236846ce80e701a636c40838db907e60fb40b68db51b5e4184047924f03a33b4c6d44107801a346c13f81bf0432367c6d3824f0696368c67f872b1f86041a069c00d1a36367407383cb01b2034c066805f00f6046c86f83e10c3236e46da8daf0332023c833906124ad06fe0068d1b03fa21ca0b6c00d1a36046c1f6856d1b61046608182ad0d66020c6db94ad0abe36e408c8db102da064ea0b901b04d105b6002807b081e4e7c9f34119810636dc0068d1b046e36d43958da3282e045e2388d9c8207020c03280d91b6e44fc15b8db9001a346c3238db103fa188c7cb83cb00be001403d81031b4207a46cf8da7069636746d48465032e505ca5192631b45040e0068d1b079609fc6d3834b1b3a36a40cb8fc31b5e0fac6da88250d721e9c3e285f4810b020c6d680d91b6e328c042933d01b2003468d807b19764d54129825d1b46367c10c8da11b4e0d2c6ce8da904f24e4c72d9084816b1d3c6da85a921a5021604180651b5a36dc0068d1b194602146d880b5227e0fb46d790c30f1a1bfc68b803d227a367a05ac3cb1b5a003468d8065010a36c40fe86d903e6328c6dc92fd1b4202d46d783eb1b6a1cac9788da2816b0f2c6d68065001a346c0428db103fa07cc36c8db925fa36840418db719460e741fa8d93046d021604180650796036406980cd1b6e01ec08d864721be0f846dc82b71b6a36bc32380b51b4202146cf85771b4616a411a40b586b6003468d83950f0a1e248348fcf0ee6040c16985bf016a36643d18d9c82074214a0b870c816b16fc08c82ed050236a2042d2ff03821cdc83485a30dd244241298da280cb02146d080831b6e02d405e8db90a9e36b408180831b6e02d405e8db9010a36842a78dad0a8a477c6d783d9011e01b413f800d1a36017c002807b03fa045c14190cf05660fbc1278db51b3e08640e0803d2812419c80f873900ca07fa08bc1fd010636dc05a80bd1b7202146d0854f1b5a15148ef8daf07b2023c13f800d1a36368c0e285a901d636ac1ae8fab182203646da93550b961ba426b874d1b664b84a5f40eb87b20d6488b816c817b18f454040b5810a36842a280831b6e03ac31e8647055236e46d8827f0a9e36b40fe807b2042003468d805f016a477c1f78daf1b6a023c7698da90d72069419380bc820749046d840eb810615142ce8db6816b01b406d802d073502162a280831b6e02146d886470b3902162a280831b6e499c6d1807b010a36e414292d3016a36b40068d1b0e5636d41c1864301d652b47cb40eba726499c8fd4085850a4b4c066939300d618f489f9017295a174c30b4083801a346c43580830a8a064c0428da105e2497c6558d9f007a02d46d685471b7201dc1f686f51b5e1e0c44f40b5850a003468d840901690216041886b00f615242a58db91b5a0a2487e4083801a346c041806b1b4208840348d99001a346ca37883c810721ac0068d1b000a01ec6518083010a08841138da11b3e369c865901b038e0b9c81e83cb05ba32cc9068dab01d636b443e84b31b3903ae6d58da91b720fbc1f483e31b6a1b544148792810b020c6dc886b0b02003468d807b01d6045c6d0857904fe021486780db1b4642fc14390411b521cec81c87730dea01e40818d99244e068416a94a705dd045e075808310d616040068d1b00f6432c1e583991b5a52440df8db107c20f946828daf1b6a074480d8d9f1966045a0e8c00d1a36023c2df8cb30dbd06fe0068d1b10d6001465181fd022e367c80d81c70d3248346d586f7007e069e3c686ff1a2d03ae435800d1a3601ec0758da105e20a1492f8d9f1956045c6d687fd081236c208bc00d1a3600f41e590d881d7020c6dc800d1a3601ec13f8085219e368c85f904120721bd40758dad07ba4c12075c00d1a3611dc03b408584fe21ac0068d1b00f603641e58cab260a36b43fe83ef07d236c46da8daf0c4a330c075819f034a07146cd81171b51020e435800d1a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e2056c07d1b6201940418da104e2003468d821d19be36640568545016236e498283db010902d66ba9336816301940418da104e2337c05840ad80ca020c6d0827119be02b46dc80b187ba1882056cd9900fa36c403280831b42003468d821d0236152c484896b1fae02160568db480fb0e2c03280831b4209c40068d1b043a337c03d8cf50c0e0f3c6dc80851b46025414780db00d2366403e8835016102160418da1001a346c032821d04e20f3c66f93050a8a33d46dc838b0c0e07140428da9052a02d403e8d992296024c6cd819f1b6a1b2c2318c6f065216943a5823a816b020c6d0808d079e003468d806504e2087466f80b180be442a042c0831b42071404683cf001a346c0328271043a337c02f910b079e003468d806501063684138821d010a07fc39f90390dea20e40039152810b06840a5408380ca337c0068d1b00be020c136829305160a446dc8da31b5202340428db107a618a405a8dad0162367c0e387f5017a15142fa85f10d7216a46da8daf241e06748328daa817b003405e8d1a816b02146d880830516368c1498db901b2019466f80b5020a15946d591df01d636ba05ac083052636e403280851b6218a414b800d1a3636dc3278229156902c601e82230386431403b408581060a2c6d182931b72019466f800d1a3602d46db82290c4e02c46cf906b010a16942d487551b5e1be4a2291771b5502c60328083052636e405a8db70c4e003468d8229052236a40358005038e02c48478dab22ee1bf43ab88231b3902c60e38065001a346c11480830516368c1498db901b2032c03580051b5e16a405891771b56016c01a83630b9e2aca05ac0830516368c1498db900ca328c05a8dad0aca45448ef83691b5e173c2d480e7271643d48b08da681cf0a5c0068d1b1b3e098c1118a90816b003468d80b5017b020c1458065052e02f49c592071b3d02f60068d1b01060a2c6d182911b5209e46ce40b581060a4c6dc83dd0516368c04682911b5209b406c806519be003468d85450ab2082405e8daf01a636ac01f8357016a45ea069c413190a511205ecdb91b4602341ce85a906b6173c55980b58a8a0f7466f800d1a36017c002807b1946088c6cf8da7241e36ac4c383951b6641840b5906703423662041c06b00ca337c0068d1b00be01ec0418db1209e36bc04780bd1b5a02d41ea835b0452088c08d8d9f1b4e36e492c903d272e0b9413a85451b5236640d09062817b020c6d8806b00f60f8c43580da816b020c6d8806b00f602d46da83e5110a036a05ac3d5011e020c6d8806b00ca337c0068d1b016a046c6dc827528121b7c49e8545007a49646cf40b580ca003468d807b10d6036c1f38db90a8e09d4a04903e810701ac0328297001a346c03d80831b6e21ac11480db016a17bc6d682a11b7217dc1f983ed042a36d46d782d30b7e44dc30d889f0006069a05ac00d1a3636dc032862b04520fdc14b80b51b5a15c43278ab4816b15140068d1b00ca18ac1508db907e60fb46da8daf218641843d288251b39020e032800d1a3601ec65180831b5a0f3c05a85450abe158c2ac8db904ea18a405e80d30446367c6d387f5207a4e5c17285f50be236a416e8d990b4a1ae433a81a11b6a3f0c6d783eb095e42f2069ccdf001a346c68b8007071e1e2c3ab829e817b1bd43c18d0a816b020c6d68065052e003468d807b24b2367c01e82231a2e1bf43ab8e97041e17dc969408584de0a7a041c5650bd6159403d83f125a501960068d1b1b4a020c6db808501a636c40328da1050a1594204406581a636c46d2808500da01ec073806507a60f346dc8daf0512025c06d406581ce369c6d2808500da020c6db807b00ca36e414480bd01b60d2c7f940659b4a019405a8da304ee034c6d881fd001a346c02f8103011a419c39c92db05a6039c042806d000a01ec0838daf012e036c14381199b520b54a2e4107816a368c13b80d31b6207f40068d1b00be040c04687110e9a07146f7410381ce02d46d181c51b4e3694042806d00ca020c6db807b017233fc143834b01b602f415c80971b72188c6d785a90e9d039e05a8da3038a09dc0068d1b1b4e034c6d881fd1b4a021402f83cb07de0fa41f88db51b5e36e407381d303463662073c08d0e221d3437440b5801a346c0818da70432367c0698db103fa3694042806d00be01ec86780e7016a0fbc1f483f10c460d2c6da8daf1b7236746d4808f04fe065c2ad410381a636c40fe8da5010a01b4032807b1b4e041c867810307960fbc1f483f11b3e36d46d78db90382023c97f827f205605240f741079b4e034c6d881fd1b4a02140368065010636dc0068d1b00be01ec6d1808d04ee410439c902b0232041c06d83cb07de1c446da814983a64b846cc41079b46025c44881071b5d04666d1808d03fa003468d805f05120a1c6dc8da919fe35f2083c5570aba173c6dc85a91125040e0698db11b4a0214036800d1a3601ec86780e7212a0fa43118dab1b5e00fc40740d39b4a020c6db9241010b020c6db808522da02146d68065010636dc0068d1b00f636c40fe83cf01a636bc86190610f4a040c6d18095219e432c6d081070232188c31e84051b7248b413f81bf212a08646cf410780d236640068d1b00fa3f0c13e81d0820736b4032800d1a3636c40698daf21861e2c81581030292368413b92db020e) (ReplayFast.packedGroup 6 0x65c13e87d3011a368c056804e8027001ca548012809f020c6d0800d1a36013c6d382191b3e08846db80070026367407e8db101ba031403d9095049e36ac15a90a30c4618f437f8db90f524084032935d1b65013e0418da100fe0b4c03e90390eda001c0098d9d01fa36c406e800d1a36017c027883f204a1be46d190e11b52065c102827d1afa0cac2a287d31b721adc59683cd0b8636ba056c0831b4201fc169807d0eda36741968da9032e1532041cd0d00ff004c003800d1a36020c6d0849b0d2e01fa041c007002636740418dad08e636d40cc80fd1b620f442338db30a12003468d937700fa037402f8aad16ee23fc0fb87d2810701f43c180070026367407e8db101ba003468d8005079e495444f83931b7236bc2a2854b1b6e2b746d182770f0e0664255407f80fa1e0c0038013018a003468d8ca309361514974846f1b5a52a41c9407d800e004c0068d1b194601f46d0849b0d2e01fc6d9845d2022421403e924a80ff001c0068d1b002601f46d0849b0d2e1bd46ce80dd018202fc0028ca302ca10548518d9f1b56406c0e382eb241901f63db87a10dea001c0098d9d01fa36c406e800d1a36013c11082191b6e367c6d380651b660594284877b2146123c01b8dab086e42546d190b704ee36b41e78787216233fa032c0070026367407e8db1018e001403d8ca308ba11a423186a702d63f1c6da920f0a0e20946d5862319aa40cc1b6852f0765013e00380131b3a03f46d880dd001a346c0328db308ce118c6d68db5079e0664027827d1b4e09ec6d4406582ca01e2009c0131b5a119c0068d1b1b4a01946d083290e5e004c6d684731b6a119c6d9800d1a36001c06e8d9d02ca066428240139b4a01946d08271001a346c10e807d0dea1e0c81c807f015a0804009839080ff003407f800680fb001403d8151001a346c6d280651b42087400380dd018202fc0028ca30d3601f46da846d08c636cc20a80771b3e00fc0588fc7241a36aa03ec271001a346c10e83db2812013e00380dd001a346c02f93f3015a013c6d84065800a01ec6868150809f442c0008d16800f001c6d680e7009e0fbc075404f800e36b4036800d1a3601940418da1043a337c03d80bd1b5248546d1807d0a8a410481c86f5009e119c6d983b900f1013e0068d1b00ca020c6d0821d00fe36c403d80071b5a01b405e8da9242a368c03e8545208240e437a80d31b56039c6cc819b0346366c6da809308d6117c06d804f03d901f605e8da901ce01fc6d880071b5a003468d80650106368403e8d99034636d47d5814480fb01fc6d8807d000e36b40418da100ca337c0068d1b08ce11cc6d98db50a06477c1948daf0f4a100c18e922c817b039c00380bd1b59039e03f8db100fa001c6d6806d00ca020c6d08271001a346c10e8cdf000a01ec0738da3020636ac01f80d3127a1bd4047800b207236bc0ff83e905a6485408c4103800e36b41ae80e71b46025403f8db1000e36b4036806500f6040c1cd921501b636a41478ca88207003468d805f00ca337c0418da104e2001c6d683e91b5e08741f78db524a21d4403f8db107e2480c6dc40e780fe36c403e80071b5a01940418da104e2003468d821d19be017c04681c51a02496c83385450e9a1be40698dab06ba477c97b8daf1bde36e2069c03f1a2d01fe03e80071b5a01b403280831b4209c40068d1b043a337c02f807b07c601fc08d886b01b60a3c6d1808d01a6419c68086f90a8a45dc0de40d380fe001c6d6806d07c601ec43580db052a034a03fc0071b5a01fc07380eba81236d2073c4731a7901fe03280831b4209c466f807f1b5e023c0068d1b00fa001c6d683e3043a1372069cda9017b06840d2819080ff001c6d691df0a8a020c0038dad00ca36e403f8da900fa3684138800d1a36087466f928b1b3211cc6da81a5017a0abc6db40bd80fe36a40038dad00fa019466f80831b4209c49458d9908de0d941f18ca31f9a02c6002807b02a20b7c6d3407f800e36b41f1806d001a346c03280831b42087403d92151b46477c2a280d3208236ac81c803f0dea20e203ec0071b5a01f46d880bd01ce36e41ec814280fb02c46da8065010636841388cdf001a346c10e807d00fe081c6d480071b5a01b41e983cd1b7236bc04b8fc081cf01ec0038dad00da02f46dc83d91b5e413c1e58065010636841388cdf001a346c10e807d00fe081c6d4921519b102f60588db500ca020c6d0827119be003468d821d00fa01fc1038da9000e36b40368ce6816301940418da104e2337c0068d1b043a01f403f82071b52001c6d6806d00f60f441ef83d71b6236e46d78295209d01fe03e8d99000e36b40368065001a346c03d94a71b7202c46da83d107ae36c46d7904f00fe3672058c00708be36b203ec0071b5a01b40068d1b00ca020c6d0821d000a01ec651815105a611bc2398db507a20f7c1eb8db11b7236bc08d886b06ca413c1478da3204a40e437a883922ee00dc6d582c3175e3eb2003c07d0172001a03ec07d1b62003468d806519be020c6d08271043a4c14056c54f0161001e0568069017a0f540038dae817b01f46d8806501063684138800d1a36087466f93f30c4202c62a5811b1b71001e03e8db100f6413c03e8db100ca020c6d08271001a346c10e8cdf10e636e408d828f0a96368c820873f20721e3437a8391000e)) (q (ReplayFast.packedGroup 6 0x3aec79285071e3902de05b80b904323b0c2838f3e8173353c2838d94816f4c4c79e40b18666517a056c5fb0d9d02169f391fb065a044c93382fc8107174456b8c851f624c2203fc5f90d9101f62ea82ad0ca101ee1bb853c80f30ce48a440778dae3e8a03ac031003e04c2039c12914c501964ec89ce80c327044e184871391013e33b868f1ae6402ca1782f7069a24945b3403f8baa104a01ec5830a464daa009ce8b14550046a0b8168801f174ca4082650bb24a92006c5d3048a1732005c3d1034a1f4a004c10d128d001e0d48186800b03bc8a640038c2e187c1f685cc8003001416980091b42004c6cc8001000e000c80d8d9f03ca52da001c00505a600246d080131b32003468d8d9d02b2000405d800701ba369407f827504de000c6dc8da31b5a046c7c98e610b0215142b78daf10fa4c246794005802636640068d1b1b3a0564000800701ba00146d280ff04ea09bc1398db91b4636a408d947106221bd481d8d9a800b00246d0800100263664003800b1b5200146d181e51b3e071c0804005801636a40048da1000a004c6cc800d1a3636740ac800701ba073c1888d9b215e00dc01e8d9f049e079a005c00701fa36c40048da1000a004c6cc800d1a3636740ac8001017602dc06e82811c0a36e403986f50022215a004cda7002636640068d1b1b3a056400380dd0012367c01e800104fa36a41388da5069609dc6d1800506020b4c8578cd28013000413e8da904e236941a582771b4609fc6dc8007000a004c6cc800d1a3636740ac80dd018a01ec12781c906220ad41268d9b0bf60d2416980792062417a002c001000e031c06280bf001a346c0028da104e209fc13e8277215208646d28db91b52368c6db8d9f1b4e0d2c31e824f056900166ce80010176001c05f800d1a3601ec0028da904e652e46d28db108e2002a002c0010176003a001c00104e636a41378da304ea36e41388da11a063e6a000c00100ea36940068d1b043a00fc6d040018002003403a800701fe00146d78d9d00c236b40098d991a3600246d080030dea1c5481c91df0a8a4de43fd40058026366400683d907ae013a001cd9d001236840098d99001a346c0ac8075000e03fc6d28065000201846d680dd00e600140018dab1f5a1514211946c8013019400380c51a12004c6cc800d1a36056403a8da5000e0374a2a86f50e8e01dc0048da280ef1bf43ab80751b4a019400080611b5a001c06e8f931f3615946dc80cf1b6d00fe03a8da50002003468d803f197101d6032800100c236b405c80131b32001c06e80c7018a02fc0068d1b00f603f48108db11b3a36e41e883cd00ea05646da8daf1b420d946d394a51b5201f42be4065800201846d680b90026366400380dd018e031405f800d1a360b4c0328da100ee0f4c1e68db91b5e0d946ce81590e7a01f685480c880ef004c6cc8007001a346c6d880fd1b3a1fe46d2406585a602e40098d99000e03740068d1b00ca367c03a8db101fa36746d2815928aa1bd438a814680eb01846d6800d1a360f441e98db51b7215c42db4065800e03140308dad007e071c009800d1a36083c2b88db9294e489c4c240618026366400683cf07ba0f6c6d8804f810a36e201fc1c7000e03140068d1b041e00fc6d282291b6e4bd42af92131b5900fe00380c500f603f48108db11b720f3c2b88dac801f340c0098d99000e0374062800d1a36084c80e8d9f0446089c6d28db701fa15946d88d9d22d636b2004c1c30465000600080131b32001c06e800d1a36017c6ce8159032a335c3e986f50012000c8244009800e037400680751a3500060098d99000e03740068d1b00be36a40d080011b4a36740ac80091b420b5474d80651b3d00260008da5001236a4005c00d1a36406c6cf803d000e004c6cc8d9d02b203f46d881a101ba017ca0b8da324e21be477e40018012003468d8001044608740308d9f038e3682000c00701ba003468d805f002636646d481a10002419c39c904b0016368416a807d001e4b62005c009001a346c005803d1b3e071c00380c50419002e00480131b3236a40d0800d1a36017c00380dd00021f4c37a80c5272e01dc6cf4005801a346c01f8004800300246d480131b32001c062808d0002002c6d1804f1b3e072403080050dea40e403e93971b4101f616a81fe80c3001c062800d1a3608741068da0800b001c06e800d1a36001403d806100e5013e00480131b3236a40068d1b0446013c6d082d510f5013ea5e80099b52013c0048da080ef003468d8223000e037403b400980fa002400082d3002636640d0800701ba003468d8d9d02b2498403a407d85a6004c6cc81a1000e0374062800d1a36017c3e990670dea4184041807d00fe36946d580d322ee088c6db8d9f25ea49646d685450ded020e00380dd001a346c02f8db101fa36748b98da480ff004c6cc81a1001a346c00380dd018202fc0028ca300fa36946d382dd05ce01fc6cf803d044624f203fc1c7241901f600681171a35019603287d3208a1bd4001807480cb001c0098d9901ba003468d808d0012368c0a090951f9e36ac37d90a2809f004c0f88dc28027001c06e800d1a36017c002807b1b3a01f43c18013009e528c0b284b31b4e36cc6d082e308ce36a46d6819704fa4e22027c0831b4201fc009807d000e367406e800d1a36017c6d382e31b52) (ReplayFast.packedGroup 6 0x43c21b1c93906b745fc88a4359877616b21aac33306290bce013828683db0bcc7df407380e625fa0f3c1ed03cd0cae1bb8a2900f50ca634184cf0d7d082e346820a864f12244ba431d87fa18ca181c3ed07610a160ad8d24841f083c933828504c504760a6811c85ef2a6c2c98b9885e730446ba42f19f6235fc23f42ef884a47aa175c9df13010ba615c826285cf3e5492342d597ae2f6c24489ac858704a472842b59c963b440a98e8485673fcc7f841d38d06074a042c2c501090abe33c8bc2854f17449b14239805e08e20abc1570ed50a8e12891128543165c76f429fa50e4a5214ec2ad27610a5634b853085270f848f042918ba22142147c06b11a100660168018851717547324287898246ba141c69314c909ee2e88ad684f30224a1f4277884a4cca136c42d26ad096e1f58ffc849b10b4576423b86ca4f4211cc01b15e1055e41b86008043055c6a640198032008211bc4f9281d07260f481eb03924a3a0b4c3e923be116c2b98fcd02d108d602b900881c704c4099805923c9026e0719055013508ce097812d1081084e1488212843f0ddc243939a84374ef43524215899a46c2106c4c90417124c0cf90128413130c1fd42078baa4552064c5d5055a032473242058bc60712101c5e3259a4f72100c4c723ee0d3a0ffd3eb062d07f691586a083ef131c28f41f387e618720f8c4c70a3107be291946083db07b464985e9192d07b62ee85e31921079e64a8c9d0bb6326a0f2ced51d1a05646c141d9842e038c14e41d38a5617a42a8417189ea05c20e8c6770d1a3bb433a41cf8b9a171c147861e838b265c31641bd88fe042c0f140e9950a06a457182bf023e228c45381bd0ec21d6c3a187e70ece071431181cf0b02165c58a8b1703c2148c0fd86871af608aca30855305b60b5c13980e907ba068482141cf901607140de87630f66047c2428a03161a2c5401285d122aa2c3c1bb8444838f084c1488314838b071458d81bd0ec61ecc3b087db023e2c540f092831d82196458b868b0d5212142208493161d07160de87610fb6160458a81e10a860dc45018b0d06ee466c58741bf8666182c7ff41bd83522b8c15f811f05a2078458a411b80b2113408d41a995ee013e17f82c1065a013a0cfc425238e113c02c838500620d8c1ae847908fe06bc0a89351256106762798b6e8337200c3f29460828f0ff458640ff8a42194c94985c8819307a40f585d5213102d687c911a80270fcc14a81b1033a062c0498013031e043405a819b019219e40a38fed033e463c9fa80fe833f1b2c0ce81b1033e062a0a3c0c9033a063c0d886cb0316051c0cfc17720f1051e33c86af0d960a541f984df0622068c89740c9816a066c365819d0316063c086816701260c7c1f985d9099a05dc187937b028e1ad434b80c90cea2f0c20d84591dda147c1fb840d190e00340cf81a918361b0441886ed0c5a160492e93728353047c0d48c0509461ef43d78bf7088606ee1bb8be68367163c61741a9819e1b0441688310f761bb4316858124ba128c601419f823e30b460b819f0b0249745f981a708861eac7ca87b9108a128c63b419f833e069e5978bf2833f2cdc08f8be308861ec43d587db1f2a01ec32986c2832b1b043e692a4816b1b2c0ce8013031e02d40ca8581063e17640cf41958182067436583f3099a19dc884805d032a4d342e9913f08263fec1a940b5899a02d492e805c816b06746c681470d960c7c266806d00d2246448e8a8b090a02d2009c19d031625440bb8173031e4dec34d8013002e01a4036948b0269067e48c8f991239065631a88be828f1b2c1f9911923c631ba009c6cb033a062c0bb83f3031e0c44009911918de478c2e891550cc6069a009c19b12a21b2c0ce818b0d36063c0b982c10126067c35780c9002619d2064c841220e012c31b863901fd004e365819d052a062c049895102ee05cc188818f26f6066c0cf82c10d5e22bc9c080dd0a02116423684250a3e23e407e840d15ea321c2d281a9006a00dc02b80c905c2004c4d140c98a8a0b4c0a381b3037a06fc0648195038a35bc0ad81ba8193032408c8ec4838b06540ac93271c323caa0dfcef31aa63bd47568ef102ca21da0dec1bd216a35447718ee51d56056443b41bd8386026c38382388367026c38287010e721d1c0d990b51cce08e20d9ce691a76080c73a41478366051c6de8dbb1b8233ac6df41b3819204646e94147832a06cc8458146836705640ad8d228353082c90c81d8833f06740c5817712a20fcc0c783110582067c29792b1034f17340d1d4070761067e0ce818b02ee4dec1f9818f062205cc45f83b50cf248641c082690cca096c5688574833b130c263937a83371b2c0d88fc10126062c94384c320f1064e31c86b4832301d429c8feb25b905b619d8f212349052e2af84b882931a4427681458c2a1b320a1cd8b077a36220a0cdc51d29046ea03838682332abc5538aa8822f1774a3241138bf64baa083c6910da104161f083b08207062c0288188820304340be40eb8bf61cb2073cab10b062aba069c177265649240c540cf8b1e3e62064c0c9019e351c10c8ebe819f088c10b8d4481933abc6a1821d1d5502f62e9824504d102ee1fe862c81731f5c3ae92c10a7d02de05b80b9293a02ec283931c81773bac1108d5c8173526c113821b1ad6141c6b340b7816e))) (q (q (ReplayFast.packedGroup 6 0xccc7f98f21014e06fc21e802a814f0a0c58d80c1066608245df835500ce1214344938d08b23ffc33b8283171e0af40ba8b1505960d4414b85d905fe029c24d862f17b22f7c5b887ff083a453a165cc0d155a26cc09488c48507082406083331fe63c84058843c84130304199820917da2fd4141876b17de4fdc5544283818208244588bf517da2fcc2c78499167a1a9440f87d117d62fcc0608bd7081e0ff42d88f8b099a3ed45b7420981820ccc7f9820905063c8427641df8562077a0b6c3331fe64c8c158828302d9077e214852d03bd08261aa8b3d05960d540608333234613342798209072a3062165c355070203041998499091e468c9e18bbf099a0e542d18109060e3e0c9f382cb02ce2d743524395982e301c5ee8bfb07fa10748dd8419073e19fc60a840918250d5645880c081eb12c40be82c9171d034615180f506aa0adc33680d083af07c40eb81f68413292452384571471075e277846082af502c4da407189c601c2060cb9302ae075c5cc84a1144a19dc1048b91172a0dd45ce80c115ed055e25081d717322e845818b91172e236c10f85810b0a2e6c0ab85d10baa00ac50040c18bf6091406088a884134e8c2e88208802f005c1ca4235802e08d2119c0170465080600b8200816b005c05a4565802e21022b1c017118505b600b816c8ac3005c82740af802e02ba2adc017199510f600b843c8a9b005c5e4454b802e35b22a3c017279914c600b929a854b005c152435f802e0d7a296c0172349145600b90f28a1b005c455424d802e0932282c017133913e600b865e89db005c7f744dd802e2f4a26dc01721d5136600b86e089af005c86744b9802e433225bc0171f81118600b90de8853005c7f640db802e036a01ac01700690e4600b842883af12840eb8b99092a42b41c885fb09722e421fac7e328c1075e2508b99144a236c0eb8b95083a2e445d089a3117a122c4d28b9b0f62148c2c283f4804b131c9a991e30049075e00b84c709c6118411b81d689432e4c51284b7172e12841c0840f17222bdc5cf83fd17320ddc54d85911f02167408393c309732e741ba8b94896f12843e78a24896b138c25a44b389d214b2053c591014d12ae1bb89ac8943289425584c7094112ae25584a189422e62251c381081e128a257c143233d12ae5cc926f090a2e845cf84571721123e207838118562f941c9848f181d0cf61bb8a3882eb13cc216938d067a4aec4548689098605d472c910902a216e4a118482895340bc05d44a397ca30ac1c98c0f07fa168c0848f8088af163c22b44a197222e845818465043e2e5a03dc65900f5126e1bb91d30f9620042d8944d0175087e1bb821f0ca61954504853c891f0ff47bf44778916115a238c1e10b0e363a235c6ed217218ba232cb9f0b1e2e82148d3e30f7903068a080c10521116e2c9858515610dd61cf8377083a0dd42c08e79090a42343d887ab0fde1ee42d5944d09410dd61bb839f06ea51348ee445797964f82222c9a5136910263488e7688070914286800c87b31a8c27043cf8ce613821c9cbf515263062110c6750287005c87c41078c161b22073c377172503461a286130d9d030629a9380814f039c55a407196de19843358333020e1b4c4818bc1097e344c25b406d8d2604e44a192b880d7005c3cd91b304820e4a034c60b2595019e2ce8e7880bb050c68e4017802e2202011c7f3105d005e424805d079e125490f92a1002e235c011891f026a49741ec806d00d235d4988867701a20304035806711ea241c09486eb283210240f9913f0696029c646406780ce0f3c02e92a10a8a01c2033c849002e0f3c011891f026a017424a806900ce100c69c8d4080e3235c1e782ff262d01761e7805d099a4c4446b806b00ce008c00b8071088a35cc4408849123e494c48088f5026a07840948d290442388a222c445079e4c440118017110224040f0891f026a23d442481291c4d11161e7805d099a1a9c90f4441a4fa5032211c583254d105e1ab837e814f034406084c722de029c20b86b487e31bb41f7d0dd0c590f3e4408919079e108c0118017060e04d41f843cf914a0fbc1e7915510cd0f3e42488fd091a108c465868111ae4c642e985d5121623cc1e789010b4624447fc83fd03b63cca1f7c4c50cf2108c0358067060e4c441f78d791aad108e34d8422886b13340f8442391ae01ac03482c1065a0bf2110c22100da01ac7108e110af64cd220dc1fb0b161da220bc25f056d10568f1802a881301ac0338409082a34ac10b8d2c882b08641118e34881301ac0338e231a52087471244079c6a34b410c8e24880b0a5c2ca40a78182005c8b79353014d100e0358d391c850fee26091d087eb1f6c03d43f180d2019c697884887df01ac0338bcc83fb163c34081fc87c7148ca0143d989d2487a0c6c2231ad1016602c818c87af174c8df91c487a72adc610858718310f3e2c0807d02110d66264845686770d64316416d82da0cec39643b9868602b2084c3b902124dcc60b43b998564dcc2c88ab686b70d6c37b4211842236021d9c089011e37321cac69b08fe35d43398394874332246398c6327be310a1cad0f51e610e4e21a8433006905066e281411b8e0f0474c4391897e137c28c438f801a0fb48cf438d80a607aa1c5c2971fe90e1e8cf830300190e0e206864c86db1454207436b848a) (ReplayFast.packedGroup 6 0x5e4206840b0682020c17e814f09ae0d420bcc07705ee07f434c849b1fc605e401584d482f321ac2c085d1041a17e4214864a81070a3c36b817901050d0643585812616181406d8337234101de17b81fd0b0201f41a084b105820cb48fd86d71f46128426f846303ee01da250d2bd004e457425044b18b0207f417b834100fa12c42c081fd05ee01f4160832d0bda135650585931509132e06180c709fd12c6160832d005601da250c2c1065a01da24dc32d234101de9f391fb27d601da1c8c679072215321a0c5d10bf2192219fc33f0682036a247c4c90cde08cc228438d84ca0e3413344578cde15ac24142cd84ee0b3221ad22908a1101633e84cf08310c9e359864a85df09dc24882cd870a0bba141c39d050d07fe160832d27da4f9a0fec69d0211005e0a6801683770cb41a741b383fe0bf20a3c3f30879045e08481171636019c0d98283103e1f4408b81bb03fa0b340a38a02864750dc91d414786462c4c0a383271c36142a193c4cd099e46c458843238922070a166ca0306462d34166432383861214166cb0f08ae2c32165c31f01fd051e0a38b128387131c33e82cb0a3e0c7c1fb840506a1045e1668a47064e06cc0dd8067050620743768435059a20547ca88170fd61f5c522867d0bba1e7c5519289022e47a42d593e90c5a0f440e1832301e20eec47892ce864f06ec03381b30506207437681fd091e06cc0dd806705060b341938a42891f1b242ec93e915d23e62193c81d0dda205c3eb85e31d820e2c9f442cd836606ec33e82cd064e132433c86b50ba611ae612852508cb4ee455a446181460e12193c1fd036606ec1668461064e19f4183842508ca2acc0f09239201a0dc408f8ad888cb177496a4461859a132433c81b300ce16648ec8c1d0c2e0c1c7b342cd80ce06cc1418817037607f4166891517e6118424293ef03e20b2c27584e7063e10f2230cbf3034e474a166c06703660a0c40a8f95103a1bb440b81bb03fa0b3459e81fd036606ec0338283102e207437688151f2a0b342d18499060e3d92193d12d064d0b3633e9287098e3f242328351052e4fa42ca85e307ee147c2428461064e2fc416691d288cb3f24943831f27420b2c2428461064e2fc422b8be088c32fbc22b8bde886b2dfc46488cd086a4fa47cc8a5d0c5a09cc0789364837704240dd43278ba6091436488b5064d06ee0d981fd00ce0a0c60b88151f2a2074376867d14822c540dd8c150bba47a4574862e837724142e98245116a06ec60983958d920c9e306860f0a0a266c06d41bb902a3e5440e86ed27ba22cc26683f70f364af41938bfa8367019c60d81b3185a2e0c14188170fae11846118681149606ec5fb84c9072a30b480692392512047c1b88c2908aa19cc1f741bb872a06ec91c44618a464a0c55c43ef8a5e0aba0feca25173211942308b99088e2da43408b9f11b2235457b846b06460c840fe847b173907f6841881d0dda205c3eb85dd0f3e4f6c1f781fc88f7174c8aa44619732111c5b4846108ca05dc3409083102e1fac5cf8af708d60c7c1ec8319073a08c4122918d173911ae84188151f2a3e649d091e90bb22e6c3648b9c88c311948418817172a2e4c20e896106ee2e42223c067174510d62ec85e30bba2dec3648b7c882b1244177439583c22ae21aac4c3027210b442184991286120423d839723bd0c9e2678c06862717742354201a50e08040f842cb886a3a220d9c067183606cc61642838d42420c3408b82841b183497983e922e908267488d8502b23b5a0b6c63d06a1029e199869525764bac18991fa80cf029c0b6806682eb0ccc8d041458f7a3e72058c2070cf2132420a40ad8b1a304a053ca25014e019c1038af680cf029c0588175015a0b4c344867906663ffc24993ad084a019c2ae85550592078a056c0b102ea02b40a241d78926402a0a2ca1505fe05120bac175015a291a0bac0ad02ea29240588a030666075c5218691020e2efc3678a450bb2149418389ef23f64a0c11881df8faa1fa4a3241d78a4619fc9dc89ee82eb02b45204137884a158a068d415183102c651280ad814e19e426480ad0d6a0ccc7f980d1264604dc0588fff00ce05d414481bf03ae00aa09bc0a7015a03445df84c9026e067a068c0a7092603420bad32306663fcc0ba818b036b05bc15240d1815a0ccc7f980a7099219e435a81b50bae03445df818f025a04bc2268447028604dc1998ff316de1b3c33a85b908be1432068c0d1264506d605680a7099219e435a8bbf2646094c304830682eb097c991414586720d3a07ac0f5077a0eec6f540f59eb20f046f6405d80ba34841dd83c11a3d030634984fb028902b605680a70d120832056c0a70d6e2e6446c88d5173e2e844d18465253e2e5c5c8848d0d4a207c3e8881d0dda205c3eb9433017614442d88633279609d40da81b720461c4c0f093db0ef241fc9e440a781820ccc1048fff271a029c0588689015a05d433b81df177206ac27980f483bf0ccc7f9938d03be02c434480ad02ea19dc74384f30995077e27781df06a105d61998ff309da468426a40a7814e2fb45f980c104120ccc55481e10b2226bc9c684cd1ffe17641aa8beb17ae0ff405d8801101202e43e885b102c2143a053c0c104122efc1aa80a7148228b452382ff147e0c9c0ba82bf142905d646289ee814f0d5406082090162)) (q (ReplayFast.packedGroup 6 0x47ea170c5d5055a0a2c09e91a101e60c1c1708335066e358c25c859f0c06102c32645318ba648bc97380bd071e14c40da44d18cf20d021f6cc7f1892080c63341b5848a100c18c92c907da06d220fc4c704a2062c1889398859b51cc8d38404851b0a7415682cd06a20c7c14683371d1212e4266840b25790de62ec92c88677177419d428384620a0a1b9ca6b14e64f3c538435598823f2462143418ba647b2166c69d1cb9020e58f8b1501060b3454281e100ee19f47d0852119010b3658a808300ee420c40b863f150902a634c867905820b32041c2f7150a2c7c1a08083162a420c40b867d06aa2c8c0f080b9247e4ee408f83710cb228141fd8ad9164219cc05443558682020c589869d140602c418385a3081e51047b041dd95962b341018ac08107020c54a9083151e191440b40838682020c5ac8b511656080c59d40838682020c0ee90830c7e205a0eec1791416420c40f87d1102e1eb43ae85450d3a2d245988aeb11722c9445b899909a24ff4094888b134a2cfca06837906e6107c1aa802b03ba1b8c26685a50f8a16c47448a5d064217c21a0c341150919163eb8a87151201ee1bb807a8683191426383410d3a2d640f0830706a6338c6bc8f048c8b0d0450943d386ee0f4a1a0c0830682420c40b8b150c7f1f5c5878b0d06ee07842a1408385ee2a1432280830cf21a741838b150c7e420c40b87d70d3a078483f92891e0a2d6c8f1859a8c7f132431f464596b2078483f8b5e8c7f078483f8a0c869b0c1c1a6463b82ee4ea499084cd0cce4f02041c3810d3a0c1c1a9939301060d4c34e859f1eb604648598d5687731a541dc4639869647e231bcbbb23f518d6262890c88b3146c22c851e8c4f0e7c561462581f209aa075c33301d50676349819c8c43143c02a80bc8c3f035c5a0461d97ee122c4df461b8706036a30cc5571ae90ba604a8091017e032c1744615a3be4bdc2e5461384a60d420efc1df251118467e391588c1f184c30880da8973175425c412382461b72306cc5907fa30ca305c9f713ea27cc10189f087eb161c292933107e9182675d8e7302b2357a302d1450c09181e88683610a71181681386d08c03143c02880bc89a34f2c26886f28bef309c5f2839f180517d63a4862e8bdf278463a86ef18c917ae4e589d30406276a2edc5db02ca056c69f45db9a9605747314349862a52841a444bd9ca63a4c0a98ed88957278c4f385dd13d10cf651d833d148110ce4d784ab13690ebe0bb84c308660ebc25e45c19bee3dd41e08f6c8b5741e424040a5814a09921b7c5ab06dd16fe4a19093062d081634182048753318c8018c72849b02b41d4824c8b730d9c23f45b789ce4af2166c491082a0d8416645198c2e14622c2c58508f914662b68f6687cb147c28c80fd0c8a0f9420945ad9fba078c0188fc48b572ecc01883b68b531a5c7ec81bc8b2b07ec4bd4593905225bc72a458d9a52085c695458581ae40d20f2c56d03c915c66158be507fa303a008c5f9002232121d4c3a901b515b62b8856c8007000c2e4457d8b92172c04b81428af742149088350831b063442c8d5b043a3bea0c6cf2f031a3ba2127c24f24ed15de95492888ae34dd42b845758bba07122b8cc1f185915be3a0822e8adb4eac614419b833602ea195c5830a460caa2b5d20b0aca1532247c48f190115a632c844280f701ec4b041b987fa02ec28885b10c664f2c13a81990371159e04a809104d112e689a84b928fe036a275c525290d13865ce8b6909c213ac4c744e189c2122c2b384eb15f5159e4d184e1091a13ac17b8aff0d021a8440b87d7082a0dc495f8b0089d728944d184e109d62a6c270848d0cf2159c34093bb1779159e9a9811689c313845b684e11352159c2708a328acf138458284e1178e13842b38bcf15420bdc340869f102e1eb43ae87d72506078491f8659281a0dc44d2811f26722eb22b3c4e1178e138417b86810d3e2a8440b875d057e07841688129040e2eb2270c4e105ee2dac54b852503c2129a11cc2391329158e0798081031d138608b84e10d02159c51744e185ee1a0434f88170fae158c2b484e1040e2eaa2b4c6810acf14949dc8a9a8ac72c0443192888ab729643164555a00631c2270c2f70d021a7c40b87ad134e10dc517812920062ed422bc94f098610b40bb84e12822501c0c443418d2e10942488340836f06dc81143d380ce2fda08bc69d022d087e334845680d737240354203890e087a041c08307a5037e34182028073037c01c4239806208e21d9c06718350d9604583b282d30d940b441d984e207621afd1c906bd034e26180d28a6302442ad452d8b224b32136c66f04d9136614f84d88407164410140ed81da4bb2002c1990009143e2e98cc48a1b3fcc58344ef9fe614c2275cb930916268a22dc031072e116a25dc4c715ce45ba060c333018210f2013c0270975135e790852d0e59135620e92808963319424589e082f332840bc44a18062116e21781e2881b2e2c2438b8883630d440d6c1b1035a1202141cb4b2382133414141378cf204da1a0d28d059a0e5c0de42f786821a7408480770d3a0c1c09e82f686832a142c98b14851f035406182b6841b06c427f41fd9fd62c2a0bcc9d7090e273203bc077010505c62128482815b10b40b8408388b602b4557407785ee1a640fe858100ee0b0419693e723f6) (q (ReplayFast.packedGroup 6 0x311c3408485091e2e1200ac0b1002a227444d8acd15b62b7c069848d1315034e1fe86a52706207440f86ed0fa206e405d85b10a2217842ef8199036d005626481e1002a149494484a71f421f7c24286570eca0b4408f91c6802b02c40f0907f190632644b2896707fa403454f89e50d4a129c9c18121024e207432985270a520a643768419002a02ec3bc93c881332b546228c7d191625744ad80b1191e0ff44f0848d0d4a4e0c40b881d103e0a6414d87990dda1f4405d82010b62177c63a839f07864654288819900861cd2041c07300c20124007808303ba078404c8c3f186a312c2438f9e8133078404c85252512129c7d087d50d021fa4206898923f608c42d985eb091a2cd204ccc83040631a2041c00f00c201cc024808315aa31144ad895d191631f463284870d4a205c40e881f0f5a1bb43e88099191e02ec18e85b10a2206e42f085df053606649fe84748133257c2ea829d051648bc120823d014627849fe8c75049a1452039c0610092003c4fe8a7503c229bc53e8525094e12344c140618106034c039800f1572034c0308049001e020c34e81e105c202646268c35201a04a44e54099898e02646348c6b0a4a4a248068fa10faa047c32a87b92656062453d8c5281330ddc03d821b0a86205c24287df0d4207dc3b2865707ee0b441e4811f013245ba069c061001e020c06989fd098a19e474381e114fe4d2c80640d380c2003c52d8a6708ee260a030c00f010629d403080738cf2131c74381c280c3003c041804914ea322c030807323f60a345c6825f0d0245bc93c811f02ee17ba039cc4518ca018434e841f01a64f9c63a816709620a449ef40618d3a0b32024c08304a2003c024806101060dcc52d8a67040629ba030c08309a20124007806100e6327c53393d3201901ce04192e7055a01840078a7e8093003c041825114e9003e07a8049001e420c40b87d7010609440398179042a156c0f0928917c10856841881d0dda205c3f5867d042a149455193b906762ad210ad083103e1f446128c0b07fa080454f840517fd080693d91b1099a48d42d8848523c905e684188151f2a05e461e8c43188217745a59473099a46c461c4179a106207c3e8881d0dda05e460b93cf180d05e66448c7913ba0ff424684050b62085463840738092020c007825101ea420c40b87d702f20804841881d0dda205c3eb867d00f601cc1399083102e1f5c03d8073102a3e5440e86ed0cfa2b1c4e883ed126e24d430681e12772123418e85e7017610642a180b90a4e14a413a829b09a60dec090903684e714949e7842682f3094484188151f2a205c3d6867d02f209cc62189c5188230c45a5940b134a13343188c3884e7420c40a8f95103a1bb440b87eb0f5a19f41678313068247a42ee9443279e2d2c8d6862d04e625344eb81a507f20ffca059314868331ec9e2845718e50c4e63c89dd08ae0d02167cc5518c64f3c63042518ba64b9c05e922f0122028c0da8505071e19c40a18173238903d6024800f010603d40e1c335022d03d6024800f2106205c3eb808300c2070c07a82018ab6078494480b9138e04a461940f58d3a003c16682970106131c030823903860124841881d0dda205c03d820104a6097c8fd916f09760c1c08f940715ea02e41db81e101ea18cc564420180c20a34128916f023e02e40f08ac706262b220e1c0490106003c03084c72106207437688170f5a1a741aa8239059a0a5c0e191fb051a0c1c12f820122de12ec242811f280e2bd41d483b701ea18ca0e1d083102e1eec3d6869d083e09449f3916f02ce047c1d081c31f9212142aa8c60859b0d447ae8352851b131c35a82690cce0c6c18a817f06960b3c6714061a50e244c33386630a6101260248083053a08c400785d5051a0ab484188151f2a205c3eb867d0d3a18ec05892e70972143c21f82cd091a018221fcc3b087e2aea287d083102a3e5440b87eb0cfa01ec2878525231a4ee4313450f98a2274424682cc89731f5c039807b1386502c61b407398b210fc5624049801e020c2ea828d055a420c40a8f950c7602c4973817900920b3461c9083102a3e541668c4f0cfa01cca058bfa868331c49fe8c6080e727544ee93c51399012633e8c5518da502c4eb400f897201cc84188170fae020c024800f06e6184c1a08a5527b6156a1a0d083103a1bb41a09083102e1f5c0f093db0a8602e44be8a6d06e2047c24683fd07f610145344373848a143c31086010036007c1fd83870ce250748e24049897201cc841881d0dda020c34e89f714a229cc0248372868327d49e789f8801f420c40e86ed102e1f5c30581e1251241fc2a1834106ee295c52a800f14a50d065308a6314be003e122800e80e712e484188170fae020c039867906822904322855b03c24a2452a455ba10620547ca881d0dda19f455f8abd1112221c8f494430f3e17742ad4645a106207437688170fd619f4309864526d227e2322c7d70c7f4f6c52246138cfa27ec9dd8a7880e712e4841881d0dda205c3eb80830d3a290430989f103c24a2405c80730092421a309c08309722904841881d0dda205c3eb869d00f6298c4f9804927b62982024d2e7048a522428780bd060e00740249085001e166c6ab407b8fae01ea301ca6113f20ddc0f0923e8973020c34e813d09360c1a19bc31124f10cd68aa832d0c26) (ReplayFast.packedGroup 6 0x43c6128aef030606d2087c067185a043c5bf8a47063e048c18c81771802059c60b8be30a4a051420e81ca828b1fcc0a24123982e019c616810f16fe291c5f1831f156a078415f868504620914612812303972fcc0e0c4c90415048e29292310faa1fa4373918d083a0e741ec8c00821f013c5cf4045821e305c0338c2d1636174c03b867d0d4220547ca8465008a4d12087c067185a19f42358c1681f348f461040158582005205ac5d1048a0ab414e836b071a4e440dc8053039a072c05a838f261d026e0dc8386802314bc008407385ee4e72025d3eb0856473a01bd3eb2605001600280371eae05840408e4a806f020400292f91ea21c6407d8f5501e637a415a846706c63d4a002d07501e603e4002907325f2048c0e090b301023f7c01b809b1e12376477c804b011218ac17284631dc23c34031827100e5026e29d8f471ed237c408782250c560b9404d82711e6d070609182ff1731048e9f28300821f3a3c0a98e4c800b03e42c09493000903e6002854501e6043c35383a101021c641c180f905ca048c0e0816106fa37d40628f0a8383000472380c51c51048e79c81611c71043e002854501e637dc78790b31e96031479d8123021e3dc404084670979048e7bc837f02b60b94749410f81e637dc83992f91eea0d6c7b640c58382076410b9484800b0014859907501e602041a882cd0d6609ac57b404188fe120421684ca800b010424a804101e641cc97c851f097e0e8404087191fbe0e0c063801f05ca0ec44f78a43147200142c94041a7ca0102025ce2902a639b2020c3010d1e010402590a5282604c4062802f021e5262020c3a9060228c44f680f307060b9483992f9000a39447278509147d00160b08df51e72018c0fc81f5008202240b08f731ed60f0488a87050e0200147bb84730f023dac7b7841706ae048a1d4c301146227b407986a720e64be404083a91ca637dc7ba85c1097a022404e82e50e023cec03181f9000a118c7bd43a98b0e28ba1d1c7191fbe030c00d815087431c647ef80810186006c0a883838706054c0ad8e50870738340b08e9086ff3de40b2816102b6361c72990511d250df63538f4902c23b1a008c59700210dee07884e086ab078454243498ba2192a1a1d1c50ce200321a0c5870a46154a142c28508420e8a19dd10d241d0a161e683bb104d00866998979050a00840b08d36850b25e41428d2681cb0cec73f8e811b82039473e433b82b60cea104c5db04110cee7668dd11d9203947654321a5be50d218ec59512e50c4e03383b307a62f9a173d2df07610b8607986250e310b3e062913a859b03cc0c742cb87e6439a162c0771f310a66217913309060fac27f4291a4ce35c418a428d87fa2f7208ec2c5023909d628591f127b909ce1d984cf17f509562ee81de802b17a400a920103bd09362c18805248d09062c191f50bc641748f987d50fae09f47ca880127ba18b431784d321b90166264812f00b22b6211fc38508a5086e29a81ec814b0754052421585820d0c8ce420381fa036c20582b684034fec20b411d886204720f7c667117d07761969394828f199c199837d16de051c36741c3837208d20dac1b506d506e601993b6836f22d428240f181e2045a092c94302a20b2418b410784c24612082d09726b20622078c69d1cba033e0f4800e8177091474385ff0cce0d2203dc23d01b501262ec86c8808b09141654015a3ea0b9c3ea400b85ee01ec00a812703b6012450b868120fe294c3508fa1102e149c294923f140a295c52781b7024e076c34086a1102e1d7415f886d05a2011440a8f95103a1bb437893b50ba61b2408382450bb2296c07f8a5d0c5a179c26983210802002c81b877d024a0dfa024c015024e076c05d868120fe294c02481048177005450b407b85ee00545138015036e02ec00a807b142e1a0415f812703b61bc49da852f1f421a842938529102e20744368a0514ae02e491f86ed09a2467c0838045149a176452d8125019e2974507862d0db6069419083d101e21c2a05dc0bb002a06de50b8681020b049c0ed8fa10a4a295205dc1270ba201ec642827b0bf207a412a82ad153a08fc06483830ac2007c08291a1097e4f5c2728311111d01ee00a812703b641fc52940498bf21b240f4401585ee077409381db002a138451b907f1462041c500401583ba012409381db00f602ec340907f03721a847d0881d0a4a1bb453e8a7714da1a44199876b0d9e005453c40bb824e076c5118a1b20fe28744ff86910666041c3b586cf143e28842ec84a9251101ee09381db00f61a040e181b7024d01ee94f8a228093049c0ed804909c201ec0f7820080f71a043508fa1102e14943014049824e076c03d80bb146e41fc0248a3080f7049c0ed82010d0241fc350881700f6297c503810714cd080650c8203143502ee0f7868120fe0804350881700f602ec52f420194ce0ddc91b41ef9162288a0eec67d024e076c0dc82f703873e842928a448373049c0ed907f1406290c03f8116836f13440f441798bf642b2093c00f144904861bb844281eb019c5f340d38a5e153205fc31f259102ee1998408814f161c0f74099805a0932041c0bf087901ce077905a80c3029c9f3400f80ce003a024c4e900d100562ec80ba801f0bdc007804900c201cc0418099002a2b044978c4b03c2149483f93b9094e))))) (q (q (q (ReplayFast.packedGroup 6 0x3442ea915517da4c840ab8bfb09aa2f720abc8bf044a301a03ec2ad0baa091403e82c7071901f603f869d233a167c03e40d1973208e45bc80d1009e3062068c0d117da0ecc33e81d702ae2fea0ebc23916f22e644c48a4081a308e45bc8b990766011406881d7183219f403b86a1102e20543f58f95009647ec1418c1481a32fec06884cd04722de45cc81d7183208e45bc8b990766011403b8a5d0bba09c2068c23916f20ecc022824918321a6c1398c0701a20a342024273884a4a34248827703e23f6c23e427180963052124c23916f2013c5cc42398472133416981171832290411285a7180d08e652082d3022e30641248c070472131c10542398492301c1698239063e2e6408b8c19049719dc2638351092a0f9211ccbed0492301c2638b9907664014416875d0f76092c08f940d03b62c541288c1517ba135411c8bfa84974cac0c485af17f509261698117183201141468249047a07045f6424987661a1402290a10a160c7c3e48b151f2a509435d8379182908f624489b4844b13344a78272833314ac9424169863e0d320a4c2dd02d104fe09f819881574c841ec8177260202ac18c4071865a06ca036c59103c2150c94882d080d3138c036806900e208940a4823d00e228d211ec4bf09650526036814909c601a425a406d89c650ac27184bf00d908a630784ae844f26c44dc839f13590896a1584e083670b040d9420186620d42076c21d01d9074e5d2934703a50776231916283b30f3c18d40ef8bba03ba087c10f04cd040e0c58103007f03dc01f41cf847a0cbc18c417f809603c2028c051021a05fc09841cb9c5e391410c8d34838741d417041978986065a04ecc5718be24c44998c5b0bc6160c0e18c5d01e241fc16293f1265a283c04e81a5103a09c410b83f083872b140f08c57084647cc17f8f45170d06d65568489155100a601481b51b2e088c79441b5845208946b040299e9e35dc1138f00802f00a40178016834f3e1470183bf1f1100fe01f90c081db208c0768750808724e402183c10401068e41081c28333185c7b3419782ee0f5a0a2c0771d11044e35c8f24820f4dec12d85ca80fb0ccc156807d26160f9c2828c6f01ee0daa001c5d3233a0914338800281df47a441886ed274a519c2fa857481c315043d9856881a7041c0f440cf945a28ea057c56d0d75027633f83e321fd024625b809100250216025802a80c702bc1f9851a809752240f4800f010a012c8fd824927ce0cb42e880630b860b0408980e1013a1714a4481e90c46092c02781cb01a6033c958813305d638ca069cce50d6a12b49f58d7f1f62473a067c5a505a6034c06740e1a0523bfc84d84290c35034e14083df25ca1ae479640cf850216941698ced0d6a12b49f58e7103420c943bb8779019e0f747d88f16819f0a0416085f10a8a0a4499d404b813a018c9f380d707d20fac1d6804a813b47ec03185c3291202140f4862304960b0481493e7065a013c2d282d302de13b41e583e907d60f8400792bd0396034c04e8f271e3e033c75e40d39d623c3478480cf8a0e2d3a04ec281013a1fdc3b9832525ca065c75c409d850217cc2f886b90a8a3c5c148854f1dd5018e04282c120524f9c19681a702de018c2fe84ec80c747ec12582c1010a09ec148832d034e17449f3948903d2013c2d282d30b8e198c33486b505fa003c0c1818109b2072c1e58351013a3bbc78d8f111bc23af4031827d011e033a04ec3cb01a602747708dd91d623c1c031827f01c203bc786819924a21c04919409d8c460a0404e832525ca065c75c80ef8a2610e204ec28107961dbc3bb87750e061de42f985f10d7203bc7728dd71dd63aac04e8513077a3b9a077c2810796018c2a785491e2a023c0778eb908e63ad2077c1970e2203bc0708ddd1bbe49046ed40d39c5238ac71180011c2a0a040478063019f065c0709170810b0214a4480ce810b0514a44804f010a16242cd81e9039633ba042d1fb04960b040a28291034652249f3832d009e1a6c04282fd029e06d49f580d30b76162433a92b102d611b40f881ce81a7034c35a41b5a3f60b040698ff70b761ad20d1c69b03b90516a4480cf009e042419693e7291205140d181b50a5e1a648fd824b058240a402781d927d605f4080842b05fa006c018867507221abc17591750abe32f20ecc32d27ce5224297869901a647ec12482c1009e05cc0ec835105460adc07e916f0c6a2bd422c83930b46344433a41d9809e06d429782c129124ac40e741a3a3f60924a44832d03460adc1a841cf860a072c5ab8b39165251645a241cb911a2d5a0d1d1fb0b7a06d406980c7018647ec9f3832d0d6a19e40d1817d00620ec20d1c0c706a20a8c0d1818e836b26240d3d489034d034ea4480d31312069e02781e9024e2842069c0d329121acc35888bf22aa013c0f4800f0945034e19693e72912051435886b3058240a4030817d0856006c01880d3010a19a40d38bd10762073a0d3c32d06a105161478350821f0c440c54045821e30ac0228116821f26ec0a28c0d021e305c0338c2d173e291c0278b7f03822fcc0d3943911161eac7ca923b200a50146004145948e2e7c263804f16fe05145778b1a828b305c61284c700ce30b434282bf041649744068bf3034e1604600841d09d5048e282817715c9043e58d8b9f063e245452381230632) (ReplayFast.packedGroup 6 0x7640f141fd8a5e1a34354900b0cee47642e984c303b212841c341d98a5e15747d885c682071a340e086770a5e0444a289219017a03a201fc28f0401004e26381f103ee139c884824b007e104c081940701ee0c2418880130b9d027e2b186b3038500fe27384c703ee44248b78413013e00fa0d8c431201611bc0a8828f036107461a5818f030e0c4494741a184d60cdc13141759c82000471e83631c7505b6a2585ac824b07ec15f86870a46078494187d50fbe1d9c3f087450eca0b5c16d8551068208ac116940d03420a042f2829b02aa0842075c6b302da1a3435486ad201619dc0ba82ab01d64d848a8839b23be193406b85c7069604940f640eb8cee1acc0ba82ab098e03ac14f84c302da1a3435681d1005e006c0b984312636136c2a38479069652547d4864c83a3131c26186b30d1a1aa480581e30cde07442e3863d036205442d541d18d1a078c339866f03a2096c30f4175853e131c261816d0d1a1aa48058677055a05d405a81c9036207640a88481008241e45b08a9c83b300bc00d8feb0a8d07269b09151153905b634686a9201619dc21784a103720da41b381c70d6605b415582ad053a0c341a8416da3be19dc2e3900702d9071e33b91e3199a19040fb802a8217042c0f68110809b09ac02681c8834f1a34961416b9f2645840e34141880e1634111821d1c4501760a0815d00b9058e06685650595056621281bc81cb03947678e8302a6392207eceb71a86058c70a40fb8676472a076d2f90102472a06ecaf90d4e358a02fc6b30b69010e0bb81d8801310dc20a8f8500e600247c6804307823e1c5f28bdb0a0e12347c8845f1f1d0026104842500e60b3c2078fe3001203ec6cb80dd221e2d842b08f89050e17dc1bd805f239e3d9c172857881bb3e1421280dd01fa03dc1938e031db61154227808902b23a7c7b3846308ce40d484b8f911f0e0b947be83db22563d04830924e8013103c10480ed081e17442d28fe3059e3e142128411221e2d842b083cb1f0e3e447c482870b8e44ac1ab86690f0a120c3c783a5074e069c24f8ea927d6002456c40ed81fa0d2202fcfe3059e3e1410484251a32188c03980fb1b2e017c0b580fd01ee0c9c7a78e031db61154227808902b23a7c7b3846908ce40d417182df05ca0c847c38f7d1e823e241ea80ec82d701f47f182cf0412109468c8411221e2d842b083cb1f0e3e24143912b0bee1e2c1bd902b05a607f495691cf1ece12140b582e305ca14847be8f410cf6129a07dc0fb20ae525c2b083fb15b23e2409385f68413126459e8f8e840b131c93741b580ee1a82055d28903b6049a039c991134601cc4dc80ab02fe26f2055c9a300e626e405580450ba2213405a9108815702ac4de8073137205fc4d140ab934602ac02789a0815702ac03389be81572644002868513460afc33b80731372174c4ba825122aa4c8403e81db037226bc21989b10b220e1c2a1841d0a4240b2039c9a300e606d402280050cee019c03e89bf0a4a16449ed81e10bba1f543ef85771f2a1d9402789a1057e1a14a0694250d7a1b9c08f849d063e25d405589b0836b01cc0da85d91322019c4df85e9136e165c98589a2836b268c4c885d500e619dc0da89b3117e25d20dac067137e264415685d500fa01cc00286770b4a013c4d083f5136e165c3758485275a26bc4ba9321086626c41138e0a80e726f4033807d137e1494039819b83c20012075c0eb0055005e00d8016827714bc10d40c1a052030209cc42f0b7104662c5819a8107030c0414105865a47ec9f3804b066a0d445dd824702de080c31a40059536001402781d6800b2a1454d8a99000a019c55c4005800a075c4c282bf063e27bc442868500fa070408c8aa9025202b45558f23020a1ed42928765156650340ed8250815b02b44a784f10879041620e92971e4500164c2800503ae013c54d4005820a2ab44f781d715320014102938d157204e40da8aa8827304145568a99057e075c34689ef0992124c212847d0276250c16c81390449081600281d70d1a27bc1028aa90992124c2128451212611f2102c0051532041455689ef15360ccc55c81b5838a253c5554005820a00140da8a9b066627bc442820d0986048c54241b59532041455689ef03ae13c427d8aab157248ec41687ad27fa07045544005899a2a640828aad03ae00142498aa9040a06d4a2f84f115722aac80291ef27f908160828aad13de02b427e8aab1572071645693fc836b2a6c442843d1509001608289ef03ae071497c8081000a0d640da8ed6838b082408281d70d1a27bc2368473037a011c55481b5058504164f781d7098e4a8424a8a9b03e207dc17f84e70ac62614082820915e6250c081410593de075c3e78ab925422a6c17f8a990d0a12540fb83f7098e07c426f84e724ba16043468677020a2bcc3208103008a071418882050aea17645588ab30a5e0bc42e74225899e2aaa0ebca9b00fa2adc00781db01e2019c03b8ab90cfa3e8402585251565055e5a3832681a301dc841407d962a2e6403e8c191482034448285d5221202d460a867727464554579815717f62fb460387bd083a08f43d7844480fb03445cc82ad0baa24141d9807d182a0bdc84188170f7629048aa8bed02ae199c0eb84cd044a301c1a892bd065e0cc427c41d7902a3e541d9900f16ca0c7c2f68bfa82af)) (q (ReplayFast.packedGroup 6 0x112c0f640d3814a1a6c2128679089611fa05cc2c1014a1a6c33c844b02710296160869b0cf202948aa80b9002e034c0dd80c280eb103c03a40d385824ac40a6801b0d36109433c82e5204e06cc18a84c123ca07740ea846725be50a49ad8578817302e4097814d0ace005c16084250cf215ac2cf40b9829e005c05c810101934f9c061c127146902e68f28463002e006c17985a2802f005ca3480b905821a6c33c80a586c20e2200bc0b909260b0400d869b084a19e435984c90982404c35492b106c2005c29c8611003a029200bc69b1f96156430c8017204e06ca05cc4930582006c34d919b2396479480986a9256206442ac8619212e06ca056c5890b32146203ac109007d01762e483030b99011e6978072807f15c47b0401b8582174c34d842525620fbc29b853500ba4a340239029238a085412293452942185400d8035007e4efa00dc01b00b62ea456c817c808f011c02e842500ea2b641b940758cf211248ec404780ba109402391d500ea4fac8e2407582764ac2037c00f055a42cc2b8840f1e3a364479e8219000901b601a90910261017634d92b10a6a174c212867920524714122810d00a208d4134403f8ba6109433c9029238a0914083817702f60fec110805b06e500be28283168043130c056894f09e2048a009c00500fa402c010868b0d521bac0098677005e00fc02e80cf002619dc80580210d161bac354802f007e017409981e100da1c647ef90750186006c7168e1502a201d4039406d80260084017867720161a2c37586a9007e0174099845b03c234a4892833d1a6101760f0858101da017408f8159100e02e42ae85570e8204441178131052e09dc207810280bb109422d858123964a3411f8371271e103c02d854303c635643ef855d0e8a3584314822e807f1bac022402f8dd6011403781e120161a2c22d86a90b0219dc039802f007e10948e580fb271e0dc40f183991f9a0af4036815f01f900fe80580cf03c20cf42a1806d0fba197415f87b308862dca017c1e108b6047c0998159084a0e642ab8fcd02220af409880e305a210d43b086b30fb6076431f402180261a34354802f023e008401f805d00b607a4064859c80bb472c0674021804200fe08f900b007e033c8e59183018601740a8403f8d1a047c01f4021823e034c85980e101ca00844b840e581c21ab4069834b0d1a1aa4805894306320c5c3398671022a0b1c0f191df01ee44fc92240e18d1a1aa4145859c81a71a3408f80d3007f00fc06740d38d5a039408f80cf00bb10c4018801b047d00fe2129015239500be356900b02d6004c02e803f20161ab4346812b01a6128435480e106963fcc075859d0c8e0ac426b810b005e006c286931a8217078c085842d063a00840d781cb0a3a28f2085c15100420c72075c68d0d5207a4156859c81c3402c346812b01a6050407580e1090103ae346900b0256402c9c8914503f90386346900b0d5a038421880e5a04e0d42070d39103c5034e85992f901e61c647ef907520e6030c00d815100e6039410b8e151c5a01d60ad8e06807f1a34009900b00ea03ac01f407580ea04cc1cd8c11084a161201fc68d01a6402c35686a9007e038401881c90b39038635690272342167201fc0f701c2250c8ef810b02a2409c06a80d707360da41a882b3007e44fc921410b805e00c47af81410696143207bc0c3018e43dc0a840e18036007c5db815081a70084009805d20160c7202ec68d002619dc07080d306ba0174085945a80bb4be402e40d3a5f21a3480580d280bb34ac721805d00e5038634680132016038407b80d380e6034c095c159026503de079808120e605d2070c0e101d71c647ef80c7025503868ef807301c245441cd8c1101ae03ac099903527b103ae71d8d2b1c86390471f8e4502ba140c70482851286127c70940e180ea034e6958e4300bb059470b404183c20ddc16887610ec61f6c070401380261a3435486eb01d6071a009c1a70082004c00d8031005e424434686770d524c6c2ab85468027004c02e80d30056017402086ad0382027c07b945103f903de1a581d124320682069c6ad0696070433b84c703e207dc27380d328a6104c188910901ee098c2eb405d837e402c12593e50082004c34681c1070206140a584c302da01720a5c18520161a340e0801300824f941a8824b0296424488485d704be063c09a801d0af606340de848100ce06ac136418d852e1a3435485810732157415281ab036106160e0804127ca48640fe414b87021a34a2984c302da06fc02e9219041101762078073004239bc0c2805c80831a3435481c10b021ab4805867712860634106835100820a5c0d191450296406c0df81b0841b010481341a38d5a402c4a1818d0d1a1aa400981c10b0219dc14b834b008205448a2860523fa15fc23781bf0362068c104d147030d06fe0f0807c836301cc0d8807d037e05840b280b90add06fe1c08eb11d7a3acc75c86b9062506c61c08a8306263c4a0c6c68d0d521ab480586770cde19c42ab85590b52078c0c3939101e601cc03e81e101fa06341a58316831b06340b08140820735846ac86291aa9017602e82d48083045487140138d1a1aa40e0852f0026040c0d881fd01e61c642b193010d6607640df804083fb008403941b18d1a1aa429781fd201619dc4a181b1031219d435984c3022a) (q (ReplayFast.packedGroup 6 0xfc49191ff124d00c64718045032e2374474803111dd00fe045808f0112465401887971c3e251201ec183006719dc1e286b4804f009c0198035004e00cc01e8013090a19dc1e293d7107604a48db8870807b009c0198013092e21ba01ac3c515e500ce43c8027010e00cc460803512c6244c331838f006f174c12281b6806b2304019831f004e131c047808d06660cc4196832f12da234c34293a712d23a1c2ea82ad0cce043c27c80a1257a02443264033804e0234019896d118246844b4889912b216440f0803504aa258a01ac9130cce4672019c027098e021c1e288c12356051c45f4027804e00cc01a885f004e00cc01a8949007a00dc49d403d825212248db40378066009c01a8879002e230201ac8fb006a004c24988f6806b023c045918b0f7a1ebc9fe884a8067009c4a98941002612142498beb10aa04a48db4027804e19dc1e2932110d1009e019896310f2130c4a9819d0116023c0158177039e2b9401a89691d0e009c3338cd11dfe0fac2a5403592da00c4495403390f2021c1d781771182091412891c504f2014c26e4031811e022404691bd232900be47088ef00d2238a00fd275003d00b6005837b005a19e426491d901e22bda016c0f117220dec07880e725a2045c57b807f1735007e04a809701960334a474017803e13240c48207084a00c497d812d0382007c02c84c900ce00240198ae506be00b426d801721260cc49439139205100b621292fb06e204b4016835d03c619b434b85bf005e120427380348067006400b835d03c619b418b81ad23cd00c610384c90cf247640968425003e0164018886b002d00c60e08491006215c4207844d0992007c2128059025a019c0048033006e185c2d081e70b123e3201bc02d0d2e15941cb836e80672e8457281cf013100c6004837a803f132410580310126007c097812d0aca019c00482af012604bc09685650d2e250c0bb816f09ba116c1cb8491089a0a62018c01f010200c423d82070012250c033861703ca01ca018c009060d007e94680b1084a2b64019835d003e00c494680091286019c33c80370d2e05c40d5817709fe03649748162806f4a34264842515b20dc4a34800900ce00d603e8045022e30bc07c8571007a3082019c42515b20e140048033006a1094264946901462e9c1318311069900d62128ad9099251a49468009055a0e14886805102122e9c842806e8067002423d84c928d213845d0401b8066174c29b801a8053174c0f581cd0037090c02e4017806a1374a3c40098cf2109434d801b0582002400b81b90c21005e00481db002e0b0434d8425256200a401b805b00ae2ea48e58ad900e212142908a3500ee129c5174037884a19e434d9111001100a621282c10cf2482c004935f084a1a6c00d8009058219e49588559005213242608807098a02cc05c90750a42076c00b91cb090a00dc985810900fa129c05281fe806f132400b830b2396130400490750d3600fc0b882ed006d00fe2318046805319e434d8009084a3f1c5d381ea8013005c160801b084a19e4004928d005200fc036805515b211541fd86b32562049c056813d00e902b634d8127038601c4052c69b0ae602cc172930b25d604242b880a480ab01b401f802900124a3400b82c100361a6c212867925f2015400792b10ae602cc98592eb021215c4052840f05ca3d82052c21f08fe0db472f8d911d3a3e340aa84aa80ab00a401f806d0a8a005c004928d052a003c1c280550516103c084857100de3cf478e8f4d018a3802036c03f002e0b04004928d084a01b435985d525621154228840f0a420dc4242830b02123d842b886a5102e1f5c29e807c80db005c8ab84c9018500fe00b8e3700520b0421286792416002400b803f04d2099402880c308c22b62028c2ad0b4500fe2b3802905824ac42ac8425002e002401f813700a20cb418880590185014634d82f5061646842d1403f8d36053408e831105f900a600b859f00124a3400b801b084a00a402884550baa019c01f82ad02ad0146160801b0d3619e430392b0807f2b64061402980124a3400b82c100361a6c21286790b12103c958860700ce15b456c86171f1a049c2b84009802e0b0400d869b084a19e405285d525620024808803f0b3214e400f85d50102083c5aa8067057615b40148004807f002416080a52562175400b84250cf2482c2ac82ef0212103c03e8005007e003c2b881e11e3900fe05285d5084a0b0433c920b05de103c00b800902124ac42ac82e904660c2c093803e8013014405285d5002e0b0400d84250cf2002490582ef081e019c0368579244242940028d6305120ae40f9800f016e303a036c0a5002e38da004c067014a005c2ea8599001202046b180048013006c052869b002e1754359825f015a185c2c48599033e0c2c08d800f03ce0022028c679084a1a6c00d82c1014a4ac405c806d04b2014418d40b986ce40442b9853880db109434d801b0582005c05292b10d6619e41b38389089e119c05c82f905fa01b429981d50736098c06c80c70c724d52004cedb0012380a036c32d00da04b406140b98cf20d9c00e812f0a72049c2b982fd065a28d2052c0170582006c34d84250cf2029405c801d003e320429c80d30ae60be417e832d061502e605c80e10ace00d4096810d002e0322070c0a505824ac405c86790a66) (ReplayFast.packedGroup 6 0x84353801d00ce169433b8073004e00ae1a590b303263c3c3048f2908c6044a013c3510426358ca4f90190e310086782864306a500760338b1e803312540094017802e00140008013090a019c03e892103c2292c58f80f5004200bca2c849317ed005e03e85dd0012001400b81e103be15dc118839d16e20e7c5ba80431429005e0028685002e0c7c0f09466802f00142ee93db0fae200443a862e801f003c2d286230d6e151430b85dd0002037c2ce81a5027e05ac7a081fb03ea07e40f0832505f6077a007c6830bba03bc29692468013013c000c001001e00242e885d3022e012c57b4009800200740168009102a3e5440b87d70056009c35b8017001e000400c824500fa00b49a28035063e02f407f81db00ee14fa016c02d000100d605080a3268a0b0419f91c5071e05cc0a1402b8002003c0bf8af6804f111c00ec00f02fe000200bc001001e05fc512400f802e003c5228001002e003c03e837b0012205c3eb82f70155005e000807d06f6002440b87d700ce0bdc614803b2511003e03e8001001e149433e93b903ad003e000867d06f62e7458c898917fe005c5f8940b00e500065d08a49003a00040158c2700ce30bc6078047008a2f945998027180500060338c2f00fa011c022801d181e246c48b804b17022c7412282510ba622d40ed800f184200d40004027807e253a00ec01d1702009c1998c2f0d0a0c7c023804512362c74002807d0212106c0f094671842309c01b852f071d009e1a78307003b131c0138047008a246c160804b23f60cb49f388bb184e0d440b98105185e1774151818f026a007431b803d00a2094c03181091a3222fa023c91b008e2e8419693e7149205bc026835105520ab421482030b6d01365d08047065a29248d08084808f2c742ea804717ea4554524404780ce30bc0238c03009a303c2678005163a2e841568b81057e1a1403e841d08e2308403f8c270a4a05a4935404d80fa00140f08b81057e2c742ea8067185e1a140238c0328c62fd420e8471184201fc6138be50a4a107470e4047963a2e842ea803f2752292201fc4df09e213cc27a8a4902ee130c0e78ae50a9500f618a808300f500ee0f081d6805b00b403e40358b060492014c52f04f632142fc86770dd61aac15093d50292505a004c077036a19fc8418035001200a494f8b5f006a02a4014c035001201dc841802916a200a401a800900ee1a94841848d133d00a601d8035001219e4014403b806a002457b403580ee1a9401a8afd117601dc84180350d4a00ec24589aa807701dc8418bb1006b00d40da867f00ee1a94841869d1612019419c8f21060a0b04060403580ee420c03c861d0d4900060008240804b0094015403386ee0784020865b0cba15049fc8120806303cc026402f80ce3012014c8bb010a0182013c33102de08040c4818b24920c62007c2450729002e3ad8f950645001e2c389768003001c000800b01e2012c8fd832d049e0d42005c00f0001001e45088650016009c4758001011e02340148817102a1fac7ca802f11de47044749345063e0b149d08006805f00a440b87eb00160854474919711cd00a6000800b00ee1a94068848511de081400488e3090e237a005c8a111ce0004463868109c2009c475808b011e002c2c786a1102e1eec0cb88e12316005c46f40278002009c01484e1114200bc0bc88ee805f000435b80270052138443284c7017500a60138865098e021c01485d1114247640f7866300760a9c1b5919d01420cfa014c02711ce140443280010116023c474919711421fb43f8820710321f0446f80d1231600ba013c029004e239a014c001005223a417b88e72512476c8cb402991c6219400088e7005a228416083b9032e467447788e1063e133c0a2402783c221fa00dc2450ba647148ce84ad063e4a4c2e540018002009c432400780922422000c02711da009c01a88a1007a00c433b802900021a248da91c305ce091401f830f04f10006014801b007a00c433b8089011a00cc023800700aa09e46f3830f00020ed4173836b0d1e2b82000c0310112000404683e11bca063c6e7850709922fac094885480ab0c440c34047806200f40148033106600fe05e92c925ae026a019c08b01120234a23909b048a372a014c0310112006c000803d011e02346f18365062209146f98033007e375447780471bfa00a44234047811e022435c8dff07ce37e428388e2807f00c4044808f06ca05bc01e84ff1bfa23bc47084cf11c500ce045808f011202349c68fff099a17646ea802910a6213c252885a8053023c044815302c2371c2318dfa8037006c0188365030200ca00dc03d0062006c06b83eb11ca02f41d580570051006e1da80bd0036460201ec031098605dc0c54031810e19dc01e8031008e00fc47340478142028c2618237264201ac12c84f706320d1406d403f810e028c05080470116023c04691c31d4609648aa803e808f471412282c906320d1c114403f91ba238446f837511d100c601885d5040e4e8c47788dd11ce022c0478089007e25045f5918b06ee475a01fc8e10116023c04491b90f7e1e741e3837711bd00c601888eb007e022c0478955129624b48cc81c10f2e4ecc49f403f807a00c447580a10146238c043808b011a00fc8e285d30686091416482930afa3a9418c84b71d42141c753403f811e)))) (q (q (ReplayFast.packedGroup 5 0x7c001801b008a001c015802d22aa00bc5f08bd917b62f5c29584cf083a008c9ee402f8002004c2428067000615142b68045000e00bc5ff8c0b099e2a9413a402f808a14ac0178bf902320012017c52b166606645f587ed083a1fca016cb9d172a2e5c5998b908057005c9d18000803f000c00d8045000e005c000867716fa2dc45798b7716664c845ba401b800e005c00086772746007c5ba801b099e22fc5bb401b8002005c9d1801f16ea001c00d85e900fa148c34192b7073e2dc200fc007003617a40008025000a01f42c38017274607ec1fa81d3055a2e5457984cf172d006e00080250006001403e801727462df45ff820717e21074238400780ce001c5d140038006019c5d18003000f019c0008013090a01f429180170cee292c9909155005e2fdc189841d211a1eac02793c71705000e00380450bc6009400193a1105a1f5c03e8ec107160932001c01b000e00940338545063e1404000824500064b24201831901aa0a2484d92e706d6014c11d84ee8037006c01280010cee2e5c4898a24803701f40008013000e12540338bdb008a000400984850a8a124c039809d02520caa003c02500ce005c00080072212007c05a40078002005c33b80250d6a01f40028587000e076c34191f50faa3e5401593450582145c18f801b172e0ca45ca402b8fc21d9c03e802516d2029c2ec80bf2001001e002800100fa00942a280170cee00ac0038a250faa4424a0d9321048a3e545cb8b9500be27ac194402b8002005c0099109055a0a74018926701b9009e20e926a804b2bdc0008013000a124c000801300fa07a40f08587161e03a401386a7004a389a013ce31004b04a4039402197220ff45cb4017802e01f200ec5910009005e00b8af7002e111c2e98017173a00043598ccd008a177400e8017000a07842c881df0aee08c4512839d073e010c5ca401d9722005e0008013002e00842e98be100fa0014012849717e20074039402580021acc0108ccd008a01f400b85d3000a16440f08be1002619dc2078c0b07fa291401286a7013e3c746c8825704ba09847a18f4d1c0209bc9118038804b3c0c12e83528043001403e81e903c2005c000801316322c342e880450b2200842078b13288246a2010c001092e01cc587801d825200ca00bc005002e0074022859100f9007600085a5002612143598677199a01f401280010d6633345014017801200043598017008a333403e801d000a0d5401085970d161aac03986b3199a07a400986771d76009c1a8802b01020e8c71881531ce500ae3048d6308ba51f2013c6b30055008600080130012005c02280050d6633340f4807d06aa) (ReplayFast.packedGroup 4 0x40068013002e19dc249801b2642003c006800500ce002c0948bf717d62dcc5878be917ae1a142678011008a50c42c88b331fce01245f8401196e61a14000859700224c2c5f885d90a4a0e7c95b400b8002003400281e100261214033801f00662fdc5f58b73161e2fa4a0684cf0ec6002c3e882ad0b62011200fcbd916e22f6c5eb844127f9006e00680010026124c00280cf142a28ec15f804114710036512800d1726132400ac01722120002006cb69172e019c5d1800f00fa2bdc15f8685001a1d7c00d400d801a1ef43f6802b172a0054955926d063e0e740b38319080608c45ce927f1721006e3428af7001a1f643f9819b08765032006c5210a4a2e740cb86c9001a2e542ec839d280100562678026801f000c5cd800316f6019c00780031486000c5f78001002612146118c090d0a005c33b932117fa133c0398129038a4ff476e831f0f560e747ca8b1708064684057400f802e45540018a42800f00040278b76800700540018a45000a01f400385e9002a006c000804f142a009400b858707ea003c15680448037289400ac01f00fa006c00281e1004a000c24d8587000e00545ce401f803600042a28003000e019c30b856d008a007c17f801715e619dc990802c803f000400b8af3008a103c7b1804f0041006e000801715e6)) (q (ReplayFast.packedGroup 2 0x340164003800601f400580010d56001417f8073025200cc5c8401380060004014800b0002004c0278a248027133c00980030092000c896807d0016011400b801d048a4d1401a8267063e0652009c00b03520002001c003001600040278b9a80232894007c00900150036005800900562892005c07d00e6) (q (ReplayFast.packedGroup 1 0x5c8aa80108007002c1698003000e2e5a001c003001e111a001c00b0002000c0278b9280070034005800300122e52001c00b0002013c0098003008a) (ReplayFast.packedGroup 0 0xc00080190006145c00a40038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33148 : (runProg 6 (evenMask 217) (s33148,get4 s33148 0) p33148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h64 h76 h80 h84 h90 h93 h100 h102 h107 h114 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R (R (R Z4924 u14 14) u22 22) u32 32),Z940,Z940⟩,⟨Z2050,(R (R Z5684 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2856,Z7029,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z4142 u36 36) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),(R (R Z5058 u22 22) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2240 107),Z5848,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u57 Z3022 57),Z7243,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R (R (R Z4490 u36 36) u100 100) u114 114),Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5241 u22 22) u32 32) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2454,(R Z6538 u28 28),Z2454,Z2454⟩,⟨Z3372,Z7521,Z3372,Z3372⟩⟩,⟨⟨Z685,(R (R Z4749 u14 14) u76 76),Z685,Z685⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5452 u36 36) u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2666,(R Z6846 u28 28),Z2666,Z2666⟩,⟨Z3635,Z7810,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R Z4963 u14 14),Z980,Z980⟩,⟨(R u57 Z2100 57),(R (R Z5700 u36 36) u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2877,(R Z7080 u80 80),Z2877,Z2877⟩⟩,⟨⟨Z287,(R (R Z4203 u22 22) u32 32),Z287,Z287⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5123 u32 32) u84 84),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5990 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7295 u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4512 u36 36) u100 100),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1571,(R (R Z5260 u22 22) u102 102),Z1571,Z1571⟩,⟨Z2507,Z6726,Z2507,Z2507⟩,⟨Z3443,Z7561,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4801 u36 36) u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1885,(R (R (R Z5596 u32 32) u36 36) u100 100),Z1885,Z1885⟩,⟨(R (R Z2717 u84 84) u100 100),Z6888,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3982 u22 22) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1054 93),(R (R (R (R Z4996 u14 14) u36 36) u100 100) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5739 u102 102) u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2916,Z7102,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z319 71),(R Z4247 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5147 u84 84) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z2380 126),Z6178,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7419 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4623,Z514,Z514⟩,⟨(R u93 Z1591 93),(R Z5288 u22 22),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6760,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3509,Z7632,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4849 u76 76) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z5636 u32 32),Z1937,Z1937⟩,⟨Z2758,Z6906,Z2758,Z2758⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4046 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z5017 u14 14),Z1121,Z1121⟩,⟨(R u107 Z2221 107),(R Z5775 u114 114),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z2949 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4439 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,(R (R Z5209 u22 22) u32 32),Z1372,Z1372⟩,⟨Z2429,Z6354,Z2429,Z2429⟩,⟨Z3323,Z7492,Z3323,Z3323⟩⟩,⟨⟨Z559,Z4702,Z559,Z559⟩,⟨(R u65 Z1694 65),(R Z5308 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z6805,Z2647,Z2647⟩,⟨Z3568,(R Z7761 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4893 u76 76) u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2007 71),(R (R (R Z5659 u36 36) u100 100) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2829,Z6958,Z2829,Z2829⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R (R Z4929 u14 14) u22 22),Z956,Z956⟩,⟨(R Z2055 u36 36),(R (R Z5688 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2860,Z7040,Z2860,Z2860⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4147 u84 84) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5063 u22 22) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,(R Z5857 u114 114),Z2255,Z2255⟩,⟨(R u121 Z3045 121),(R Z7250 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4495 u36 36) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5245 u22 22) u32 32),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2472,(R Z6554 u28 28),Z2472,Z2472⟩,⟨Z3382,Z7534,Z3382,Z3382⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4766 u76 76) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z5472,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2671,Z6857,Z2671,Z2671⟩,⟨Z3647,Z7842,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R (R Z4981 u14 14) u32 32),Z989,Z989⟩,⟨(R u121 Z2117 121),(R (R Z5704 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2888,Z7086,Z2888,Z2888⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4211 u22 22) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1217,(R (R (R Z5128 u36 36) u84 84) u100 100),Z1217,Z1217⟩,⟨Z2323,(R Z6042 u80 80),Z2323,Z2323⟩,⟨(R Z3118 u128 128),Z7397,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4543 u102 102),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1578 u32 32),(R (R Z5266 u22 22) u102 102),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2516 57),Z6734,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3449,Z7566,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4834 u32 32) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1908,(R (R Z5607 u32 32) u102 102),Z1908,Z1908⟩,⟨Z2735,Z6892,Z2735,Z2735⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4002 u36 36) u76 76) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z5000 u14 14) u36 36) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2173,(R Z5747 u102 102),Z2173,Z2173⟩,⟨(R Z2925 u128 128),Z7124,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4321 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5154 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2393 126),Z6202,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3256,(R Z7436 u80 80),Z3256,Z3256⟩⟩,⟨⟨(R Z519 u43 43),Z4643,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1604,(R (R Z5292 u22 22) u114 114),Z1604,Z1604⟩,⟨Z2620,(R (R Z6783 u28 28) u80 80),Z2620,Z2620⟩,⟨Z3519,Z7701,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4857 u76 76) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5641 u32 32) u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z6912,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4075 u14 14) u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5032 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2225 107),Z5785,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2955 121),Z7203,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4455 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R Z5215 u22 22),Z1378,Z1378⟩,⟨(R u107 Z2433 107),Z6374,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3328,Z7497,Z3328,Z3328⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4723,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1701 65),(R (R (R Z5431 u32 32) u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z6814,Z2652,Z2652⟩,⟨Z3575,Z7771,Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4903 u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2016 71),(R (R Z5664 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,(R Z6992 u28 28),Z2836,Z2836⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z4935 u14 14) u22 22),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5692 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2865,Z7051,Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5069 u22 22) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2269 107),Z5864,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 Z3055 121),Z7261,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4502 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1487 93),(R (R (R Z5250 u22 22) u36 36) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6622,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3388,Z7538,Z3388,Z3388⟩⟩,⟨⟨Z705,(R (R (R (R Z4772 u22 22) u36 36) u76 76) u100 100),Z705,Z705⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R (R (R Z5587 u32 32) u36 36) u100 100) u102 102),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2679,Z6876,Z2679,Z2679⟩,⟨Z3665,Z7852,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4986 u14 14) u32 32),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5711 u102 102) u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7093,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4222 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1228,(R (R (R Z5133 u36 36) u84 84) u100 100),Z1228,Z1228⟩,⟨Z2334,Z6078,Z2334,Z2334⟩,⟨(R u126 Z3205 126),(R Z7402 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4561,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1582 93),(R (R Z5271 u22 22) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,Z7586,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4841 u36 36) u76 76) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1919 u102 102),(R Z5616 u32 32),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6896,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R (R (R Z5006 u14 14) u102 102) u114 114),Z1105,Z1105⟩,⟨Z2185,Z5764,Z2185,Z2185⟩,⟨(R Z2930 u128 128),Z7141,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4362,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5180 u84 84) u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2409,Z6270,Z2409,Z2409⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7444 u28 28) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),Z4659,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5297 u22 22),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2635,Z6793,Z2635,Z2635⟩,⟨Z3545,(R Z7733 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R Z4864 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R Z5648 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2800 126),(R Z6935 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3762⟩⟩,⟨⟨⟨Z155,(R Z4091 u14 14),Z155,Z155⟩,⟨(R u7 Z1135 7),(R (R Z5043 u14 14) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2232 107),(R Z5824 u114 114),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z2962 121),Z7212,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4469 u36 36) u100 100) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,(R Z5219 u22 22),Z1387,Z1387⟩,⟨(R u107 Z2438 107),Z6398,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3339,Z7504,Z3339,Z3339⟩⟩,⟨⟨Z629,(R (R (R Z4734 u14 14) u22 22) u76 76),Z629,Z629⟩,⟨Z1712,(R (R (R Z5443 u36 36) u100 100) u102 102),Z1712,Z1712⟩,⟨Z2658,(R Z6829 u28 28),Z2658,Z2658⟩,⟨Z3609,Z7780,Z3609,Z3609⟩⟩,⟨⟨Z917,(R (R (R Z4910 u14 14) u84 84) u102 102),Z917,Z917⟩,⟨(R u71 Z2022 71),(R (R Z5668 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z7001,Z2848,Z2848⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z4956 u14 14),Z973,Z973⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z5696 u36 36) u100 100) u114 114),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2873,(R Z7071 u80 80),Z2873,Z2873⟩⟩,⟨⟨Z247,(R Z4183 u84 84),Z247,Z247⟩,⟨Z1189,(R (R (R Z5090 u36 36) u84 84) u100 100),Z1189,Z1189⟩,⟨(R (R Z2294 u76 76) u100 100),Z5870,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z3059 121),Z7278,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4506 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5254 u22 22) u36 36) u100 100),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6710,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3425,Z7554,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4778 u22 22) u76 76) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1808 107),(R (R (R (R Z5592 u32 32) u36 36) u100 100) u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6884,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3974 u14 14) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1048 u22 22) u29 29),(R (R (R (R Z4991 u14 14) u36 36) u100 100) u102 102),(R (R Z1048 u22 22) u29 29),(R (R Z1048 u22 22) u29 29)⟩,⟨Z2140,(R (R Z5726 u102 102) u114 114),Z2140,Z2140⟩,⟨Z2908,Z7098,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4231 u22 22) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1233 u84 84),(R (R (R Z5137 u36 36) u84 84) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2344 u125 125),Z6102,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3231,(R Z7408 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4582,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1586,(R Z5275 u22 22),Z1586,Z1586⟩,⟨(R Z2556 u114 114),Z6751,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3501,Z7601,Z3501,Z3501⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z4845 u36 36) u76 76) u100 100),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1923,(R Z5630 u32 32),Z1923,Z1923⟩,⟨Z2748,Z6900,Z2748,Z2748⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R (R Z5010 u14 14) u102 102),Z1112,Z1112⟩,⟨(R u107 Z2216 107),Z5770,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z2945 57),Z7155,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4423 u32 32) u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5185 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u43 43),(R Z6318 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3318,(R Z7459 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z551,(R Z4687 u114 114),Z551,Z551⟩,⟨(R u1 Z1666 1),(R (R Z5302 u22 22) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,Z6801,Z2643,Z2643⟩,⟨Z3551,(R Z7742 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z859,(R Z4884 u76 76),Z859,Z859⟩,⟨(R u7 Z1993 7),(R (R (R Z5655 u36 36) u100 100) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6950,Z2825,Z2825⟩,Z3778⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4115 u14 14),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u7 Z1143 7),(R Z5051 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2236 107),(R Z5839 u114 114),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7223,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4482 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,(R (R (R Z5236 u22 22) u32 32) u102 102),Z1391,Z1391⟩,⟨Z2443,Z6446,Z2443,Z2443⟩,⟨Z3353,Z7513,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4745 u14 14) u76 76) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1730,(R (R (R Z5448 u36 36) u100 100) u114 114),Z1730,Z1730⟩,⟨Z2662,(R Z6840 u28 28),Z2662,Z2662⟩,⟨Z3613,Z7792,Z3613,Z3613⟩⟩,⟨⟨Z924,(R (R Z4917 u14 14) u84 84),Z924,Z924⟩,⟨Z2033,(R (R Z5680 u36 36) u100 100),Z2033,Z2033⟩,⟨Z2852,Z7022,Z2852,Z2852⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R (R (R (R Z4925 u14 14) u22 22) u36 36) u100 100),Z941,Z941⟩,⟨(R Z2052 u36 36),(R (R Z5685 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2857,Z7036,Z2857,Z2857⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4143 u36 36) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1158 71),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2241 107),Z5849,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u57 Z3029 57),Z7244,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4491 u36 36) u100 100) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5242 u22 22) u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2459,(R Z6542 u28 28),Z2459,Z2459⟩,⟨Z3373,(R Z7526 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z687,(R (R Z4750 u14 14) u76 76),Z687,Z687⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5453 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2667,(R Z6847 u28 28),Z2667,Z2667⟩,⟨Z3642,Z7813,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R Z4965 u14 14),Z982,Z982⟩,⟨(R u57 Z2102 57),(R (R Z5701 u36 36) u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,Z7082,Z2878,Z2878⟩⟩,⟨⟨Z290,(R (R (R Z4205 u22 22) u36 36) u100 100),Z290,Z290⟩,⟨(R Z1207 u32 32),(R (R Z5125 u32 32) u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6030,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7337,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z444,(R Z4523 u102 102),Z444,Z444⟩,⟨Z1572,(R (R Z5261 u22 22) u102 102),Z1572,Z1572⟩,⟨(R u57 Z2509 57),Z6727,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3445,Z7563,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4826 u32 32) u36 36) u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,(R (R (R Z5597 u32 32) u36 36) u100 100),Z1893,Z1893⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z6889,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3983 u22 22) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R (R (R Z4997 u14 14) u36 36) u100 100),Z1056,Z1056⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5740 u102 102) u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2917,Z7103,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z320 71),(R Z4248 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5149 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),Z6182,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R Z3237 u61 61),(R Z7421 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4627 u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1592 93),(R Z5289 u22 22),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6779 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3512,Z7680,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4852 u76 76) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5637 u32 32),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2761,(R Z6907 u28 28),Z2761,Z2761⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4055 u14 14) u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5018 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2222 107),(R Z5776 u114 114),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z2951 121),(R Z7193 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4443 u32 32),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R (R (R Z5210 u22 22) u36 36) u100 100),Z1373,Z1373⟩,⟨Z2430,(R Z6362 u28 28),Z2430,Z2430⟩,⟨Z3325,Z7493,Z3325,Z3325⟩⟩,⟨⟨Z561,Z4715,Z561,Z561⟩,⟨(R u65 Z1695 65),(R Z5309 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2648,Z6807,Z2648,Z2648⟩,⟨Z3569,(R Z7762 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z884 26),(R Z4899 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2010 71),(R (R (R Z5660 u36 36) u100 100) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2830,Z6976,Z2830,Z2830⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R (R (R Z4931 u14 14) u22 22) u114 114),Z958,Z958⟩,⟨Z2064,(R (R Z5689 u36 36) u100 100),Z2064,Z2064⟩,⟨Z2862,(R Z7043 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5065 u22 22) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,(R Z5859 u114 114),Z2258,Z2258⟩,⟨(R u121 Z3046 121),(R Z7253 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4498 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5246 u22 22) u32 32),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6562 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3384,Z7535,Z3384,Z3384⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4767 u76 76) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1765,Z5493,Z1765,Z1765⟩,⟨Z2673,Z6858,Z2673,Z2673⟩,⟨Z3649,Z7844,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z992 u28 28),(R (R Z4983 u14 14) u32 32),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z5705 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2897,Z7089,Z2897,Z2897⟩⟩,⟨⟨(R Z298 u102 102),(R Z4213 u22 22),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1222,(R (R (R Z5130 u36 36) u84 84) u100 100),Z1222,Z1222⟩,⟨Z2325,Z6046,Z2325,Z2325⟩,⟨(R Z3119 u128 128),(R Z7398 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4547 u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1579 u29 29),(R (R Z5267 u22 22) u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2518 57),Z6735,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,Z7567,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4837 u32 32) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1909,(R (R Z5611 u32 32) u114 114),Z1909,Z1909⟩,⟨Z2738,Z6893,Z2738,Z2738⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4003 u36 36) u76 76) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1067 93),(R (R (R Z5001 u14 14) u36 36) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2175,(R Z5749 u102 102),Z2175,Z2175⟩,⟨(R Z2926 u128 128),(R Z7128 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4322 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5156 u84 84),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R Z2396 u102 102),Z6206,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3257,(R Z7437 u80 80),Z3257,Z3257⟩⟩,⟨⟨Z531,Z4647,Z531,Z531⟩,⟨Z1637,(R Z5293 u22 22),Z1637,Z1637⟩,⟨Z2623,(R Z6784 u80 80),Z2623,Z2623⟩,⟨Z3521,Z7703,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4858 u76 76) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R (R Z5642 u32 32) u114 114),Z1977,Z1977⟩,⟨(R Z2769 u125 125),Z6920,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4076 u14 14) u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5036 u14 14) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2226 107),Z5787,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z2956 121),(R Z7205 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4459 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R (R Z5216 u22 22) u114 114),Z1381,Z1381⟩,⟨(R u107 Z2434 107),Z6378,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3333,Z7498,Z3333,Z3333⟩⟩,⟨⟨(R Z625 u29 29),Z4730,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1703 65),(R (R Z5437 u32 32) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6815,Z2655,Z2655⟩,⟨Z3579,Z7772,Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4904 u14 14) u22 22) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2018 71),(R (R Z5665 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2839,(R Z6993 u28 28),Z2839,Z2839⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R (R Z4936 u14 14) u22 22),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5693 u36 36) u100 100) u114 114),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2866,Z7055,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5071 u22 22) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2271 107),Z5866,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7263,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4503 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1490 93),(R (R (R Z5251 u22 22) u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2482,Z6626,Z2482,Z2482⟩,⟨Z3390,Z7542,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4774 u22 22) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R (R Z5588 u32 32) u36 36) u100 100),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2681,Z6879,Z2681,Z2681⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z4987 u14 14) u32 32),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2126 121),(R Z5713 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7094,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4223 u22 22),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5134 u36 36) u84 84) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,Z6082,Z2336,Z2336⟩,⟨(R u126 Z3207 126),(R Z7403 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4563,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1583 93),(R Z5272 u22 22),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2548 121),Z6744,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3489,(R Z7592 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4842 u36 36) u76 76) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1920 u102 102),(R Z5625 u32 32),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6897,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4019 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R (R Z5007 u14 14) u102 102),Z1106,Z1106⟩,⟨Z2186,Z5767,Z2186,Z2186⟩,⟨(R u57 Z2939 57),Z7143,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4363,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R (R Z5181 u84 84) u114 114),Z1341,Z1341⟩,⟨Z2411,(R Z6294 u80 80),Z2411,Z2411⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7449 u28 28) u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z547,Z4667,Z547,Z547⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5298 u22 22) u114 114),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2637,Z6794,Z2637,Z2637⟩,⟨Z3546,(R Z7734 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z853 65),(R Z4867 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R Z5649 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2807 126),(R Z6938 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3763⟩⟩,⟨⟨⟨Z162,(R (R Z4099 u14 14) u114 114),Z162,Z162⟩,⟨(R u7 Z1137 7),(R (R Z5044 u14 14) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2233 107),(R Z5825 u114 114),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2963 121),Z7213,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4470 u36 36) u100 100) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R Z5220 u22 22),Z1388,Z1388⟩,⟨(R u107 Z2439 107),(R Z6410 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3341,Z7506,Z3341,Z3341⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4736 u14 14) u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1717,(R (R Z5444 u36 36) u100 100),Z1717,Z1717⟩,⟨Z2659,Z6835,Z2659,Z2659⟩,⟨Z3610,Z7787,Z3610,Z3610⟩⟩,⟨⟨Z919,(R (R Z4911 u14 14) u84 84),Z919,Z919⟩,⟨(R u71 Z2023 71),(R (R Z5669 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2849,Z7003,Z2849,Z2849⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z4959 u14 14),Z974,Z974⟩,⟨Z2083,(R (R (R Z5697 u36 36) u100 100) u114 114),Z2083,Z2083⟩,⟨Z2874,(R (R Z7072 u28 28) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4185 u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1201,(R (R (R (R Z5115 u32 32) u36 36) u84 84) u100 100),Z1201,Z1201⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7283,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4508 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5255 u22 22) u36 36) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6713,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3427,Z7556,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4779 u22 22) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1814 u100 100),(R (R (R Z5593 u32 32) u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2714 u84 84) u114 114),Z6885,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3975 u14 14) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u29 29),(R (R (R Z4992 u14 14) u36 36) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2145,(R Z5728 u102 102),Z2145,Z2145⟩,⟨Z2910,Z7099,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z316 7),(R Z4237 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1234 u84 84),(R (R Z5140 u84 84) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2345 u125 125),(R Z6130 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7409 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4583,Z493,Z493⟩,⟨Z1588,(R Z5276 u22 22),Z1588,Z1588⟩,⟨Z2576,Z6752,Z2576,Z2576⟩,⟨Z3503,Z7603,Z3503,Z3503⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4846 u36 36) u76 76) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1925,(R Z5631 u32 32),Z1925,Z1925⟩,⟨Z2752,Z6903,Z2752,Z2752⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4035 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5011 u14 14) u102 102),Z1114,Z1114⟩,⟨(R u107 Z2217 107),Z5771,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z2946 57),Z7158,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4424 u32 32) u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),(R Z5189 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2426 u43 43),(R Z6326 u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3319,(R Z7488 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z553,(R Z4689 u114 114),Z553,Z553⟩,⟨(R u1 Z1672 1),(R Z5303 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z6802,Z2644,Z2644⟩,⟨Z3563,(R Z7746 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z864,(R Z4888 u76 76),Z864,Z864⟩,⟨(R u7 Z1995 7),(R (R (R Z5656 u36 36) u100 100) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z6952,Z2826,Z2826⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4131 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5052 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2237 107),(R Z5840 u114 114),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3018,(R Z7238 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4483 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,(R (R Z5237 u22 22) u32 32),Z1392,Z1392⟩,⟨(R u107 Z2444 107),Z6486,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3355,Z7518,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4746 u14 14) u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1731,(R (R Z5449 u36 36) u100 100),Z1731,Z1731⟩,⟨Z2663,(R Z6841 u28 28),Z2663,Z2663⟩,⟨Z3620,Z7794,Z3620,Z3620⟩⟩,⟨⟨Z926,(R (R Z4918 u14 14) u84 84),Z926,Z926⟩,⟨Z2038,(R (R (R Z5681 u36 36) u100 100) u114 114),Z2038,Z2038⟩,⟨Z2853,Z7023,Z2853,Z2853⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R (R (R Z4926 u14 14) u22 22) u102 102),Z942,Z942⟩,⟨(R Z2053 u36 36),(R (R Z5686 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2858,(R Z7038 u80 80),Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z4144 u36 36) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5061 u22 22) u36 36) u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z5854 u114 114),Z2242,Z2242⟩,⟨(R u57 Z3031 57),(R Z7248 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5243 u22 22) u32 32),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2461,(R Z6546 u28 28),Z2461,Z2461⟩,⟨Z3375,(R Z7529 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z696,(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),Z696,Z696⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5463 u102 102),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2668,Z6852,Z2668,Z2668⟩,⟨Z3644,Z7817,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,(R (R (R (R Z4979 u14 14) u32 32) u36 36) u100 100),Z983,Z983⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5702 u36 36) u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2884,Z7084,Z2884,Z2884⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4206 u22 22) u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1210,(R (R Z5126 u32 32) u84 84),Z1210,Z1210⟩,⟨(R (R Z2319 u46 46) u61 61),Z6034,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7338,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4531 u102 102) u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R Z5262 u22 22) u102 102) u114 114),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2512 57),Z6731,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3446,Z7564,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4831 u32 32) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1894,(R (R Z5600 u32 32) u102 102),Z1894,Z1894⟩,⟨Z2719,Z6890,Z2719,Z2719⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3990 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1058 93),(R (R (R Z4998 u14 14) u36 36) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5742 u102 102) u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2920,Z7104,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z321 71),(R Z4251 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5150 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),Z6190,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3254,(R Z7426 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R Z517 u43 43),Z4635,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u93 Z1594 93),(R Z5290 u22 22),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2613,(R Z6780 u80 80),Z2613,Z2613⟩,⟨Z3515,(R Z7693 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4853 u76 76) u102 102) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5638 u32 32) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2764,Z6909,Z2764,Z2764⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4071 u14 14) u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5019 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2223 107),(R Z5778 u114 114),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z2952 121),(R Z7198 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4445 u32 32) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R Z5212 u22 22),Z1375,Z1375⟩,⟨Z2431,Z6366,Z2431,Z2431⟩,⟨Z3326,Z7495,Z3326,Z3326⟩⟩,⟨⟨Z564,Z4717,Z564,Z564⟩,⟨(R u65 Z1698 65),(R Z5310 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z6808 u28 28),Z2649,Z2649⟩,⟨Z3570,(R Z7764 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z887 u22 22),(R Z4900 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u71 Z2012 71),(R (R (R Z5661 u36 36) u100 100) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2831,Z6977,Z2831,Z2831⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R Z4932 u14 14) u22 22),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2076,(R (R Z5690 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2863,Z7044,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5066 u22 22) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,(R Z5860 u114 114),Z2261,Z2261⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7256 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4499 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1484 93),(R (R (R (R Z5247 u22 22) u36 36) u100 100) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6566 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3385,Z7536,Z3385,Z3385⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4769 u22 22) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5498 u114 114),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2675,Z6869,Z2675,Z2675⟩,⟨Z3651,Z7848,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z994 u28 28),(R (R Z4984 u14 14) u32 32),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5706 u36 36) u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7091,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4214 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1223,(R (R (R Z5131 u36 36) u84 84) u100 100),Z1223,Z1223⟩,⟨Z2330,(R Z6062 u28 28),Z2330,Z2330⟩,⟨(R Z3120 u128 128),(R Z7399 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z473,(R Z4551 u102 102),Z473,Z473⟩,⟨(R u93 Z1580 93),(R Z5269 u22 22),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2525 57),Z6737,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3470,(R Z7578 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4838 u36 36) u76 76) u100 100) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1911,(R Z5613 u32 32),Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z6894,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4004 u36 36) u76 76) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R (R Z5002 u14 14) u102 102),Z1072,Z1072⟩,⟨Z2177,(R Z5751 u102 102),Z2177,Z2177⟩,⟨(R Z2928 u128 128),Z7137,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4323 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5177 u84 84),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2401,Z6214,Z2401,Z2401⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7439 u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4649 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5294 u22 22),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2629,(R Z6789 u80 80),Z2629,Z2629⟩,⟨Z3524,Z7725,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4862 u76 76) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R Z5645 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2770 u125 125),Z6926,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4079 u14 14) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5038 u14 14),Z1129,Z1129⟩,⟨(R u107 Z2228 107),(R Z5817 u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z2957 121),Z7206,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4463 u32 32),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5217 u22 22),Z1384,Z1384⟩,⟨Z2435,Z6390,Z2435,Z2435⟩,⟨Z3335,Z7499,Z3335,Z3335⟩⟩,⟨⟨Z626,Z4731,Z626,Z626⟩,⟨(R u65 Z1704 65),(R Z5439 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z6816,Z2656,Z2656⟩,⟨Z3606,Z7774,Z3606,Z3606⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4908 u14 14) u32 32) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z2019 71),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2840,(R Z6995 u28 28),Z2840,Z2840⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R (R Z4954 u14 14) u36 36) u100 100),Z969,Z969⟩,⟨(R Z2080 u102 102),(R (R (R Z5694 u36 36) u100 100) u114 114),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2868,(R Z7068 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4177 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5072 u22 22) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2274 107),Z5868,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 Z3057 121),Z7266,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4504 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R (R Z5252 u22 22) u36 36) u100 100) u114 114),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2485,Z6646,Z2485,Z2485⟩,⟨Z3422,Z7546,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4776 u22 22) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u43 43),(R (R (R Z5590 u32 32) u36 36) u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2684,Z6881,Z2684,Z2684⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3903 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u22 22),(R (R Z4989 u14 14) u32 32),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2128 121),(R Z5716 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2905,Z7096,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z312 7),(R Z4227 u22 22),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1230 u84 84),(R (R (R Z5135 u36 36) u84 84) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2339,Z6090,Z2339,Z2339⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7404 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4573,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1584,(R Z5273 u22 22),Z1584,Z1584⟩,⟨(R u121 Z2550 121),Z6745,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3498,(R Z7595 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z765,(R (R (R (R Z4843 u36 36) u76 76) u100 100) u114 114),Z765,Z765⟩,⟨(R Z1921 u102 102),(R (R Z5626 u32 32) u114 114),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2745 u61 61),Z6898,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4023 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z5008 u14 14) u102 102),Z1108,Z1108⟩,⟨Z2187,(R Z5768 u114 114),Z2187,Z2187⟩,⟨(R u57 Z2940 57),Z7146,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4421 u32 32) u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R (R Z5182 u84 84) u114 114),Z1358,Z1358⟩,⟨Z2415,(R Z6302 u80 80),Z2415,Z2415⟩,⟨(R Z3263 u125 125),(R (R Z7452 u28 28) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z548,Z4671,Z548,Z548⟩,⟨Z1659,(R (R Z5299 u22 22) u114 114),Z1659,Z1659⟩,⟨Z2640,Z6795,Z2640,Z2640⟩,⟨Z3547,(R Z7736 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4877 u76 76) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),(R Z5652 u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),(R Z6940 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3775⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4107 u14 14),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1139 7),(R (R Z5046 u14 14) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2234 107),(R Z5827 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7215,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4474 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R Z5221 u22 22),Z1389,Z1389⟩,⟨(R u107 Z2440 107),Z6422,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3351,Z7508,Z3351,Z3351⟩⟩,⟨⟨Z632,(R (R (R (R Z4739 u14 14) u36 36) u76 76) u100 100),Z632,Z632⟩,⟨Z1720,(R (R Z5446 u36 36) u100 100),Z1720,Z1720⟩,⟨Z2660,Z6837,Z2660,Z2660⟩,⟨Z3611,Z7789,Z3611,Z3611⟩⟩,⟨⟨Z921,(R (R Z4914 u14 14) u84 84),Z921,Z921⟩,⟨Z2024,(R (R Z5670 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2850,Z7005,Z2850,Z2850⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R Z4961 u14 14),Z976,Z976⟩,⟨(R u57 Z2089 57),(R (R Z5698 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2875,(R Z7073 u80 80),Z2875,Z2875⟩⟩,⟨⟨(R Z269 u14 14),(R Z4187 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5117 u32 32) u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2306,Z5872,Z2306,Z2306⟩,⟨Z3071,Z7285,Z3071,Z3071⟩⟩,⟨⟨Z436,(R (R Z4510 u36 36) u100 100),Z436,Z436⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5256 u22 22) u36 36) u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6723,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3428,Z7559,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4782 u22 22) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R (R (R Z5594 u32 32) u36 36) u100 100),Z1871,Z1871⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z6886 u80 80),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3978 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1051 93),(R (R (R Z4994 u14 14) u36 36) u100 100),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2151,(R (R Z5732 u102 102) u114 114),Z2151,Z2151⟩,⟨Z2911,Z7100,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z317 7),(R Z4239 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z5144 u84 84) u102 102),Z1235,Z1235⟩,⟨(R Z2346 u125 125),Z6162,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7410 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z496,Z4586,Z496,Z496⟩,⟨Z1589,(R Z5285 u22 22),Z1589,Z1589⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6754 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3505,Z7625,Z3505,Z3505⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4847 u36 36) u76 76) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1928,(R (R Z5632 u32 32) u114 114),Z1928,Z1928⟩,⟨Z2755,Z6904,Z2755,Z2755⟩,Z3737⟩⟩,⟨⟨⟨Z88,(R Z4042 u76 76),Z88,Z88⟩,⟨Z1115,(R (R Z5015 u14 14) u114 114),Z1115,Z1115⟩,⟨(R u107 Z2219 107),Z5772,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z2947 57),Z7163,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R (R Z4427 u32 32) u102 102),Z334,Z334⟩,⟨Z1369,(R Z5190 u84 84),Z1369,Z1369⟩,⟨(R Z2427 u43 43),(R Z6346 u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3321,Z7490,Z3321,Z3321⟩⟩,⟨⟨Z555,(R Z4691 u114 114),Z555,Z555⟩,⟨(R u65 Z1689 65),(R Z5305 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z6803,Z2645,Z2645⟩,⟨Z3564,(R Z7750 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z4890 u76 76) u114 114),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u7 Z1996 7),(R (R (R (R Z5657 u36 36) u100 100) u102 102) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2827,Z6954,Z2827,Z2827⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4138 u32 32) u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5053 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2238 107),(R Z5842 u114 114),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u57 Z3019 57),Z7240,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4486 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,(R (R Z5239 u22 22) u32 32),Z1393,Z1393⟩,⟨(R u107 Z2446 107),Z6490,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3357,Z7519,Z3357,Z3357⟩⟩,⟨⟨Z647,(R (R Z4747 u14 14) u76 76),Z647,Z647⟩,⟨Z1732,(R (R Z5450 u36 36) u100 100),Z1732,Z1732⟩,⟨Z2664,(R Z6843 u28 28),Z2664,Z2664⟩,⟨Z3632,Z7796,Z3632,Z3632⟩⟩,⟨⟨Z935,(R (R Z4920 u14 14) u84 84),Z935,Z935⟩,⟨Z2044,(R (R Z5682 u36 36) u100 100),Z2044,Z2044⟩,⟨Z2854,Z7024,Z2854,Z2854⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R (R Z4927 u14 14) u22 22),Z943,Z943⟩,⟨Z2054,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2054,Z2054⟩,⟨Z2859,Z7039,Z2859,Z2859⟩⟩,⟨⟨Z194,(R (R Z4145 u84 84) u102 102),Z194,Z194⟩,⟨(R u71 Z1163 71),(R (R (R Z5062 u22 22) u84 84) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,(R Z5855 u114 114),Z2254,Z2254⟩,⟨(R u57 Z3033 57),(R Z7249 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4494 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5244 u22 22) u32 32),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2463,(R Z6550 u28 28),Z2463,Z2463⟩,⟨Z3378,Z7533,Z3378,Z3378⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4762 u76 76) u84 84) u114 114),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5466,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2670,Z6854,Z2670,Z2670⟩,⟨Z3645,Z7832,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R (R (R Z4980 u14 14) u32 32) u102 102),Z986,Z986⟩,⟨(R u121 Z2115 121),(R (R Z5703 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2885,(R Z7085 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4207 u22 22) u36 36) u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1212,(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),Z1212,Z1212⟩,⟨(R (R Z2320 u46 46) u61 61),Z6038,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3117,Z7340,Z3117,Z3117⟩⟩,⟨⟨(R u26 Z454 26),(R Z4539 u102 102),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5263 u22 22) u102 102),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u57 Z2515 57),(R Z6733 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3447,Z7565,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4832 u32 32) u76 76) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,(R (R Z5606 u32 32) u102 102),Z1897,Z1897⟩,⟨Z2731,(R Z6891 u28 28),Z2731,Z2731⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3999 u32 32) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1060 93),(R (R (R Z4999 u14 14) u36 36) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2166,(R Z5746 u102 102),Z2166,Z2166⟩,⟨Z2923,Z7119,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z322 71),(R Z4319 u32 32),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5153 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2390 126),(R Z6194 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3255,(R Z7435 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R Z518 u43 43),Z4642,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1595 93),(R Z5291 u22 22),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2619,(R Z6782 u80 80),Z2619,Z2619⟩,⟨Z3517,Z7697,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4855 u76 76) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5639 u32 32) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z6911,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4074 u14 14) u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5020 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2224 107),Z5783,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2953 121),Z7202,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4447 u32 32) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,(R Z5214 u22 22),Z1376,Z1376⟩,⟨(R u107 Z2432 107),Z6370,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3327,Z7496,Z3327,Z3327⟩⟩,⟨⟨Z599,Z4719,Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z5312 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6813,Z2651,Z2651⟩,⟨Z3572,(R Z7768 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4901 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R (R (R Z5662 u36 36) u100 100) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2833,Z6979,Z2833,Z2833⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z4933 u14 14) u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5691 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2864,Z7049,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4163 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5067 u22 22) u84 84) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z5861 u114 114),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u121 Z3048 121),Z7257,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4500 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1485 93),(R (R (R Z5248 u22 22) u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6598,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3386,Z7537,Z3386,Z3386⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z4771 u22 22) u32 32) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1788 u36 36),Z5505,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2677,Z6874,Z2677,Z2677⟩,⟨Z3663,Z7851,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z996 u28 28),(R (R (R Z4985 u14 14) u32 32) u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5707 u36 36) u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7092,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4215 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1224,(R (R (R (R Z5132 u36 36) u84 84) u100 100) u114 114),Z1224,Z1224⟩,⟨Z2332,Z6070,Z2332,Z2332⟩,⟨(R u126 Z3204 126),(R Z7400 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z484,(R Z4552 u102 102),Z484,Z484⟩,⟨(R u93 Z1581 93),(R Z5270 u22 22),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2544 121),(R Z6738 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3471,Z7584,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4839 u36 36) u76 76) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1914,(R Z5615 u32 32),Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z6895,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4007 u76 76) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R (R Z5005 u14 14) u102 102),Z1103,Z1103⟩,⟨Z2183,(R Z5762 u114 114),Z2183,Z2183⟩,⟨(R Z2929 u128 128),Z7140,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4346 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5178 u84 84) u114 114),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2404,Z6230,Z2404,Z2404⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7440 u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4651 u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5296 u22 22),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2632,(R Z6791 u80 80),Z2632,Z2632⟩,⟨Z3525,Z7732,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z849 65),(R Z4863 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R Z5647 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),(R Z6934 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R Z4083 u14 14),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5041 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2230 107),Z5822,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2961 121),Z7211,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4467 u32 32),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1386,(R Z5218 u22 22),Z1386,Z1386⟩,⟨Z2437,Z6394,Z2437,Z2437⟩,⟨Z3337,Z7500,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1706,(R Z5442 u32 32),Z1706,Z1706⟩,⟨Z2657,Z6825,Z2657,Z2657⟩,⟨Z3608,Z7778,Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R (R Z4909 u14 14) u36 36) u84 84) u100 100),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2021 71),(R (R Z5667 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2842,(R Z6997 u28 28),Z2842,Z2842⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R (R Z4955 u14 14) u102 102),Z971,Z971⟩,⟨(R Z2081 u100 100),(R (R (R Z5695 u36 36) u100 100) u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2872,(R Z7069 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4179 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R Z5089 u32 32) u84 84),Z1182,Z1182⟩,⟨Z2280,Z5869,Z2280,Z2280⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7267,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4505 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5253 u22 22) u36 36) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2501 u128 128),Z6650,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3424,Z7549,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4777 u22 22) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),(R (R (R Z5591 u32 32) u36 36) u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2697,Z6883,Z2697,Z2697⟩,Z3671⟩⟩,⟨⟨⟨Z35,(R (R Z3927 u36 36) u100 100),Z35,Z35⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z4990 u14 14) u32 32),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2136,(R Z5725 u102 102),Z2136,Z2136⟩,⟨Z2907,(R Z7097 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4229 u22 22) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5136 u36 36) u84 84) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2342 u125 125),Z6098,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3211,(R Z7407 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z491 u90 90),Z4575,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1585,(R Z5274 u22 22),Z1585,Z1585⟩,⟨(R u121 Z2551 121),(R Z6749 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3500,Z7597,Z3500,Z3500⟩⟩,⟨⟨Z776,(R (R (R Z4844 u36 36) u76 76) u100 100),Z776,Z776⟩,⟨(R Z1922 u102 102),(R Z5628 u32 32),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2746,Z6899,Z2746,Z2746⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4026 u76 76) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,(R (R Z5009 u14 14) u102 102),Z1109,Z1109⟩,⟨Z2188,Z5769,Z2188,Z2188⟩,⟨(R u57 Z2941 57),Z7147,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4422 u32 32) u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5184 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2417,(R (R Z6310 u28 28) u80 80),Z2417,Z2417⟩,⟨Z3317,(R Z7457 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z550,(R Z4679 u114 114),Z550,Z550⟩,⟨(R u1 Z1663 1),(R (R Z5301 u22 22) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,(R Z6796 u28 28),Z2642,Z2642⟩,⟨Z3550,(R Z7737 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4883 u76 76) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R (R (R Z5653 u36 36) u100 100) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2821 u102 102) u114 114),Z6946,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3776⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4114 u14 14),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1141 7),(R Z5047 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2235 107),Z5835,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4475 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R (R (R (R Z5235 u22 22) u32 32) u36 36) u100 100),Z1390,Z1390⟩,⟨Z2441,Z6442,Z2441,Z2441⟩,⟨Z3352,(R Z7512 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1729,(R (R Z5447 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2661,Z6838,Z2661,Z2661⟩,⟨Z3612,Z7791,Z3612,Z3612⟩⟩,⟨⟨Z922,(R (R (R Z4915 u14 14) u84 84) u114 114),Z922,Z922⟩,⟨Z2030,(R (R Z5671 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2851,Z7007,Z2851,Z2851⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,(R Z4962 u14 14),Z977,Z977⟩,⟨(R u57 Z2093 57),(R (R Z5699 u36 36) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2876,(R Z7078 u80 80),Z2876,Z2876⟩⟩,⟨⟨Z284,(R Z4195 u22 22),Z284,Z284⟩,⟨(R Z1205 u22 22),(R (R Z5119 u32 32) u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2310,(R Z5970 u80 80),Z2310,Z2310⟩,⟨(R (R Z3092 u58 58) u64 64),Z7292,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4511 u36 36) u100 100),Z440,Z440⟩,⟨Z1553,(R (R (R Z5257 u22 22) u36 36) u100 100),Z1553,Z1553⟩,⟨(R (R Z2506 u80 80) u128 128),Z6725,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3430,Z7560,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4783 u22 22) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1879,(R (R (R Z5595 u32 32) u36 36) u100 100),Z1879,Z1879⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z6887,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3979 u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R (R (R Z4995 u14 14) u36 36) u100 100),Z1053,Z1053⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5737 u102 102),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2914,Z7101,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z318 71),(R Z4246 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5145 u84 84) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2377 126),(R Z6174 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7412 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z499,Z4587,Z499,Z499⟩,⟨(R u93 Z1590 93),(R (R Z5286 u22 22) u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6755,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3506,Z7630,Z3506,Z3506⟩⟩,⟨⟨Z811,(R (R (R Z4848 u36 36) u76 76) u100 100),Z811,Z811⟩,⟨Z1931,(R Z5634 u32 32),Z1931,Z1931⟩,⟨Z2757,Z6905,Z2757,Z2757⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4043 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5016 u14 14),Z1118,Z1118⟩,⟨(R u107 Z2220 107),Z5773,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7165,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4431 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,(R Z5191 u84 84),Z1370,Z1370⟩,⟨(R u107 Z2428 107),Z6350,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3322,(R Z7491 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z557,(R Z4692 u114 114),Z557,Z557⟩,⟨(R u65 Z1692 65),(R Z5306 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6804,Z2646,Z2646⟩,⟨Z3566,(R Z7755 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4892 u76 76) u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1997 7),(R (R (R Z5658 u36 36) u100 100) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2828,Z6957,Z2828,Z2828⟩,Z3783⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4139 u32 32) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5055 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2239 107),Z5847,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u57 Z3020 57),Z7241,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4487 u36 36) u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1427,(R (R Z5240 u22 22) u32 32),Z1427,Z1427⟩,⟨Z2451,(R Z6534 u28 28),Z2451,Z2451⟩,⟨Z3359,Z7520,Z3359,Z3359⟩⟩,⟨⟨Z683,(R (R Z4748 u14 14) u76 76),Z683,Z683⟩,⟨(R Z1734 u36 36),(R (R Z5451 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2665,(R Z6844 u28 28),Z2665,Z2665⟩,⟨Z3633,Z7808,Z3633,Z3633⟩⟩,⟨⟨Z938,(R (R Z4922 u14 14) u22 22),Z938,Z938⟩,⟨Z2046,(R (R Z5683 u36 36) u100 100),Z2046,Z2046⟩,⟨Z2855,Z7026,Z2855,Z2855⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33148 ok33148)
