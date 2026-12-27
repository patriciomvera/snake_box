import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s40615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440941) (lf 84668301180954) (lf 57349)) (node (lf 14966579351) (lf 9150611964845915668504) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1053962166686400570) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 16845586458) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143287027277830) (lf 3391845) (lf 11140792358) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 8486484144393913319452) (lf 11879637157) (lf 11879637157)) (node (lf 50033081294923) (lf 9150593976835685220424) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177957) (lf 1103492970789290026) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 11543085067) (lf 122058542137432) (lf 5436088337)) (node (lf 11745452199) (lf 8634103141776224976940) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353743) (lf 15436071014) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056419) (lf 81372987424776) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 1053962166686400519) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 1026920777309962294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967331868826) (lf 1103466580228128776) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293443) (lf 9395961868) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204357) (lf 3391803) (lf 891797394520850458) (lf 1204357)) (node (lf 2617548835) (lf 98966515908636) (lf 2617548835) (lf 2617548835)) (node (lf 125357748953220) (lf 8043681241621995257920) (lf 125357748953220) (lf 125357748953220)) (node (lf 16040911075) (lf 138001997414432) (lf 16040911075) (lf 16040911075))) (node (node (lf 1155085) (lf 3375473) (lf 130853293113386) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 98967589650476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212746) (lf 16643981388) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826438324303) (lf 134701986283568) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 475147) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 98961147248692) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 130851011411976) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268885128) (lf 85772107743256) (lf 10268885128) (lf 10268885128)) (node (lf 1107989974220062870) (lf 117659958689846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105785658228184424664186958) (lf 1103496267042521096) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3244301) (lf 81369766297620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 107764890763296) (lf 1409359877)) (node (lf 55528894275589) (lf 1053928081825677340) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 136352327729216) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175128777) (lf 1103492970386636836) (lf 16175128777) (lf 16175128777))) (node (node (lf 385041) (lf 3219847) (lf 13289111622) (lf 385041)) (node (lf 1351106279510458404) (lf 94566456180780) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 125352782102604) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 16443621486) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10182728842672787832836) (lf 131948912148487) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132503030833297) (lf 900818889976905780) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951430) (lf 8855473103149164445786) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 25233924184) (lf 855766401967898636) (lf 25233924184) (lf 25233924184))) (node (node (lf 981871590655615114) (lf 8265042148516679974936) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 864796144030826654) (lf 1035927978309894198) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 1130512367516958732) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 882809990501924884) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3195219) (lf 111061680865316) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1035913683047907356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 1117002666804346952) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 1103492970520854566) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302663) (lf 774704907143184412) (lf 114362765934666) (lf 1302663)) (node (lf 8707709976289488486564) (lf 123156845821996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 136354072559706) (lf 14966972615) (lf 14966972615)) (node (lf 16174948529) (lf 1130514570432561222) (lf 16174948529) (lf 16174948529))) (node (node (lf 84022336846697872777953286) (lf 15301959780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 8265105214304626065460) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987498056) (lf 1035953267077333092) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 210015244697694) (lf 891789696731185164) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 86321998758028) (lf 8043744270026546003992) (lf 86321998758028) (lf 86321998758028)) (node (lf 140750441906352) (lf 128649974612026) (lf 140750441906352) (lf 140750441906352)) (node (lf 17181712592) (lf 16442900502) (lf 17181712592) (lf 17181712592)) (node (lf 3195173) (lf 111060741341206) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548869) (lf 3309873) (lf 765696604954247194) (lf 548869)) (node (lf 53330676293663) (lf 1035911485635477528) (lf 53330676293663) (lf 53330676293663)) (node (lf 55530236715075) (lf 123153758814266) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848296484) (lf 1130517866014703642) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 10268844169) (lf 3359079) (lf 104464745431078) (lf 10268844169)) (node (lf 1450151) (lf 8412724189696705167388) (lf 1450151) (lf 1450151)) (node (lf 58829979639883) (lf 8855473093253559795784) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1103503965905731626) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1053936877918584843) (lf 8781587035567761784900) (lf 14026940557)) (node (lf 16040452263) (lf 1035922480751755308) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670280) (lf 136355548954736) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1859763) (lf 9127067656) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 1117012563684425818) (lf 18143619768329) (lf 18143619768329)) (node (lf 1396180759362289686) (lf 105565330604086) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 794715) (lf 1103472077786349576) (lf 794715) (lf 794715)) (node (lf 3449251) (lf 104463000600588) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 3350935) (lf 104464745021472) (lf 1204359)) (node (lf 11476967587) (lf 810733703289798684) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 981890277923455040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 16845045792) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 7453367404769078444074) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 810742499382820908) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436448843) (lf 1053959967663112268) (lf 5436448843) (lf 5436448843)) (node (lf 110620845065368920025317422) (lf 2056382) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 136348770959418) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661712) (lf 1080962874132086836) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1761367) (lf 1080981566769725526) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 104462732165128) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029859676187) (lf 8486276976612030644248) (lf 50029859676187) (lf 50029859676187)) (node (lf 172627285393434) (lf 126456051843126) (lf 172627285393434) (lf 172627285393434)) (node (lf 105785658223678075989245982) (lf 1103512759717183496) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162383) (lf 93468420816916) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 12751405088) (lf 2483134469)) (node (lf 12148056227) (lf 900805692481929244) (lf 12148056227) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 8634058116775067467840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892553) (lf 1130525563267301412) (lf 1892553) (lf 1892553))) (node (node (lf 385055) (lf 3408255) (lf 14899724382) (lf 385055)) (node (lf 130304007577771) (lf 900814488574951468) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 123159664394326) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713584) (lf 138002266832970) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 86321931657349) (lf 8456339467) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607889) (lf 1026919677798481972) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568553853078) (lf 1053962168028708954) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105595) (lf 6051225687487578062860) (lf 2105595) (lf 2105595))) (node (node (lf 18143888236565) (lf 1008889885857775640) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1035933474257109050) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338081) (lf 1130525561656688652) (lf 6510338081) (lf 6510338081)) (node (lf 3162395) (lf 909808494495481876) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3178841) (lf 882809991575666724) (lf 188423)) (node (lf 10846928735012479320070) (lf 117658213859356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614661) (lf 123158724870216) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900334283) (lf 137999850078246) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1695903) (lf 10469212171) (lf 122059750096976) (lf 1695903)) (node (lf 8707709976289488437388) (lf 131952938975276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 128657893703776) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 1130525565549002822) (lf 974899) (lf 974899))) (node (node (lf 100615582834835) (lf 16107044871) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 8412697181293080428596) (lf 1482805) (lf 1482805)) (node (lf 6376087627) (lf 8855491124144743727206) (lf 6376087627) (lf 6376087627)) (node (lf 17249018049) (lf 738667310608580620) (lf 17249018049) (lf 17249018049))) (node (node (lf 103364630315148) (lf 8855401009271242670104) (lf 103364630315148) (lf 103364630315148)) (node (lf 5570601027) (lf 14630469690) (lf 5570601027) (lf 5570601027)) (node (lf 6778806339) (lf 1130512368188047382) (lf 6778806339) (lf 6778806339)) (node (lf 3162407) (lf 130851950936086) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3424565) (lf 108861986488346) (lf 286731)) (node (lf 53330676293657) (lf 774704902915325980) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 1080990361923141690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 137999849668640) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3359083) (lf 936839987864404006) (lf 106507)) (node (lf 1351817) (lf 9150611967044938924060) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385788735498) (lf 1080973870188331080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 16443113520) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 936845489248239752) (lf 94567329153068) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416622125) (lf 7379517383576880857140) (lf 35737416622125) (lf 35737416622125)) (node (lf 8855446076609906933904) (lf 8412697199984778100822) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007269) (lf 7453250292487068925960) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233365) (lf 1053968763756265479) (lf 48930482233365) (lf 48930482233365)) (node (lf 100617327796375) (lf 8043681236124437119030) (lf 100617327796375) (lf 100617327796375)) (node (lf 794653) (lf 1130500272620437512) (lf 794653) (lf 794653)) (node (lf 3178761) (lf 675621313871790100) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3473729) (lf 93464394285088) (lf 1335435)) (node (lf 12013887651) (lf 100066027552796) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 105561572606016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 1130496975964553252) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 111062486171696) (lf 6346382602072256233604)) (node (lf 1053937981860438154) (lf 8633895976193365557292) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5167996941) (lf 1053962166686400588) (lf 5167996941) (lf 5167996941)) (node (lf 132507192090799) (lf 16443326538) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161240211) (lf 1008916274136809479) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 8043645206227906461748) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 8634085152666482901082) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 891787498916200456) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738740763) (lf 819738700165857304) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 12214845494) (lf 12953559213) (lf 12953559213)) (node (lf 123710025162959) (lf 1130493675819008012) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293455) (lf 792714904183635988) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 114355115524128) (lf 4630814725)) (node (lf 12148121765) (lf 8412616103305648078876) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 1035933475868033088) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876169) (lf 1103478676869480486) (lf 1876169) (lf 1876169))) (node (node (lf 1187979) (lf 85771235328007) (lf 114362363281476) (lf 1187979)) (node (lf 103915460059277) (lf 8486403088396713525292) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 131955757547606) (lf 7449862223) (lf 7449862223)) (node (lf 16175194321) (lf 134706147868782) (lf 16175194321) (lf 16175194321))) (node (node (lf 6641530511650192507012) (lf 14362435670) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 8855473106447699329120) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105581) (lf 855768600991186956) (lf 2105581) (lf 2105581))) (node (node (lf 1946378261) (lf 119856968712216) (lf 1946378261) (lf 1946378261)) (node (lf 21475368992) (lf 1008916274136809530) (lf 21475368992) (lf 21475368992)) (node (lf 6510288929) (lf 16442884116) (lf 6510288929) (lf 6510288929)) (node (lf 3293467) (lf 855768601662275606) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1237127) (lf 3342681) (lf 936838888352776228) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 126454307012636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 131954818023496) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234498250) (lf 1130500274902138922) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1140957193) (lf 1035913685531148316) (lf 891820491110137924) (lf 1140957193)) (node (lf 7449485359) (lf 8412697176895033917484) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 126459138850916) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023669) (lf 138002265997386) (lf 2023669) (lf 2023669))) (node (node (lf 118209782161559) (lf 16644104312) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347742228) (lf 981883683269722164) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107521051) (lf 1117019159881777254) (lf 6107521051) (lf 6107521051)) (node (lf 1157561459784024256) (lf 765688908372852748) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 6375612447) (lf 8634058094784834912280) (lf 6375612447) (lf 6375612447)) (node (lf 5570650179) (lf 15704342586) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 137998776336406) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 882787996242837526) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3408183) (lf 122056126218266) (lf 548899)) (node (lf 87046201075363972919820304) (lf 9150359765465805717532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 109964384813188) (lf 131949851967546) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029808136231) (lf 2007072) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 3162479) (lf 108863060230186) (lf 1155211)) (node (lf 58827831877675) (lf 1035913684658733084) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 15301640268) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574767) (lf 1103490772168654896) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570207763) (lf 1116991672963498036) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 8412535051706494795828) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151123) (lf 9150566962934502342742) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 111059801817096) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122707067016) (lf 1080992562758418538) (lf 84122707067016) (lf 84122707067016)) (node (lf 855784546461073558) (lf 1053942375476985910) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701915) (lf 1103489669972656136) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 693635712381304852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3195205) (lf 13959299104) (lf 1597603)) (node (lf 55528357404707) (lf 900805692213379100) (lf 55528357404707) (lf 55528357404707)) (node (lf 118211393167559) (lf 125357211287616) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711999717) (lf 138001461313572) (lf 16711999717) (lf 16711999717))) (node (node (lf 774704907278172292) (lf 3449251) (lf 882809992380973104) (lf 774704907278172292)) (node (lf 26941055131685) (lf 981879282807029804) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167947789) (lf 1053965465221333068) (lf 5167947789) (lf 5167947789)) (node (lf 1080995317913796782) (lf 2007128) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004465171) (lf 109960223506504) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 109963242962996) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 8634103167064992415834) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 855765302456254476) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 963853888912834584) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 9150566945342316298294) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708973774) (lf 16442818572) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227925) (lf 111060607123476) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 93469494558756) (lf 13221568645)) (node (lf 15369412773) (lf 900805695837372444) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 981894675969966152) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664420122824) (lf 138001461329958) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1695889) (lf 10201686040) (lf 114362497499206) (lf 1695889)) (node (lf 130304007577741) (lf 1008900880974053420) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 125358956118106) (lf 16040730831) (lf 16040730831)) (node (lf 16175177937) (lf 1103496271069052996) (lf 16175177937) (lf 16175177937))) (node (node (lf 810733704834072708) (lf 15033171979) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959840803) (lf 131953475846196) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769417) (lf 1080987064327864416) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941693) (lf 747674506507845644) (lf 1941693) (lf 1941693))) (node (node (lf 1946329101) (lf 128653061865496) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151792) (lf 622650) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668560) (lf 1130494776001740822) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244321) (lf 936831191234117654) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9739988966106397196292) (lf 3277151) (lf 107763280150566) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 10470015004) (lf 12282355879) (lf 12282355879)) (node (lf 13490495625) (lf 9150548940839411433544) (lf 13490495625) (lf 13490495625)) (node (lf 9224444022773874507946) (lf 1103489672254357546) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 2214731785) (lf 85771236130844) (lf 936857586895552582) (lf 2214731785)) (node (lf 11879702699) (lf 9150566939844758159404) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 15301853284) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056439) (lf 138002668650576) (lf 2056439) (lf 2056439))) (node (node (lf 7895918115861830975622) (lf 1008923970718318603) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 1080962875072053300) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066907) (lf 1117024657439916144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 12751831052) (lf 3219847) (lf 3219847))) (node (node (lf 10671579287) (lf 8855446045267516456984) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 981902372551442490) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1130493676758532122) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 738675003700281370) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 738675007189975066) (lf 90117)) (node (lf 14966841503) (lf 1026904286380720152) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1080983764853276730) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 138001461231642) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9731907717) (lf 3424613) (lf 122056931524646) (lf 9731907717)) (node (lf 11208532105) (lf 8855419025868775440412) (lf 11208532105) (lf 11208532105)) (node (lf 58829174317131) (lf 1008916276150272072) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177901) (lf 1130514568553513002) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 981879282806915079) (lf 130854635290712) (lf 5436219409)) (node (lf 12819226795) (lf 1026915281496997932) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353737) (lf 131957099724906) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 82472499068936) (lf 2056403) (lf 2056403))) (node (node (lf 18143619768341) (lf 1053962168901124186) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098981675319459988) (lf 1116992771199549494) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1126021967331803290) (lf 1130488177992351752) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3318163) (lf 130851279847436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335429) (lf 3440955) (lf 909811793030365210) (lf 1335429)) (node (lf 2885984291) (lf 8264952078723155656732) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 138002265882656) (lf 15504007367) (lf 15504007367))) (node (node (lf 42334217805837) (lf 3408241) (lf 882809991978319914) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 8043591158634331406380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173196812426) (lf 1032268) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826438324271) (lf 138000521166896) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403094675) (lf 1138746) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 12080070708) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 9150593984532266614870) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 882809989696618504) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268868744) (lf 9150287705672744402968) (lf 10268868744) (lf 10268868744)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 1130517864806744072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260685) (lf 90169885884436) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 108864402407456) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 864776895462899740) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023109831) (lf 12885934144) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974503) (lf 1130514568150859812) (lf 1974503) (lf 1974503))) (node (node (lf 647185) (lf 3416479) (lf 13557547082) (lf 647185)) (node (lf 1351104630041640972) (lf 7379562415175108132908) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 1117024657037197388) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 16846274670) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 131950455947340) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460881) (lf 12080218164) (lf 12953460881) (lf 12953460881)) (node (lf 999917328870719638) (lf 1035947769519194202) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477940) (lf 7305586270103599759372) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 981870491076804746) (lf 9150485864056349065240) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935550638) (lf 1080963974583681078) (lf 105565935550638) (lf 105565935550638)) (node (lf 1004422578034032798) (lf 1130514566540247052) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277079) (lf 104463537471508) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 114360215797796) (lf 13221666949)) (node (lf 1368103) (lf 1080949679992700956) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 109959619117128) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630361895557480490) (lf 1130514568285077542) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 810733704162213916) (lf 13556711498) (lf 1433735)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 14630764634) (lf 16040714439) (lf 16040714439)) (node (lf 141303419117745) (lf 1130517868967493702) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84023517438318590189256710) (lf 15435874311) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 8412679166894570913844) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438467608) (lf 8855491123045232099428) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 210015244632158) (lf 936825693675978764) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 103364630364308) (lf 8265105198911463276568) (lf 103364630364308) (lf 103364630364308)) (node (lf 1597507) (lf 131948912148538) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 16845553686) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 114359276273686) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3326257) (lf 8781415875692177211418) (lf 155655)) (node (lf 35736342732825) (lf 9150666008041444212760) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505150531) (lf 1053967664244621370) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676933) (lf 134700509888538) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490069641) (lf 3408231) (lf 1071961176059789350) (lf 13490069641)) (node (lf 1368201) (lf 9150593952646429409308) (lf 1368201) (lf 1368201)) (node (lf 99739700883462732043010058) (lf 1035937873914544200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 1130525563669954602) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 1053936880133685292) (lf 7674755370644922777670) (lf 11879456905)) (node (lf 16040583343) (lf 8855491092258906521644) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 16107159664) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 104462731706376) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233367) (lf 119856096591962) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512780695877238806) (lf 8633941017687197483062) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745549) (lf 1103473177297993736) (lf 745549) (lf 745549)) (node (lf 3482023) (lf 1071961174314958860) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3375425) (lf 936839987327189024) (lf 1335431)) (node (lf 12013838499) (lf 819740897981153308) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1008911876090331200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 138003608223776) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136398098442) (lf 3359091) (lf 882798991359115306) (lf 81000834017453136398098442)) (node (lf 129204361715875) (lf 819749694074175532) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 117656200593484) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361574202983892762670) (lf 16443277380) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013723795) (lf 12885426183) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 98964502691892) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 1117010363788755030) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 1071961174046523400) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437539397651) (lf 9150359763266782461976) (lf 32437539397651) (lf 32437539397651)) (node (lf 172627285327898) (lf 128655075131446) (lf 172627285327898) (lf 172627285327898)) (node (lf 123710025195735) (lf 1130485979237498892) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 7453250299084138692628) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 130854635290656) (lf 4630618117)) (node (lf 15369281699) (lf 109961632350236) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 8855464081656258527296) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175112393) (lf 1103512761596231716) (lf 16175112393) (lf 16175112393))) (node (node (lf 647199) (lf 3441023) (lf 15973466222) (lf 647199)) (node (lf 103915460059301) (lf 109962706092076) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 125358687682646) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792661942320) (lf 138002669486160) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 99516339658901) (lf 14362001415) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497320592) (lf 98964502839348) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798001593970114710) (lf 1080983765792981082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056429) (lf 6125012663782550487052) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236557) (lf 1080947480969445400) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 105561572507706) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018385) (lf 1103472078591655956) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 936830092259754004) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3211609) (lf 104464611213348) (lf 319495)) (node (lf 10847144907794593103878) (lf 119857237147676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 125357748158536) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962059) (lf 1103503965637296166) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695919) (lf 10470121500) (lf 130855843250256) (lf 1695919)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 131956428636256) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 1130534361642156102) (lf 811091) (lf 811091))) (node (node (lf 118207768879251) (lf 16107044875) (lf 118207768879251) (lf 118207768879251)) (node (lf 29140480991253) (lf 8486484157588052852788) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376087579) (lf 9150639029324633423974) (lf 6376087579) (lf 6376087579)) (node (lf 17248952545) (lf 91268860657676) (lf 17248952545) (lf 17248952545))) (node (node (lf 1302559) (lf 9150548914451132366872) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 15033172026) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1130514567211335702) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 909831588400414742) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3473717) (lf 111061009776666) (lf 548875)) (node (lf 87045020344130017658339344) (lf 94568469331996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 126452293746746) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365639) (lf 138000118136864) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 221195) (lf 3391851) (lf 96768432144426) (lf 221195)) (node (lf 1450121) (lf 1026906485403975708) (lf 1450121) (lf 1450121)) (node (lf 120410416439491) (lf 14362001484) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856897103) (lf 16845766704) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 12080021511) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 100067638165556) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898621072) (lf 8486484176279750525014) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007221) (lf 12751798280) (lf 2007221) (lf 2007221))) (node (node (lf 48929945329673) (lf 1053968765970890854) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 8265042165009354391606) (lf 105015642742935) (lf 105015642742935)) (node (lf 630813) (lf 16442785800) (lf 630813) (lf 630813)) (node (lf 3211529) (lf 6051225691885624573972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3522881) (lf 1556512) (lf 1597579)) (node (lf 15235113123) (lf 8633895967397272535068) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 117660629778496) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 1130500274499485732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 702640716170477700) (lf 3375481) (lf 114361021104176) (lf 702640716170477700)) (node (lf 1053936882281627786) (lf 819749698637578284) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436448837) (lf 1080983764853276748) (lf 5436448837) (lf 5436448837)) (node (lf 131407411994831) (lf 16845979722) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 1026930675532202056) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 8486367063997741006900) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 8855446081551400173658) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 936823495189987336) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 100065759117336) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559197) (lf 8486466144289054965814) (lf 12953559197) (lf 12953559197)) (node (lf 123710025162911) (lf 1130494775330652172) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326223) (lf 12751896596) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 1071971067906097184) (lf 9463472261)) (node (lf 11611185285) (lf 8486403079600620503068) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 1053947874377547840) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040049) (lf 1130500274633703462) (lf 2040049) (lf 2040049))) (node (node (lf 1187975) (lf 702645114081869848) (lf 13154058308) (lf 1187975)) (node (lf 130303739125901) (lf 900814491930394668) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 136353804124246) (lf 14027448523) (lf 14027448523)) (node (lf 16175194289) (lf 138004682752110) (lf 16175194289) (lf 16175194289))) (node (node (lf 702645114753925252) (lf 14630871130) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882121) (lf 1035951068054077536) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105533) (lf 7453178237092054122508) (lf 2105533) (lf 2105533))) (node (node (lf 18143888187405) (lf 123155503644696) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 1080973869248479290) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510223393) (lf 16845537300) (lf 6510223393) (lf 6510223393)) (node (lf 3326235) (lf 693636811892932630) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1368199) (lf 3162463) (lf 93469628776486) (lf 1368199)) (node (lf 11745419427) (lf 128653330300956) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 136352864600136) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234498218) (lf 16443064362) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 2214731789) (lf 1080949681804935196) (lf 936856487383924804) (lf 2214731789)) (node (lf 3154468903) (lf 8486484153190006341676) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 128658162139236) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 1130525565817438282) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 16643981323) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995749) (lf 1008905281033994292) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909840411) (lf 9150666053121420951658) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 96766418878476) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 981868290106933272) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 16107044922) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1130525562327777302) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 891795195497594902) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 130852219371546) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 6715425576528734748700) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026930679425286276) (lf 900825483691229248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219142) (lf 2056224) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1269899) (lf 3244399) (lf 111062083518506) (lf 1269899)) (node (lf 58827831894059) (lf 1116978477951549468) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173398212802) (lf 15435874380) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 69826438324327) (lf 1130512369932877872) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 98964502642695) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 819754096684089396) (lf 62125695672337) (lf 62125695672337)) (node (lf 12470404365078690807826) (lf 981902374967394390) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 114358336749576) (lf 8121147479) (lf 8121147479))) (node (node (lf 84122707067016) (lf 1117021359777448042) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107989974220161190) (lf 1080963973643862070) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701911) (lf 1103490769484300296) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 738671705165398036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 720928) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 85767007715356) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023060679) (lf 126456722931776) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023753) (lf 1103489671851704356) (lf 15504023753) (lf 15504023753))) (node (node (lf 139275) (lf 3473785) (lf 104465416519728) (lf 139275)) (node (lf 26941055131661) (lf 1035922479140782124) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 1117015860944044108) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8855513644349823500462) (lf 2056280) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004497941) (lf 1138764) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 8043681235024925491252) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068487) (lf 8855464095949909688410) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716307161176) (lf 666609716570521612) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120407060603027) (lf 105563317338136) (lf 120407060603027) (lf 120407060603027)) (node (lf 864795044384964764) (lf 981884782781349942) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8265145767599913156766) (lf 16845471756) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277077) (lf 114359142055956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 765702102512386084) (lf 10000375941)) (node (lf 15369281669) (lf 10469605404) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 1008916274136842312) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 1103489671985922086) (lf 1925227) (lf 1925227))) (node (node (lf 1302667) (lf 963853892201398296) (lf 13288276038) (lf 1302667)) (node (lf 103915460010125) (lf 94566456328236) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 126458467762266) (lf 13893198023) (lf 13893198023)) (node (lf 16175177905) (lf 134703328460868) (lf 16175177905) (lf 16175177905))) (node (node (lf 810733705035423876) (lf 15033524320) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3959840787) (lf 136351522422836) (lf 3959840787) (lf 3959840787)) (node (lf 53332287234073) (lf 1117015861346893920) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058959936815292) (lf 765688905285763084) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 86322065875085) (lf 131951596797976) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441922748) (lf 119852807847994) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101313232) (lf 1130496975025029142) (lf 15101313232) (lf 15101313232)) (node (lf 3277089) (lf 91269531746326) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 108862791794726) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 8043744272225569259548) (lf 15503581351) (lf 15503581351)) (node (lf 14027399305) (lf 9150566955237920948296) (lf 14027399305) (lf 14027399305)) (node (lf 16175177963) (lf 1130511270018580522) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 810742500255236140) (lf 108864402554950) (lf 3288473609)) (node (lf 11879702695) (lf 981879285223211052) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 128658296356966) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023651) (lf 1130525566220091472) (lf 2023651) (lf 2023651))) (node (node (lf 7896026202252887867526) (lf 1008926172627337306) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098981675319574692) (lf 900819985864540214) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122610245001371) (lf 1103458883646619656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 107761535320076) (lf 3227907) (lf 3227907))) (node (node (lf 12819095707) (lf 9150593950447406153752) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1008926169741606970) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 1130494776270176282) (lf 15772442819) (lf 15772442819)) (node (lf 3260715) (lf 10335027226) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 91269800181786) (lf 155653)) (node (lf 18144022470681) (lf 8634112137980363456536) (lf 18144022470681) (lf 18144022470681)) (node (lf 8338874188302428700867) (lf 119855223881786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 1130512368456482842) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 10268778629) (lf 3457381) (lf 130853024677926) (lf 10268778629)) (node (lf 1368229) (lf 9150566931048665137180) (lf 1368229) (lf 1368229)) (node (lf 50032947060803) (lf 1026930674659786824) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 1130517867088445482) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 981879286095626284) (lf 891820484265033796) (lf 9731940489)) (node (lf 16040452267) (lf 8634112148975479734316) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 136355146301546) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056371) (lf 855766401699463176) (lf 2056371) (lf 2056371))) (node (node (lf 13745439023113) (lf 1080983764853276679) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 134699301470216) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326211) (lf 882809989965053964) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597573) (lf 3473723) (lf 1071941381092212762) (lf 1597573)) (node (lf 2886000675) (lf 8412526031313100505116) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 900825487046672448) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577847527) (lf 138002668584992) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 104465013866538) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8486313016404165951532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 981902372551442508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291535) (lf 1130525564072607792) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013707411) (lf 128652189450298) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 981883680853540916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 1026938371241181270) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 891817188951375880) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 94568200896536) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 123157516910646) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 134699301928968) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293453) (lf 738671708655091732) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 111063425695776) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 105563585773596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7896134315035445444742) (lf 963875881829974080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999689) (lf 134701180977188) (lf 16711999689) (lf 16711999689))) (node (node (lf 253963) (lf 3359103) (lf 13960200272) (lf 253963)) (node (lf 97318390292645) (lf 105564659515436) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 131949851967564) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 138001864179780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 131950724382796) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174817457) (lf 963869282075770932) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553951382) (lf 8855491117547673960538) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 8781325796003048243212) (lf 2056427) (lf 2056427))) (node (node (lf 981871590588432522) (lf 900803496814116888) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550622) (lf 105558217064506) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843297) (lf 1130517865075179532) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 882786896731209748) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 11006574628) (lf 13221798021)) (node (lf 56628540137507) (lf 1116978477548535836) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460473106039095364) (lf 117661166649416) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407546245347) (lf 1130517866820010022) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695879) (lf 85765799510027) (lf 130855440597066) (lf 1695879)) (node (lf 8707709976289488486540) (lf 126455380754476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 125359358771296) (lf 16040845519) (lf 16040845519)) (node (lf 9445818464107209818288) (lf 134703462678598) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517546408279848181766) (lf 15435874315) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 963869284760207412) (lf 12282388627) (lf 12282388627)) (node (lf 103972048137830297584074776) (lf 1053967665586847844) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17249018097) (lf 76971719786508) (lf 17249018097) (lf 17249018097))) (node (node (lf 103364630364300) (lf 8412679151501408124952) (lf 103364630364300) (lf 103364630364300)) (node (lf 4765294659) (lf 8456339514) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 138001461198870) (lf 6913040483) (lf 6913040483)) (node (lf 3260709) (lf 10067050518) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 792718202718519322) (lf 548871)) (node (lf 53328528777241) (lf 1116976278928293912) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 125352782102586) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 1130525562596212762) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490135177) (lf 3424615) (lf 882796792335859750) (lf 13490135177)) (node (lf 11879620745) (lf 1008892086894460956) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 1053952272424058952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 1103512761998884906) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940553) (lf 1080958477897957420) (lf 999913472794493008) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 1053936879261270060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080978823360086160) (lf 16644030584) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9224480056518695862450) (lf 738665111585325064) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48929945346057) (lf 1080989264223535204) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 900819986133090358) (lf 105015642841255) (lf 105015642841255)) (node (lf 745501) (lf 1130496974085505032) (lf 745501) (lf 745501)) (node (lf 3547567) (lf 891789697939456012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3408193) (lf 909820588183601184) (lf 1597575)) (node (lf 15235063971) (lf 7379517370382741323804) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 1035933474257207360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 138004682096672) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 3391859) (lf 909820589123387434) (lf 95118293082253)) (node (lf 783720904639398026) (lf 7379517379178834346028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167996997) (lf 1026940568519524428) (lf 5167996997) (lf 5167996997)) (node (lf 132507192090855) (lf 16443293766) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 12886040640) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 7379562419573154644020) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 8412724223781565628506) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 7674728314962298044424) (lf 16712130775) (lf 16712130775))) (node (node (lf 50029725442067) (lf 810731499703140376) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 131953610063926) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 1130488178260787212) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 765693306419363860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 111056580591648) (lf 2483200005)) (node (lf 99517413499043) (lf 8043681221830785957916) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 1026926276613275712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974501) (lf 1130534359360454692) (lf 1974501) (lf 1974501))) (node (node (lf 647215) (lf 3473791) (lf 108864805060676) (lf 647215)) (node (lf 95119232770189) (lf 8043681230626878980140) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 126458199326806) (lf 6375989319) (lf 6375989319)) (node (lf 202317723467824) (lf 16845881432) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 99516071190661) (lf 14362402902) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1117012562812010586) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056381) (lf 6272586616372495335436) (lf 2056381) (lf 2056381))) (node (node (lf 2214830107) (lf 1116976278525280280) (lf 2214830107) (lf 2214830107)) (node (lf 1581121) (lf 109956263641146) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 1103473178103300116) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 1071938082557329428) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3227993) (lf 1071961175925571620) (lf 581639)) (node (lf 10847144912192639614982) (lf 123155772080156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 126457259802696) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962027) (lf 1130525563401519142) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7600842271574581133446) (lf 981870490002604060) (lf 14898937944) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 11543756844) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 136354475212896) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 1130517869235929162) (lf 811059) (lf 811059))) (node (node (lf 100615985504407) (lf 16107266160) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347856932) (lf 8855419039062914973748) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107586635) (lf 9150666050922397696102) (lf 6107586635) (lf 6107586635)) (node (lf 17248952513) (lf 93467883945996) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214846491) (lf 963853891597418520) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 15301640250) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 1130517865746268182) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 936853186164686870) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 114359544709146) (lf 286739)) (node (lf 87046200935750735069642768) (lf 8043555121041219354652) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 1080992560946430010) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365607) (lf 134701985955872) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 352267) (lf 3441003) (lf 792726998811541546) (lf 352267)) (node (lf 96768164659336) (lf 8634112140179386712092) (lf 96768164659336) (lf 96768164659336)) (node (lf 129206509461699) (lf 14630469708) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856897071) (lf 138001461411888) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 12080021515) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 7896026217641687826484) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 8634058128869695373398) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233353) (lf 1117019160754192486) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322663) (lf 900819989488533558) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 16845438984) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 84672327663636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3547567) (lf 13288128544) (lf 1335443)) (node (lf 8338730055520019054755) (lf 9150404801462079504412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 119859653066816) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 16443015204) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774698310208405636) (lf 3408249) (lf 11811881008) (lf 774698310208405636)) (node (lf 1053937981793255562) (lf 900814488306401324) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 119855223881804) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 16443375696) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 15944596496403) (lf 1053952273296474184) (lf 15944596496403) (lf 15944596496403)) (node (lf 132504104607919) (lf 864790092957876276) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 9150593986731289870426) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 6051198665889813790732) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 7896026202248525037592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058221) (lf 963870384271835190) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099727) (lf 1130496974353940492) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178773) (lf 107762072190996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 130849266401312) (lf 10000343173)) (node (lf 15369347237) (lf 8633977032190565351452) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 1080969472141819968) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974473) (lf 16443031590) (lf 1974473) (lf 1974473))) (node (node (lf 1302673) (lf 83572212318232) (lf 122058944790596) (lf 1302673)) (node (lf 97318390243469) (lf 11543347244) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 14362329174) (lf 14027448519) (lf 14027448519)) (node (lf 141303419363537) (lf 1103490773510832196) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 810733705035423890) (lf 15033171975) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (node (lf 48934106505241) (lf 8855491120846208843872) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007277) (lf 693631314334793740) (lf 2007277) (lf 2007277))) (node (node (lf 2214830101) (lf 125354526933016) (lf 2214830101) (lf 2214830101)) (node (lf 106115691421873) (lf 1117002666804314170) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332287299617) (lf 1130488178931875862) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 10066591766) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3211615) (lf 96768163708966) (lf 1630343)) (node (lf 12282290339) (lf 131951865233436) (lf 12282290339) (lf 12282290339)) (node (lf 14027399365) (lf 13422805064) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 16845717546) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473613) (lf 1116978478823964700) (lf 107764890927172) (lf 3288473613)) (node (lf 7449468971) (lf 8634058105779951190060) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 131956697071716) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 1130534361910591562) (lf 2007251) (lf 2007251))) (node (node (lf 118209782210711) (lf 1032203) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996995733) (lf 1026919679543509044) (lf 103915996995733) (lf 103915996995733)) (node (lf 50033349713947) (lf 1080992561886003306) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 7674638245168773726220) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 8486511163792654336024) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 16643981370) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 1130534358420930582) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 7674755344256643710998) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 882809990904578074) (lf 1106053)) (node (lf 87046201075363972785569808) (lf 7379508363183486566428) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1026930679425286276) (lf 109964048269376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219110) (lf 16845881376) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1400971) (lf 3285391) (lf 114360618450986) (lf 1400971)) (node (lf 58827831861283) (lf 810742494819418156) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982089117834) (lf 15704342604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833871) (lf 1130514568956166192) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570224147) (lf 12214951990) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446929) (lf 864790088797077556) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698602707) (lf 8412724221582542372950) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 9127526408) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268885140) (lf 1117024658312331376) (lf 10268885140) (lf 10268885140)) (node (lf 1107989974220161174) (lf 1116992771199696950) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825364451415) (lf 1103492968507588616) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 9932374036) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3342661) (lf 14898937888) (lf 1089541)) (node (lf 55528894341157) (lf 10469457948) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 128655746220096) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892581) (lf 1103490771363348516) (lf 1892581) (lf 1892581))) (node (node (lf 139271) (lf 3539321) (lf 1071961176730878000) (lf 139271)) (node (lf 24741897609229) (lf 1053936877918699564) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 123153758814284) (lf 1695823) (lf 1695823)) (node (lf 1080995317913600174) (lf 16443490398) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 29138736029701) (lf 123151745384455) (lf 29138736029701) (lf 29138736029701)) (node (lf 106114751766673) (lf 8265042163909842763828) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 1026940570264436826) (lf 122609976533143) (lf 122609976533143)) (node (lf 25233924214) (lf 675616912067182604) (lf 25233924214) (lf 25233924214))) (node (node (lf 711654513434574986) (lf 109961363914776) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372719) (lf 1008906380545622070) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708973726) (lf 138001461116940) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162391) (lf 9932832788) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 792723700276658212) (lf 11074117765)) (node (lf 125906229502117) (lf 963856087936237596) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 1035937872303718472) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 1103490771497566246) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 1026904287253135384) (lf 122059079008326) (lf 1433739)) (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 128657491050586) (lf 14966972619) (lf 14966972619)) (node (lf 132507057660081) (lf 138001863344196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 15301640199) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 12080627764) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 8634112179761805312100) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640414) (lf 9395503116) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 103914386186389) (lf 136349643374616) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151792) (lf 123151745384506) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17181712606) (lf 1103478675795738646) (lf 17181712606) (lf 17181712606)) (node (lf 3326241) (lf 12751912982) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 111061815083046) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 8634040082585348653084) (lf 15503646887) (lf 15503646887)) (node (lf 936859236700815496) (lf 981894678385999944) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726117) (lf 1103490771766001706) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 819749693805658119) (lf 114361960693840) (lf 5435957257)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298454544) (lf 131956831289446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 1130534362313244752) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551489900678) (lf 1035947770123173978) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1098981675319574676) (lf 12214288438) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 120410684874907) (lf 1103464381204840456) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 111060070252556) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 1008889887871205400) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1026940568519524410) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 1130496975293464602) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 104463939665946) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 7453250302382673575962) (lf 286725)) (node (lf 35736342749213) (lf 9150620972045170425880) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 1035951066443415610) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 1130514567479771162) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 13490004101) (lf 3539301) (lf 882809991709884454) (lf 13490004101)) (node (lf 11879637129) (lf 981870489130188828) (lf 11879637129) (lf 11879637129)) (node (lf 58829979623499) (lf 8634112164368642523208) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080994218402152620) (lf 138000118513706) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11879456909) (lf 1035922481624170540) (lf 936856480538820676) (lf 11879456909)) (node (lf 12819226791) (lf 8855473077860397006892) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 15704506474) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 675614716802023432) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346069) (lf 1080983766665396314) (lf 48929945346069) (lf 48929945346069)) (node (lf 1396180759362289702) (lf 864791189114060854) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224371956382669815962) (lf 137997836353544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 909831587729326092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3522875) (lf 11140382752) (lf 1138823)) (node (lf 3422904355) (lf 9150395794262824747036) (lf 3422904355) (lf 3422904355)) (node (lf 56630687899719) (lf 12885524544) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 16442392608) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 1071961176328224810) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 8855247897879028072492) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 1035945568885194828) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 2007230) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 131950724382778) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 1035926877187293236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 981902380672499858) (lf 1035945570495938646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 936853185225162760) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437673631771) (lf 7895981166252251250712) (lf 32437673631771) (lf 32437673631771)) (node (lf 172627285393450) (lf 125356540198966) (lf 172627285393450) (lf 172627285393450)) (node (lf 105785658228184424395685918) (lf 137997836812296) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326221) (lf 91269397528596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 114361960628256) (lf 1409392645)) (node (lf 11611185315) (lf 8265006121918684200988) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 8412697187890150195264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040039) (lf 1103503965503078436) (lf 2040039) (lf 2040039))) (node (node (lf 385031) (lf 3383707) (lf 1556568) (lf 385031)) (node (lf 97318390292621) (lf 8043645201829859950636) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 119861129461846) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713616) (lf 138001998397510) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516339626131) (lf 136348770959436) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686353) (lf 1008905279020564532) (lf 16174686353) (lf 16174686353)) (node (lf 1108003719927611542) (lf 9150639022727563657306) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056411) (lf 693631310576697356) (lf 2056411) (lf 2056411))) (node (node (lf 1286173) (lf 10201169944) (lf 1286173) (lf 1286173)) (node (lf 105565935485086) (lf 12885426234) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338129) (lf 134699570364428) (lf 6510338129) (lf 6510338129)) (node (lf 3326231) (lf 891794095985967124) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3359063) (lf 130852890460196) (lf 73735)) (node (lf 56628540203047) (lf 85770363306012) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460473106039095304) (lf 119860189937736) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 131407546245291) (lf 134701315194918) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433759) (lf 10469212167) (lf 13959364688) (lf 1433759)) (node (lf 8707709974640019669132) (lf 128654404042796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 126458870415456) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 138001997561926) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 15436177510) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 819754100241744018) (lf 8265123228703135580212) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1794139) (lf 1080989263351119972) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 1071933684510359564) (lf 17249018081) (lf 17249018081))) (node (node (lf 846763051944411276) (lf 8634040080386325397528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 14362001466) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1103489670912180246) (lf 7181475939) (lf 7181475939)) (node (lf 3309861) (lf 122055857782806) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 12751945754) (lf 155659)) (node (lf 53330676293661) (lf 7379472334386467536924) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953832472922519257092) (lf 1053968763756265530) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074083391570215076) (lf 1130534358689366042) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7379382255801213173892) (lf 3457383) (lf 891803991590617126) (lf 7379382255801213173892)) (node (lf 1450149) (lf 8855464061865049227292) (lf 1450149) (lf 1450149)) (node (lf 99740291233317385855918090) (lf 9150666034429723279432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 1130534359763107882) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 1080958477025542188) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670224) (lf 8265123247394833252438) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2040053) (lf 91268592222216) (lf 2040053) (lf 2040053))) (node (node (lf 18143619751945) (lf 1117018061242564708) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 109963377180726) (lf 105015642841239) (lf 105015642841239)) (node (lf 794701) (lf 1103478674856214536) (lf 794701) (lf 794701)) (node (lf 3383707) (lf 82473304375316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3440961) (lf 936842186350477344) (lf 1204363)) (node (lf 11476983971) (lf 819740899189112860) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 1080969471202000960) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 1130494776941264932) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293049477) (lf 3473779) (lf 108863462883376) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 100067101294636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 1035947767908483148) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090831) (lf 16845946950) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013756563) (lf 963880280480464968) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 105565196386356) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 8486511200076538052698) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 882780299661443080) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 98966247473176) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 136351656640566) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195679) (lf 137998104789004) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 96766955749396) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 1071967769371164704) (lf 4630683653)) (node (lf 125906229436579) (lf 8265042150715703230492) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 8634112159970596012096) (lf 1646665) (lf 1646665)) (node (lf 2040037) (lf 1130496976098770982) (lf 2040037) (lf 2040037))) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 111063828348996) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 8265042159511796252716) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 128657222615126) (lf 7449731143) (lf 7449731143)) (node (lf 16175194349) (lf 138003609010270) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626117) (lf 14362001419) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1026943868799320160) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105589) (lf 84671790792716) (lf 2105589) (lf 2105589))) (node (node (lf 15944730714125) (lf 117657945423896) (lf 15944730714125) (lf 15944730714125)) (node (lf 21475369008) (lf 13422362682) (lf 21475369008) (lf 21475369008)) (node (lf 53332689952801) (lf 1103478675661520916) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 84672461881366) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 3277145) (lf 891802892078989348) (lf 1122439)) (node (lf 10847144912193109417990) (lf 125354795368476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399367) (lf 128656283091016) (lf 14027399367) (lf 14027399367)) (node (lf 131407411765419) (lf 1103512761730449446) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 1026906486276390940) (lf 15972810840) (lf 1187857)) (node (lf 3288719399) (lf 8265123224305089069100) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 15033417824) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666396739890462770) (lf 134703731114058) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118208171548823) (lf 16643981319) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347856916) (lf 9150566944242804670516) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107586587) (lf 1080990362862747750) (lf 6107586587) (lf 6107586587)) (node (lf 17248821441) (lf 7453250294686092181516) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 8265123213309972791320) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 15435874362) (lf 6644359235) (lf 6644359235)) (node (lf 15772459235) (lf 134700241453078) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 104463671689238) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 10335485978) (lf 548883)) (node (lf 87046201075363972919820312) (lf 8486276978811053899804) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 125357748953282) (lf 128651317035066) (lf 125357748953282) (lf 125357748953282)) (node (lf 65428391780391) (lf 138000520839200) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 614411) (lf 3457387) (lf 12752076842) (lf 614411)) (node (lf 1400875) (lf 8855473069064303984668) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 15033172044) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574799) (lf 1103489672657010736) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 12080734260) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 8043600170231632674868) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151171) (lf 8855419057754612645974) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 108860778528776) (lf 8523817079) (lf 8523817079))) (node (node (lf 84122774184073) (lf 1080992560946429959) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322647) (lf 12214435894) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 138001461084168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 855768601528057876) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3178821) (lf 13556596768) (lf 1597587)) (node (lf 1351717) (lf 819740902544556060) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 123158187999296) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175128805) (lf 16845668388) (lf 16175128805) (lf 16175128805))) (node (node (lf 774704907479523466) (lf 3424633) (lf 130853695766576) (lf 774704907479523466)) (node (lf 1417261) (lf 11543199788) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 1026943867054456908) (lf 5436448781) (lf 5436448781)) (node (lf 1080995317913796814) (lf 16846028880) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 29138736029715) (lf 1117002667811340360) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460909) (lf 900818886621462580) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631447) (lf 1008926171754922074) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028512710705334) (lf 81373255860236) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85232590831888008332066826) (lf 10201022488) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058205) (lf 8412697182392592056374) (lf 12685058205) (lf 12685058205)) (node (lf 122610245099679) (lf 1130500272888872972) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195157) (lf 108861583835156) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 91270471270436) (lf 11074084997)) (node (lf 12148056197) (lf 9150485866255372320796) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 13422395464) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040009) (lf 16845684774) (lf 2040009) (lf 2040009))) (node (node (lf 1433745) (lf 10201653272) (lf 130855037943876) (lf 1433745)) (node (lf 103915728511117) (lf 981879282807177260) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 123159932829786) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 1103492972534120516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 15033491552) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 9150666047623862812768) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007229) (lf 738667307118886924) (lf 2007229) (lf 2007229))) (node (node (lf 2214830093) (lf 126454038577176) (lf 2214830093) (lf 2214830093)) (node (lf 106115624304816) (lf 109959619084346) (lf 106115624304816) (lf 106115624304816)) (node (lf 141302345490641) (lf 137998775877654) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 104463671230486) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3244383) (lf 12752044070) (lf 1122313)) (node (lf 15503515811) (lf 136349911810076) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 8265105225299742343240) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224435015574619766954) (lf 138001461362730) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5435957261) (lf 85770362912779) (lf 1071964476205285444) (lf 5435957261)) (node (lf 7449468967) (lf 8855419034664868462636) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 136354743648356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 134704133767248) (lf 2007219) (lf 2007219))) (node (node (lf 6715326495144419672198) (lf 1138814) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 1035926878798266420) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066955) (lf 1117021358905032810) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 792710506137124876) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 8634085116382599184408) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1032250) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 137999044313114) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 936831191771381782) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 104463940124698) (lf 1138821)) (node (lf 1335331) (lf 810733699934355484) (lf 1335331) (lf 1335331)) (node (lf 125357547602052) (lf 7896107289032050409536) (lf 125357547602052) (lf 125357547602052)) (node (lf 13208400238163494748198) (lf 134703328296992) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1663115) (lf 3309935) (lf 11409227818) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 7379508371979579588652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053955576127045770) (lf 16107044940) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 61030076833839) (lf 1130517867491098672) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570256915) (lf 5100748811) (lf 5570256915) (lf 5570256915)) (node (lf 11215908654132681342992) (lf 900818886352912436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 8486511197877514797142) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 122054918258696) (lf 8523800679) (lf 8523800679))) (node (node (lf 84122707067016) (lf 136348771008632) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107986125593821334) (lf 100064014467126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364418591) (lf 1130514566271811592) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195149) (lf 104463537012756) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3162439) (lf 15972810784) (lf 872488965)) (node (lf 55528357404677) (lf 1008892084880883740) (lf 55528357404677) (lf 55528357404677)) (node (lf 127007486173379) (lf 131954281152576) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712081639) (lf 1130512369127571492) (lf 16712081639) (lf 16712081639))) (node (node (lf 253969) (lf 3187075) (lf 13154893892) (lf 253969)) (node (lf 26941055082509) (lf 1080958476085575724) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1117018059967332428) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317645164718) (lf 16846143582) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 83417800140907063963435012) (lf 123151745384459) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 8486403092794760036404) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068439) (lf 8634112174264247173210) (lf 135804653068439) (lf 135804653068439)) (node (lf 206716307161176) (lf 6124994649384040972300) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8043492070650799079562) (lf 7896107267041817853976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 8855473083357955145782) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 1103489670241091596) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 130851816718356) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 12752027684) (lf 13221601413)) (node (lf 125906229436549) (lf 1026906483658948636) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 1053952271081635912) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 1130512369261789222) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 1053925885017407512) (lf 130855172161606) (lf 1695883)) (node (lf 6936768500368374268044) (lf 119858310889516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 131956025983066) (lf 16040714443) (lf 16040714443)) (node (lf 17248952529) (lf 1103512763743715396) (lf 17248952529) (lf 17248952529))) (node (node (lf 47832447000599) (lf 15301640203) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 8043744285419708792884) (lf 12148170915) (lf 12148170915)) (node (lf 66526426767385) (lf 8855473108646722584676) (lf 66526426767385) (lf 66526426767385)) (node (lf 210015244697710) (lf 104463000141836) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 103914386137229) (lf 10201579544) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922736) (lf 126450682921018) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589668560) (lf 1130500273559961622) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178789) (lf 108861718052886) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3375461) (lf 114360350015526) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 8412697168098940895260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8486511190180933402696) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1130512369530224682) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288604689) (lf 900814488306286599) (lf 1071971073275052112) (lf 3288604689)) (node (lf 16040468655) (lf 1008900882987483180) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 136354877866086) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 134706147213400) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 1035947770391609434) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098977826827436180) (lf 981884780365168694) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126021967331868874) (lf 1130485978969063432) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260675) (lf 114358605185036) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 8855464059666025971736) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1035947767908483130) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 1130500273828397082) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391789) (lf 936833390257373210) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p40615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9476e92511df21fa43f687750efa200c3d692530d8a3b8c7048efb099e07d406752538e8a35a460882990645494604a82f10e8a39946fd8e6d098a1b140fa8d691822033c14c87b1249f2024191524d80d601b472f4edd812a0bc43a387451dba13143628d691a82304414c832310061dd43d487e9019e3be4925c1b11bf53b763a38e651dc63be4267924c817b041404c844f240e07fc7618e9305e21d1c05e80c301fe040c76e924b08f639947718ef9249b1fc43c18847085610bc1f585291dda13742e1524b83fe01c492484d701da0c0c709524983fe01c47428e651dc60c0c1e580ed070a13741378eed0fe20fac3c1884708553b7608180bd01320bc43a2924924963b7423d8e851cca0c0c135821f0569492e23d8efaa49303fc71580ff017a0bc476e8e111df308941354edd820603fc06180bd0fe21e0c4238e21089e10ac21783e50a563be423b8edc9d4714ac751524787d610aa922c2b70169490e04c92418e8e1d14250523f8532304291ec74d0e921c1437c839f24770f841e152398e8e483291bc303236d48d6035874504d2472410f8e7106060ad2906c53d0b85071604d81c4a40f0c1c90381eb23f12c1e3a28b07246a2c2a903cec3241a481a488c7451222242c34d8906a46b1a6c587520d860e1d343a483e107860f1c1c28393040607ec74980951bc60a2c9065233a2d63ba2903d20723ea475c73a52318226046c8f28dfca45f01e40028160a43b4874067522d814a0c7c915c79f100b23044025229813e134c0765227a442033a912c8b10f81488e2988de2a4431f0490fc8b10f5948366ca806905e203ec70d8e01241a062408d87af22ba0582903c285240d48763d8832510131e0c404521b83e607d46f95219801210aa90bc093012a37f290ac10301f6368a909c0990169481e183874d0e92481c8db5211917e1ef2903ce37240e3a4a8f4c06923d1482603c91c3819e470c3c852079d860c1c04c92071cea088c0fd81ff040607ac074874d0e960b8415c9208a41f14c40b3520d9bc63afc03484d1019d482604c87470e8a378c034920909423aca905c89d0f9d482617a80950e8e1d14265865d15ea0a843fb87790f56033c07f8df70ae638aa903c745045e0ad2902c4690835480e8b2831ea4030bbc03580cf238e1eb41e6877d07861fb41c282688167026405951ff860e0e7a8fec31f22ca09a28fdc8bf0fd147e63a68749236d47de46087caa3eb1d343a5874505ca0ba404e830323e708a415a51f1917e20fa8f7c8c10f5547b63ea8214a3cf046c03491e68383026c0e051eb87960bf41f051bb8e0a1be40388073073e46ea8f4c11b019e479e3d487ab0f5a1dd43bc877d0faa1f2c3e08215036e165c0b151e583f646c28f1c7c3113a1fba8f0c16100f2477e3de88bf0f2147763eb91db91821eda8ecc8c71155475e3a291cd813a47328eac7830fe1474e26985dea3a32324449c8c31125473e3f880cf0f061ec20e2c7470389473618182b0a397026c0e251c9844a09a20e2c1290389471e18f91c5819e200c8e1c8bf0f51470614783e0a37f1d1c3a284cd099246f6775916b1de946ee07080e3079546e606a80d70795229e46686c90f171e2c45351b787c20f1a8dac7170f1e1d7a8d9c25922d146c63a391af813607128d6c4e10b85448e38b9122878b13842ec43c3878a039c1e1481d8e8a0c2c36080e9078d1e363c6881ca30b461440f51aba31a1e3e3c788c4a35302240d051a782e20e7a8d2c7190e75468e38b8760a2ff45fc40f51a186a21cfc8cfc36f233b22d4407c8c3101d466638991988f1322dc3c4882f079d1e3e3c788b30e7d466e1db875aa3330d741be51978e5e465638787690e85464e38b873ea32308b401d518f8f1e20aa8c6c7230ec1462e3c7882b07a146261e883891056205e4638816902320441e88789105d461e4629185918e20328c1c34f06dd46060af8388a2ff231c459517d8a0e17828bdc78910360e22433c8c710cd0d2645c8810866b0d2419a80ec8d9f1b3c3ad5179806a00dc2ff517786060ab28bac40f003620dc45f8772a2e71d743638513918a231c45045098a12036428951718e460e1a8b7c021006e10628b6c09d04520c0c15742cb84520b2c156514387f6450a8b5c09f09b60fec25251698e260ebc1bd5167864645963f49163917e200a8b0c3b10eb5457e03a84470e6211128aec89d0f85188e22386230c561c328adc0df01ca00ea116c22b045a1c322a1c7310a8601d426d8446a2b301d426d8444a2af139407651558df61c1c2a25153897e13ea439c8bf10e545460908152a29f135c288514d8e8a305a8a5c4f7229320fc8a3c8bf10a909360a2824d0075451617f86bea287027c26d849c8a93152437e8542a2831d242f0513f8bae1d6a89dc09f07ea44ea2dec4d500ea11a41f984468b7316f407485b8a27b01bc0868477011d44ee269849ca27313542388444a26f147c290870b0dea0dec89ac25f049e00ea899c3b30eb544c611782aca25f1cf4303912d916a22064618880a2571c2c37e827d073d44a638586fd03f207ec1ce512789fe141407651258e2e18d434491238e7a1d7c890c8b3223f231c462511d826206fa88dcceb0a9e334288cc71d0e7d445e18c86cca22b0d5c1d35113845e0c0413f511186320b02887c4f109ea32ea232c42708c9) (ReplayFast.packedGroup 6 0x260676192071d2602f40ff829d122219742658297012a0bc43a6874b0e8e1d140fa857313022bd4170829124c2033c3d6877d1cae1fb477c4911812a07fc3c187450e8e45ac0e28e071cc63bcc0fa822509a2371214ec0950f061d143a3916b038a0bc415b82b905760a743628319063624447038e631de607d40358ef909a2473a50bd21f0fd924463a387450cba285c55d806b1222260255dc4cb0cba285c04a874d0e921d1c3a28abb0efa1fb477c8dfb0ae60f846244abb8f5a033c0fa81f11bed285e6e48e491df6264604c805d1137042405a429d8f060714178829d09961974354889b0efa1fb44c88e6d132f01ac77c49918e8e1d144cb86431322285c69f49978e8e1d144cb8d45142f3be4488c5731bf50a7604a87830e8a1d1c8b581c505e2381c7318ef300d63be426881f50fda1df43d680cf02060a74776478389c248e214ec7450e8e45ac0e28e0705e2135491c8ef309a207d450b80ce817b07fc0e28ec31d260bc4903874b0e921c0437c86350f06244404c80bd056e0ae455d829d0dca04249218b070cba2a5c7214b07a48e49343a387451a7e1aa444d877d0fda3be46fd85711cc52aee3a687490e8a495418c829907c2313a54bc05d01690a763a2923f1ad102f64888783012a481c92686f90e0218d40ff81c51d863a4c178874b0e9202f46fd82251df21fa43f587750ef2200c3fb82a10cba381c92186e51c12040c3629252817b1d343a58783052e0a741708911012a02f4903924d0df21c0431a8ec31d260bc43a4874715761b945838b09152e1b1492a8e651dc6089477c84cf05221fac90a877924021fdc0d882a11adf1a346a14a97813207fc0e282f10e8e1d1454b8d691a8230446b780ad1dba1a8490a84a101d6492a584c0950e8e3bb49238e6302061b1411292011a8206c46084abb8e9a1d2c3c18297053a0b844888095017a481c92686f90e0218d40ff81c51d863a4c17881092486491c5848b071cc6089477c87eb0ef21fdc150829f1b3e2a5c76e8aba9b3f1d1c3468d43052206c46cf80fb24012c1e3a38745160d2c263a6874b052e0b8417887470e8a1b0c1488abb160f19742b88d3e9577398c6cf8ef901f6459a14ec9110f06025490386f90e0218d40ff81c51d263b0c3a587490e8e1d145798abb160a2c24583829d0cba1a8437292431cc6381c0d88dc5a402285e07f8e2292231e0c04a9207249a1be4380863503fe07147618e9305e21d348fa81e524b2285c15d80f51b8a03ac4884a17812a36cc6d68daf1df203fc0f691ce92231d1c3a2891115e62aec5828a170cba06bc2508e06a4b31d1c3a284bd248e3a1e04f84a0960f1d145828b090d1a2c1a6e2c2f10e8e1d145798abb160a2c24346924a8f07481c9268ec31d260bc43c18a951c9e39fc6c684cf01f649646da8e871b89496e0f681cb019e029c3d488bf0f39496692c8783240e2a546c68e7f0132496c22c84551d0a39ec084926780be02d292cc783240e2a546c68e7f23ea496c743c45b1d0d2a563a2809d06060ac492c91f48f0707fc3a68749246e02f4903924d0df21c0431a81ff038a3b0c74982f10e9a1d2c90b8e4f1bfa39fc2678783021a3b7454a829105c238c4110826b0fd21dd44018a991b6a499607a82bf06452a6604c805301612a56178874d0e961d1c3a2829105c238c4110826b0fda1df43d6925524ca2a543468a98a4cb069c0d780cf06362bca92ac74518261a346074a978e8e350460881af152d3b76038874d1dba023c0cb81e29dbb1d34029805503cd1e0e7618e7f017a481c37c87010c6a3a4c3a587490dca3a143628c8908ae3a1a05ed207249a1be4380863503fe07147618e9305e21d343a587490e8e113c05e91f523ae1e0c6da8e4f1bfa39fc07a84cf1b8a363423d86e51d0a1b146a08c11035e079454b4dc5807e486403e826b0f2200643ba883f08551e0e0ff81c5017a47d48eb9217089e481c37c87010c6a3b0c74987470e8a371476e92550f06498e04f84d309413b7607f80f51b5d371676e810301ea371205ec44f240e1be4380863503fe07147498ec3017a496490b925b24c6485476e52638f06490e26992428f070bc4923878324c303fc07d8d86a48f132c2678ee08f0749343a387450f06397c7028ee11df219743f68c0f1a7e1df40d8925c8f07498477c87f124321e0c6cf8847248d49863a387451bf6398c32e83eb181e34fc21581b124bf21243c3c0cf0f0e1eca90cc7e90fe21dd43c18791108e486292dd20724b2026492686f90e0218d40ff81c51d863a4c1788e4f1cfe363426780fb24b6042492f80eb24863a0c1f5842b107e211c3ba87830f221fc403e800704d5497e0ff81c51bfa485c03883cb01da0e1426b826f1d161fb40fa877d24bb1eb4067525b8e961d243729248a4b302643a2830305620b3414a5249a42a0bc43a392171bfa39fc7428d8d099e1b146a08c110362033c3d487ad0eea1df43c888432433486403e40bd8132481c37c87010c6a07fc0e28ec31d261d2c3a48105011a02f492a847b0dca492467e52579162210a925c1ff038a0f1c1e583cd070a0c9c40187750f521fa4067826f24954926227924d03fe01c417887450e061be43628ee31d0a133c1819249056a150401a8178a4ab113c23d8edca4a31fc443d88469dbb025492686f90e0218d4178874b0e92)) (q (ReplayFast.packedGroup 6 0x48be31486c0a3c3019c3e2887b0fe209a400a800723c11f1603387990f8a48ba8dfc4d1237d285e50b826ea53f1b4c716529da52a36aa94dc7470e8a13242668deb22d637a294cd2250f9947be00d80cf23de1dda3fec87b0ff947ce0ff839a9c671d147198e71013a47ca946c229251920ee458883aa52f20a4424529581321d1416382b0a5270bfc948c6d30d794a3e3d580cea28f033c27e91470f51361e04e8d86952b071c0e58a951b754a363a2809d058a0aca945cd9f042537c66bf8df0a513019c07880a500f64a1e6c687a0a50b046c0b0528385fa0f1a14fc095053d4a0617c82b49b0f1d146c3527f919220864618820a4fb019c07c81ef0426058493dd2250fb149e644e87faa4ef217c41487a6a4eb1ff443d87a4952b026408382d5152938a645b882e8f0f1e1c42f4d87845e0c0415a4d7f9b0e375c0ca8d7e9b0f06340c58d869be337c471481891b4d462e36b86bc903f462c40f48b7917222da939c7b1019d49c670181c51bc949be0c1836ea4db0d441b75163856a39da3fac7f522c60c7a8c7c3cf231e207a935c281073549a68ce836ca4971b0c35c51b78e0a1be47548e01038a492c8db839f05123a4a930c7210b361d8292cc35106d9494e4888ec8a49b3b242658ed2a47b026c3a2923ca49748c491fc1fb079548f615982b1006a039c8d8523b843e0aca91cc7170e7948de2f2912e838b07e40e2523186160bf405e51b783f61d343a4830f017a0c2c8db521f86ae0ea290ec7450616136490bc6d10d79231646388c5234548561a883a9241f207c46388b30e792076187874d0e9248ec40e830f017a0c2c3a687050df21d241cf81ff236d480631386c0a3eb1d1477851d989b203b28e2c2ed05de393a40ec30f017a1d343a483e11039467e0348e8b1cfe48c40fb920e903b0f0c13e881ca2cf24447704a99820a2a628a6c12323c93bc636086430d793b763a286b90d821b0c25e921c9aab0d446aa47758eea37540f68dd69c9307ac70981ed03de37f40e28dda9c6301ac3d787ef019e1a941384e0d8542033c8f787f69c1322fc3fa4df78e8e1d14741916b1cfd372604e83030e8a0ac415a82b7043e48026e2ca17239136b645887ec9b3f1f646c6c8b10f29185603586149b0706241094d7580d2033c91081669aab0db48c283a89a8f231c40f4afb88b63bc24c0c0e9079524463a3877d8e8a3a1a3bcd19d0e791dd60f781f31bed1a763fb8805064502f690380bd2479185602080788c27467c39e40bda40e260405e429d9cc6186477040bd817a0a721d2c8c10f3d0c868e28322853b481c72b40bd9d86481c0ff81c5017a0e94309829d242e1d1c3a2832122d63aca190cec30c3208940358e9305e23b8430a869d05421fd43fb87750ef2200c3f591c9070a0f0c1e68321063e1b1407a8ee32486370234ecec30c323a4c3a3869d0d161a6c488924323ea370457d8ac101ea1df2488ce930e961d243a386e51dc6352c60c81030efb06c490046159d86186474982f10e961d2415c82bb1c7e370414892430dca3b8c90a84c50d8a185434d829918311856112806b0e8e1d146a28c151b8a06c43ba80cf10061eb4193877d079a1fb41e183852391184e3a387451bf6381c30c916b1c090e9614e81ff038a485c05e8e93240e3b0c3a587490e8e1d1432e83a51bf6186470287831c1a184c15b82b9057637e46d6805d0c2a226c3728d451aea16642ec8d549137026444d46158e9a1d243a2869106320f84629461383fe0714112806b05e21d1415087f50fee1dd43bc88030fd647241c283c3079a0c8418f869101f62c344888d82874b3b0c14e81ff017a3a4c90383a50cba363473687831cbe184c32e85710e9a1d2c3a387451a8e08dc15c82e115e90e96761829d0cba07fc0e29217017a3a4c30a8d9f074a0ae42b88d469b8b1ea43fa80cf03620a926a3c7470e8a35243488d450ca619346a38d390c0e468c30bd11f10fd15d677187831df50e9630a8617044a01ac32e82f10e9a1d2c3a3874505421fd43fb87750ef2200c3f591c9070a0f0c1e683210d222c346a4914d05c209542ba83a5046e359430386ef23b221fa6cfcec3053a19746c6c5730e8e1d1466e429d83fe071490b80bd1d863a4c17892070e8e1d147278dfd00d6186473f916b0f0636347418e8b099607d42b980cf0f521eac3d687750ef21df440187cb109e1fb414e8d9f04d20e141e183cd064e1a443458d489b3f0adc3a287470c3239fc8b58e8309961d2c3a48015003208840db8491091638c40e3868b0d36028c6a5898b1b6a1b940848a9580ba02c214ec06b09960bc406787ab0ef2213c3d487751006480419180190d16124205ec1ff038a3b0c74982f1240e1d1c3a280bd22d61e0c14e89811c9e3a2c6fe8e8309a2025c6c6806b03fe1e0c74581f5152a033c8e387ad079a1df41e187ed070a09ba6c6c0ff1c252a560ff87831d1615cc0fa809700d6071415b8a95019e03bc08180fb01ea3a146c68db5153211c476e4a95856e025c03587ab0f5a1de43be87cb109e1fb4137826b070a005400c91b9079606dc24580dd038e028c05b8db493031d1404e830305622a54488c1ff0e9a1d2c3a48291246e0b8214ec1ff017a1e0c0e28ec31d260bc4903829d122219745848dfb130239b2584c09500d6089477c82a1160f1fac55dc8c10fed) (q (ReplayFast.packedGroup 6 0x170c2948485085136c604e87a9117e1e440338745056a08a4717804300fa121622d8e68835b0fac04e8067019e1eb4458884304da1d1c3a28619086214a42e180eb056a087c6eb402b813a024c03380cf25a209b43a282f9251a4a5415882b5056e00ac10f81ad183212147704c198e8e1d2427085bf01da043c2f044858f5623043bb87a9117e1e7404980671c7e37040218484835b024c03380cf0f5623043bb87a9117e1e746d880431832398c6d983eb035930660338c189b631eac46087770f5222fc3ce809300ce390c6d883eb007e06b60d680a4a5ab09b4033874707d6186421892bd0a523a1426b85c2a5a70c2491752018e8a0c1490052938e8a4a4a968c56b1d7d306630c8dd6982b1d243a5874509ce1b143728c190d363052967c619181d4a5617c9294a59307b47154485a592029424281ad835a006a966d2bb1c494b2e1c283caa577027c3a3874509a6043c95d84a4a59300fc05452c780ce4722962cd8d0ff14b0e193916523914af625f806707d64af2960c067257b116421547e9a3921fa490c8803917e184440192bd0d71499e15b9266866b46ec19a52bf89b247d295bc745013a0ad4015874d0e961d1404e82b1056a03b411492b6a57b1b0c19352bb805a03b295cce871d914ade08482e8a56302743a28305056a00e43a384df09494ab63088dd6a42f13643a28305242d4a6e067804325354aae3a286bd24663a6c36b8ee2a553361c73a52a58f66033a769ce7b05ea3b1c9198ed2a37b1d1c3a291bca54339dc17a8ed2a487129492183f51d894a76067929b8f5222fc3c8807c8f63019c0c4816284db09b414487b0a523019c01e807ca4e314c46f552478cba1242921c7a9117e1e44033804508aa01f28a3c5cf228d49066c68858a4671d1495651cf831249f28b1c18925093aee9238eeb098e3bd273dcd871ced380e3d480ce8f6309b43d892071d5137669578e768f634a84136c7b103fe09b472c45a98c4e3a6a136cdd901d2039c3a285a90d8218443d881ff1d7609b40f5806724e238748b18ecf012603e46eb8df78e8e1d1426484cd1d9237d68b58ec69bb303a43a280e70b521af43d881ff01b637d417782f31cee376474a4df58f6207fc72c4dd986760ac22d4c7b103fe16a46eaced305ee39622d4c7b103fe3b4c3d881ff1d7616a476747c5a4663bca2d4cdd50f6207fc0f5806709a21f146ec8df70126033c3d688b1108637d472c85a903fe458a2d4c4d103d6019c04980cf0f5e227443c87a9117e200c0ff8dd70c32184426881eb01d2039c07080db0e8a3b247638e771d2a15cc15a82b100720adc22683230a521a442d44df78f6207fc9548e029bb31ec40ff92a91bb2380a3e2d1b70f6207fc70e84d11baa07ac0338093019e37643d488bf0f3a1ec40ff809301ce036c3a28e7705624a5415b87c51b7937d607480e701b6019c3a3874508fe129401c83e307ea0ad473d8e4f1bea37da6ecc4d11baa07ac0338093019e1eac460884f0f961ec40ff80e901b61d1c3a284a11bb138de30c8ef89beb18649524dd9812613440f58e1d1d9215cc32e92409bab1ec40ff80f91c391ec675d826d255207ac07380db00ce1d146ea8dd91be6024c71b929b0f62376c15a8039239e37d417b92431bae03ec078929d1bbd490e07480e10df21c0c30886191bd2151422651cf84da4aa46ea8ebb1be6036c074874501ce1ec46ed8dd905624a6c71b809303d6019c36086bd0c22490c6eb82ef0676377a6ebd1cf04d51ec61368ebb1be64a6c6ec8e372552375404981eb01d2039c033874505e6375c6fa86c10d7a184413587f110f61ec4067924381f603f46ef86d71bd9375e1368dd905e63aec6f9929b2552375404981eb00ce4aac6f585730cba375c07c80cf0f5623043e5884f2483124400b81cd036d479e3a292909d7709b410082031bc938de07380db0e8a087c11282b51bb538061379165064d09b61368e1a952b1a2405e48ad918622b4377426d9d52395c3a4826d070a0f0c3a683e10406062407c92a903d6019c7008ebf02362a5471b8db70f2222fc3de81630a5a3aea54ad2a91c02024c0c480f903d603a406d8067251a2a5473a91e705e6033c26492411d6536de0338db6a3c33634403516381ce036c3a2821f044a458a747c4611d99393607c8dff80ce02026fcc5290b8a16e26dbc04300f11f1601f8e8e84db062407c92a903d64acc6db8dff04da37e494692b11bf909b60c480f9255207ac07480e700ce1d1411091e10f8a0bdc43d8e0f0fe209b26dbc1eb2566490c0c480f900ce4a143de88bf0f2239346db803f00f14ace0c480f905de4782726c067031207ac94287c3113a1fbc3de88bf0f2203e407480e70e8a4acc8f0807905ee001c0218e4d04db09b495ac6110d813a3e0e580a49c9b3a3c9468e4ca56706240f580f925630bcc8f0524380ce06240f59243250a1ef445f87910f8622743f7818901f207ac07480e700ce1d148f0807905de0bcc17b8007008638cc13692950c221b047475243831203e495481eb01ce478417782f31bfe4a546fe49798e8e1be43a487450e06025404880971c2636d47418df722d6490c298854b0bbe3a142e78978a413019c90452af85da3a52956c6330d814aae07480db24814aa60d291b6a54f197473b52a588aa10aa951c5cf09f94a8607480e70e8a) (ReplayFast.packedGroup 6 0x49343d94849854a1d1c968826d005616fc0d280770e9a0bec42483cb072645040878df103424b3c04c88d503ca06bc4694849861e00ac0d482a514820bec9558911249a2bea152c2a51092303c54a4c1582361ec2607c84903521d1c968826d0056170c0d2874d0e0a1be440582fd021e0f2c8dd839f01da14f40b880991c423b9c6e081e5032a072c4694849854a1a240d487470e8a3b1c424916b24990a963a392d104da00ac2df8ec3181e0a947618489861609b48fc42a5a5a200ac3a3826d0b8616fc60781a90b8a14a404980770e8a39647638e951d9a38748b58783240247146bf81ed1d92379473b87b30912046c11287b10f7a1f0c45f889d0faa1fec10a81af0549303e3a4874505fe1af436b85e095f73b4c3d94a4189ce4b44136802b101521266ea87b290171d1c8a085be8f6706a4968874704da00ac2e185290126019c2d4cec70f063794766811b03e6063424dc0cf2442058a0d8c26d00ce1d1418583c707961af436083cd070a1b0c30886270b52380472f41a9a5a21d1c136802b0b8614a40498067035206c496d8ec3240e133c74a8ecd1c3a0bc422d81ed032a033c3d487ad117e22c43c8884300f6002421441b1835200ac968809300ce06c476184cf181e2f8442188b10f5a033c0f680bd1c3906c60d881a90056212424d84c70f66244457d47b3805606a40d888490936131c968874704da170c29487450f66037418584a189423b223d9c84904da019c3a286bd0d821b0c30886d11d963a7c3d983c7085a0f3440548498e8a0bac35e86d11cca0bbc74f449b836206a4968874704da00ac2e1852900ce1d1424d845b1d9a0c2c1e386bd0d820f3436186110da21ecc74f843110172124193882910151ece1f183eb1c923bb224dd2d10e8e09b401585c30a52024c033849b019e1ea43d688bf11621e444218e430851126e0f691f5061638720d8c1a90e8e4b44136802b0b7e17142e185290126019c26084590936361c3cf8ec3240e39dc74a82f50d8a13f442c885f116220a442187b3085e033c0d88c148f3f0c24520449b88b213040d4874725a209b401585bf0b8a170c294809300ce1fc47618be1182e06c4067879f0935305e37c84230e0218d46d98c168fe31164260806714820bac18583051cee396411287f108520f8c1f58e491d911fc63a2883f108e22fc43d88550fe213f413586c30c221ada0d4c28903511dd60d281ed0eea3874716c393079530466c387470b861be43818e7707960e4c2a34a4189821d1435e86c10d8606b63088c10835300ac968809304da019c9498ec3099e06b471f8c0f108622c43d680cf03da06a47118e1d05fa4b320d4c02b25263b0c267809304da06b471f806725a2303c42188b10f5a033c0d481b103da20fc45f879d034a1d343a2847f1c5a4b8c050803f014e121c0f28a40981f133c211874704da170c2948067181e0f8c1f58e49053a2bec2174e498e8e1d14252c09f094938fe17582f505ee37547278e65013a043c6fcd1bb01d9303e267874704da170c2948067085210c422d86191cd106b601592931d86133c3a392d104da170c294809300ce11640d6849b181e18646fc82f5019e07b47084c0f80ce00ac968874704da170c29485bf0b8a108c9498ec308b206b424d84cf0df21c0431a8093181e305a6fcc4230e8e1d1414e8619013e129472780392501305e2679255182310bc8a484fc8937133c21187470e8a1eb44588843085210bc1f1849b053906b622c842300564a4c76184cf0df21c0431a874725a209b42df85c50b8614a4049806707d610a441f8843117e22c442a87ad09fa13dc24381ad181f06c406782f71cad06b63618745182e1a44608402ba5a2138475792d109ae3adc96884e509ba06b401592070ae23b223cfc7ad1162210c3d488bf10aa1164033874707d64af421486190a52394c2dc86c51c7d06b6144802ba5a200ac26e81ad1d664b4427286f909c21c0431a8ec30e8a197460786191cad06b696884e51d8600ac17a84dd097a03ac049826d00ce06c406787ad1162210c3f68e57044a186495e827125963b22015d2d109ca00ac0d68d87240e39da0d6d2d109ca135c3a4874b00561b9422c8ec309ba138425e80eb01be069438086f90e8a18d43cf82b1056e06b40d88c111b67186460a8e529823495460841ad97c2024c03381ad1d3a1b141904be185e20bdc729479f80ce01dc7388e4f0c324922015d2a925a2139476184dd09c212f407580df012609b403387010df218d43cf8db317c200ac94a8e4f05ee4b54724925e805700ac0f68dae97c312ac5f04db38e8a3a0c14e8ec9056249541e3833f18212f863a28be117ca1a6c5ef479fa5a212f404981b1035e37e43cf802b252a39d2015d2d109ca3b0c26e84bd1b6a00ac6d94df9a5a2139476184dd097a3a0c731802b85ee00aa3cfc03f07d612ac05387a10f3e22c4460884310ae37e2967c07305f603b2716c4230e021be43a292930c6a388c7168e110cba4b3a971ce13252a36ba969c745098a4b4c8de52e188be13da919c30924654b7e04092dd9b3e086a96dc74525a54b6617d91e6a5af019c956528d80ce390e004807c9c7f171427e4df980ce1d1c22c84291bf213da242c09f090936c604f87470e8a121626e84a0835b024c03380cf0f5a22c4421826d0e8e0fac0d68db101d6)))) (q (q (ReplayFast.packedGroup 6 0x15d605a81a91b0e00ac04980670e8e1d142ba92a1019e1eac460884f1cee3b0c5fd8ec9013e490a2bac459016a06a417d8d870056024c03387450d7a1b0c70e85950aea451a05ac1a905f6361c1368ea907961dd41c28393016a1e0c5ff8ec2980b37a48b18e20891f019c2478e2a97ff024c0338e7505ea033c3d688b10f82378c94281891c351e0e2718eae816b3aa40d4826d05f60f2c1c98385078e0f343ba8d870056024c033874708b202d476187831d7e137446a82f5019e1ea43d587ad117e230445887d5109e210c3e08afb0a5216e42e28bfb1c4637ac0c4821a97f70fac9234afb8852005c1f581671bd5235695481a88f071164211802b0126019c37c87030b2a23542a582f5019e1eb4458884324461d1c3a28782816b139475f87031d5206a413682fb07960e4c37c842309ca152c27387490bbe1dd46c3802b0126019c3a3874511aa02d40678a1705363524698859b1a29285e3a38c0517f6166c5fc40b589be3aa40d4826d05f60f2c1c9877500ce1eb445887c1016a388c6f58189023614c40b140b58f5a22c442187ab1182213c3d488bf0f22116475481a904da0bec1e58393078e036406f802b0126019c3a283eb257a10a424586110a6212ac35c92911b560cfc05a48d58e061be4211854b09ce1d242ef87471c26376c2e785311a1d202e73b8ec71d8645ac46a8ec88f073454217869b1a3516a60fa8ece8aeb139c3a485cf0bbe1d1c3a28bfb1a620a6c73b448fa2c637ca14ec7ad1162210c95e8ec8835309b438286f9053a0bf41e5839f035212f4247929305fa3b0c8df84cf099615d495d8ebb0f063bca247c4bd09ce130440587c483530a7417e826d237600ac3a387450352123c2d48e65021e4aec3d980ed1cc63b0c04e89830cba393a2d4c29d005606a4247897f1d860bf413691bb0e8e1d142d48eaf1d6e45ac0878eb301da02744c1865d1ce925fe3d98eb68b53123c0d4829d05fa09b48dd802b0e8e1c0437c842325263b0c31a86191d6e25fc08780ec891f06a414e82fd04da0f1c01587470e921d14273880b0bbe123c7088e6d0b9e34dc698897b066a1af4699868d1d85123e24782fd04da0f1c3a285a91d860d1435e41a98352285c0f6848f09ae389250bc1a9142e3abc26a8eb68353037c14e82fd04da46ec57d81a903da123c60c8e2083532bec14e81a91d86037c72b82fd04da46ec2d48c191d5d16a670d84e704da0bf41e583850e92177c75f809300ce0bdc01587470e8a173c69b8d310d3616a257dca1703da386a50bc1a91d86395c136829d05fa0f2c1c2809300ce0bdc30c85a8835313640d48eb68b53285c06741a989ca123c27181a91d5d123e0fa92c88353395c27281a91d7d0cbe17991c883530a7426f82fd01260cbc17981a91d660fac95e802b01262104460884f091612ac73a92951b750cbe22c826d05fa0f2c1c28067019e1ea43d688bf1162215442187ed065e4b0400c8270865f1a2417e87450c221ae494f86c325450a76015826d0e8e1d1414e8ecb021e123c25e87b3249a0cbc6fa448f853a3b2c087802b012609b40338747091e3b3c70e84d703da1ecc2e18dd5065e14a40678ec70f5a1e0c4588de50f823052247c29d1d96043c015809304da019c3a3874503ea16a43d98dd51d86033c3d588c10f96213c1978ec700ea45ac764897d01da0be473b865d248e123c00b8593036d25f63a38745013a4a9c4c1432f9d8639643a387010df21d1421186190c6a25f44bf8d3f17fe350c076868d05f2350473b832f05322bca3d9c74505fe462a2d4c29d1d96396401587470e021be43a284d509b23b1c31a8ec30c3234fc6a1868d0dc23502152c747097a1d147438eba83531d140d4429d95f63964152802b012609b403387470f66170c2df92930a5217146ea8ec30b521d1c38086f90e8a108c22c829d0c3218d441f8d431a7e22fc346885509f91ece015809309c2139426e8ec71d863b2430c83eb257a1ecc60bc841181f23044274afb897a130426284bf252646f254ac5e10b7d212604e82f901d90a76033845905390a96015809300ce1d1c3a282a510921f147678e591d8e07d403a916b1d924a4c6ea8ec3019e1ea43d588bf11821e4442787b307c60064946844f15291f163a38745098612fc3e24a95a55a111a520c067019e1ea445f879100fa001c6eb4849854a00ac04980670e8e1d1406f80eb097a3b3c76381f522d6138c7648dd51d86033c3d487ab117e23043ce884f0f6600244248e7711ab1974254848e90931d1494a82b11b7a0adc25580a88f67491c2458e7709564a546de42a58056024c03387470e021be43a284230982116415292931baa18d47678e591d8607d430c80cf1a8634fc3d487ad0d1a22fc4588855108613f42cd829d884610a421783e307d6392414e8ef4854b116426084230056024c03387470e021be43a28ecf1cb207d41528ec31baa18d430c80cf1a8634fc3d487ad0d1a22fc4588855108613f42cd842e854b03ac260802b0126019c3a284df1d920fac15281a925790a964208843118222c442787ad0916033c25582f31b7a4a5473b41a98c221b4c35c402b84da4b4401580ef01f203ec07880fd1c3a385c6d782fd0132389426b8df880571d1401582a5109206a4183922f240d06a642482a51b0e06a401587470e8a3b1c8b592331bb2) (q (ReplayFast.packedGroup 6 0x18d407184911ca618646b78d3e8353139c05a87490e96020437281a908b200ac13680670e8e3a5414e85a91d86170c2df86c501c614a42e281ac853b020414e8d87254200ac05a84e70e921d2c3728e950352024c03387470e8a033c3d588c1109e3b0c73b86c517f6261c250429d89ce02d43a4874b01021b94211802b0e021be431a8ec31d2a038e3628490810306a422c802b0e8e1d14344808106161af436086410c7e31f48918c7a810306a496d826d0e8e02042d485c30b7e14a42e287f0810306a422c80b5012609b40338745053a4abc06787a90f5a22fc458879110861fb472c8a41239201f40408611070a00240c086c10852038c294815f02fa379214ec329053a0bbc72c429d8352024c0338745019e39dc9588305256a0a72194c0b51d2906a627380b500561d1c3a4874b0e8a06a46c38329240e1b9474a83350b523b0c73b84dd0d8a123e764865d1a890cd605a81a91b0e0ca49038e95254211640498067019e1ea445f88551d861b1427e858f09f10ca60d480eb04da139419485a91c5a486a194c4df09ca06a46c380eb08b2108c05a802b04da019c3a386f90e8a1c0c19483c707960f341c283930a96123c19a82ed0aea345414d8bf8866b116405a809300ce033c3d688b110861f0457d85751d7e0cd493845759d4a14c46ef448f88463a2c7418ddb07d6467c29887c7252e10a2194c4df09ca03ac22c80b50126019c3a28329255e033c3d4829d117e184442a86b90d8613f476785cb1d990ca673d81a988b2108c27380b500561c0437c87490e9606a4372863506523b0c24886c5091e3a52248c7470e8a352c6a2869b1a81123e0338e53091e186490c432997c23b0a0d4c0eb08b202d413680670e8a13940d480c903ea16a47368ea5078e0f2c1e6838506521fa4745432981d6037c3a282b50562087c15b91fc8353139407580b5012609b403381a907960e141948e6d1d4a0bbc0678dc50ae90ca605a8329052e12448e2877585e6394a248c32904da03ac0d483cb070a0f1c1e684df016a024c03380cf0f5a22c43f68e93066a4b1c73143358126019c06787ad1162210c3d588c1109e1ea445f885508b200ac3a283eb257a124421486110a521ae476e86c3053213f42e28a16865303ac13681a9078e0f3426f80df08b202d404980670e8a0cd415a82b104520adc2ba877505de398c717804300fa1e443ca88bf116220fc40392bd06521844925477581d602d40338e9d1c660fac021807d0f2222fc41f8ea3085115d63a280eb01be116413683c7079a0cd415882b700ce033c3d688b10fda471c247c26d01d60f2c1c280df246a394a19ac0670e8a39c472782ef019e290440187a8835303ac06f8459016a024c0338745035239dc15a82291cb23a5471c82ef253506a626f80d901d6037c22c80b50126019c3a292af019e1ea414e88bf0c22215435c86c309f23b2474a84ab094e0c846de92671d8902d6015826d0e8e1d1418781a900e60bec05a84bd066a15d49558ec30996123c08780ed13161a844c14575866a12f417d8423098e123c95d87b31d75123e4888eec866b12f426084c5097e46f49199166816b06a417d826d0eea02d40d482fb1b0e01cc187802b0126069413680670e9a1d1c3a283350f3e0f1c1e583cd070a0e4c24792ab1d8615d417a80cf0f5a22c43e088d5021e4aec07680991306079432e88ed1c46072c6e1457584da3a147098ddb021e062408d80ed24fa02640e58db4891f024c0338575091e0bd406787ad11621f0446a84d5180923560338e2522c637b23cfc335016a06a417d8073061e00ac136880b25563b2c761810f25761e7c076480b9d961354763448f891e3bf426a8eea8aeb3a1426a8e7e891f13642718ee2866b02d40d482fb0056024c136874708460cd41e583850726123c4bf8ec311aa046c2ba8ebf0b86304429482f51ae9123e19a81a904da0bec1e58393070a02d46c3802b0126019c2478ec311aa15d475f84d709ba3a1477682f5101515d621186f90e0616542a5857491ab0cd40d4826d05f60f2c1c980b51b0e00ac04980671bda376c95d82f51bd6202e0678bfb181e1eaa2bac0930e8e1d1408d85311a2a346c3518d74891f108c04987470df21d243a2870309ca13642ba85df0a963a146f68a17023614c468a829b1ae90cd605a81a905f6361c015809304da019c19a91e7091d15d627284d91df50cd605a81a905f6361c015809304da019c19a848fa542033c3d588c1109e39dc7658ec325762fec764433589b23b2a05ac1a905f609b43ba80b509ce06a417d8d8704da1d1c3a4857507960e141c9833525b63b0c54a809300ce3a2c24782f5244d0cd64058575035209b417d83cb07260e141e380b509ce361c01587470e921d142ca8bff0bbe3b0c91986bd1c420cd42e7897a901715d40d4826d05f60f2c1c980b50e8e1be4381842310163afc2a385c2901715d446a8423035209b417d83cb07260e141e380b509ce361c01587470df21d243a287030b2a2ffc2ef854b1d86285c35e8335067e260c14c89048f3f25f476445758126019c05a81a905f615d476980cf0f5623044278d8700561d1c3a2880b016a4b640d44575816a06a46c3802b0126019c2ba879f2542033c3d588c1109e39dc7618bfb24a51e7e0d48ecf08b209b403387470b8616fc29485c50f3d) (ReplayFast.packedGroup 6 0x220e45c888290a7230c42947ff91861ffa3bdc8b10ef521b6458886c8fc722c43f147b991621ee2442c8bf1c051dce45f8772909b22fc44c4835917e2132419c8351065209e41a8826902b20d440a487d9152225a43dc8a9111d212e454884a90f322a4442484f918e213a438c8c7112120a646388888a3720a428d486f905221f2432c82910e1217e414885e907b20a441e486390f6227a3f3c87b0fcd210e44e884290c3227443c4851913a21ba3edc89d0fb51e1646087848eef23043bb4839918220e23f0c8c10fc11bbe45786ee909f22ac377451b90ca146a421c8630a351e16430851a80371e1400d47818f02006a3bfc77f00351dee3bd801a8eef1ddc00d47738ee6006a3e5c0f900ce1f2a197c06b065d123e26a848e907f02748bb42cb813a0b2a339c0752271127604f849c8173026405c437f8e260dfa1c0c7130701127e04f849e8947027c251427f8e8a19ca039c07304fd0ad604e82b4855b027415642af813a0aba158c09d0561202e04e91308567027415945818e8e160233bc7450ced160e3a385828b0b1d1c2c2457f8e8e15fa223c075088d05de038817682fb01c40be417f80e205fa047c06f011d02c604c80b0816f026405b417b80e205ea0bcc07102f1183e388860e8ceb1d1433a46798e8a19e2338c7450ce10df6389837c87071c4c1c1437b8e260dea3a1c70f0e85201604d911c837f026c0df41bd813606f20e1c09b0385161e3a38586889301d4224444b80ea112a222c0750889200e1fd91588fef01cc889402b8056369a3fac02b1b451fc60158d908fdb0c2c8ec47e98fea0a8230ac0ff022e063c0e480410c2a1ede3c988c10f6e05023e7c19504291f2e94580788f93175423192de8f8b17ec01d47c380b602ca3e0c3b105c11ef640287f68f77014c08280b28f67162410a47af81324912226c07508991eb62df85c10a3a16121efd2790f9d0f5e1ef875307ad1eae41488508f5322fc3e4479fa3920a649014795812203d415f804901491e0e0158d968eeb00ac6ca463f8072107a2d4c43b0a8d15d602c913c89430afc07a91c684d701ac13544898e3e45ca067c7af019d0ca6029810524250a9608784d501d90a76087826d89ae03b210fc037083d06c619880ec835b0ccc07641a9913a1eea05ac6c509f100ae01591b6810347c43c8402b805603e470d402b816a020401580bc81c7019c961402b805602043a284bd06163bc2040c02b01c61d1c3a2808081c706b40718309257d038e0d680e30056032c06684bd04da019c03b8747035237dc72c8ecf1d8e170c70e853d0a5237946f8811b0f621ef43e188bf113a1e443f780791df2011430884a0835300ac25e87470e8a131c95c40e380561d1c3a281b101033b0c26581a9054900ae05a802b017a00ac05a84888057038c04080b50056024c03387470e8a0ca410f8d871bb2033c3d588c10f961fdc427829d0aea16a47658ec31d8e45ac764897d0cba491c00b8019036e0a840e382b7057636f408480b68b5315d414e80810652024c03380b5043e361c6ec80cf0f562304427802b0e8e1d147658ec317f6498c76445759cf6087a247c07308de18b4225429d8102087c3a283091d961364917421f81020ca4015809300ce1d1c3a2829d1baa033c3d587ad118222c442787ed091e087c7658ec71cb23b0c8b58ec91df2491c30883e7094316f4762421f891e0204194809300ce0a746ea80cf0f5222fc3c880e3016a09b47658ec71016396473b92b701ae087c2de8ec5008a3a3c03e421f813a1d143088dd708de087c15982b706421246361850c891f0ca40498067053a375406787ad11621fb42478e591c6e3b0a247c6f9053a1c0421186351baa0ca4071802b0126019c3a387451cb239dc761809d0c3234fc6eb8d43043e1a3415982b706410cd623a850c853b0a74194c1ed1c390a760d881ad016a4abc0498067019e39643d688b10fda136403387451df2184436886b6836306b490b8e76835b020476540e3816a0ca405e8329010202d490e8e9e810302d43a38745010212f406684c1098a12fc8de92d30362038c0d4d16b1d91038e26084bf0f8a36c47704081816a06a405e84e7016a1d243a581a90dca0204015832909220cd419484e7016a1d243a581a90dca0204015826d0e8e06b407181f3053a16a2071c1a91baa0ca427380b50e921d2c37280810056024c03387451d86396424786c501c6027430883211bae0adc91d43358652139c05a87490e9606a4372808100560cd4248cd87091f1d1c3a28ec31d8e39dc362916b091d0cd619484e7016a1d243a581a90dca020401581ad09c216a43a28747005602040d484e7016a1d243a586e5065206b48b58dd501d6037c04980671d863b243628d450642197415b82b11ced06b638086f91dd618d407141a9810206a40d6878325b506b605a81ad066a06c48e282ef2402397a19ac26d06160f2c1c2809300ce13942718e5f1dd20bbc0fa8dc9019e371473f41ad9d36138c900923303621dd473841a9810206b40d492da835b02041368747035206b40f985a91d8e0a769068de4835b020419481a90126019c3a28ec71cb248041778e77044a4b5c36086b701ba035c3618321056e0aec15c8dbd152e38e20d4c4e31d8d020627380b500561d1c38086f90e921d2c3a2842301021b940d492071d86))) (q (ReplayFast.packedGroup 6 0x22563028883112910863b2875a882f105c01284209dd3017c773c3f508313b8e40a836c9dc31c243074edd84ba0e02769c7350a953b3e39a839c9d9b0ebc12c83829d971dbc2ec4ec98ed61d6a763c08d03453b163b585030bc13afe1a783889d770ebc3ad4eb786ba0dfa759c3af06f93abe39a817107393a962f786709d471cd40b885449d3f1db41a283e09d3b0c0c1e34e9b9072215a74ac8b50e7d3a4e3b6875a9d1f17cc2f8803a9d0b38a41e84e7f86a20eb2157c229055d39ee04b80950cc539de45b88949ceb0cdc1ec4e71916e1cfa736c4d70a0e03b2331c5e70cc539a6181923e802301ac423925723aa4974008826a9ccb025c26588849cc7042472fc05f0165396607e80f101f63dd2729c42b010201f2727c1d30149390e2fa86709c7f011422a842b1c73020403d4e378b6a38ce28e857e9c6307e409481bc930f02944c382149c5f04bc0de4e2b8a3a16ac2bf4e25834605da6e0c3f30a7a3702349c67d0d2537c60de81c1026215fa34ec2b904461a7230ac05f2425109621286151be11f162fe87c48c2b185481b46318c5e18c43864e2385fa0d2a710c3ff07fa1c3270ec3b706f510962128df101f240da70dc3f90831385e16c9212884b109484d47b386ba0dea212d07d084a37c43d990129c07138422647b38f6607b481b4c7b88d6111a3d9c7b318f536d6261888498f731ec3cb87db0f260e947be9037007e072c6da47b385e6380c3c882251c120a8415b90371c2e1ecc7dc4e17820e3842709c07103fe03b2708c05b2425380e6db8de520c1380601f845f096a37e603d8df7a50e029a6fac20102ed37ce370850e8f67045c02081c90f6537c62128ded85263c62371d21123d91b7637186dd0eb537ae078803f00f137a617a925c9bcb041c02e82d52425378e17e82030539377e10187e88fc7088c15087e3048937660a9815b024a0dea6ebc6bf0d7a37562fa86769b93175427b4dc587ca10a26e1c6af01d9109621290b09b7b04840bf46ef8f161bba3f6c1ff00e21fb26d7c611088d261e1d287d6884b109484d497987f210723fdc4e51a7d1fa618591568f93138429e844a8d2717bc33b413f814a04fc275c7b90f4113a633d8676884b404c274818120fa0894177842505760a843fe87a501ea0254035903703da072c6d79273130e02ac0258f19219e15d487084eb0d3913a6809907d044a0bbc21282bb05421ff43d287fb0fb603d404a806b206e07b40e58daf042a49cc4c380ab0096171425e84e9219e3c64870810d08ee142a212d0131efa40dc83e90c31b7a3c642128615832a438a212c1ed0c2a109407f82ef1fc207fc34980d70f911a4e0ff805b01fe484c112809505de01ac15b82a10fd21a7444687f915760f346d6928f065e1a4c1c289789833367c10a442583da03fc177842501ae03543e4c10921c21f2487144258c2a016c0f68c1902ba10926e0c4e10889185630a8fb89b7b40dc83e90c300a604140f680ff0f5e089404a82ef00d60a8434e888d15761b0c308928f097a1a4c69f90e49b771ee40a04987807e03c44c34dab81fe074c0238daa9b6b029c2c782149b670d441d34db1896a029a6d7c0ff039636ae15d89869b4f13542224da386da365e407882d079d36562ea82149b23058c8ae877e8dbf135428546d98dbe1b643ad4d7f81ae03541e34c198f5e03fc084822500d60bb404a82a10d3a1fe455d86c31b1a4a3c6ff84bd089e14323e4c7c908c60f346ff8c190f2113b61f98418884b1ebc0f680ff044a01ac17680950542223427687f9157618447fa8d8d244a4a3c08d8dff0f6212f4212844f0a52112c88544ed85da0254150869d0ff22aec6c6928f09da37fa6b7cd55027d35262e6852d042a49ec0b14d41910a47b269fc30b0d7d34de0a382490075346e0b19299036d34560a08d0f83521dfa63ec6770bde17f41304c7b80f200fc7be4c19844a47ec13483850781305629c8622982308b41304c059b1a01f25ffc4e317f70fcc2234bf987ca10aa4bcc97921c92f8633f82e0961307fc171c12102ed0b7e171875905bd1a76176869d05412bee18583c6952f215427b4a95806a04ac1be826094830fcc20e4a1780b602e24c5c1090a191ece03c87910f2e1ea43ed87b3036d0b9633f82e4930f029493a82a092ff4b1403e497d90660f421fcc3f907ee1c324bdc1f5110925e618583c89223205c40647e38fc61fe2482c2ef118703d402482bf11850e86030815687330e6437f83a091ab4944215479f80d61e7a463c1f523d11f2603387c88fd30bb43f448c3812248b2250c091094123060358dd6917f1c7490a48b985ee38c2458c0f324b5188e03a8622915f01540ab40e385de038a455c06d2431150e2a18544849b053412648a981fa4b8244fc4c3254522762ca89789133025c923489781224a22152c07505491ec60f787b0912307bc959488f89824b02446c2f3161101f6033807c80f3019c03c407f80ce01fa03dc06700f506d604981b484d301ac13440a9812202a2150c095054106de04981b6885b01b4216442b80da10aa052c0910149123604b848c885301b4214443180da10c2217c06d085d09c6035827084df01ac137416780d2059a0b1c06902c50596034816482c301a40b0448b812e122a053c091014d02ae04880aa8547025415148899172223240dc8b91035) (q (ReplayFast.packedGroup 6 0x3cca98ec7070df6151a458c093116144164a1844f01ca034c98e80751286113c07280d308b6441298ec50b21cd441628590d89e63074c27549439e62117c231931d09de13d42278075220a00b400e931b12854c8e38b875c9e6324bc79889718ab225c2798d31d00de01d4798532184424bba98ec4f5263a13bc4a1531d88a2116422b806f263a3cba98fc3eb091548ce0f99232a63b00b400e844f2637193420e5319901e0db298bc5e50c094c5611e860889d7029c2758140a62319ec24f4e53a6223c5a408c81124d9001e00c80071ca54c4e1d8833f07c14c4622c845f21994c3e3c891f108514c26342875a9b470d3c6d14e3f87ca38fa983c8872025038607280e100ea01c42e093070b7d24be03793091e3e4c24497530d8e3e4c2e3489172925f01c403a854921da43747f3845b0a5e195c497530981ca038403a80710b8216fc39693078a3a151a982c0711f1e4c140c681951fa94c167c7807126073f940c4903a9f1f3e3c038806f26033c740c58f02a5ff060c7814f8f80de3c220c2c1850312063c7c741859f3a06147ea52fd831240f297dc0e501a6142a97cd18d25ef0f3c97ac833119d4bce342825d1dc33b841bd52f18f2e211422c8429001201ea977c2ef118122ae455826aa31307cc8c452ed8e0e1c2c11a52eb87ca114c21452e984424b9e17b826a819b10ac066826a980b13dc6028858a5cb014c082808ea5c7138c22352e18bea19e2716c3071c594b7e06c80d70d814b6e1fa849ca5b3045c0e781b6a5af012417a8223057a1dec3fc82a0a5ab0bc407a925ca5a715e48d7416783e6046c0b352d18a3e4b3e201870ca59b15ec8a1427185e609c2965c1db02b54b260f9811b0392060c68d52c79d0a1d02962d2bf0e194b0e2ec91c7224d4b061dc81e503d2048c8d752bf89be19ac201849ea577337c2c58c9ea5732d4c537813b13a94ade45a88810c094ad639a870ca2c31dbc8b052b38bce1812957c7350a894ab628e857f1dda152a955c40d0c094aa6374873c9c231d640f28e1103c54a9e39a8540912b179c44a865e90e3179c43f88710cbd105634585eb0cbd104e209841500754a8e046819e843f008410f52a180be02e26eac09f013a375294fc30f0d914a6e787907908aa41ea94ad07320fa1974842488391062292771c5e70c0e221e7718886a527026404e868504ba0b9a948c099013a0cdc946c25105bd4a2e1288382a5131d0c06f80dd013e027437d872b24cd3db615f8f6ca50f13c43635285813e026c2c1528187d647ba93ed18124f723ac2c9893aa4f3447c3af52758d021d6a938c23d24b1499e33b86790cf61afa931c6890ebd497e7ce8f9503963cda92dc8791025495645a873c83cf026404d81e68b531cc42d451818766492a79acf9b03963cd248bc8b5101e496246cc8eb11b204ec48b47298e524602310c6210e193d461da8f50a49b1e2c363482590fa2092921c38924861cf2924c5e70c0d3d4612882e69e733ce47a84f9f8e3a492279ccf391f3e073c7af517ba2f6232a7a8cf511ff949261c4873f24871e3445e4ebb851a0f82476c7131d75206606d80dd0796036c017817f124623b440c858d11d523b640c924311d9466e80f904903963e22491c09f0136247628e85849033248c0ae80990136493448e919b249220628cdc0db01ba026404d83c1212f0ecc0f24819903224b61d983da923b026404d88fb8eb2079240ccea910321c4c8cd481990320ee49254819923a24b438e83570132027404d90971ef20e2440c881b03c2203c4178133079e0dbc15d88faa4a71c741ab9188a49b00bc06d892302fe037492587590ea60ee41d983b70782027c04c801f013a491448790971ef20a6415e899b18fa417a925c09901360792924c75303c9491e40b8388a48b1cb43a14f1987623c627cbc72d23293d467cb81d31ea13ce60e481cb1e713d960e78f64a48702649218f79039640ca921c09b201d05868ef8160a47f08c4119870ca47702541769272a46b226c1dc80b28c770fdc20f863b083131ee1f98c7aa467046c24d5041a082072c80e522f812e1324442522d8442090a913c14d0705488e08382c7242548860fd81bca43b1c7c3af521ba1a6117c87352199f76117c7da521789c6112a90ac6e1241b135428642c585f20b14903c2290559480e02b808e918b231445952018c1247f6896873ca3f310d401d51c780e2471a8face770cc147b636491e98f1622ea8f3ce85223138e671c8428a393127433c48658aca21943cd51c780ea15228e2c65d0d3946fe01f91bd8956029a8ddc57309153fc6231845f1fe1467e3198072836b07cc08d81b4a3174a1c0525177809e05028b3c09d060603b28b1c0fb00f11ede23087b700f5456609791ae893701a424d515780ca00ea8a4c5f70e661c328a0c0d901ae1af23dec2ed063e1ef414f513d85da088c15c82a0a27307e4094817ea26313842254eed89b63bb288ec35d076e0df2889c1fb06060f02885c72f0e850b6616c81072425439614c868d214d42c617e83caa0c341841f0509b89ca4512830cde30bc1404e2f286069feb18747bac82910fd1bbe37786c89e330cdc1f04efd82960df277dc25106f53be63b4875a9deb14742c0415b824606f20aac15b00420552779c68d0ebd3bc633d875a9ddb0fec2234eeb8bc217741f08de307b5) (ReplayFast.packedGroup 6 0x336c2c58c9aa82f338c2c58ca2a82b33642c58c98a3fb47f495954138b163282a07d40f0b16162464b54118b1233baa07cc950b1e335a9b2d36527d150365a7858b1685474e8e98e86a8171a6c38f875c9d2b0d3c4568e94a813164c56a54079686164c510540590f6186aa01c5e50e3244baa00c34f0e4e213a9ffc5eb0d364e029fed2f727694fee399839ea7f314749535269822a4ce21a3d269223106b61a381aca7ef1cc421d8540a7eb164c64c53f38e321cf29f8c5e726a14fbe02e80b8a7db08f49f5c34f06d94b3e20092cea7d317ac34d865ea7cf4f9452d858f14d94f962c88593192d4f8e53b859319414f86613859314894f7e2688320a7bb0cec17053db861e0b829ecc1090165311638d8c44a7af100c2ff53d5834a3bd29e9c4d309be1b929e8c4d3093d4f3e1fd84db093d4f3687e90fb08a243d29e5c97d119d4f2612a82e0a4d30d3c93453c786161b929e2c7310c694dfe1d8937ea78703a41e44d118b363442738c7171ce14f061d88ef8926f007449b53bf81d205da9dec035006e0ad407584a4a757039c07493aaa77707ec1e353b98e1e1d9c3ad53b78a3e00ea9dac7230ebd4ece3988540a763139c2ef5185a30a36ca9d7d23922fe36ca9d6d26d233b467491c53ab856a00e42525377a6ee232a9d4c7070df615029d3c69123694e960fc8129037d4e8e1c493a182ba15229cfc89311461b1a9a5c33726954e7638f86910eb94e6e9cd8d02a4334864780539b8d2233ea644c68d0d3632226a8c68d0d3635429ccc68d0d3633f29cbc5990b36331a9cac54f0ab231929c9c5210e19347e2ce8d1ea72314840b98ed2a71f1a6c8da538da4363c72210c70f08414e2e3b585dea7131ebc0d05387867a0ba277cc70f1df14e1673f918524b14e0e3458d00918b231439f5381884e186a9bfc33705d14df688f8fdea6f71a348da5325a64a44629bcc87d119a1d7a9bbc8b724714dd64109114a6cb39dc8d253518e2e44ba9a5c25505d10c06117830105694cce0918158a65b153c4e7531ba43e49fc3af5313860a1af2602c0fd18094b5e04892d6a3571c8c8d5498781e6261a712c2011c4934de12b8d369a9307c46a44a9582422a52978c0ff2665433638f90cca5ab03f497852b181224b523e7c0f90f9d36ae1768daa81c703ec07147e981321fa291ac049263548b6021922c9b6303dc6d85215821e4852727c0471c9d380607b8e00913f040444f489d82ba227244cc4cb1131225e01f8896a33f12fc9a84efd83fa4d2a716c1fd2675385e023932c9c1f1db49894e0783fe38b2702c3b71df937f6184919e9bf7042491a4d878212385a37cc0930e8a1d1c04b8e0722d6381404a8dfd1b0e37ec9588e0f0e021be49b24ea58cfa3a92098c1fd02614a4e1da9292a6e71d9c922537182964472405c30110154dbe02e8260a6db190c32a8446800f1864003536b8126025473f536989ca4d9e18280eca6cb186431a8964a6c722dc39e53618d9a47a43a0535f8e160e7a455c3e508591ebe0be8dbd03451aee08480b6864b137c182866f0d75001e00388aa8413216436282f124ba13f410487af064909c611282709ecb01840ac4f559eaa3d94800535d8e4a1c6c3908d70991727442c689a0990f321c645868b1919321e348868d190d4b4e39a853d073d462e01f918aa35b14d48d6413182624b4a3f4c06f020a1fa29adc0550242065c0a9535983fa056a9abc5f900751e3e38b878ea6ab0fcc6d353538eda1b929a8c3e7094e122a9a7c62725c54d36086847b011d462e078918b00f14d2e26e857b0b7d4bce1da92f2a6530ee43b59328a2c701048b146b983fe0f2235bc6b701d61ae29a4c6910ebe232c40d8889070e1bb430e4ff58bca404c3488ff4a68f117425a804b09820f949a392eb108220e4207534788ba12d402580f70aa23a6e2078e9b09ed4d162a8855719d94d0e02c8479011d4ade38c85e5256e1cf2973c61925cd4cce0e99332a6831604252478f8f1e1d7299fc7eb04d14cf60ea8214a67715ec0df533983de03fc24d523b853e1ff491d53378a4e1c327aac1d303923d5299ac1f70a62058a999c2bf01494cc60f787caa65f081c18f4c1983de03e460c532d83a603cc053532b8f721f32798c04701e63cc260cc189183201e298dc2bf01514c0e45d87408f8f168c43787c68f0f1e1c27d51c7844209a2882c29922294336348861a9fbf1a4490e4f159e2a3c5c23090cc9e2b116c2298f149f1f11548694f0381f60bbc442849b0f22001403c49438ea6177246dc76f0bb9007600e8595238e01d4038806f11b63c5c7818f1d0342441478448db8b2a471c03a807100de250c86d8fdf0a5a06340d088da928716548e3807100de116c7f2853103424c0c46d40d388b2439a016c46321b1007606989431f1e1784069801d08b6115401690d2a4b7089446050dda4b6182200ec94301a63e3c00e85e0932f0bcc4cb401d80ea436c069844f00ea118400e90cc9f1f01d47c7845908b643b42eb90e69f1f436c86e84630bae4362072c8c52471034e038806f03423e3c46b401d81a60072016c0d3089e0076072850d005a007498d53298d061d6a993c71d12af1de48c149439286255a992c8b5101e460a97dc57b25b544160c5852f11b525c6422925722ba4974007816292871714882892f128625c4227806f25f6))))) (q (q (q (ReplayFast.packedGroup 6 0x553e200849caa9b0e7c1cd81ff02f153fe2f794feaa972e942ac8b8ea9630354a585135876e44d2aa4c3b70e121bec98e8e0506fa1504100814702ed510ea218584aa8f076c0d1554586161b02aa1c4e1088d55063918ebea1770d7495a4891a11242ec794904911223fbaa9fc525037654fca308584aa7f15fc2c0849f0376456aa9ec11b267124469f589111d7d54ee0dc8580a4d3025c2659268aa6f3f9478e90b52102224481d5135a26a549ca9b55398e66547c3865537828e0df2a9ac11503de126aa99c3f32a4d31de7128198938331dc4e055318ab22f3aa97c39f025b04b4386552d8e6a4e4aa95c6770d620ab2a94c1470075549e1af83610075547e1b1951eaa4b15fc8d7552384020682a90c169033553fea7f827eaa3f0d9401d551d937a15746344f0380d63c0a9cbc39f2a3a0e6a68cc59b1a31278e9cb89e2a8ff2774a3f8cecaa3b0c0c0ff83c6aa3706e40f154f7a9ee3102a8cc7350a420d943865451a8a23432751c1711d46152428f8446aa2f1cd48d3551597ee49645ae551382e20e62a88c14b07055116385839a93df5114620446589e211924f1ccc90b3a335a4f0c9e113de16744f149f393e6165c4f6550f83721612769c1751da5543640d88caaa170494093870ca30b461492c4917922e48e2a84c12303c953fe2f7867f0cee137c1dc825505c21b4ca7f55078b323382960c0ed015a4b02a82c5250b01540e2d981750a95540638c8d26a9ff0ee4170863d228953f666a89df0aaa31d2a7dcc33183a15544dd54f98aae276aa7bcc330aae26eaa7ac68d224553ce44092b2a9e32b2c2af89a4a9df31bc2af89d8a9db157c4e754b7805e52daa75cadd0aae2692a74cccf0aae2762a73cadd0aa62b2aa72cc6f0aa6333aa71cc1d0aa630ca663ccc70aa6319aa70d1390335537e66989dd0aaa31ca86ed0dd06d953762a38df50a812b36564858b15992cee59d858b166d536e2f392aaa9b31c5c38d8d2897871c5c38e8bc2a9af44e40f154d5857e462aa69c1090c2953463628786a99f1a1c9dc54cd8ece442aa65c34b0529532617c8294a98f035c06a83c8980b129c60254c587e61122a61c5e70cbd53065e0873aa97f057c7f24adf95be162c56a54bda9420dea968c51f25a21012a5dc68d23da464aa5cc0d7242552de00f815703cd4e063459380a96b0a141cf54b386324bda97ad2f50ebd52c606c85c2a827504c67054af8b2a4e2aa56c54f19953a1e2428e86a957163c5cb46e98dd2181aa54c7310e1a4d5e2fb9356918b1c5c4625303a606181aa53d2611ce339c446554a58a9e2b72a51c319222e174c1e954a18492095c01d549f8b1e328aa4ec4430c69526e28f9148a93349dc27b530390f24c0a91dc2ed24753a5638e8e94a92f1cec8969248a4f3163c4e348a1a4f22282a35c68d27f9218606788610b4535466a8946b1ab152563469378a91b08f4a465493834a078a8e8c61724911d8ea4791d10ec5516e18c945a9a2f16642cd8d16a923162456f49e18b32166c4f05379a6f2523e2f38660a8fb51f41e745bb89ba16ea293c0390a4d32662c78c98a91b0d3c983548b974e27540af8ccaa913388422654878d0e1d6aa42c5450a8e13842df548383c6079402d8156a8eb51d463285511379520606c85c0a8ff156c639547d8f1620c2a3dc51f0e1951e63469432a8ef476c42054758a9a156c4e754738d1a4ed2a38c3190d9151be41488a0a8db0c5c18880cea8d71a2c6a954698b1e2d0aa33d46319d9519634687230eb94dde3469323a6ee4c8aa31c58f1941518626e849ea8bf163c64e54378d1a50daa2ed43123d24692a2dc21107a5516634686c6a8af008c01c8418a8ab315c2c78c68a8a70c643c451f5a3ea1cf2a28ccef0ab231d2a27ccef0aba277a9a4c723269151361a7871d070d5116a228c36a8972d6c5a88559167151162ac8c1ca88713742e05395a88a4e54a21544983c6511e89c819ca88b3324676855318d1510e669854d18e52f0638b871d0e322f02a20c5f30496183aa1dc4dd28754efe2f5868b0cc12d7e5af8b710b2e2d925afc59b0b322d7a63bc55d0a9e15644df49c19382155c2af8c76938327042a989e2a2d703642dd4e87a2d63a1c9df854aa87f0c641e7543d8282477410a543b87ea127aa1cc68d26454c2e38b930aa5ef4bdc3af524d917613c49265437863250caa1ac59d264550ce8f69238a8631a44363542f89c61112577caef0b162b62a16c427219945ce27a871f0d22166c8b95319847a1c5c98c542b863208f46d15319a4724c5689788b50dda4c62443c23d24024c54374c6e9110d34c602d80b0997305dc2a54cb19972163c2c48cb0997334c42c58cb89a23166468854298b1e162465654278b3a16646914cb7996e162c6964d1d9976181a65fc59d1a3932ee896873a9523018c20d4a8b9522164c65f4a65997629942c78a8a9977164c2c88cba98570f4497a918c95132a242c7859114bd291ea138c2b0b26291aa13c58f0b22290a544ccb70b262a22546d427197a164c54654278b1e164453354259a9e163c6604b49943e2d1e5a385931445287e2c78591143d28965a485931449508e34d93e923a24872a10cba30b122e92a0fc58b14b550765cb858b1745506ea0d85890b1a29b2a0dccd70b2229aa3c4c7890e795046a088ce2986b30d42c58c26a833) (q (ReplayFast.packedGroup 6 0x151c0b88818ad131c4c387944b0e222bac11e8cf6ad0f04ccb42c08903455a0e02c8a40ad031c44520567f882e3662961c5b1258559f6b38874f0bba17842d99126acf7339c2ae89d6acf32d6c4ee813b14ed59de09987570e26079c46c56758b1e326ab39cc9919c959c637886f500e201d42a355cb8a0a17824f9c04f2b9527864f089f313f90e8e39983a2acdf0d4414c83aca3a34744779566d8cfe59ae2fa827ea3eb17ac34591f4acd3048c7165667a22a0f3c9edc29727b556be18795ae894b10042bb84a4accb542c01d56638b0a59869ac857eacbf08f4374565d81f636da6aac1af1aa954b6a96803aacb71474aa756598b9e0862b2bc06701f60bb406756558e8e1d6ab26c58b14b950f608a81ef287958fe3de948e9ff71394b1f4f4fac9a3fec7a756538b2648d2b28c123024e1602b27c6ad1c8559360e98f4e9e97074c0e48f4aac97185c50654458dfa5112003c4cf000d592629795a2ac8f03c403e564589aa112a8c7d18f22293cee79d8f9903963e827a7cf5d03923d3a46ac45307ca089426788d49ff7073c7fd51e9a3d21b32b21c98f121e08f448c5641808601eab1fc30b0d794c06980819503123f92b1ec03f014928562c58a14ac77046c0b15639823606dab1bd23f05594bee26e92fa9be307ec6f8563589ba4b6ab19c03f183158c615d82ed063d58be91f883ea6ab11a49aa562d87d6131c215562b807e01eab14c0d501d21432b13c47f0afd58960fe81bc82fb08040be562387260f5ab10c09501263d32b0fd1f70fad1ef611182b90f79587601c803706ce0fe2b0dc5750bc1586641e87a6ac2f0ee433f93b8ac2b195c97256138ece17826cac1011b29559609495649183136c1fd844c8033004c00c88c09b93115c6e455c78cfa571a355c4d10d550e2e034806b07155846363919f2985583e97282948f831a0c3e0560da44a1dec28b9554ac1704840bd531582e20682374d3150dce1ba298ad3150e7913e625f84f8a94f153ca535609aa4e00ec0a2837cac0f165497c56058e321a6c3ae44038e0e16042c2840328c1580e26e849cac031c2c37f8544abff53ac57555fd8b4606dc8fb8874abf71a4489155f989e21034441c6c711061812afbc8c9119a224c3c5841509521b2aafac68d23fa530c25386c6abe71a4480988830d9157c61df83d6abdf18149be887eabdb21ec46655eb875e1ecaaf4c3af2bcf09643d955e5893215fa30bcfdf0c2e404aad7c5e710f221f4ad78606a73f4e7c32f55e380ca3dc2af0d49f28a2512c488c723122145ee391917b231902d608180b4abbf0f9c028877eabbb076c0df529d80ce4a72aedc041022e072407c81b72aee01eaaecc1f70a5a5552975c4cd25d5575e260852f25d509b6086806f040609b2aeac4c707d610a2ae9c4691b81574608b81ed036d37e623084af1bf108ce15882ad046619c2ae7c5cd03e21f3aae6c1291c591ede02087b6ab970f94229840ea62719bc98955c98212134c05980250939571e2f7827eab7756ec41655c581f601f2ae1d18724d95706133861ca5fb3f9c97e8f1eab7f133c11088d4ab7b19bc24f55bb904256e61a883a8ab6f03e41098d9f00f556d60d2921ea3d347a439e55b386a2213a896d013225a4692ad8c357070d56bea478237052e0b82ad6c0b305d156ae1da9198a6970ec49a54ff58e3e3fd2978c04725e1568e0c195a2aa230edca8855a9875e3a7a3f4c2030fd148d607a9234ab4f1d9c2ee521588de4852727c0f31c9d56963b387428413201c1044dbb830e36ea8c4c1ed23113bae3b78eea8f3f0a6c3cf48c78126231a4b8c06912e1235630c88d525cd568e0f79554a5ab117c022807a9c73062496a845922ba1ec400b80051c7148ce0499232ab43015c8c8433daa4e3812196c33d065a03b2acfc06322de054aacec055011d3bee1da8efaab370434046850cab330ed43ad559780c610625ccce850e7928ce519859317315656637855919d1564e17482e7065a0ad29c3c0ad270d564602f806303c1563e07380e90d79563613f880b0c69241685a90651f022414840558b8136027c2c2558982e6151caa18544ab0f14c486d552daa3e54b23d6c09b013e036c3d69284ab0b05a41cf55838ad6468aac0c3b31d3d55fe38486fb073955f613a8234aaf7251c2c58988aaf3273c2af8c64aaef47dc3c95575876607a2ab9c5950bb9556e10183c6aa9715fc2c28e3703fa03b2a80c57f281d527eaa58bae874307a40f281230741509e03181569a6b0d948d74d19a84e346469a547b924654fc01d535d8e6a51ea89ad35d2a01097e12f9134a1270edc0f481e5028e424a97fc5ab0bb920762d58ef4830b061478492ff1e011fc640e87f0a7270ae41e750958e624e4a849c09b007541663a981e89edb424c7b69058a0bb427c85a82bb1f01416ea4f8cee9eef46bc0f24f71813e556a7b4cf69212a3ddc15e905c9ed33da415c82bf1ee13da67b482bb20b555c626b85c0aadf163c613550583765412ab6c2f905614ad628e92b4aad70be417f827eaad30be4156556785320e9aab2c1f902f136c60258db0aac708a4159556183f204a40bb555f87b655760fd91aeaab70fd401d5531aa622faaaacc59501c9555e07582acaaab04540b1555386060ad2923d451178248e4aa588b3069e491aaa8c65d0541479601a91e51d51) (ReplayFast.packedGroup 6 0x115c27e41a983521f92b12c05b02b156ee25384f90cba215c607848ca697018c0ac44f9894e13e2970c0fd08c613f4920807aa503017cb405267893625c400b84288b7f16fc3d680eca2ff0434ace4f5591da0ecc0aa4b8d971a164c516495b8b26326a274c09f013a13a24a8c9510a9e256a7a8c319231d3d3688c917f2229121e14c8486924b026404e8f50890f027c04c809d0136028c7b78f4d090e06bc4924f3b9eaa3cea4a9c68526951ef608187bc9277254c2c5893a804f009c04c8033005e007c01881532126055a172c099013a0b923d6c74701be1eb28f7c75324953fe604c809d0ea21d4c1734f9b813e02749704f939bae19d279acf351f253d5e7ab8ff9039e3e6a0d5c4c72501069e0d381ab23dd39d606f80dd013e0274933499983960852493c3b11ce9243648689990532249aabcc2512a2110863418420a9d71614b12857ea8c732ec959544b97d2163451e54018e8e3002983c58f0b2628fa97ac09d013e1a4a960c2e71feb041c05949cf876a0944170496fa5ea0f421aac35502720dba4b1d5bb07a125563a785e0929f1c4437986f10e1e19644a6c2890c69252e1638a9890d7137c69f484f84fa196241bc6350cb120a626f857e8f0b478419345618e3a1de49f5451b8dda0db2205d1f110d10fb623d85e081030204aea43d3821209ae269850c827b09ac388870f0e2604f44d78b4d16b62d4c2af8b390caa19245ae8b5907da2d5209ec13d04d649e409e855d0e1e518c09e433389e6328209ec3d3066609ac3878ced13a6157ca8e864919ce04f409b93f3116a1c446728c970bca1c3c676871912aa256495b912f08160dac11d877f115a162c42143d3ace22532199c33304d604cc1e988290a3615844ef89d70e1e277438889d50eae4c644d281e9137a1c444ea92e5015a271c20b840d1b323b64a2586430f091586199826b0ac120a6387957919a5146e199826b0e221c3c2b089d50a3627722b0c1330322064c2b092e51b0915863ab81e88a3726f44ef85e5247222d4440860287a709ac388870f0caa0f4c4e789d513ba276c32489d713be0fb62f2968924710f4e0c88137027a0fb41e9864919990f4e135870f19a61c44665965f29d64fcc45e88330a360c3c19b83d329ed146e3888ccb0e1e334c9f988b51042500c11d836b046e4adc2f2871904d6597ca75894f12961d5c3aa82e1052e324c205801b17ce39fc456856f0a350fb613596770caa1c44387864907da342c67c8d012cfa3434a01965f046e2bb438c87570eaa0cac1708297054e47d468343ed8c92061c32a844f109e0fb438b92391166205c2b08ebf1751158691c88b3223e1c443a7856119ea55cc9ce4561a47204f409b85e52d1225a44b5883687db04f409b87110e1e25cc67b8d090ac233fc5d7896f10d20fb43b9823b04ca3fd21f6c5e50e3e1a44960860510fe20a4a0083ed0c35213e32a870f0c9204f409b844f0e22213c4b98cf71a12158467f896f10d6258c3bb8e9f2583179438f83e507d243344458881115a0dac80949638e1e1c4467b8353260d213e32486550e221bc43a786f5247222cc88f884f19e233d49ce85950a8211bc2ec484f84d659dc32a8649027a04dc22783330de61d5c3aa9319258225945728963106e179c67d86e9046e5a2c13f82e10cee137c8a24837a47222d444088b30e2e1814897836b0476213c1f48773003620dc28d858b081d4b0691c88bb10f61c5c37987550bca5a2457492c10846186c34493991a0609fcb45c2a72cf94b0691c88b3223e1bcc37887550dea1504a8185950b6216ac991940b0d12340c13f82a725815a26459911f117621ec37886f5219a4e7421185950a8149462c889d29d6316ac6454603a556271a199c26b0e263ac41998603135d3ac64d0860383223862199c26b0276164c4e3426bad165a2404286032d021c4420e83f507c60ccc387865905220a2c14986111c6a39547488ead1d62088417784c704d6494421846038e1e5a24199968b0112180c38886592d2a3aac3888ccb081a324ab4aceab08a611747568eb50f0b110c28646039d565a2cb44833303021c4437b870f0e2631946398b3918d61ba411d860306d6196414582930c223954a8b8e91171e0bbc38e826b0e7a1fac3f788b510a222b42b1858902320fa43c24ed988c2118c76c569384425a46177826aad1f130427b4ed588b6105c76a568d882e3aaab45c13303455a260998ec6a60f08ec98355ef80e60a5296ac0fd25a93a7e2f295ee86671d5c74f865506655a1e3a795078b66177246ac6d10bc10cce75383330e220f0cb4386432a0e03ac18183070616112c72a8ec11d5a105c46a5507aa0e0f1ab43d5070de21bdc8d395e1860e0f1aa83c74f04061772a4fc711082d512e75584531d590cce099865506660672923c71d17310cce321870f272a1bc43a787550e261bd40ae81710666491ca25854109aa138c372833b2d125782a25c595293d491e387939502e21c4ca25815d248d0cce38786430dea5a443e48eed0afe0ccc344968d28a2448c387950719d90cceb43870f272a5a2c0b7967101da0ccc3a787552d1d5a36387939502e20574a4fc70f2d1a527a46ace7311aa3aaab48c6f50e1e4e5437885410b2a05c4a4f815d2d195a3e28586e4ad1b1c3c389944b069e45eca28568b8de21bd401980df26da))) (q (ReplayFast.packedGroup 6 0x1af627286bcae8304cca49573f84fa0e621d0c3a105d152fe348871f11414c263958742a1431c449844d798aae52fa6bbd5b1111a44526b9c68507620cdc9e448a786321a44453939c953735340d78a9a9adb42847c182bb216d35ae6b58d6d0d3635ca6b5c68d0d2235aa6b8cd711af21a2c6bb56ad89b25ab2b29c7eb074a594c3ca573dac1205348cc573baa96125c07685b78b6e54ea2fcc5f50bf20ad2b9cc5e5273a57b486657378cee19c418286bea9db1dbc47648a191421b1a441c691110551d6a3a855329d951d64de855718c93326a3a8c6913a615546644e0d812a3832b9ac54702425372b99c6911fbe57b430e5731a32e2b0ab97d0271fb60624787572d852a5cae1838072ae531da41d7972786f65c8e37f8742ae431a44a1956bb82963b1ab0cc58f15a9551633e96baa29b0d5c456497d8096103cb0c80a68a3708f4440880f0a36181a49cc5e30dce498c13f49378aba464a2e4c7170b921d8446288cf0ba225f2070d17b1192233c40788211066038493645c98b2a172477a81a512c503861e892c907510076070874f003a5c8c49b83b30d9d0386185820301c20f2a497cc71081a327a070c01d2e4624dc1d984e501c25b4c46ac76f0d9f0d0c1f040e18616080cb908937076607a48a680e10eda1b3a070c7350616080cb908937076607a4098914d0ff6189c310838f0a8d0076185820309ca00742e083cb0e6a038200ec9370ede007446a87fa803b24dc49786890c920072497c3b30b2a1c3c49786472a8924de185955a803b007449b91231271551627287fb234e551271cc4c11c715c960f78214ae47080c1858ddf01365c8684b83c6a6630624998571f83223652aedc19122ed54ce0c795daa1bb0d4486e52af8ed20ebc1ed51f9a55e4a9c0b991f880eb01d4a99571d9c421112b8dc023006a054ab8cca7113ae04ec5aa57178d1a523a061c56310d221b48f887d90852032c0618214881713342e6852b0852102c2b15715a2865c4c23e43c183fe0c1c1e0571389a61272b88c46f0dbd5c3e26485cd0b455c3623095cf1b3e5ada8eec1911b2a47748bb47b7822e1eda8ddc4c9237537ce07480d51be54c3eb5f84c1261d5c2e0f2805b03c506ae04b81aaae1309d4a8b570785324efa9dbc127276d5a8eb518398acc309e41de9512904b16c42ed84d50a9119863308825074d2476b30891cae0b048c0df53d980b64f62b81ce210891469e3b58ef080af1cc413e91a72a2605c438587050dee1c242a285471afe1384101844101da54e417e808500ae0a52b80c67709be4b6a6adcd191ab55bfe2d7953aa30f082c9234ef18e8a3bc26e1d3eb230e4ed2358c6b11b855bf61d78382a39303ac8e456fb875e57ac0309198adf30d740a6837eadef0d7475756f5852e0e9ab79c20b258d5bc61dc81e2aa0f1d4ca83405780c2015c0cf56ef86ba545ab76c71719c551f6a3e86c8add70ed412887b2a4d70ebc1ae95eb24d60f62b74c4e70bb55b9e01b802502a14d1653a813b16b1352e535813b169d34a69a28d290aba3322697c7510eb20f62694d34519a5344e2cb8d288b37344c2cd8d2e9a6734cc68b8d4aadcb163c4e6532da65a27722ddc1fd0b754cb699689d2adc71bf4385839ca8bb13c4a2e492d8ede24b2b70c3b303795b7e2fa85ef0cb14c06341850c91071794441516585e645927ead3011fa93b761da8361028e3b72accc7132b315b7634586c6a46348c41e356db8d0a183ab6cc6892b8d5b5e07f8320adab0e24296918c87bf445490f82a107be06da68dc11b1a354a7e33f966d05c21a2494f54d7a9ae0662b69c2030b815b4638486fb07355b3e0c0815503093a4e1d98e92abbb048caee526781fe499a9e8c3f32b2d1b5e17f86d70695226e44d802527a136d60808db4ad9b0ebc8cc56cb8d6e1afc26f86768b4f173c2d356c98a9e30cab63c3f30889496e022845f24b55b162378eecad8711bc40156c1856e0c8ab5fc45924b51f9e110804324b609143f38798ad7b01d40768033088d499e178925c92e313040f7818b08ae14bc4b8801324cd25c60c5845703de14bc4b84bf9898211445fc56bb8bde183aa8ec3f32a395ae633f82e8a45f07c491751d9821e4762218c4dd0af6127200cc3052d71004600880190861477e8ef8162ad7319bc15a514783e2451a8ecc2ff23b15ade07c96b5832a01eaaa8c2f52aa125c64b88428ad671dac2f056b1804a023ab57c4511b895ab636b8510a3bf477c6ff56aba47e0ad2b54c531085d4a7607e929c889b138c22656a783fe05fab52c3e709195a8e14383d6825b04ac09651478986451ab50c059083119ce1fd8672a2af0fe48ab569f840205e292dc0fd00f91b0618284df0cde1b02252c4dd0949459604a925a84df4594137569d85722232b4dc6d10a194a662fa8402836b0b54a69416782ce4a640da46218c4a1882a8ec46b269d441e1dc80ad03d13cbea8e8f2f08b2441aa8ec45108aa3ccaa3fd47f2a3a157c2ac89d2ad330dec8cc806102a55a5e2c68cacad2b1574672525f8d060cec4e74f4f9e9e497a7ead03b1e1206347ea568ba60240ca6c1c0f91b0518ce31983fb09c64db2b44d51f1d9d5a064d28a1302762a82b3bc175255d18ce319830909c659dc33d86c0acef18cc18484e30d8219dc1ff936cace306240b2469d81fe1a723f2c4c10baa) (q (ReplayFast.packedGroup 6 0x134417a818b2a79082e10289ad01c21d4c1dc83b50416250a50dc753119255cc8d149438e3a1cf445a88b30bba208488f8595243e468c51481af16e10b5e8f1838884171c741ab8612840b290c1da820b077203849b982d7040a250c2ca8a1b1f22570c51a858d17713e4650d8a311f222ebc0e4927e9f232e8c0d789629e77208490f81af19c5286e58b858d14353abe2d996769c53026416f4d75878e0bf49e34c298ea613541e24a47835e3382522c3d11c5248e2511ca2314f1082e1d8820b2a0e0ee41da8a4706ca2912105c0e10416505a5b7c9df14f204ec5ae420b876a0ee409a8a431852082cb3c89430b2a468c467883307a206440ea89a0841726b452183b50772038461487532ae6082c4d78d751441289e5b7858d144d082eae189dd2b8620441058a769aeb082c2c68b6f2796468a614c75324892eee14b966c968f00dc012815893a31cd44e84a4782e2067498a805502b1291675795e12a2d290e1d883b901c228fe522858d0b2630a251dd543263928ae35a8e4285a30b443ec49f1a286553c2a349d18a8e5b8c1838f2c935b03841dc944a826b1d4c09a85e085af2dfc2c68a2a840b2eec2c68a36826b03841dc95070382405c3a981350bb904e6237934e826b04e47c081350b6216cc1dc83b50762026408482d700de014c07682052c4a06740b882da840b00dc0b5819d024a081416dc3c3218d0b5e0d081a302d65892168d2252c7504e609a85c5027106ae8b7934a8273060429481ab0271081639a91ff2d1106ae1da818107720adc0b5903b039607b44c3803d008e05647de41a781ba0f1a09ccfe52c7648943ec8937207504d651d80e107720ed43a982b702aa250c2d985b1038227c4038853d026a3e647e3809300da178479d8fa12b920b4416d82d71cc607b47e48fad1f4a3ec47e284c707d60bb4111805101fe069c91d4135877207041da89ad13a206bc810806d076a0ee44d689d1035e23640e0815507621d4c2f08f3b2b920b4416d82d7021203b4175900120464034804900301fe01341118139040a04d40d54139935e01b409c89bb040e06aa4e8cd4b13a127c607083b9128616cc0e083b502aa28ec29483b10ea61d6451f83c3078e3a7417e838505d60c2c2f08f3b2b9219d452189ad148e06bc0e48d4b13e240c482a865d2099290e7d08f991f223ec47e68fc9012607b408d80ff099635d251fc9430b66290c51d49ad947e5d6c4d64a4381c20ee40e083b502aa290a523d0011fa6408c8069025030649a2521cfc3203e07248244a3f82762c8a51dc75312860ee453c8595118a491453b4a238b1a338a50fc58d19c11726a0f8a6a81c31d4c07083b9103a38c42d58e2b0a3a15142ec85490e625b12070d76107620ee41da80e1151a287c2c88a65147a172452240e1876a0ee45a383b9147e288c39a83b12ec2159c2948c3719da2e9407085951dea069445f4a23aec65d9451183b10772291a511ca2307720ed45a44a238772288c2c88a3a9447147451185810b2a0ee452191a306a249fc46488cf101e20cc1b783d1039229b2521c3b9147f4c1c5ee4a23834a5da42ca97652ec60ec41dc83b5144616442c98a3f076a2d4251fd27f17b9288e5218a23147e49fe8d1927f2b71290e2c78a43144228ee2c785c914755da61dc8e312ecf14742a25765aec20ee4532576387722a32bb0c3b92ec21cb4bacc51d103a16acbac576187724f9a2a1c51d0a855d7e61d869b18791f1e26887c681c333bc0708ba49d0b3a148c9575d9dea2084ada575b947a04ec4db45438a8615fa070c35701c24632bacce310a895d5e144830105bd150e28e8ef51c62150abaac7f700e60c24ae355c3ab86468aba9c2ed0fc55d460e483d0ae9f16ac2ef574d8dfe1bdc382870b2d55478e90f83a72c76478c4cb4d4d82565a9a5dac71d0e2e2ed24cccd191a9924de0f689988423084449b553383da54cab86c0452e195aa626696a892e304044b8567183de59c2b81c4d306691f9608087e4ac6303d4b184d8383de360ab2bc0952cad02d626280b4aa7f00d4a9f538787664e1a98fc4c7263d5abe3799702ad5b043cb5653098ed24c22b15c4c12d5d0f061c983c08daf043c36b56178e8a585a3e0c0f12c550cfe19f87c0ac8f00fcb23531389be4c4aaecc1872bb14bae29592eaaba30724ae851358e7244d2a00c7452801593e33d964eac430244b1051cb83f2472a104c0ff0411568603795a09b7704546dd554b8a3a552aa97c3652a5d564e1d89592aa5719eca95553f804254faaaac75325fd2a560108a94a1771c4c85d52b58e8e4ad289ac7172269540e39a9502a9bf51d4a6f47c78f8e55529b3c6710cee138c9b345bb8af616ea8c8c061232126660798998ac7707ccb1d563d857658f2b60d74d2d823e02ba6c22125ce47ec3c880492d7e3c74b299749852642d2b60c22125ce36b440382f7046e098cba490b5052a040c36296c106515d2e02f83f508355d2630c92e923f61e44ba580092d7e5d22ba5c61925d21fcc94b888f2e930a4c78e535f83f6459a797c3050cde0aba6a4c18b1a913cb637e935e9ca7394c797845b08ae114c7964e539ca64362b81c6fb0e121c04b81520587e6481249bc3d11c5224daba3c81b070d5d1670683a6a4eb1c4493a574387721082394c3570e5141863b783b320c224b28f6d1ed0e79) (ReplayFast.packedGroup 6 0x2eee1db8bbb2a7a4184b9e947f029607a419481a2aa7b2eec5e781c72a7a159c63a8717171e30741ab9247224648e407285d103e2134445a88b31042447c40b921f2daa5b8c1c44bbb977631d410e945497772f3c6388c7523264dec8da93a7116a22f4344882110662e3caa78c6f18da2eec88a575ba22a0f3cad88319111955de3469576ae7b4184abc947eae7723247795061a302418446d421d843a0392b71c11b2bf956fe0f191cb03392e5639e92390e3a2e52aa7cc71183a50fc565531d8d661ad40764c1980863062844d10321ea4224835931d21f5523eadf8e42a47f48fc1594a49aa9e2922526c299291d2926526858b14915b662f1903098b70a643314b91945a16345c84a4f949e164c2c88c5a949f293c2c78a48979b28e42c98bccad8b0cacb60c33901d9433e630859314ad3df63e286789ef75b047be84ab094e3dea7bed0cf096a3df2b60cf7f21c212bc8684f35a35e425a5e8cf3517a12cf659e858f166d5a2618c91ec8f8f1c1c38587c6acef07ec0f15665ae360e020d8c3430361582608380b69f4308dc809406f80de3e82381c06f0e0540c603790308a4b01bc292504d80de41328c8c06f23214d9e0379366abcb01bcb9d535f80de4d7aaf1c06f2e7941860379060835b01bc0d653b780de4eda9abc06f26ad52a603794a8a3f301bc8fc405780de015a358c06f0d6148a60379228a2af01bc8ab55e180de578a8ecc06f23b154e603795389d1f01bc74745bf80de16fa0d8c06f03610cb6037832c867b01bc19e55c980de5822a3dc06f28f5552e037954a9ee301bc7b8509380de424a12fc06f04bd549e0379526aa3f01bca8f54a180de5282209c06f082521260378848a2cf01bc8b34eeb80de3baa736c06f1cd934de0378d369bbf01bc6ef4de380de378a14ec06f05390936037824ca26f01bc89b40ed80de03b2893c06f224d00ee037803a9117224c44555c39496164c62b55bf900618d2adec237249156be14c8660ab1b17d4ac65599852e09faabec2372a2155de3c595af0d91149e01a8526aa9f164c2c68c58aa7b315c2c58c66aa5b02e4950805d2a8954a64519470a97b01bc29295e50075294650e823d14a1529638687c580de1f12a0fc06f297928860378249294217ec81845518aa228829e5c2972db13d563ac8f54a78f19fc3ad53bf80de053ca94524da49a1cea9c9c12102f104b60968178a70317ac9c053698ed20ebc8e0532d8ede178279dc2f71e754c761f295bea60f0ebc982c76f07b54be63b783e0a55b0974174528b8ede49fe1d983e0843b165446d42178cfe09fa05fc21d017e085a93bc76b24e949a63459470a4ab046c9175253898210a291dc7a9093a48be2b381b6a45716ac95651ff895222528fad3932229235e38c868b23d901be982806f11ad01c60f8821480df01c403781a0a3c7096414a4f758bca109c3028f752199477e3419598906f0a1441b4f578ce219dc18296369e930c0cba64bd39e922f342798bd29e9313bc27a8be29e6b163c5e64e779cee1b1a5b3d4a515c100a601b8029223a34dc3d94b619e6a3d5c0e981c91e912d7e5af8b6116cd46c63a7875707c1028e0518f369ea7024404b8f52a2f71c348aac57709ba553a7ccc5cf1f31448606d83c6a0ab133c2174209898a0822381c7350a8e4c74381870b20992ed638d8bb4815312fc25584f724ee02a27b7c0950122025c7b7504da6ba54b2694cd29265940c63a3870d0a4b1494291803aa04b43bc36290b4827f03d4023813ea047164c64f501f898a1b1427e500d8bde28acb9b50099102224c95984ad0829400e38c91f492df17bc4b75001844a0bcc1504ffdaba255dc54240118c32133c0084fd78cfe17f4154827e9fa706348ef4fd19fa207cc0f78ffc9fa33f440f68fd69f931fdc13f4fc3876a4a2a7d6c4df2b793e8604e936892f7024c4bd4f99897e04049178a969f2307ec7174f3b81e2001a5b9c0d501d214425b0cb730b3a2d8265fccbf1a9d39de253865e9c93446489093b49ae3469473b93be947728ec8aa4d6b80de0154b324d4b87265caa63cc5fb093219e260bc08d0cb119a638386690b092ee62c98ca296e3164c6494a9b93662e842ab8bae839f14940a9413f822e073c09f4a85808203e40c78078948f0254176925c9387043c28845518a52270464085511385290e877906521ce436cb609080946b35ac6b84a29a63e305caea4a27a7963f7a510c9c113d631e42ad8d22935b07f426e91b1006e39224b7c2552db5258e11b925892871794955481f855217f4abe481181120a523e3d71d0c69082e40f921e826b48d4915926481c304d407083b9283508162c78a60835f44ec338413581c214a41dc83b50b8a04d45219373040a26b410588110f8e250c50d8821243e06bc5358a1b1042487c08b880f27d601341ab89630ad630aa4b1c753032217740a085950f6a45ec90895a29287204453c871d1e7649523e3cb5d0b8a286c410921f144206be1ab871d231206bc0e48d4b12de30ac3e3925290231d4c2948a271a1a59e40c0881112c630ac523856b150920461ab85c50bba16548c692f922f6232407f81ef2b462084912921f0fb2291c10a420b840a290c4d68357026a4dcc070852907720ed41058a2706de2034407911f102e351c4169115243e4dac54d872310221d7c8c69541079e)))) (q (q (ReplayFast.packedGroup 6 0x2ed44d3873b117a20cc9bd8ab1134e4decbe949b5934e314c6838bb1075e2bbc6928a03181a057c1ab8f9e934f154c2af89ed137226d44d389e513ce0d5c14c868d0bce19825c5ca730c9227045da873b1166205c45a889317162eec5d58ba729765c5ca4b82b9155d2eee9bd8bb9af9a27625c5cc53075e50946838bb115df2ed4a4b8cd513be08dc6bc960b070529ce5778a7317162b9c5dc4b8b875e49f45c54ae78e2e53d461e945315cd2ee65fb8d0715da25dc5d882991ea2310c1d78b8bad2e4be498395c9216211045dc4a7395de192439c873f0c2245045c58ce32326418445a8881112629cc5198aaf174e2eec9244a73a32622d4410906126f62fc4539921f0b1a069440e8cdc99c72ec438e873b116a20844498cf91a0e2fdc57683570532198c1d6847f0ae238ac6714b8b98a6464c45e88332842516c558cb8b156150866299193116a5084be94c5397621c7439d88b5117a50844198b0d287e314aa2dd7d1155d508641097c8a283157ca7897a529de26cc4db89df05321c74a4a4aef8e62192439c8aef27ce0edc702814b2a221c241b081e704ae528422081e92426450441b4aef8e624f9c577927d2f6e00e422097b495df4f9c1db86490e7251fc38987712f9e2bba658c25700c60e0a518cba30b1a28c2577d42115de1c7439d88b5117a20844198cb1220a2f1c4db945b17d55f5622097b2971750fc5c557d39a0e2fc4a9e8c3caf933924be457d1971250dc5d857cf8e8e521abe6cbf10e52333abe5d0c929ea29e2ae4d5272b915436aba8123212d50a6a868ef2996f50a465b54d78766535abdad7b322d23acc12b97b49c931a347245771849e32caa2fc0d52ee133a6a2f8ce8af93341c5fb910515d95f1e4e3855719255726ae48035283d5f162ca93f6af87340c574910517e55f0634d8e48997316ac65c57bfa60e5bf69c481ff03415a5e12b814d2df9297e52f85932d2d5ef628e85ab27ed53e6a7c8cd0ad2b2e942ae89b28b9317242c995ad8b1a3252864ca730b263272861c3b1066e4be2688c1a30242068265fcd11197d2e0692c93eb17013ff680790c31e2643248198fb31a3f15cc7fe40238046091cad64a83974e33cc8828ae28b371c6454145998b36166468f49d5ad2a2752bddc51d1dea15fc71893cf0a915ee60ad837c9d271a043888e92a8d351a45a854aba9562e92bdbd7b104ae0924b324cb98b6e1474a828cb8af6b4edcb9a57b38e160d84a6e57b1876e38741c1814f2a4d59961db93bf2a4e0df25dcc20303fe152253ccbb914f132ce1af966497672e5c2c98a3095071c6c38e8bb294c732cc531858b150532ce2c9858d19655ebea5885deaf5b0964a884aa796ae2a9c8828b28af5707f42e04a37973e164c51b50238e2e1d7a53ad02314e9563eac783ca96e3154c5b88a68af53154c66542118e2638141db814b2a221c1410857a785323d32bd2c55f13a95e8e090969eaf430ee48505491865207a2577d49115dd5e7e0b493d50506067abced50b02a55e6e02e806103d114862909588af335a8c0cc5797a36a505a899c76f22655e56292857eaf270cdc94553f99c564f3c9fc5675a0c25b8a673d67519cd33ae675855d13b55e4612d824b0075589e2ca9626af1f0f6c2ee8de30bc14ab634292acaf1b035c075850eaf1715646755789876e3b22bc3c58d0b2632babc2cb372f07164c50e4e138a0e14047095781a77e4472a8cc7110e8a17bca8c577f82da0e624f0c9e121d954860a1952099df33bc2a78cd4ad935b2461b55898e6a5622102c20519cd5df678e8fbd031e40eabbdc58128355de62f88a3aa7bb4f7466553f5a7ea29babbbcccd0aae275abbac95b14e15dce8bc95188b23018c20f42058b220812696c021242532fe65f8d2caee30ecc0dc976fae165db690990968b6f14742db576b846619d2bb4d765073d44a68948582a9030354a40576780be07a2a56d4ad19c917e618185f8aecb0d740bc812106f95d8e1f9942eaec305240cc575d935e155c5a6573d99aa155c4ef56f989aa5c72b71c1551f7956ae10180ecab0b33ac2c78c9eaab3449c2f054a78b5a03b20e1c12303854fe62d593f894ff0d0c1eb4a5f94fe162c52f543d8bc217742d79126a7bb155c4ea53d586ca56126cbcd9724b146ae1ae96cd18ce370e090839e98ef54bcaa64c6984ae5be2633d4a12bd509361da835d2b5609341bd4c5f8a3e52a2615d02521cd308e62f859314a930868c18b568307060ca1e4c1f861e0f3a463c2371b8508461b082108e7f082c63945d18b565d9a105d5c328aa082c10e8c748ad71264338421183d24ca44c8832918ee4e2a105cb8f0e3a31d45e7856b041627bc61191ab0e7e529c2ca8599116a307cbae8c208417071c6348211294e231c632820b0ba230aa105c5950b9a166410593d518cd3a1614b868307724f722b5c56b1d0a31d288cc5dd0b5630d2742c76b2ab21772463c357223246ac7248e851f3e22d445e84d1104220cc88a83a9079e0bb407f88c6977752ec15c9716917f0cdcb07937e8ad731ccae18bcf1776071c63a8c6b171e31c459c9239117e1ba498c93ad2246039445a81f50ad608ec08b86990d1a20841ef56d5911a5132aa7c5ab11b52eee6398bbb2b8554f61ab87171c9244648f388b5116622f48d581f11042205c41984d1222a0e1c1e780ff22c9) (q (ReplayFast.packedGroup 6 0x1cec45a888114650d561aa8bab06aa1ca44ec477f83e23502394c2db06aa30f4add8bf08c0704cc4ab43558c0626cc30182db0e72157c3948a9b2d2a2e3c51885ab0a3a2ec49fb835517511ca616d86030e722a6cb4a8bb106aa2ea4398872928390d5634d9122823348e45d3871723fa22ec3c58b970caa12cca2c8bac80371c7439e88b5101e460c2b0804d1166205c1a7838b1126179c73d91fd0476046445683550b2616341f4877f0036210c41e8553081d180e38e873d1166447c68786030c9a56f2301c71d0e7a22d444082db2b82180c10555c19a1e1c7439e88b3223e1954adec9df1de6276a687c71d0e7a22cc88f82db0abe343c326865118e23bcc63a4d0f8e3a343c16d95bb0abe1cf4459911f0e721cfc5fb93b51de61a6c5f9864117dd343e39c82db29ee2eec68786511871343e38e873d116a310c2f38bc7229a448c07285152f8a5d7a08cc04d0e7a22d444985e71cf647f411d88ad02320fa46879176ab771c7439e88b3102e0d5c1c4818b248d1ff61a787fcaa931104a6e43418d06035c1a0974d05c1508631e82550d0a1944a10553f87863aa27f7c3e51fdd4d169a289daa9ff39246808c750d164a1c65154d99a165f0467e54a9958a30fc61d9707178d2c7635b90ee8ffb0d5c58e47818caa526a2b7cc1d29b6309a2b6c6ff2f6610d4a93429fa7da014473d85e70e3a0d3c8c1823b1d2a0e2c1f481190f021dfc3fe88430ada15bca618663243e0bd414f549b86761a0ca105495acbe2aba541ca8317d9522e3468bb0a8eb30ec61f87251839516e389978896031a2c20a84a90d8d17a62f48b00a89351242c9858d19495126b268a7aa84b17ac34f95c0a8430b8417487f72c1d37e60788df8a76317b4bbc4211a6e20842105c739041500a61db8028a03f040c80f538181e258f22d3c4c30b4d3d563a68f549b9304046e44d79820235e271cc0f91c7107060fd81c0a68316cc2ed530f8ed2249a953c0372a7d3d4e0498f529a9b0e3c6a652918d1657da946c229107d047608e960ca3af5c0413f51d1897e56ea8d5c35d2d3137e60258df8a28307d4afe51218e0e55226ddc0411b753fee28e95e49fdf116498747b783e25c3a0c9c1930f6d247628e891c9b6b07c46da45a783e2169a7aac7531ea93e7ebbb8cfe9f1f475cb17400785ee001a6e4c4c11b9135e60f896589a4b025caef4d1d8cfe53fa629cc5315d51c96392938084bf097cbd84c0ba9b62d0a2f4d1f51815102620485e90c09338e278911699733e3c78e4c53959615645704a6d94da153c5344c4d80c63762625d60b02f60d847594bb984a22ee46ec4bbb9376157c60e4a93936e155c5f348dd84f60cac14a43818c8623741c0957913fd0e0646e96eb0c7a1ce4324873f070209447e1833717724a4432483b50c7a105c5498dd89773016c02a97570529237e398870911be549a577c2e905ce2b9e19582b487030e0446e8efb2dd61bfc385864313fe26e4bea97b695273bec384870b1f86192412897b7029e2a4c32486432eae18b4145840507a6394a549cefb04a20a54972808f251a035cba647299c564f3c65c438191ba18f4b75864904a20ed439c873f0e72537c20b83c315260e04b058fef0e5243d2549c3c306c205ec54987291fdd2a4e1e190f4951f0fe42c849c7881a271a394c741291622cc206881719262f644e38729172d237631e88dc93ff5f2c53a49b9ab1624ea4b6c3f92b2d237632188dc8c0753bcbd2855f0bce180a49ac40d17b12376549893526e2237453a493591ba2a4c399835d04fa0e6c1cf81ff13720ebcaf59765152a25b449a49b995260d74399827d07360e7c0ff88dd0e2648c44dc976502f231dc1db81210bc63adc11b94f929b2347462589ff2de62a3a4dcc64913712a4e46e8bc30e7a22d441097c31759269e2af89da91bb19244d3835d04fa23749b89517152629e49bd90c895272b9c499498381ba4482499c9b518e923764d3835d0e6609f41cd839f03fe19243898a9317720ebcaf596fb2eca2a54ab188dd236a4dec462868915de5574499809f130615a42124933adf609f439991ab26ae237e220863491bb57ac11b835d0e6609f41cd839f03fe0ebcbb28717126a24cc2af88df23a2237249ad5eb04925becb6693b7177524ce49a91d112652eeeb7d835d0e6609f41cd91ab26ae11049538ffb27892ee6549835d0e6609f41cd839f03fe1c4c91889b9025a55940bc87070bc617dc090923f078e3adca3a80eb046e464c9bd88c5116a165444085812682181c21285691a7126e61ae873304fa0e6c1cf81ff24624a0c6bf83c7137203745394a9386ba1ccc13e839b073e07fc3898a93075e57acb7d9765152a505c577c74712461474a544ab18abe277a549c35d0e6609f41cd839f03fe48c438992831afe0f1c06e89b9046e29cc09697650bc651d41db930314063134b798a9294e70d74399827d073e1c4c0b9949b294126e675b959d0529269e32487390e7e29cc4d38ab1075e26e45da8ae70e7622ec3c58aef075e4f9c5c5c14b28912b9ea7a94e495632b9c4dccbb513720ebc4da873b116a22ec440878b15622bbe3b792f9260e0c3c85886cd04064ec2558d42527ce341c519d5bd2a2126e662989b58aa633524d3ca730c9218445c58bb50e721cfc4d3873b1166205c4da89b920c24dec5dc8a329373) (ReplayFast.packedGroup 6 0x28442c68ad68b371c6cb76858d2c99145e8a493572a71066e38c87171a0104769f4962728150386adc975124d9006e070801b1755038600d80e10b360474a0e85ab0336176c5e08bb109ce2eb41aac68d1141066e2d58e2b0a3a192a070c64d01c1047600d8bb301c2193400d859b01c22e2408e8ba1175a2abc38d8319291647b208ed41d0e8e1c449948bb517621cf445d88b30f16447c5d681198d1a145ca1c40e186aa006c2cd80e10232047451b8a311c5611fc91c88b511264fa41c08ba8823b55e40cd411980362ecc00d8ba7023a0386070801b174d038600d859b02322ec491c88b511762084449941d0c2603842d58e2b0a3a177423f93cf0ea21dac9f493b32aee2efa08cc01b172e2e8438d91fd081a2e3c08c8bb0823b0d5408e85e72afa44ba309caaf16262df41a895668bd308dc374459b803652aa08ec3810b35006e08e801b0e3a0d5439e88b5104243240a583b717e256d40f1411d80362d5c08e8601187a2fc438e873d116a203c9f588bd106620848fa87fc823b006c864811d06aa1ca43bf819b16e104761aa818100361dfc3518b570ac21c7439e88bd106622d441085e90e3a1cf445a88211166205c1a786130ac201341c5965f0476242455e921f222a56c43c4838923120bb4150888d0ff2179408e95b28ffb1c7439e88bd106622d44108561069e184c02691152ea60f3a3bfc77f003643223bfc71d0e7a22d41aa801b101e1dfcb78871d0e7a22d441081a5243e006c5f8477f8266052c6104729803633a2351c01b18790a7e04e809905cd050671797b88037050414f86a312ae0d5400d89ff0337052c1db81e903c60ca40cd91cb1c5616ac44d85da8d47255c4ff8957053e05041aa81810d460a7c0a0801b186a1c74aaa8e2b0b561ff42ed889b03d204cc3098b2e8037006c4ff801b0e52050414f835503021a8e0e3871d0e7a22f441988b3223e22d441085c51692505c9da918d28e60f3c52286a30d4207c44b589691511006e326895713fe0d54abc872906aa006c1aa8141053e1ca44ab8181038e1c7439e88bd106622cc88f88b5112620842e28b49282a505c73d93b5231a51cc1e78a450d461a844b480ff0efd2d2640e95b5186d255e14f8b490281006e0c093f5280e006c4ab4b498ed61c7439e88b3223e17742ca85ab231a505a41ec5ab2f751ca614f8141186a38ac9e785ab0a3a4ecc23f871d107a1cf445a8893187e10543948c50907b1dac88c47299166447c45d878b0d1a145ca32464ba79e4eca2acc40d1839145e2ca96e90d8d0a7e14f871d0e7a22d4410851715c244145f545178e3a1cf445a88210b1e343a14fd3e706aa55e41aa8141053e060441e85170ab21a1438e873d117a20cc45a882101c21ce45a88c970ac2162c11b8cd72cce192ca98455986aa060414f81410a2e1ce42ac858f18ae192ca0745178a2e51a400d8ce48a2f51a400d8c98853f4f9c28b8355053e5eb4394429f86aa071c0c0829f0c9a5614724905a8a2f4f9c1aa957928d2050407085170c9a158411b868516910a7ea34829f2ce5192e34280e10e221d1c3ad864b0ee122b6524855328910506456814106aa2dc438e873d116a208460585931a1f2b548828bd89817284c8828a3c96e3052c1db81e916e2078a456cc0b115a27fa61bcbf328e62fda605c14106aa55e41a04843876e4f9a394c72910852dc619494e0915b0d54abc8140848b2ce42a98b4c8283091460581408a332f3c2a98be6848b09144ff851902820914325856f96e2570a122c2450e3a15bc39e88b5101e460c09981410a320d5461b88ad1a1e345465d94e69a2b33442a98c709a1f511cb784c378e7219449ca4a8981fe35020a0c141048a27fa0a0c51902821934544414182820d5428c864d186d32ee38e9452986f1c7439e88b5101e460c09988ad11761e2c31e94ff29b105069f382450a3218042b783550302071c61b94692b0a050431e8ce6986f51a41dc85190d0a09142b08237169318f4ac28ce716924f6c6b841418e3a1cf445d878b24d205025a4cce711ae5612538ca6914e2109c525414182822ada122c64d0a3106a62c78bd88283158438e873d116a203c8c1804d069e22cc40b88212f4e487c7a683890236088c12281a9028114661aa85191692302e38e873d1166447c5a685531672153c7628b5928e62d722a7cb4d0a9e2d425a4c71d0e7a22d440781810036460ca568133150622b49fa4a83af5231aa28cc56f06aa1464a03895783024fd438e873d116a203c8c1829f03aa4b1a28cc95716a6255c28c8a831d8a2a265ac8e4916b92a0e38e873d116a2204519cc0b1671255e1aa871d0e7a22d44079183026606040e3829f0e3a1cf445a882112ae5bc4ada8bec92af1c7439e88b510422a0a28cc5171692145c1aa818115124f9414f4517ace6071c1aa818128d20a7e38e949728c6014439e88b5112639ec2f388b3102e2084407834f230608ec74a838b053e145c28c8d1490872fb4bd38ae28c07034406e834a86830ed43418fc304a20cec77d814d05d20d04059456fa7c220f41aa856f2f5a30cc38e86030c9a538c39d88bb10f618f4a3a46038e3a22b43018b2e8adf0d5441e871d108622b4a718cbb0ade30e2456d2a32272078c0f087530bba17841008dfb004205fa421c71d0266052c4ab8b2e907b55bc61b47298e3a))) (q (ReplayFast.packedGroup 6 0x97c012803914d24cb49ca8601075e29dc12c863d2a8a3b844df82b305b20a2478e90e720ca427c7c09081057a1f9a53bca69265a2d42534c27b20c21b6c28449e784f6279c4f4c14b0345279e36d89e713d219642a6876f16a21cfa4f4c76f0a11279e13d90610db614241d7871304f627a4a6f802b0eb619642a691c10db6196413d927d2f6e17dc01c873f1ca6200c313862d052a0cdcab489e691db323c63084f319011b6e1d7876d04f627a48308cc9005623b436d83e093ff394ca2a49e9829627fa4f3c6790d0d272e79284511e4d27264f689e926f6279a069c629052900b601680d289df13bc4fc84f1139127064018c888927124c076459b8b361cea2a8cc371e1d153613e8a6887bb0f742a844ef89de13d44e543dd9382153213dcadd07ba0ebc3898c9914ee2a241ee83af04f62ea4af58cb312d232d4aa286589753096420b8ba92b8532be840818d1fb52ea61ee8a7704f609446578ba91ca532be40192172d5e19c433c928d1a5d2ea613d964513af3c54484427b94ee2a241ee8745075e17d4323863d13ae2ea44b4916907060a5437f873f1bb218b413d862900b6394c610958d1a5e58a41e54c218cfe4dfa5d4ca890c8e0f742fa874513ae18f420b8c211752094412483dd14ee394c40185f50c4e390c33c883f1a5d2ea654483dd0bea1d144eb83af0c7a191ca6f850911aa105c28684d51212308253bca8907ba0ebc1a28337051e57ac659896922d20e0caa286ff0e1255a46ec8025175229dcb94865894ef49f41a286470e7e394c144962914ed2ea6401942f0cf12abe3b7978e95130ebc55795eb22d20d7c544876d17512a2655795eb195e2a2265ac7690c8e26fa657c3dd2d2e2abc8b4870906c20d7c19b9569194a105caf58caf0e7e1964bdf85091ca6200c3138678995f2abcb944ca5aa8a3dc43494c998eda3bc2648c50d09b248a406f8f7c9913485c33c4aaf875e0a3c5574c879cb237fa62cd10f1a113136847908d08a24242069d0db01a63c7261bd07b08b241fa610c20b219d302eb65827e860b0c141564bbf84fe19d404f87c497730ebc3b483e097530d1432189be97433c34838845920dd0f76ad483dc93ff0ebc4ff83da96e345a41af89be96a34e549c64b49a0ae3dac15e9072950f539468243dd87ba4322530c68514c10f761d78713150e0f74148916907061c1437f870900aa5e7258ec037004a054a540cdd907050f761ee8a87075e2a04bb8838104b23b34af4927d1bb2018c7708751137e5e3c9f3459b917621ec2cd4a87950e2b761d78293155f4be49f34a89adfa0f5a543c3af150e1eccbdf83af22d21c2c3d981a1271244e4100977a950f09641ee8a818e720e0432c43dd879a0f72136c26d0bb929ee399839a94ef47646d3863494d30ebc1ae873307360efc1ae87332ed129861c1814d0e264ab417080b301ae5aaa4ebc3af0e26275a518c30b2b1d21c6438924893ff0df46a6819893d703e410d49bfae5a0f624abc3af0e26054c6ec8361024e45e4147870d0e571fc41ec455b89ae17722a6c72b0ab615344f5472b93f615546914725a1d6438432e909c805b00b478d84571e2d00b622d802c8d9f0884b2996908b3b28c42ce441d8e1210121eec3af07ba10743b7872529be442cb948c4b0e861bfc39594fd06fa1adc0308153006e112414886cf19123fa486f8f210a5e06344df46cfa7321b3c7904725883a1c943b789571421275eb6691ab0e66542a4abc3af12ae0d74399926b077e09f4bb4495798963f944ee8cd302be2eba484c9ff21a51c96323872514d2242462586b7190e3fa44de8b8f02be3192392ca6912ae191c4848c4b13ae29843928ba117ce0d5c53b472582be1c92530c6b714c24e0c7f449d7936626dc1ab89d694ef191c4ab8ccd14ee2b72445cbed05322b8a392cba916fa2abc392888b2e0d275e323895713ae269453bc5eb0d1656ba534c90919a2342c4ed8c4b175a057c3238a618d6e4e647f4441d94c2299466483af0ed21d0cb9386ff0e560df435b841d190e43ba530cd0919920ebc3b487432e4e1bfc395837d0d6e10748778c8919210f761ee8a6127c5299e14c8aea943f287c53b4a61875e4be43b794cd2e4e0a34bdf43dd87ba29923c2c4ef19850f761d787692e524c2435b8ebb07ba35448778f21149e1b3e230845b21ae531486f43dd875e1da4b9491950dfe0df498486b70f0a2984643814d075e1b3c128828f016258641ee916d1ad9298627a8a5d0a9a3334345850921d5297628490e68f0b0ebc3b49729232a1bfc1be8ebb029a31c40c083af14ba1b3c128828f050a02c43c24a5d8a9a33423c2d0ef1e3a42d48408f8105ee03ec3c28dea8b3b34846ac859d1a6528c668b8d131a6526060758980942b080cb6980eb0795284e1bd837d00c24542508ca35163927fe78e845521b525a6626838292af0ebc19b8bb91f8510760308153006e112486d864f0522107465c4909875e57acb66835d0e5e46ac09094b491371cd40b885d08ffb5e2c6384557af8e164c4d0855714d11fe6645855f14911dfe3a390a08b3729242cd87fd0ff2226c3bf93ff0b1a299a44dcca50b1a29723fec58b0b262a1c53d93ff15011fe6bc38a608eff32d462c93ff195d1ca6ad68a5a8d475024509461b8bd61a6ca05852b0c35192e32488c08c27184c2c98a148c27) (q (ReplayFast.packedGroup 6 0x2abc127448991aa4a2c19b82df925a4a2c89989e12161093e03a865500ea0ebc244837d0cae0d8416f82512d9a49f412b952704b209241278c4b139220fc4c086491a7e1cac2da8d29046e0a440c289790b325b92395c3af09120df44e48f912d9a01d416f824f142a312c32b870b0b0234a43958291030927264fc82de849f0ebc244837d05be5b3493e8257049d16d663c955d03c5122603a8655091115362dc8b5089130b7c2da93e7028e12242a680750cae27e44fd946705be096403a93e70b6a153432b83bf028e05e469482370b320a447ea4599a26a1cec459911f116a22044bc89c90b32498450149fb84ae27f41288249107e095c73a8c67281e31e43fd94bc93f30a3c1eb448980ea0b7c12482570b6a27e432487350cae09641bb871313f630dc50287070bfe00cc21a83f923f2165463084e7191232646848cff1a1a28d42444c9999d659ec985905a9913519c462905a98c30a4423e4a0585be27e42da93e700ea092412b81470c9227ec1bb8a04986f0b7c4fc80750492095c2da93e7028e19244fd83770e2627f45dcce75209928161d78713256a4134aae809903c927f63e287ad281d27ee3a286b7051e02f24fcc5b50e6a0b7c1bb8285073527d62fd8bbf22b61afa4bcc9fb13f227f49d389f48b6b01d432a85b505be49f412493e7277e30dc502837704ae1c4ca0787470a4a0f5c5dc8a150e6e4b3c2bf475d8bf619e22cec5b90b3916d616f825724fa09249db93e7277e01d421a8147186e281412c8237075e503c2db817712f2195c89094dd0a921c542ca85b518c228d467f8d0d0eba2324440901319ed25e69f38147281e16dc0bb82df04ae49f412493b7277e01d421a8c37140a096411b83af2242152458485b512f2318624c97370ea20f8261bc64900e93056a21858096a31444876459d8b3a43b2584c9d5280659ea544c4971c6d281614782de93c307ec70844938b6e124caa54599a92e404c50245978b32350c2cb8d26933316646a942df80ea195416f45119a32356c4cc85971a550b7e03a91690dfe195c16f8d2924fa1c4c1d783830e0a1c241af85111ad6021c045870b0c920a2c9a6934308e61014a0784990d6e290a288c0750caa01d48b495eb06be144414a864916a125e6a6088b51166224c88f905b19d20474673451180ea195caf5927d06620d0c19b93e72f620b7c6258d290a2210cc0768fd528be1cae2dc89e08a2301d49f3916905be57ac1d7838324fa0d841af97b1029e195c6948331066e192403983430e121c2c39586b70a22101423a8a428a230fd4288472b855a1c2438585111ee219e484d95008a231c24385847d080a37cc91442dfabd60ebc03a838322d249f49f3814f0ad909ee37f846f2f65093e2b68075849e01d41d7829325f1097e901808f00aa0e0a12ec2df05d219fcb55424f80ea093c14895ea849f4f9c03a83af049e052cabc9490849f49f4bdb802500ea023c06b80d506860f2c1eb4075986e418403a95eb049e0a3c3a483af0e55093ead480752bd201d413d835d2df657ac389824f0e6a25e406880df0a2200cca2a8e530e6a0a1460a839e849f01d4b7d835d04f630dcb6681472bd64da462f4075986e418461b80750e0a38141d78a8926d20dea03acc3704f60ebc03a825f049e097476e92f3252644dca888e1d2f620fcc37f94dc84bf1db48ef424fa4fa01d461b957900ea30dc13d83af2f6e094477d8337007200dc28f86ff191101d6584864d24fa30dc584825f004a0ebc13d913700ea0f5c12781e92cee3262127c03902963184b9591e280eb2c24766927d186e2c2412f80392ad217c40128037075e09ec0a5824f06620d0c14791b30dfe5ecc03a93cf0c1e552c3a8955f1c21318601b87312a91093e33e8ca52b8e55ac1bb824f2d952c265848c61075e1db41f04c61986e0ebc630837d029e051c1bd927d04f61c4c62f872d1df234dc28f870d0bf61a1a62fc7130cb2317cbdb4c61961230dc13d83af18c2052ca88819907ae0f8482c816f00ba3266a5c83ca98c30d8437f870b24fa30dc13d97b71f2e3182644ccb5052a5374316865896130a3c1a28b089903103456a4b09986e09ec93e97b106620d0c58483fb2a96503a5d0c40d192d2c2661b8e1d0dfe0ebc13d927d2a225ec41c1814719021c2c9578b090a96080c5d04c818dfe1c2c630cc6129b9148601b852098c3110432c4c37a7ce30dc1d792f8986f4f9c557d27d075e2aba5d0cba11771093e389824e975318b414a4b71875e2dc25d0d0b1255d2d46b9583d695bb1cc49ab863480eb32c403a4a89a8fe00aa53bd1af11f51b762f085dd021e1b74534c4d70a19128e7438037094527a687e845f21e9279e2f7867d26cd272e4f389cb08aa117c87c49e7a1e63c8c22c90f0937f1d142fa87e68bdb377c9a9424f849e17b43f3d09518be00ea16cd2db2e6d09ee3f382d904f60ebcb66838306fa0a341b083e107ae4164b53819d25c91f9e16c827b0296053c04780d701aa0d0c1eb82910db757ac1e542d985b24da4b9444ef9fee3fc478342d984f627a483083dd075e0b6465886db0a12105c306916f083257ac0bd83f30fce51540e383cd174213bc7998ff700864cc482847e785b209ec4f495eb22de05ec7ea42d993ce0ebcaf389e704f649f412f85f105b21d4412c860e85b3279c13d92f324fa) (ReplayFast.packedGroup 6 0x503a492c7230ebe5d1c46547e19a164e0c68345978b2e266234bd77528064f8a199c72d25a1090e24c8404828333b41998d08804f009c4d9824f0d2e3bec1288fc30e161c24121864d0c7a1a1494992f3140657241fa82970fc25cdc0a080d90f860ba418793e11766463ca2547e1936609443428a031df60d7c37f87050e162b9c530414182823a92121c69704a2090c46993e68fbf3c8c7c2904123150d06684868d1a19090e34b8efb06be0944013824306760d04341925f05d20a9c32187bb2bdd090e9f3824313f110ee1fd84332e6d090e32493e70d2e009c12783c3082e1cfc21d801b11ba196477d835f0dfe1c143858fc304a226cc0c0871306d218443ef824320d11f7e50a87df136a09723efc75101ae03ac98085e084870adc1958ff5056a3e1485180490446090c3ef87e123f61e4c4cb8deb210e0a1c791443b849e009c34b82511f864f9c77d835f136619fc49295c913c219640e1894d0e7e105c1e18a8b087642fa4a6c67f0e7e105c1e1894d142b0ba44dac7bb27b22ea44e5494d8cfe1c2437f89b51c860fec4a649b59fea0ce439f84170b8a0adc1e181810d664c7428681eb2682176c2ca8a1501ca26d250ad0f51f1241ac8cd904900a2261a501d2c105c128069ca85b90a2244024fec04300fe1e4c3f08243245a088c84587f7214d237621d8cf682835cdc07484e50282161a34bc6970ca61a5c9f3824f0e2623749f145438b56150a34bc027049e26cc38986970c9e09641c1837b028a1c2c38286ff0e120d7c0418aae8d2f4f9c34b89f994ea29e4bba869112f2448c11b88d327c5278647695c88d2f009c4d980b927ce171412783c30302191c9f18a7527c229e45d9924722463de407286990d2e02440eb80f303e2239c6a049b384ae489a4d4c4990a4610124b4c0370066222a476c0371117126429294ea8eeb43d48528d05111610ee2068ca085cf243c14c892884f7443c4764083aa8a19f47b88f56804f009c9f38657049e020c77d82511f8619544b48a81163a016c043827b27c6006c33f82e705d210ec14b830f0eea53dc54d918f15251dd64d98a7514f24f849d3953d136d09ee01393e70cae020c1288fc31502021c77d824f07861dd41b0968b1bea09ec2ed443b8e121bfcbd9843b08725cdcbac971491bb469c00d4083849e2abc9f380830e26469a041c0270106096411b864912f11d865058a072c9628022ebc6b716a1020e3b08c8b0bae093c0138a81010e0dec3858cb30c92020c0a085810aaf165453c93e30aae23122ebc761004e0dec540808707061bfc9f38a030bad1d863b080268eeb582cb4547619502021c1c18a031fa9162691b89d48107039c06a848880e732fc69e85891a9d009e013825f01060a44540402780e6093c1e1802680e7093c1e193e700e63bec1288fc313c21c2c37f836111a62c743b090c729be58042d994dd09c2550c46e96c117511d861718df501aa03a428685da80e74f9c039837d0dfe5694127807307060df412b95270dfe09241e193e70ec21dd40c285d718951dd61be83610dfe1c2c1e195611c4a05ec3ba94dd279e3ff23b0c24f04b20f0c6258a050cb101ce12783c3163a01cc327825906f625a4326870b0dfe18f4aa28a0313f2006c35b9735146a537c8814073963a093c9f38a9100e64dcc323865313fa285427387670e861c549b983c31faa431ca7e94fb0ece17742ca8761119a276c3c588a1222e1a444d44a15963a112454889e99ca6570a039c9e9049e0f0c0398ea90e261b622ebc5d1191501ce12783c314061e0c4f48b1d2e364f9c3899629028228540108257283e1c2c37f8a6509ae175c28686dd01ae0a54039862d2e6a312a532c70b0b02299250ac9e9049e0f0c501878327ce1c4c0a98c37227e1a1c50a8c4ba9be431a61bd65114c927a6127873f07864f9c2ed85e10ed6280c7ea89e91d62537a5b8c6b700362d4651a90ca955f006c9f14a6587865a2c6454a15ae361c4c6ec8377137e1962469c7672e4d20662f085dd296258a428680eb055a3242013c0271032026404d81851e72234a502c6ff2fa9280eb8d824f1426582c17186ff06ee5ecc06a80e70b6a2ea424449fdae36093c50982e306ee039c06a8647091127ee00d8a6493f31124aa1960093d327a479449e184a2190ca4d443dae6a0fec21e84412e6d272639697349383111c9718eed01d65daa3bac0370bf6054c1be86ff0db60fecbd946db8cf654ac33845b581ce03541a545999e52115487d4489869657ba1d7c44b2aae2702127c3af049e122497c9307066201d404681a103fe0a3c36d4489849e01d4b5d93e685bf0ab4605424f80ea19541d7824f0e260b7c7668fc306fa1c14244876f290d122616f83af049e0e0c12b87132d9a0df4382848924fa549c1b0870b0b920f6624c94ea85bf093c83083af05be46ac0178075049e1dbc2cc837714260f641de83bf224e23540768259043e0f1463043d987b20a041cc42df8b3209441d7824f11aa1c4c2da928b051a1dd416f4957846e25e22dac5990522166412b824f02a6049c09183af0ede0ddc12c80750e2616d41ec87f10c92195c2e4881d0e6e53b44ab86690e1925e69fa8a752eea185c53c472b83ee40622dac28f0b33093c3b783af00ea1c4c8b487b30e0a1bfc38484892f3a021c2cc83af0f6601d43248b708b33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1782037c5290cda484c2b685492d1616cc03791af084a403c86095d5108a4a5c8ae879b2c76321c78245898e2626442b685490b6629dc89f456daac2079226fc0270706387412b837d028e00cc3a2825918bd10ee2d594bc8707009c1c18b8b0706009c21987091cea5edc012835f0876094412c8589093215b432b84de8adb10cc21d836104b20ddc11b838302f6093c1e18fb3218e10fc3b081871fb9137e1d78417136910ee0a088d3087511f68519069057a3e1221dc383049e0f0c21d8651189510f623885e08877009c21987091cea5edc012836106be050421e867f087652f424c85ad2e6d10ee3848027086639d4bdb8659087a19fc21d844f0706093c23e847905260a2c4da89cf2626504c1e1843f211111f63848027086639d4bdb843d02820d841c1824f282619fc0bd8025078617140e3843f2f2e1a245df87f7052a0b1c23e443d8866196401387091cea5edc1af86ff0e161d140a0824f0e2610f424c8f570ea20fb41848c79101655a414a43098cda0c2221ec027028210cc1c1834d049e17140e3843d2826196422783c3087e137c23c84730516422221fcf9f29f25cf4348843e89bf2f041e194c11166507461a881723ce0e2482f8c191e2510f601384330e1239d4bdb865906c200941af824f0cda484c184847908e626d426f86bf01ce3dda184c99709120c2414a4383804e10cc3848e752f6e009437f870b028210dc2c495110706009c0a0870b0dfe4dcc21987091cea5edc012856d0cb219f421e458986ee09441b081e903c6484c06a91ae8a4745fc2f0447d9e2640cc7ee96331ef1110600d9412887f448cb9e44338866009c5c586490c8e10cc12783c3189510ce013843306fa051c70e8257049218f40a09373049e1924148843f00660264849443f87861e0c62f4433804e0504398870b086610deac58e2b0b565edc1fd85408867009c0a58433049e05049b98027140a5edc7cd801b2af510ce38587310282009c31384330b561502219c4330297052cadf443386c21c2c39894dc83cf03ac9e14141804e0ccc0138141086e093c0f384330ca61cb2219c025006e00e433d89f9177e126421944378c8611f2219c2ad01ae039c9098f76880334145338bf4867b1f849cc939a8283009c20083ff067a079c12783c3086e10fc21a84330cae11bc291801b146a050487f443f804e079c200833d086e10fc211905b2b0a339c67485eb219a57b47ef443f87fe00e475286710cb21d4433f9245075d10de1ff824f078610dc220843f0c8e18f428493950e7e148c00d8c5921f9148e0128037006600e4338875d0cfe0ab406b80e724263ddc2e094bc883b1bf437d84048803093c291801b03ce0f0c20086570c922d42200c52303ce009c2c485f70c9e105c01385090802107470e8781852227fa20ec70b083917de127801b0786196451a97ad28fe440a2c4c6470bee18f43c044018b12195c2848589004e0fd4200824f078651544e582911392431a2c4c9b30a47009401b80330072079c01385fb129a19c43ae87510cfe0ab406b80e701d6484c7bb94bd0b8249140f385fb129a19c433f875d101600e4ab480271d4a0ab406b802524262784127803701ce3ddc2918405006603aca5e85c115ba0f0c23c8295046e0b6c0f4814b05c65374b4587150b121d824f0c6590f03105c3c049c9870654444e48cc88f03142431e873f0f0218d41458e528f031bfc4f08e1c83cf009c0f38333a4965eda0f3c02703ce0cf401c83ff06661e0432989b3849e1cb23c0d64f0db611f612895790f010cce0f38027066611f432386b688fb195c1ff833d09c6191cb9b844b0ea24912199c02703ce0ff419e824f078611f400d86b7086e11041998a0088fb079c1f9847d0efb0964aa2447d83ce00e46fe83ff004a093c1e18027067a3aa427187130c4e196433691452e6e10d4239867f0e6e0a54909877d1c410cf604f83fb2f6d079e23e865303cd0cce2bf858509ca5eaa0f3c47d0c9e0ccc01389f5136638140a5870b0e12195c20b840503ce0cf24fac47d0cae27d2501d73701d60b7a4fac47d0c9e105c23e86470cda097c28489fe8cdb035c06c86be8ccb1adc3e2866d0cca03744fa49b58e161c244da447d804e280c23e49e18a12105c4f04a03aa22052c14881a2936b101473a97b688fb093c1e189b508f927e62fd86da936b1954a3f90c6932f0bfc1a5477d86ee07a223ec333004e1df432486b708fa021c23c829106f61c2c384835f080a39d4b32447d8efa1944127864908fa087c658841f07ee265c11b82db1a52537438a94670b131624b3d4997849e0f0c1bd86ff2f6634a4863447d88fa13644da477d849e51fc16d4333804e027c26f97b7006e0ccc0a5877d0ca6191c35f86b701ce12648d781e28efb009c199951102965eb404f97b707ea137c4f0877d0caa26d23bed6850a151ab614889ca8667009c04f97b707ea137c95f824f07861c4c4cb8e1d04b2128c19986ad0ca6191c35f978d18c2332486346ad8e6e278439686ad0c921422199c713257e009c04f97b7132e093c199877c93c3318439f89998522394a3bec94d0e5b006ca3344a3804a00e404f92cf20621df2199c40107ea0ccc39687450e8e128a4cbc999132d26d6bc686490d7d2666013809f2f6e192432a894d0d6d265e37f97b3049e332416d494d8932) (q (ReplayFast.packedGroup 6 0x428c85c879905da0aec927437b9dda270401c89f8845f01bc32a822f00de193420b422f80de1954037864d0ca608ba199c01b06f508be1278027076e0f0c11790be8613582435d80b90dca272c01292e2845f0e0c39f414d8c8601ba041c059011d01be041814d011a068c0138083029a08bc13b8657011a10cc1278651030201bc22783c3076a0edc3ac836906f2018c0a280b10612006c35b8a351e5641b47c589fd057a0afc853956d217908be0138083029a02341178379034508be1278027076e0ed42198083029a023432b865113f601bc3ac822f00c60514184c63f061109de3a995ca829b020c12783c30cae10cc5b88433004e020c03783b50eb219440a6824904ae087caf083051405053604186510866009c1db806f029a08be037808308f209da0a6c063163a107a037c0830cae10cc1998027076e020c328843312ae10cc1be8083004e1d4c03783ed04ed01be1be8083004e1d4c1f6802706ea10cc1be8759076a0edc3a68753049e1c4c1178737086a05140a68309007217f403797370e1a12742bb85dc886b155c2ee422f804e10cc1be8083076a0edc3a98759049e4bfc1178145029a0c2401c85fd00de5c54b9b422fae3608bc2f087070df611bcb9a44338c92020a13bc027076a1d6412782768613052c11743058bfa052a041c02701060edcae1427786fe1c241af822f85be55ac18441c388660c142cc4083804e020c0e183b704b2255a041c083045e09463278416845f020c013875304a20df404180270ea609dc1174433a1e23c8c22d90f4845f070c1be808326e6093c01383b507860edc11787530bba10fcb05968b2e360acc35b8433086910fea919388886b582cb4589da886726944db89df21ca2762117c083004e1d4c117825086130c247e48294845f0df404181c3049e009c1da87530eb20dd411782778866584a139c453218108be9b983c3045e09cc13b8675101653241194277861213642fe973684e70f0c9b9822f04e6134c13b86fb0e8509de13f880b0a1a043c14a42738cd609cc18440838386093c1e1827716e2009c1da874d0eb21c4c20b85ef086a0dfc38586ff06be0d840414435882e17bc0e1837d004e1d4c3ac84351d4a5cdc26c843789ca177a21ac0631dcd09ce98996cb04e608d213bc24f004e0edc55781c30efa19620e1c24f0386191c13b8026886704341b9ca690bb909de1db8aae8387191c1278027076a0edc3ac87131baa18f40e183790492095c1b98425137e09da182c46108a63c9213bc73f10060f0c20b86ad09a6143408681a3082e1cfc1e183830865070e38980270eb20ed42fa81c306fe1c2c3a686ff1eae0d7c31e824f06fa191c6ea865b0c220f0c1db8753082e10fc21a908704ee10dc182948e886b1cfc21a88dc887f17d4405862904fd10d63ac85f50dfe184421a948f176a1a2421f8cf5150649348da8cc0887f103449a8b971926309c65185532a7910d61db95071c5e207421a427786be18448438277004a10dc15680d701d61434ba7849c886f41a485184372d3a582485c4277a10e0d7c30880b911be006421b41c3849e009c31e83c3082e070c13b90be886f11f444690a284ef0edc12783b50c8e18f439f814d028a0dd42fa87591baa10dc13b8235052e4fd4206892f126a32045cb8f51184d10de01d88ed086b4fd42068728838718f420b8027076a093c1db86470e7e0dd42fa83c30e9a1d64389971b163a0e0c219873103861c34405867704fe1accb2d4433a9be43d20e1c5f51baa093c38987310fce1c346b5805b0a3a0a540e185b52ad20b8c23e968b0fbd0e0e46e93f5138e10342af8383184e461c52d44258bea28ac9038676870728bc5ce89b12de62e1a1bec843004d097e23f889484a35c8c1bf422f9396112c22480eb01b200e42444211a79a0844879845721e10846229845d21f1052e3e28665013a2efa041c63d2a8a5d5404182df00b255ac14a406f81d60364605834b045e0a52013c06f0caa009a0a0ce2122b65222013c141004e1c4c03791a702960964128821106fa558c12786530786006c12f437d828201bc1be85030ed617642d59373049e1c4c8d3844086fb093c0a093730296096439f871300de469c00d83c3082e0dee46e90be8297009c0a0806f049e1c4c8d3801b07860dec382876b24ea1bfc329814b04224ca4385923f0caa097e20b873f29be1dd20a5c027028201bc1bd86ff0ca6093c38991a700361c2c21b941280df093c037801b0296195c1e184330bad052e1c1814102960944469414b80de0e0c32781410e261d9cbe78027029605041c1864f00de097c7e1837d0e0a533a12fc14107061d9c9b9864f00de093c1e1825f084a3bec3c194ce884b05041c187672e450e0e219806f06671adc127801b07862d42037c141004e01bc3b3833325125eda199c0270706050403786571c3a096420b937304923bec21985fb075e26a4013838306fa05040378e1d04923bec12b81470665097e12f917f2f5d0cce32b93730ece2062037c02707060df40a38e1d04b23814127843300de05ec11b83c305225a2c3b0843f05b501be0138333004e0e0c1be81471c3a095c1248e051df61d140a080330bf610ec26f844f086a162463083f5004e05043a283831df63874702837d028e162412b865b049e0f0c219828f05220a1403786710ea2) (ReplayFast.packedGroup 6 0x202c41f9569080a0e620d6c35f0f8a15b437e96630932125c01d8275046a0aac1bf839926b605b40d6829486ff4eecaad858086bf0d7c2744375977e02743e2856b00750d8640880ec861b036c4c18e7502f255fa0cfc37500220d741278713033e1ccc13e93fb07020e6c0ff87450bea1c341868c770a7218d435a83c6861b093c1c0874504fa1ccc38985f52a5e0d741cd93fb03fe1ce49b88c692a2e260c13b94a11442192471093951266345431a87170d124c74a5896e9114109de1ae839b049e3adc9418532833f0044127837504ee09cc0cf835d061a387411b8b0927f20d56a0a940328310c364ab824f00220dd413b82730e6a067c1ae87131d6e1eccb8d8b1d0ea61d342ff870d256a506c2ee85b30a6e46b44e8955b1d9d09de0088c69033e1adc1ae824f0e2609dc39a96f72dde05c41bf89831afe388c13a8703007602f4710427780224dc44ab824f0022067c9b8827728361ecc3a98a63061a139c2ec859514f228fc2c48612861b44d453c8355219109de0089371049e144c13b802f013e260ca758285288909de0cf85132ac6092411b801106c21d1c9b8824f18d21adc1ba835d0e2614942a194a10d0e09dca75847f2bc24f3c96785770aae0a14147875306f250f49518397061915dea72893315064e6443845578e8e0234630913f0b0238c40d04543828a05a40ce451380220d840cf8c6926e2093c39c837506ba3adc3d981450ea6150c289809b013e25dc475895112ce160c2ca85e109ce4c2c2c989448a8709d42bb85b52ada4a0cb6882348a271494a75847f14f24324a11977486ff0d740a2979f06fd09de67794ad2d9229b488d8b67063257cc4ad419f8e8a0dd4008835d049e1c4c0cf827304ee092412b8bb90bf6144c2ab895704ed144e13b82570022093c1ba819f04e61cd42a1911d028e144a2a1c713049e00441ba819f04e60d743a282770492095c5dc85fb0e0e08dc58485ab0a86562c8fc4277849e00441ae87b31c3a1d4c13b941b0bba165451f861314c6288c2c4c8a72ee909de00887b30ea60d7470e824f06ea067c13992ff27cd09ce39c973d29ee57fca7c82731f3d067e0cf823700224dc44bc419f833e004463493710e72093c75b87b3028a1d64182858905be09d413b941a8b1309e4ab58577982e0a520cfc01118d215dc124819f06f205142c4809b013a027c06e80df1cea19a46eb8bbe8b1331a49b889692bc5067e1248c6926e246643ac819f060a39d41ecc2490a4a0f64a50419f82d25e7c0cf86fb05060b7c1cc830b060609fa2bbc011049e4dc4634835d0e721c4c75b87b3028a1d641828e750ada1bf4a758499007609d411a82ab27ce09de32c808d04ee532a2b6d03104ea4e5c11a455792765eda299c39f080b4d6c14a437580220d74127837526e20edc70e84050e6609f49fd8381073607fcbb28745130629ca244d01328311016008835d06ea387411b848900220dd488e835d1c3a09240a784050a66155c8c991a51ac1155e45a88b31126447c2ab856d1aba4dec6af456d9fbe26346b1811d8a4a04722abcd611ace303458197071ac914ce1ba801106ba3874124911d029e051c9b885130dfa562ca5e859519f239c48d18cf88a270d7412787131442036c4c1892302f20e72202c24f046e1014289873b292e22d445e88811066404c6b48b05287e313a202c249046e44740a7814706ba1c4c2028715226a248c5104405a23a053c0a3835d0e261cec45a88b31102219c30386092026178c37584071cea4ad4bc094bd0a4a12642ca8405084614cc4628d268a93137c289c6e72605137e39d9497116a22048098cfa89135064896941488671cec45a8881292e181c80989932db10dd6008835d049e1c4c21983750e6609f49fd8381073607fc3a285f5130631dc9ae8d7f078e3a7495a931d239111f62f2861c88831394b9b443b8e32525a21ac69128e110ce008835d049e1c4c1ba873304fa29ec9fd83812a2e07fc3a285f50e1a260c6bf83c7263a03ac32487c687db342c1dac33d23690e0ea548c3c86fb0cf4a388ae51fbe2bb21bac741029b22cc88f814d14f10d8612796f72dde09e4aad93bb1de90d7e383958a86671344b6b4309a41e4452139c6911fbe144ca38417f82fe29e2117d7750d2229d2108c43b0e6d05fe5e0873d1166447c0a6d7751fbe29d209fd4eb0b9101bea7c8d08804f3bb45ff8670802301bc32a806f0c9a093c03786530e7e0f0c20b8333082e04fc148822f010a009c1da806f06fa194c0a680110e6e093c39f875906f60844368827306fe1c241af836104fe0ab4073817f033909ce3a687530eb21c4c1ba8145177e177404e87c522f619c2108c3c3042104fe1278027076e01bc3298aaf004e093c1e183b500de194c3ac873f029a105c1bd81c28023009c1db824f07860ed43ac806f045e0df4a838653030205341848a99010a105c39f829105160a4c008801b107a23747c2906921720afc50c858d15f1004654c84170e7e06041e1836906f60844368801106fe38bc86382731f0a41a485c901d1f820afc09f4011882e1cfc1e18211153214a40a2819702b62efc2a48fd1218e027473682eb04e63e1484390b921e243dc07a801084e71cfc1e1827286131cfc36187530eb2105c18481c306f630a400d936d11ba00e40198f851e460acc0d68deb01e2))) (q (ReplayFast.packedGroup 6 0x4dcc9228657082e1d248f78509209a5edc1ff87808487090c008811d0502519c9fc941285031c4c127811d04860044b75835d027e0edcaf393710f660924ab182810caa310450895ff1a123e7c18c8ca11a0a34349488fde85030c34a09828128cd0c3620b825929be100485542ab81a2023a121c13f076e1c4c3a2824300220d7488e87b3029e051c1248bb924961f12121c13f076e0474127824300225bac1ae95e726e244743d9814f028e092418687c50556194ca3342ab8556105c28483af13320d5463942ab8cae519a121c13f076e04741278713234e00441ae95e726e244743d9814f028e092418697b70f8a0d54a0985252dfe52f45108499272616b415597370ea20e04121843d06f10e06b0d83798b2a17847ea84e7141a281c9868a0a86ab1cbc142954c8557105c898841c8507598c24f946101d2056c2c0413f802204fca6693e684b32374639425785be03ac16c423584ea09e416f421f848600ea0e7c99b11ea24a44878947090e26220e1c11d143d051606a81bc827f4f8c08ec11d2dd6004208ec11d04b200440e795e70eb204fc30786fb0e0e0d7470e824f04ee09e42e4840306fe38c41ce413f823a09640088eb72bce1d341ae8e1d0e26070c0a2865100c6386ca2b86fd1ee204fa0e1c11d04b2004475b835d0385073e08e801104b23adc3be80630ca20d7470e81cf028a515c11a8ca4839f0d7412c8eb70efa070e3288e1d2b3d06b602196be833f0fe499b411d833e190c389801106ba06b40e182370492095c08e81cf26e2087c1408354843f087cb3d89d5281e404c95a947b10fe416c67483ff2752447c2ca9604843f1cd410f82810a925052140d2b527ae38aa10fd40f2ce6416c38b8432839f004408e81ad038608dc0cf81cf27ce4fe432a87f921924fd421d9774839f092438996f72dde05c413c828105061fc40cc9773043d04760e18257049208dc0d68011033e1ce40e7937105561dac08e94df0a061ce4aff8f9f152653a4b9e93dd0bb21a6c14c85950ec5047689a84df282a44d439d88b51166224c88f84df19e233e44b0811d19e50aae89a87391a5259cca4b8ce8839f44d40d681c3046e1ce40e782ab29be4324a4b93f4839f06b40e1819f0e26195414893e70ed60e043a381a306f21b642ec9131082e070c4cc95c2838700443d9874d0ea63adc1ae8e1d035a067c39c824f0e2619540e187352ee609dc13a8279039e087c58e85ff21760f64a3f85dd2ab614dc76743d9944643249c79418843f1cd41ae824f0e2631a4b7b81711306556c82693b700760ffc2a541cfa56a4f5c48e41c3833e195420b81ad00223adc1ae8e1d0e724f9c1c0821f163a537c22495c3038611fcb3186fd039e09dc00f805504f2394c283850101da16bc8944381915a44d42cd90c8843f00441ae8e1d033e19542b780111d6e0514634835d1c3a06b41278713038611fca7586fd0e0e49ec2b641c3a1925dd49b28a78835b00440d68381043e070a155c655033d087e12b82490e8a0d7412787130e6a2ee41cf839b0bf605cc4c194a08387070c0cf8011035a0e041248257043e0aac32a867b06f60de43a2824f0e260a441ec8ec9028e0c343e294a10486503a1ecc67b06f60d745098399073e20fc37d827f0da2394c7ea89bc8557067c0d68381038608dc33d80110e72447432a837b29be0aac0cf835f0492447432a8257043e0a441ec8739033e092432a94df04ae19ec292840504fe44741ae86fb073e38c42c08595118a29e2202c83f218d090e2928242838700449b881ad04ae09240cf867b0386087c32a837b05220f6636889e8843f087c20f95e113f10e0614281ac838700440d68257033e19ec14281c3177e09fc37d93d48387067c00881ad04ae195420b867b06f60a149b88249013a20fc1cc829102d20f640e18a48855729e48c988b51102122452f41ad80220aac39a81ad0f661d4c1ae8e1d1d6e067c127971b163a08d413b844d09d2101436886af0e0e09e458e971b046a19ec2898ecf26b619549b68b1d0b220e02289cd752ab618cc76944058cf619d4b89840489d319ec3a290bb0db609fc357965a84ef0d7470e839f23e609da226c51d04f20dfc7678e31103a4f9a1c0ce5314910aae0d680110f660d7470e8eb7033e19ec127971b163a08d42c882ab00420154226827907021b4413f86752e261c1c1bf957f1c625a7c2c0444d8cf6553414a86fb0da609fa1c0c67b080a113432a89e88557004475b835d1c3a06b4b8d8235163a1ecc0cf867b05560e04b8986d10ce90e063a98380880b1d4c14486e48557004475b835d1c3a06b40a98121024e5c6c11a819f0cf6093c15586d104fe1becabf839f04f20dfa155c0110f663adc1ae8e1d035a054cb2881210ea6067c33d824f05560e641018d748557004475b835d1c3a06b40a981272ca21654090971b046a067c33d8739049e09e41bf957f04fe1a2432a94df055506b60088eb7028a06b4634874506ba093c38996f72dde260c13a87c5209906b6389824f033e00441ae8eb71c3a1ecc6348145035a1d4c33d8405006200e413a85fd09d25c4c368867089d319ec29986710a261abc2744533ac06144a202c19f00220d7475b8e1d0f6631a40a287530cf608d42028bbe8a2717649f344e9a962170c6ef977e880b1b441c0c5e127cd0aae3c78a78846b) (q (ReplayFast.packedGroup 6 0x1c44305843288030d1405cc63d01710f662e0957109ca1b921b3c3bd06cd02e6121864d01725614674937b20b50ebe45781e886035a7c1cc40b9a51602e2159d50d1e6902e63b780b904231d641f041738e6a08440b9922a81730ebc121817f0c1e1c2437d85f301720ec417083012aa60e6a05cc0b90b910a0e0b893b0817305fc1d782430c1e1c2437d85f3056617c43838403050638c405c839f0516061416d8f6913490ebe945876f075e17243268243254200440d5945702fe1adc15983d900b20b6c7b496811f9a08bc53c43d9a2de515c20c8f7107ee53aa16dc2952c460662121c2db07b2503c97a95450ca245bca2b867d0c7a19342f78243184202bc7748375088252f21ecc2db27cd0edea3f931527290b6e3b78f1905b50ebe1d883e085b719f43a28711226617bcaa292f502fe1934328863d28ae08d412b82df075e0cc402c829484232074ba796290379067e14b900282ff067c0bf864d175a2ec4a7a8baa82ff067ca55819f283a19f43a2817f0e2244ccaa292f5033e004439c83b7077234741bc82a70ca218f48b7821128420ce47fd8a9b05b50ede0bf864d2a8a1944a2b916f0cfa18f42f7853305be018c0758f7120190d9e15a8651066b515ca20419f833e503c328833502fe0d9c953801b07721dfc7fc84872db6515c6b983372aa60f5a1b3c3b7066a067c1b3873902fe0ee432687710efd0d9e39c817f066a551497a87450d0a0044388832d0ca2308431e945722de15aa19ac3b70022067c19a817f0c7a006c3a38e930e3a1cf445a88bb101e224c3c5946927d656146748ce711ae400c1b382b92c310d9e46b90031602100219ac19f2a8a1ce40bf864d06ce18f4328844d0e3a1cf445a880f27d622f44198821066a27bca9891f518a50cd638e873d116a203c9f583d922de515c33e85ef05be03ac8068f71066a0694ac843d997e61c7439e88bd106622d44108512876f067ca07436782fe090e3268242866b1c7439e88b51042203c9f5833506ce163c56d8be518c639fc27a848886cf302457f83d90a910cd645d878b116a208490f8bd1066a163c5e9943117bd0cd65ee945d180d090e33e863d0ca20ecc2f7954528ae0b7c06b80eb201a18541fa959703d1067e0bf87110c9a0edc342819f003645849c388db265a1c0426b83352db5067e1db86850e2205fc121864d0e3a004439c87452a8a17bc1bc873d1166205c26f86510c7a0b64013916f09d20d9c0cf834f0b624e8a274cb23048a04742d893a089bf1c741db817f0e8a1cf445e88330d0a1c441dc91611a3a0a9c1bc954525ea090c00887390ca218f48b782112842307c5dd421186ce1d142b68149042225b21dbc3b709be006c10e9416876f19f42f7954509be193432883b689bf05fc26f90610035137e3a3817f0e2219f4899864d0e3a1cf445a880f0a86113638e873d1166447c45d878b116a208400886510c7a113426f84e9166a2aa45a58ce3168111365bc84e91651090e3268711089a1a14121801b22c23aa451880bd866e02f2121c243089a1a14388817f077219343a295450bde475c89982970ca2155c31e82d901d24c9409996f122de46ba121c44d02fe19341dc86850e22090c00d8d1d052e155c15395450efe3fe41bc871d0e7622d440780110e72460c099863d0adb1d1c1dc91072de207a47fd81bb0ad702bc39b961d0075155e342871d0e7622f441988b3223e22d441080110aae18f426f9667166a57ec59945579e9a2ca22a4ce7f09130ae49b0444d8022193438e873b091205fc00d83b3116a15242268821101e460c09981e3034a56e445d878b116a224c31e8bf129ea2f945808c128a9320845538821101e460c09981e3034a487c5f9444d889a2d5a244c64d09124aec38e873b1166447ca0b8fdf0c7a5062244c17f0c9a1c7439d88b5101e12242a1d183026614ce33e95450bde194431e945705be035c075900d0c2a41640f0857b0bb9144e2748c5523ea2c3a274d1232796445226fcb2b1fbe2c9a244c0110c9a19f40bf87110e8a44cc5ac871d0e7622cc88f801116462d745978fdf2a79121e34285f31d1e02bcac9432d8b6e4e1c1dc8a891ff60cb415382e0889b2d64a7a8b5c887b53d45a0443ba22a2f62219c2430b91107602c847708311016008940688030ae456c43ed82de06821eccc8309e232f21dbd4570c7a095a1d7d16f28ae222c20c417f8c7a19340bf439d99fa33442138c708707076453843818442594c973437d904a0b621bcc2a91a390d5605680af263a0dd2186c9a718e10a063a088b3223e22ec3c588b511260e0c1be83ec833f1cdc0cf427782da3a72127c76b2ca900a605b92df005109265588c7484871dbcb2a41458e8a529205cc0b9016e00840a241c381aa45aa0a7c32f160e40020a3c805274a151209fc5f5291d047638e8357248500a6b0486bb0dc90046008835d027e09f401487310736093c4c1813f06ba093c398827d07364fec0ba923114e609da014c13f0c8e04fc127871300220d74399827d27f60e6c0ff92310052047463493d504ee260c12485250a2d0476014824f027e0044399835d04fa0e6c9fd81ff24621c4c63b9565253100a6008802926e2070a014c13f00221ccc1ae827d023a55340178029143d04fe09f83b70e2600441ae95e726e244743d9814f028e0924121865306aa) (ReplayFast.packedGroup 6 0x203c45d844d174a5614abb8fdf19d2339c8c1966d026639a40f1411d88765a5408e855d24f1047691c88b5101e460c4e98beb030e047221dd2391166205c45a8821056e1524ac294ab0b1e10ec9bd95fb2da9152691c88b3102e22d44108ba52b0a2fac9bd95fb2daa44522a1c53328d1146628c8533a186087411740b9886602e48d74519a8d2597c289d61915c113a6b2f8ab6845f08bc5ae44dfab021132249c835152d122649f893d25491136008844c890f17a414d444d8536100611b86e9280d0ede14b846485370a6c200433384fa0a86324813e8537004414d83bb280e4f8453c9239117a20cc45a8821101e296c0708bd885370044a0382a107764f84b2f8593219229e451e88e711d21c5c9d78a4505360394891878903e21a3419942a1a80e1134374823b076e0adc32d859305411196344966c854329e451e88e711d21c5c9d78a450f120bb415080e5224603fc55d84d103e24a3a226c3bb27c1104e07f818287770eec9f344078bca50b2201c9c7137910060bf93f487ef213c14a43bba18600440bf93f5076f29e4a0393190d450ed6019849287074bd44f3437d8e4e5092140c67d05010de63a28f5686e70044608430da47a58da16cc101228d0ace1f391d085074a14a5e428181d64032139d319280d095e38e8bb0848b1a3473b422facbe2bb20d5c40d18e9067e17894d083372e84672417f8c7a00aa0a6cf712f2900ae3288739033e00aca3f87411166447c326958519ce3f7c82d402b8e72067c015814d0c9a05fc3b8819b07721dfca07419b85021ce462987fd13de0cf40cd968882ff1ce40a6864d0e8a00ac0cf87712f4205fc32695450bde19f4139419f8ca2067a054c0f70151067e32681ab033e44d439e88b3223e08bca728d151de624ca117c14d045e19340cf81ab02fe091495d9419274e505a122c3b90d0a1adc1c292a70efe3fe4122945704ae2bbc05780ad25ca3ba4292950f0afe05e42d696c501da0b8413c8303112109161dc86850489095e1dc877f1ff24a9c3a386850e22515ca6282571ee214942c2857f227e2bbcaa3828b148508be015864d033e44d439e88bb0f1606ac117828084af0524bb3422f9a2a538c19e947129cd067e015864d035605340bf82b3067a4fe411786850772095ca77830d049250cc18782e1033e506212bc2832db6515c12b422fa7f20cf41178171104a3a8c2ca9323282d0ace0bf864d03560534015801105021a141dc82b32db61c1c2f985f105062bbca5b80af2b1200ea159d3f90772515c8b78257284e07a4057841907ee0fcca8191af2de1095e1dc86850e2205c4925882518f62bbc0578702848b5b6c2f98e8f015e2bba117d4ef17760c34124943729e106be2ad85e08357053432681ab2a8a00440d7865122de509c1b941af80220534aa281ab0bde193433e865128ae45bc16f942701ae03ac30a850d20b217820d5c651029a05fc33e95450bde193411781ab226a1cf445a880f002209cc1b98245026649b428c41ab829a5514326817f25ea0044159837904ae19f42f7822f1a3a0a5c16c83790e8222cc88f9135080e45bc0d781ab06e604cc0a495971ee20fdc75297370d1213942bf8b43282e4684a1a8bda86e745bc1dc85ef0cfa07a40f180af1dd21064752973707ee03a42729524835706ac65541af8e8222cc88f88bb109622d441081af06e636cc5aa8fdf16b90dce5e7846517dd06be0d78be685b32fcc3a088b5104236cc5ac42b38bde551433e865104e7515c8b7823505be03acab59737052a02147b8425788f25484209422f8e6a05c42e8837c83573f7c653414d8356193489a814d0e7906be66a93af169906ae9f3864d02fe06ac12b86852a8a17bc11782d90b62176c26c81ae845f1cd4bac41ab805606ac13982b30ca208ba159d3e70d0200ac00887110b920eec1274273835605fc9f38257a7f21722117c739226a08bca718a8729ce24cc68a868d2d11090e3fd91550ce106ae9f38651005600440d5954528ae17bc33e83bb107e0acc33b886b2b8d06ae2f795450cfa00ac0d5864d22de515c16f825701ce06f440e8273045d06aeaa29457002206ac33e85ef004e54b4015817f07760acc16f82352ad6544c12142b38e22469a121c22f29c6539c68a83191f5e3dcc1c190ae845f44d439d88bb0f164f8453a8a79045e51c4351417382b2068a015c65100560acc326817304861ce43fe959529ea51420b9d32d02e6236a1b3c37326590ace121817f05661a141d882e106ce0f5a159c02b048605fc39c82b3251656546299531076e0f5c14c8329239a3db2159d3e70c9a05fc015824305661ce4a6f93f90ff10ace3b785e10bba135c286810d2352588c14a40b99a5a0aca015c0b9066e18f4015864d048602e4187817f06860cc42009181125a0efc0768433076a16c476584d309aa552c9c8955c876b193489a873b11761e2c1da840288670eccbb74403a82e16b476584e70d9a342a200d58519d252ec82d402b8c7a00aa0b9c10f14d100ae9f3876f02fe02e40b9840107aa0a4c388802b0db910061ed87590c1e0c0614496d082e74f9c3b7916f017205fc200840308660f542e4817305120c042ee443381721dbc38884330e961b72201c0b9002206ac0bf840307aa5e6471880b908060f540bf82430b9211341449444889b1614a1d85808807)))) (q (q (ReplayFast.packedGroup 6 0x36b48e382911f45021e7d78fa715323cdc177838505223e8cb2991c6806b09b40b080e300520a4c043876f124e022c49680b10732195caf88179006a09849a6847308f20a6c05196791f763ef47db8fb5268e3cda136c0e320c200a4071816104de0efc13881b107aa0cdc1de91270cae09cc13641678c92059a139c28f077509b625e844f2cf237447d38f011f763e7413682732d9e2772139cdd12aca0e5c0bc8a951f2a58dc7d1809303da3ea402182f3253909c601480e302c219249458295046e195428f820d0052195c2e880e284df1dbc32b892d124e3eccb3c92b916de09ccb40416181c60584014420d9f7a2a4cb9e93ad2eb9059e5b784412245058613c82890ede57c4aac40e38052195c1c280e31a52058409988af02aa0d9409381210246071c7f2901705160e641cf83bf0e2a30542dc854d21da2d7c8d084732b0e059a0b0c02901c6192414980290cae34a47de8eb901c6058413683d70cae34a41df820d01160ef4076826f038e021c1e68291269a11cc4828a430fd220a2137c6572cf22dbc8da8655088108362dc820d21d9058614580e38052195c22783cd070a038c6948f1d02c205540e3826f077e4e4c81d82b51fc909be7aa815507320616ab284de82c334a478e83cd1f7a010481d977d04de4944adb40e3851200a432b844f070a0f5c1df81851a52038c9c9953681c73c7485a83bd079a05847de83970082156cae291e101c509b637e85b6830b0f5c0148657089e0f341c28e071a523c747f2816102aa071c15a903a82c33c7485a80fb1fca05840c280c903ee37fc87687992da6135c272880918560c9a0b0cfe51e3a0e140c28fbd22c604540b0420d93c65042014c20d04e200a43b783bd04da178214ec2a50c69083610680290ede09c41df829d07aa5e3a14ec76f1e321ccc2ad827d07c24a2c14a826126de008403081792dc206147a789a0841b09c40149197077e0ef4106876f042219648be850084e300a43b7919707ae0d1419885e10bba0a74100973f0cb108361a2865883d341ec26690828053465c1ee80290766431c1df95810cb21844399827d0ab6083497281e927f60d941d7420da07609bc8408f1d041a03e419b95690362427c25e916484df07bc0f68fe52aca405a106c3b3070a0e84a9b40e3a10242d41778f1d052a03ec18f82b7240e4dbc82e4029a32e0f741e6838500524b947c080e3077a0efc81d80f3041a1844399827d0ab6420413882b7066e42d4177826e84e30f341c282ad213e09c46d688072c625d22106c3dd20764b947c083cd0cb21db41a28e0f04220f6487681f106f60ac482e820d05220eea1bdd0b506f6436c03684cd05160a44840906505de1282071c3dd218d00a68cb83dd079a0e1478e85210cb21b0c3b68345216a0f5c1de903b1e3208442a582b1213e00a4071905d2102083414283ba8a970dec0aa84172efa24244de45219d720e14399827d0ab6431c1df8521213e20fc2fc8337025a54da290c27d21023c741c2832f23f61e4481d8a852dc5146690c85188a3f15dc95c4441a68a2dbc3489718876b3c7c86a903d25fa17f2173c2e71335089611282f31c190e86ab285f687230ee41d042b5a39e001499840278d0a18f439a8d7312a619441c881710b0a598415a85ef2a3225bc013805f08323dc428f84410a950e4619b82550c9e254c342863d0e22142413d88bf25ca1fd413a82790c1e57c49c380af076a14842b78e8f07224132307c64f28fe59e40aa8fca8be71c7cb9940238d0a1dbc1d883371ae6254c49388d50046397c4b795528a2313742ef41bb84aa05fc342863d066e35cc4a988bf0a2257c4057827504f2149460a82b5037617bc2f9803a8c171dbc1eb83bd2ab117b696180ec8a0303b428085ed271517ee2f785fb2a89181e9b985d08147028c4d540b78e8a19f489940a3939a0554b3c80b70146268a2ffc5ef1815081654693a7040917f602287ca8bf7515c16f45f7a726078a2f9c67f093211042a445f19aa227da0f4d39303d117a604c801f0062026cb21826116c1178e1a283d6841b2bf44d5820d1431176635f976b093a00e42fd82de8b1319ec07686b127a65daa108c75104210d8e1b185888a2316e4288850904f60f7488645d7a63a52722e8d06127c517261d983bf07b5170e2f2930d2c4e4e7a2dbc7070e1631da2d6c5fb1475166e2068ba1194645cc649459982da06822c8c75904fd16367858f5f2052410c79d904a84f709ec6ab8785191d1626123881e84ef09d4976944504ee3cb2199c733066516161b197088b071c5c622457796de4d1430b971885530aa42a4456f8e6a1484a42851f00750ed67fd83b528f510ee3a293c6834f19fc1dc951b2de24c740dd843a80af09f40b8951322563abc0d380568adb1034613426f84de0c7a2b5c61719cd157604e8e288ab700d41b182752a99155e407882105ad11062208670823b004408e4549aa0a0a0a2a1d1eb07b514667da8faf1f523eec7dc8fbf0a321b1415945338a661cac7e7453383e607d47f34519820603ec78d44df8242520a21dcfd706e90b5e93697412b71061e28280b8823b14cc82d85430a320cdc299844d07660f841eb8751089a137c08e8181247222cc40b911f116a208438b83b3030e4984ac294ab0b1e3f7c1a7944d05ae2f620c3d1230d1248e4459911f116a) (q (ReplayFast.packedGroup 6 0x1e5c3ed81c7079a084c6c181ed1f9e06046ff87970fb6071c1e68d8302861e4c1d280770332050403983430136076c0d88ddf09c23f840b68f451e86001c1448f3e82db00fc05384ab1fc5050e0c08dff0f2e1f6c3c983a500ee06640a08073038e0d0c19883cd125a16fc27084e502863f440ed816d1b063d047f591bf1fd905e67ec91bf1e7905b603b82890b19050e1988141068624b42df84e509c212f40c08dff0f2e1f6c3c983a50f2220d48f880770332019c03981c7079a084c0a181db0296411482190471ebe39941f5962d095605a634f848c8297413c7b3803f237a414a0a1c34300ee06640a483372ed9050603b83370686034e0fe82012ec25db2051c0f901fa40e2039c3b3066e0d0c04f84dd036207f4bb7402b804e008c015801100e62d9ca56854f263233ba039d58519ce4e9c82d402b8e72008c14d91350e7a22ec43d83b3038e009c3a283cd06c60cdc33f937f05c24e1caf883d7236202bc15380ed0cb2023414a82db04c60e546a5838d2596050c547803b029605040a2821f092a090c3388533076a1a24039847d0b2d009e05180d30c9a18f412a92f50046004401580268147034c328863d04aa193c011802b272a028a069c65101a619f419a411183620d82069c64d0c7a19f42f782df077a55ac1eb402f822e15cc8a0402380221d140b683bd077e0444017802926e6008c1a28343036216c40bc80d30cb2449c2ed40d382da0efc01780110e8a04440148023068606c40bc9061068a0ef433e86070bfe0b141dd402382da0ef494580d302d217bc33e86510c7a008c60592070bf505a63b78f1902d105e639a820c82d300443a28111005e00a439a816d077e0ef40b480ed02f208362fa827d0bad05e63b7816d077a0efc088802f00221d1401480d302d203b49b992c30cb105a6069801102224a2c3a2802f005205b41df83bd0ede23542f080d90e6a4dcc0089127021a0fdc3ab87590e8a0b2c0b48c7d2cb60dca0b4c021004a06f440e85d92e261092069ce0f005e05b41df83bd0ede45f42c4402f82220044018801f005e460497a815102d205e413080d30ca60a6c2f488f482f30ec417240d382da460497a801f00220444017815102d200c41de82610536034c7cd81790cae590c34b898e82f3027c04e801f005e054497a80df01a200cc155841b0a1a236428c40d381be1afc32482ab01a505a604c809b00220d1419b8f4f11de23cc47188e111f208f498c861711ea191c478411182da0ef400894cd21860444018801f23024bd41308169068a05e47cd829b133e590c4ce898f0c2e26520bcd2f501be034404f80990066007c8a286490836143414d8f7b128d05a697a8031003e09848c080df013e0274108976b1bae0d7c14d89292c8623d44c48d5512310446861816d077e0ef43b7816902f249fc108976b041a177c6ef808902224fbc50b82da841b5dac26c80ed0112141c336842501a505a63b785e1046a05c40b68397077e05e4305876f23621d141c7820d259e05a41c9927f299a0ef470984d32b360a54b6f9791106e1a2453c912327c508d60b683bf02f21dbc93f90c3077a08d48d49228846b177c26e80ed0112044450b819882f305b41ea8eea82db1dbc53f892704f205e498283d70eb20d141988301046a05b40d883792ed648a42884379a3b210da180c09d013e0c0433b417980221d14014809d005e027c06d8179073255fc33b82891a5d09e63b7892709520de42f1827914fe0f6c1eb8759066208d40ba922901da13747654235873255fcb9f8234895305c4b5181a086f30044018876f124e4bd400f8261005e4dcc49688d902a23e8c14d964284f31cd43b7892704f21c2c37b870906f21d641ed42798ede249c2f1873526e629fc767839b02ea09f413c880b0d2617b432c44a1875e1582220c25502fd0f8652293af2cbe448c072878901fe07c417a869127bd0cfeb7a833e87bb146ca9443c58d9612a432f43af846e05fa1d0c72328520e1a155c01f055503864198815104e03821cfc06d012e131c92e437b85de471a1b2c12107f24642193c11d00350bce008946885bb111c31586230a6a5c7215ac22900220982158c6ed2dea24e2140c6930502481a13dc2370ac109d629b853f0459017602e8dfb13220b7489f4273896a452c5fc42718c4e485a07ac0f5148d09be25f84a7115109b6022807b25aa03e4815420dae3a5be41e24205990a06ac63141bb8896112406c96b082cf2714504842713d905869729509115d038eb7381512a3e370a01ac7510e8500a601486510052193c07180350c9a18f4a6f906102aa0834b8c8b6f274e4d1201ac0e3006a00a432783cd07ba18f4326816725ca0a4c1488905038e05820b3c0290c9e038c1ee864d0c7a3c7401585090c1a486ca2a416182aa0834102934481c700a432780e329be41840aa96791f79038e32783dd0147193405140358052194401a40878c9e519a01ac08704fa00a432794df02aa418432681bb006a09f43278a110bde19f411a40a384f62972043c0290ca209f4014864f29be3ef401a864f29be09f413c82752cf241843268a110bde19f40dd82de806b0a14015402981c600a48308154805300d401480e302c209b41de83bf224e0a4c32b928b010e083432a8166810f0f341c296791f4e3ebc7dd82ef0206021c15b831f100e) (ReplayFast.packedGroup 6 0x41e4087907505e20434787806702123dac01f8091204e03bc23096b70f22081c84184d103e22212103c0ef021e04340848f6b204e051c83c8f0f007e1184b5b82070f260e9483a80d7042240140e59381014a084e83982b7240d08463c983a50f22051c83c810f20ea0bc40868f0f00ce04247b5803f0122409c0778211110a41dc0f78fdb0252084c257907d043f15ec8e54213814e071c9104211899e132c83d820fa59a41f2103c79910121e4c1d28d8d20ea0bc4787806720ae4bc491a8795057e3e9c25781c703960c7c83e9005040e048c9588e2d09a2420a0a3c10f20ea0bc40868f0f00ce04247b5803f0122409c0778e551cae051c83d84cf2102116cb5b87910f261e648f88885074a202483b81f103da07bc84190051fb6083c82b8795057e4cba107c129021a034410781a31c4a559439a838f04ea455a107c12901a2083c294853f0a6e10a41f19190841f04a408680d501a21ebc6a6839722ae08b42bc8526834f4e4c7d3419b9c2e3e9a0a3d3550a5211a406c83f322be16f4087907505e2043478781091ed600fc0489027210206540a38dc11fb6066c265907d227610c42b385ab200a1424964863715223e9a0cdc1ef01de48220a3c10d1e1e409c84081950a52043c83a82f100ce04247b5809101de035484185cd09a207c46a08861038e072c2b38147200905ee8138f0f2e5e063c1718fa68297274c10789a0810f1c9c34892f6805700ac0438739002251a40cd817b2cbe22d4b39880f12c605fa043c2f3010e052cb3941998d1a0e9c33088270dce233c779414ba8ce00ac11e814b102621e4809864719cd052e0bd9271005502f63238653261e1adc05e402b8296144c01587691e3100ae008819b116a2084407817b28d20d4492c8237067e519c0cc819b116a203c0bd946924b208dc9368133281e1eb482d88b3223e1d1c9f39585035633a433f832d18424e1c01480af034e00aa0d5c7171de5066608e81988297052c289819b116a4f9c1dc817b0aae0bca0d4c6490355066ea33923920b5066622096728297052c289416d8aae23220a5d40f029605b20bdc1a917d505b6ac2819919d2191c67385eb02da52ac82d833d0ace066ca2a86512ce605ec108887910f621f43c59317219a0df432f96112dba1b2458084c114521eac2e381030b3e1222108c723119a3bca0cdc44f0c8e066435b833d19d2416c67385090bd6066c28e864f2ce605ec2e1859509ea38cc5d0825e8337339c327844f2ce6105c2cd95f9221213d464b419982da193c32393e70332066c1068253048e1522106c67f07720ba45f080af0551066e3d6801127ce0c3c0cd85152ce65614a55946920b6339c391834f0d221794377419b8afe54ec24b96c4833316540bdd6732b0a416c673930d273a2324467888110664c5c2598c97184e174c1e8416d8c9e05b411b86472ce656142b5905a82db191c9f3816d20b6561432796730f5a0d8c67386910bca1c7c0bc817b219a11f4211826303320c3c19583390d923fec4518881262e166c32b945483330d8c33f872f07720ba414a80af2c2a4f54182821e82f71a4433f83b910f6222446688a5273a1b242ca830f2a0a0a0c05782e882f3195c20b416dab0a05b4327967282db33a438793e702da4a9c1238253046e1d1c3d6905b0a4a05e41a685170ad505e60088ee328d105b69f392a702da416c34686470c021adc32b841728aa142486b90c509ea066a0b6c01127ce0ee40b680db01ce06e41bf970b290609dc292416d8e5e4f9c1dc92831d3a00d4170414b8a264f9cba18747281d050e4de8a4b02762ce205bc711016d050607c8d4081a7135cad540a3889e06eca6284492c8a00dc0bd84ee80e702546f4402d8526034c1a28073089e00b426b80a3125a270a039c343068a01cc26b80a3125a143a051d1811bc501ce03980a305263c22039c0a300e60a4c78b80d3a302034a05fc7e9003901ce051807306860cc41a28143017e0a4c790861905123c3a05fc34506620d0c03981410286108c0518181038e0f34b168845108e1f6c8ea80bf0296175478e85d5050e0a34521414b9e3643ac143828d20fe4ba483141438286377c04c801c8287426c27283b307b61af43a88dd5263a375c0fe90972e16488a069c3370686138406981b08283028c0398dec814701cc0c081c7079a028c6ff87970fb605b405f814121c217548714141830205040518dff0f2e1f6c1e681c702da02fc2e2821303da1e4c1d28791106a47ec8f88143066e052caea85290b72159c2c7931e8297171403b817902960e142e084e1218240447568393072e04c47c7907b065e42620bcc53d21b201dc0e391bf0baa3e34aa3902082db01cc81b81810282028c6ff8793074a071c81c91bf02da40fc27281b101323d720b6c1c7030205040518dff0f260e9481c91bf02da40d47ae84e1013206c20b6c0070512409a0a5cdbd29ad050e03b8337068606640a4814301f203c407e92131ec5050e03b8199028201cc0c081c7068637fc3c983a5028605b40bc809b03b606c46ef814b09c240dc10691bf207108367b0800705123d620bcc16d028606046ff8793074a1e4403981c7066e0cc410688fb003a40dc119821102f108ce7ff91bf1e8d08460a5806703e6399417a8233205e46fc7ad420d80ee06640a483370686484a0b6c1811bfe))) (q (ReplayFast.packedGroup 6 0x3bc72a8e5709f213f483e85c50b76401404981ed24ce291c83b9085042241ca006c01d20fe420c00685cb21010036841800d20f6004c7b5902700720244036801d20fe130c10980ef01b207c400c8db524ba4a3c42a8169157613dc78784ab096a042c83e907920ea016423c81d6803300e400e907f0986084c0d38f0f021641d41769073028e216442b9257181e0e9400c907d07d612acaea91bb091614c40d6d0050ace472c7ed4019803a41fc0d6923520ae08a400c41ad896a3eb41fa9078828f084c00e907f01de036472a84f709fa12ac361814720f9069e00e907f0986084c077816910b212dc27b4169807e084c6c681c0807301b400e907f0986084c0779085007241d408590271e1e069c83e83eb095613dc7cc885910ae090c6078168834f421401c907502163c3c813806d0426007483f80d5035a091c44f885910aa363412188730f821a9c2d381812e5e063c29481a6848f00e483a902703e2042c787801d20fe130c10980ef01b21a5434c827320f2090c43b85a50ace4b6a121c21301aa495c6c690552d521f042948fdb0302063c0d341ad9e1e00fc8138091003a41fc1098db50f22070201cc09100da007483f821305e21b1416c90268027003483d806d2106084c00e907f020e41d4813801320fa025c01c908505e21b1416c4039a0fa0414787801d20fe420c10981ad007241e20d6c4c3008a301201cd07d07d6409c0f8810720ea01b400e907f0986084c077803920e6291c92b8429011714ac840403980be41f40828f0f003a41fc01c808b03370b3430682b481173c3c0d690568073007483f84c3042603bc3c8879b23e2217c95e84fd0c221b0c3364013a04e07c4083907500da007483f84c3042603bc00987910f3636348f8885f148e00e480f907307c63eb48424013a04e07c4083907500da007483f84c3042603bc06c8e55002613f480f86c3210a051c8398a470116495c01c4147a57e3eb419286250945022e81381051e1e084c00481c08073084c00e907f020e41d480f9085098603bc27e86c3020a3c3c44786110cd9004e81381051e1e01b400e907f0986084c077885910aa495c01c8db5048625ec00981812e5e401421485292ac900e6083907501b20bc4176908520e619bc24f803900310036841800d011641f41fd819b1ed6041c0a3419ba1060034045907d07f6066c787810b028f41d417882ed028e42120cdc08b20fa032400e907f0986084c0778e551cae409c0cd87910f2e1e6c43987db10be13f48a185670b46169429486991182421431890810afa573c0e590048337409c01f82130381022e00e907f0986084c045885910ae363460783a5033641d4083810b1ed6409c787803f03835adc840419b8426007483f8e551cae0bc41769077210a41cc1238f6b095648d482b8229038241e403296471e1e098c0cd90268383467c6d885670ae6071c0e0900484c7036406883f308da00ec223915f0c5e542a123c1051e1e421400e907f2a3a496c83c408b8426007483f80ef09ee12ac2538f6b20f2041c83a82f10115003600e907f2106130c0068f6b020a041c83a822d1e1e409c00e907f042603bc103824380ce216442a8d8d1b6a000c03d422d8426007483f80ef09fa407c361822d210902a62969080801b0034813408baa3a4212006c091003a41fc84184c30426035c1218529048e20d46da806700020034787810b20ea022c83e84ab0152123415b82bf0576196c82b82af20e5022e0338f0f0116200a123c213003a41fc077879110aa13dc25a84ab20f241f4401908108da3c3c01f96b48487420c0f88091003a41fc261821301de091c442886110aa159c27b84ab0485091e109801d00ce3c3c04585db1261084e00e907f01b2395472b844f2102118c22e84571e1e41e483d810b020a0fcca8e90751ed6409c22290850d8a175429482f104c6420c10981f10c46091c29c80691fb5098e00e907f2102118c787810b20ea115c83d845d20f2547484282f1098a113c06c83f3088a14a481385d5020a3dac04886c501de03546e08fdb00d2062c0f7878704663504255825f9f4e094e11a907c8427007483f908108ba41e42318f0f00b2115c83d83f3042641da123c01d20fe130c04880ef0f0e218425585670487450c83e423383a61b8cad1421381aa035c068951f079508463378f49094a188496f41d787ea3eb424f841b20e6196c306913d20ad051e7d69072803b04240868f6b1e1e08446f58147210a0434787801d01ea420209cc2b520e503d6230845b20f2547483d401d828e4214084902701ea07c40f681ef210641dc8028fdb003a38c207ac793074a0434787902702123dac087907501ae03d47d381d325e2393c9c0821320ad03d68408793074a1e448f88147210a043478781091ed600fc813810f20ea03bc06a80f5027241ec0eb847520f24bac8418235014a1e549c082b7046508d60e381cb200a048c99d41d782123dac0868f0f028e421484087970fb6409c36885090b8a075c3e74233a0ae3cbc8394139828e42141fd813881eb41f407a823320f503d6840879123e236340a39085021a3c3c03381091ed6043c83a80d5098e5754b1680f50a5214ac308907720e6420c96f87fb0cce1b5428383d88467051c84286d1045b189c3364211821a3c3c8138207832a42020a3d081028e) (q (ReplayFast.packedGroup 6 0x3f6cb9797250fb236340ac40098006084c00e80ef0012409c116801920f202fc78781d704da1e443cb87a90fb6003480281c3001252c40968f6b204e003480281c91f4e016c0018125003241e405f81d70026084c00e8f0f04da1e4441a80b520fe03442b3919f20fa0feca939624801b006483c8213003a02fc0eb8f0f04da1e4441a80b5000641fc06a812f037e38b4006412d803241e4109801d017e075c787826d0f2220d405a9027000641fc06a81cb028a401483e812f037e159c8cf40bf816a409c00180d5020a3dac096801920f2007483f81051ed602d40018009204e08b46d8879d0f5241dc6a68f9129623f6c92a9004816b006483c8213003a41fc0e380b5017e40140e3801920f2000c0049027045a084c00e80ef1e1e075c13687910f2e1ea43ed81c3842a17140e190770ace35340db810b82363f6a05fc1c7003241e40018009204e08b437f870b0426007483f80ef01ae395405f8f0f03ae019c1368e011b1a3dac0838013015a41d418692cd20e641f425f8a46817f071c00c90790426007483f80b58216041483a8f6b096a36c43d3885f016a421405f9076803342041088f0f020a3dac001902701aa00640e3812d839638bc8024019825a084478781051ed6000c0049027045a007483f8d950fba217c00c822907e60fd483d907d0956372200cc01d20fe04b48138003001208b42ea82111e1e04147b5810b20ea00644c3422d83de41dc6a68fda845304147b580030dfe1c2c0688e551cae012402390571f4e0494ad0412da04e002400187090dfe035472a8e570302062c0968fda8423409c004801d20fe03641148fdb210208b4108907a828b074c0a2422d8a5e38e2115d533200908a600180091a9a41da0ebc00900061c2437f80d51caa395c0c0812d2e5d006600180d7056e0afc15d905720e608ac156400d8ace08a2004c01d20fe14a4006907903ae006478792d50f2247c4908962b20f614f48408fdb001241da114d19f20f900660eb800d20f214a4001801d20fe03bc06a810500323dac813907b0a7a42047ed85d503de08cc7d382290f421e8c91287db2c765c9480281c71c5d08a600e907f1b62071c0e593592009075e0eb9027003241ec29e8219a102062c7ed4019801a41e40828f6b0096007483f84b50a5258ac4208c0f074a00620ebc529001a41e400e907f1e1e075c83d80451fdd075e29e8cae82b33c3c1098e4c801b420483b81591e1e00340ca902682b3000c37f870b01a201640ac854707e6547c8dc415982b2000a006d07700063c3c0068fdb02b30e3c8dc403980220562006d027042600248ae87971c99002681381ef0a52084c00e907f01de59c43d88385000a0f0c1e685d5032a4b74b5b4003803a41fc00680030072002483b40399caa395c26284c1097e421483d907d0a6a14ec962400980723dac0eb907900be42040048f0f204e065400e907f0baa041c83a800d1caa395c10c92e10d861b1484287fb0c76188210cc0030a52075c83c902700123c3c006801d20fe034472a8e57000a01040218fa720ae086483d8e391fb614fc29b83648433000c294902700123c3c840800d042603bc29e8fdb03de3f4a001c1d720f242040048f0f00723dac8138195003a41fc2ea810720ea019c006821301de03540688e551cae086483d84c10452421417886c5203e25c497088551fb6000c0208043110a1ebc7d3905720ee07b40908397200a0fe48c885792bb908a600e800d20ee036406a96d30bc21dbc57d421983ae41e406c821187e611ac22241d7a102002478780391ed6409c0ca801d20fe17540839075001a084c009826d0f2e1e6c3ed885f203e09bc842907d07f608b406589eb079a41dca6392d30c4e380a01cc039204d05a600e84b720fd00e60048f0f007e42040068213003a41fc2ea96b7032a1e4c3cb879b074a1f6c42f8937200a05a483c81d7095600e20ebc213003a41fc07780d51c2e029c27b8fa7097e094a0b4c0091e1e420401f82132d6e1e6c42f8793074a007483f85d5001a035425a8db104de385c12f4145846a3e9a004d081001a084c00e907f01de03540828f6b204e17540a29079096a00240e381d303963e9c80282352e0a41f42b384bf0926467a004c1051ed6007483f814520f212d4004907b2102409c2ea810b20ea003410980ef1b621e8c3d387db10be13dc05a80cb210a36540c5847304e214f47ed4145801241ec00680d91caa395c1f9846d05b900260828f6b0122409c08590752102003400e907f01de034472a816920f2016400484ab20fa0fd48aa943b2c6a10c42b39005039607b40eb95d1036e3e9c089811b028a3f6c29f81972d3d075e260806d0baa1f4c90587a910be033c3ea87e5062a0862004c01d20fe130481381051ed64204006821301aa372442c885724ae303c1d28e171f4e006400484290a5214bc7ed8197272500660828f6b204e385c7d380ef01aa029c00c81c70383072c2b381a7ae0a40120b4d027020a3dac00e907f01de12d40258dc910b2215c92b883b074a575c4f980a71fb63e9c0e3935a828f401401cd2fb20f9006607780d51c2e029c98f825e8027041c83a81051e1e007483f907b0982084c07780451c7e01ec30887910f36363442f80130d861b1484287fb20ed004e00e907f23e258ac2949027020e41d4260806d0426) (ReplayFast.packedGroup 6 0x71c08082150fb2363496a8f0f0fba217c92b845d0bb602a4038907b2c5614a405a407180e2450c27b84a720f902a6006801920f2017483f80051ed6409c0ed900503da00ac2e281c7020208543ec8d8d25aa3c3c3eb91f70ace58e40cb4071898a42143f4907680bb006483c80051ed6409c0ed900503da077c01581c70b8a00340008e551cae0174787804501f208543ec8d8d00f6113c94d86d9241901760028f6b00b600ac0008e551cae017426a847124264ca4286405da0f6006483c83e5210201b40028f6b204e076c80281ed0126077c02d81c70056000472a8e5724264ca402e8d8705aa488c89f905720e6420c028822325d621043bb8003021501762e2800d000241d407f82150fb2495c975908309ae11ec2864019800a3dac81381db200a07b402d81c70056000472a8e570032534c065932900ba3c3c1498477007e420483a850d1fb603fc26b811b1a92420a02ed07b0b8a003407c82150fb21f6c6c6805d20ae590422d908080bb534c72a8e57036a0b3402e907520e607a4b2b4019800a3dac81381db200a07b40e3802b0b8a003483f8101042a1f646c6801900e23c3c2a88e4c80e341fc00c907b0982409c01585c5001a071c080908108ae05ea00cc0051ed6016c01583f300323c3c23685db2a8618f45204019800a3dac81381db200a07b401585c5001a071c83f8101042a1f646c68e4d003241fa002c02b038e17140549079000a3c3c813817720fe0064078800d0f8204143cb90830fb601c20bbc177200a409c0028f0f015241e403190810136071c0068001019641ec22d87c10f261e5c1d287db2b9e420c83b84d726be378c839938120e9032e23484d5019505de81380051e1e02a483c8063014200ac2e2800d0002069449b81e50fb21d4c6c687c1089e178484085dd08b6135c83d80cb8a1a16f431b9204803b007483f4005a04e001483f802b015241e40659081038e1714006817720f6115c260817b82f6065e0018fda82f707bcb92852f02561f520bbc46d27a10016054907908ee00149e8907a800b02a483c803f1fb6071c006802b0b8a032c23b90272e4a1f6491287d503de01a400090612102024472b852f02c658ec0029005130e077415b9597082e0fd493b907d0a1a131c07584d9110a0d2c0a8d08505e241d2054c0a9019703cc81340a9a10205447ed80a9019605a6802802b0b8a003423087c10f2e1f6c0acc937204d02a60a88fdb0242071c0fc9027015241ec2298159095e41f40018f0f2e1a420c2bd91ae82b3012c00681470197000c78740a9a04e026c02581c70056171400680010152029c3ce87a3106a1f6c10a80cb03e2420c83b84e1259a4d7c6ef907d252a5a92054c4b5095e41fc054907c82a3012c0e3802b0b8a00340a8852f0a5a41ec8418159204e5c943eb83a5014e12bc1074159a00a046c0f9804b038e12e4053879d0f5206dc2b391430ae241f20a8c02b20c2012c0e3800d02b221143d181511b62029c83d907f095e41f48a18567015240140f98d1a81534f3c26a81c70056000472a92cd03ba420c81391a72e1a02a42864159838e00ac2e2800d0fb65c94813415187ca114c02585c5001a575c21684292baa41fc30880cb099e41f48429027130e0adc36b907505761b0483941478f8203c46fb414580223d92097c2eb01d901fe787800d00fd04b62558f6a825747c49088429002e058a083c0010f850416080800d0f821e4c3cb83a50fb646fc49b81468007048402a8197000503be00084b501c71f0c7b540d786ee3d9206ac5cd10ca5ada068c011269502fe294852d088a138484140ab801a4b543cd885f0f2e21442b1826f0a5202aa05ac52f016a065c7ed40b58a5614bc84197a31fb502ae401907c815311c4787403f832e15d201ec45b01021f02006c00d204d0076787801988c64202006c00d0431004e25a897c801b00347d38191210100361038f0f0302048400888ae801300440aa40038022055a000c0d101aa000c37f902700023dac0828f0f001a071c0048181031e05ec7d3835d00b6038a004c0011ed604147878067020e41d40049083204e07c400e907f0b9e004c2618003042603bc06a8e4d0f221e5c3cd87db10be456410d889f200a0c544bd400d80023dac0839075020a3c3c0049083204e07c400e907f0986084c07780190fb21f6c6c6965720e60034136964100f641e482b803d0335003600180011ed60414787810720ea007483f80092106130c81381f100321f6cb2b90730462003409580d501ae06040c7817b1f4e0d7402d82ad015a054200cc0011ed6003408280092106409c0f8801d20fe173c00180ef01aa08540c09077071e05ea000c0092106409c00e907f0b9e130c10980ef012205a427b885710aa216c1d287db003235e40538001009200fc6da90571e1e0a3483a83110155006600c8fa7204e004c06a81c70396069a00cc01d20fe002484190270b9e130c10980ef008e074c00c90790152526405340a98026007483f80d909564b6c83e40138012000c38585670b02004c0e3800301aa38ba009d027003a41fc00490830986000c07780d50b9e07c483b80131fb602a42d1886f0fba08540c59080815300240549082803312d4a4c8db0802704ac0f88d4d071e14a40bb85a3030221bc3ee8214801b007483f80092106409c2e7810501de))))) (q (q (q (ReplayFast.packedGroup 6 0x763068475082d005e82b82bf20ea02845a490850026001400084750dc20be415b8c7104d60d2c008957514a23a9452a868d14b1004e077907501923c3c009801700ca0034306801d112e0adc15d813881df0a3c00b40c98522005e00b9057000a3e9c0778117200a026c83f80f7008e0034000829320ea0afc3ca9081204e1e942ea8987101203240f890770646420c6ef8124802f005c787800d2315005e0838f0f000a3e9c07781151fb6045c80281f9002e004c83f80f7008e028400680011692212403c87910f2647c41d291bf20fa042c26d84dd20f6420c045925281df004c83f80051f4e011c0069081024e038c077811b1e1d04b66388ee7082e200c27980650a5205fc2b2412b88da3b9a077c01301de049a071c45701c641ea093d07f01ee00147d38047001a41f425584ea824b1b148424013a0fe41e4009812388ba4202009d07f20f200340028fa71b621e843dc80f722ee005c00940ef88f203ba08dc4b7028d042e227800101c61544370826a820f3c3c82b800d29aa41d2082cee900be0fd4328841e81df0fd4b5040e3889e0fd4776800101c641fc1358637082d038e273844f2d42007206bc53d100503560028fa72b461efc1d284b11c2d03460028a851f4d01fe0028fa70392045c006908100fe45dc78780a920f102d60009229016a41d417e9076816b00147d3811703da1f340db8567000248a40559085016a032e8a1907a816b07b4049806d099e499a055c30b20ed02a61fa841c80ff00147d381ed2e3e41fc03880f92b9e064c84190792ba644ec83d856708b654ca038c1ed000a3e9c08b8fdb00e23c3c07c8dbb03261f3483c81b70ace44ea038c005033a3f6c7d38117001a15d483c91770f6a4844b24963b20f614a4339405da5d651dc8bb405b800202746ef9083000a3e9c00684d9204e4d7c07f81f1200a07242b982152c3e5742024c049242201b483a80051f4e0034000888505e20bb48429073013a377c841805b0fda3f6c08a933480b71ea4000805b20fa02746ef9083000a3e9c02e8e5f1be23dac802857325b10176000805b20fa02746ef9083000a3e9c0e3805d200a045c2b981b680bb02746ef8ecb03f62bea02dc3f51f5901260008095012e024c839907d200a0c0c1fa843103f648a476593ba807b3dac15b8614801300f4004403f8956106402f8f6a807b0fcc235844509c2176a01cc1c70f75006696a924104dd002683c907f210211742e2800d001211cc83c907f21021174401907d094e315a004cf0f25aa02ac3cd885f04de192c83e40058002001401f9079007a41ec0048fdb024200e483f80ef26b63c3c08280191ed6130c25f809900b634c4b12908320fa054c29e83fb049a10fa01cc03900123f6c01f9079210200149ad8f0f08c202d201cc03d20f613540048fdb007e41e4840800500561714006879710a200e408584450a524d6c78784610aca00140048fdb007a41ec22285390242395472b862301ae0a6a01cc03d08de41ea004c03f20f2001401585c5001a000401c8123200a01240048f0f008a01fc3cb87db0f86409c49b8f6a801300e40028009011a00f483d8001000a00dc05480e28093049c0928037007a41ec01f90792102395472b844f08ba01c201cc03f20f24204002804908c200e2024c00500ba4014024803980723c3a024d027007e41e484080050056171400680010092012a05ac005001a034202ec05d21064204296815d007e41e4002800d204e00e478781a1008a03540a9806180c20a6a02ec00526b100e602a803880970114b5b40498f2e1f6c49b80e2807b420401f907908a6001400680010f863dac024907d095e012c7ed935b1e1e37e43e0803d0f2214ac41a9083263e409c10081c08097012483e84c7000200143e18f6b007e41e4257804b07ca4204229802b0b8a00342978dc51082211441c8851082211342b24049800200143e18f6b0846420401585c5001a01747ed852f009207a481380b52cd2401205ac2d1126d0176840803f20f2114c002800d26b63c3c3e0879123e24bac84195cd02d101260029081007e41e4229802b0b8a00342978dc5108a4574428963b0aca401414d8123028900fe84080050056171400680b520f6017483f8e631ed6032c83e803f02363c3c3e0803d0f2e14ac29787db21063f6c1009027126e056c802403f816a41ec002805d20fe398c7b58063210200ac2e2800d08b63c3c01f829105263f6c008902720ae41d40f78049057e261c0e593332009032e02e907f07ea11d4acb405d816a41ec8408005001a0004260845700ba216442a8d8d0f863dac3e08f0f00063f6c813852f03de04aa02ec0b520f6042c84084570982018c002802b0b8a003408d8f0f00ba041c7b5907d0f82107c3cb87db10a2183414d85650a56420c21880ca8237042c0028009011a565a085c00500222d1a083c02b0b8a03f402e812d09ed03463e081071ed502d605a800501a10416006908108c61f043cd885f0f2e1f6c07880050056171427b84c3097e420c83e8e2d0197056480240b5800a000407183f308d602a60908fdb024640140f98113210200ac2e2800d017e058c91287d902b101c683f84d50c45017600080050f850066002802b0b8a003407792d5248222a2002d081005600147b5800d003241e402e907f204e076c80281ed0b8a) (q (ReplayFast.packedGroup 6 0x14238808120f201cc29e827080e700147d3800920fa00347ed819d022a4b940398f6a811f42040028001089e03d47878271269e14f4012819d011d020605085748017002c83b4073895e3cc201ec0ff0079012e033846101f2470c025400ba102420c004907d000a3e9c00082030016135c8b39073010241e402783e7014a3c3c033846101f2012c3c887931b1a20d441c840f095e3dac04c8ddf210a01cc44c81ed03de06b2052c0051f4e020483c9083001241f40068001014a42143f48ddf1ed6026c2578f31022e4012052c0051f4e020483c804f2106080c000800b09ae459c839800920fa0bd40528de30136026480281e11e9e3dac46884af11610296004907d20e619740028fa70002395472b907508f60a4482b82231b563dac28580710a190206841800b01023c3c23b82030002135c8b3907305220a4c82b9075014a5a6c84240a581fe002483e800109224712040d0830406000400584d722ce41cc840800920fa025c0028fa7001a03e4040845b01ea41ec84293552ba60bd429495351fb5020607c80051f4e010484182030002002c26b916720e64204b5b8793074a02047b581d3014a4e045a4828f20e902063c991db0f2238246c680f9000a3e9c02080670406000426b916720e6002483e800d0132534c7318ddf01a6378c15b81c7210a4a5417590752aa201cc151913d002a07b46b7400ba102420c004907d000a3e9c006800120fe004c2ea8f6b0132377c842800b1e1e010400c84632d6e4b8483c87910d8a017c70490752426488c6f282b720e6415c11195508017004c7b5908120fe17540809083001241f40028fa70152020483d80b320f2129c00580b4816711e405940b5894e27ca059c29300263dac841907f020242042ea80a9010241ec0368053000202646ef9085001241f404b90750d8a082463892570ca6575429496b32729020600080991bbe4214101800920fa138404080ed22ce0bac17e907320ea407c362885d0566218c83c86a907e611b46d740a9a1020014227845d08ae4b9483c907b014337040ce4081801200043f4820322ce4a5203fd22320e5004e0028fa703a6004a038c7bb26520ca2004c07f1ed6020402980a1001204ac83c40098152071c05083fb09b600248028071210607d40028fa7022e00348bb923b0f6902a603f8f6b0102014c00080b2814301fc7b5808100a6000405980712106420483d80051f4e0024802811700fe3dac00681c700ba041483c408180e2420c23f80ee80e300147d3808120f21374004900500fe3dac8408071004a014c24e8f0f0ace1184a99902680e3020483c807f1ed6000405981c7204e00147d390810012401408b800d22ee1ee40f691dd20fe02d41008070810301fc0828f6a8043071c72f400980fe3dac0008009210602040e38e2d004202ca040c08120fe4204004908309ba15ec96d9079000a3e9c00680a11fb604548bb87b523e2575c06540a18012087c841400b907621646e44009810241fc03f8f6b210211fc0028fa7001a172c00480a9204e07c40618101042a1f64912886d2bb23f6c0fc8129001641e407180a1013e000407680c9093d002e08085cb001a07c410a87d910da1ee43ea809f08fe00147d3800108ba576c005800f014204bc6da40a980fe3dac23f808120fe00e4004cf0f01fa0022040c07f1ed611fc04090830152071c3dd80ef9e1e002407c9026815302a42be807f1ed60204841908101de54ec3dd8e63204e3c3cb86907881df000403f8f6b245203bc0598021037903be054807f1ed6020484184d32102027c23f9505204e030c24f80c91e1e03e400440c980a60ca401d80ab1fad030e2e6800d07c60fd41fd907920f6114c29580c28153020484184d32102003496d9143093a41e483d83e3204e114c20540818af607f42188037235d01fe0028fa7008e409c07981d30102420c03f9005043e3f6c0c185c51df901fe8138081210600147d381d30026420408b81ed00e2080405a87b92bb601fc83c87d7227647dc917408188fe03240028fa7210200340008e5501e607c40e985cd0026085405487d920f2495c975907b08e20202064cf0f01e20022040c3fb09b6200c8a1850d0a164c44aaa824e80f33c3c01ec29320e90026840907d013e00147d38f0f0082019c0068001007a41fc23185cb098601ec3c8879723e2484442688512bb23f6c050808120f24bac2b1907b0a524f3c8a188c10cb6159c308862700f2421407682eb0d56167c0048959110902862e5907d001a136c83d852b0ac50206840803d20fe172c7878463098600340028fa7008201ec3cd885f09ee1e4490895d91fb61e5c42892e10d86027c033800125b6159c03c80ed05d625ec80281290102105ca2b812d2bc241ec0bf852b0ac90206787908120fe118c0028fa7001a010403d879110e647c42e584c325c211ac83d852b24a610bc2d083ef0be501e60028fa703f208ac813403d800a3e9c7878041001a0004269803d0a16113c03d879123e211d4000908120f24bacb88907a807b171484080051f4e3c3c020800d00f21e443cb91f110a200f483c846125d6158c83d85292d8500f601e80012e0501960028fa70082003426984d520fa41ec22d852b010201ea01ecf0f003a415c00680010d861b843689075210a03ec178965d0f322024932803d0645) (ReplayFast.packedGroup 6 0x150a017d679089a4ae2010c237053500667eb8548802f1a44203946f0d8d004e2fa9598801b008c5ab400b9c22079408485de801303ec89e804312fd00163b292448003409c0068001001607c400b907f002604042e78f6b003241e472f81c7042a1f6401c801720fe006483c80050042002483e83f3007d001600b800b20fe173c2ca80050bb624f2002c00b002e41fc2e78101001241f426481f1012e00147d3800d005e07546a0402f802e004c7b5801920f2017c010802f1fb600cc2768039802e41fc83d803908ae420201cc00920fa0fac92b801720fe01249294033802e004c7b5801920f2017c04c800b20fe173c08081f10b2a002483e80051f4e003400087d910b2085410d9153038e072418a80b1200a41d416382d502524e940a692ed0afd00be00b800b20fe173c08081f1000a3e9c006802f20ea00e48428033244a1f6499e4033800a3e9c08a801920f20084005800d006500e600b80131ed6006483c805f05ea01fa017c0051f4e045400c90790042002c00b907f0b9e0404004907d099207c404b800d033e421401784fb10b24894019d5a3266a14a4bb1907a805f00147d38115003241e4005801720fe173c08081f1001a0c5410d951d0fb241ec91293348033005c0098f6b001641fc2e7800920fa13240f8800d094e00647878123020213dc42d87db00720852010c00b002e41fc2e78101001241f426480051f4e113c0109079009e0f9c2538e9a804300bc83d844f002e004c7b5800b20fe173c0f880051f4e000423690811e1e0084020402f889e005c0098f6b001641fc0f8800920fa003400083eb005e41e4840852b24a621143ed80211b2900be004907d07d6002c00b907f0b9e040426484a709ee2164024925724a5005e840801720f2002483e80051f4e002c0199005007a025c26481f1005e012c78780730076159c8e5403d801241f404b801720f2002c26481f1005e012c78783e7001a113c238840b20f500ee004907d012e005c83c800b099207c4017908100963c3c2e6800d00a621a401d844f007a158a01dd08100a621a40028fa7001241f4005801720f200cc8028097099207c4017804b1e1e17341f3800d0002395472b807300b21edc2b1887508a6303c83d848b09aa12bc01d405983f216540048e551cae14a4295913920f613546d3844b07fa45242bf8d3480a7002483e8097002e41e400584c903e200bc0258f0f07ce000472a8e5723e220d443992eb09161edc83d84af007a135401dc6df0a1a01c47b54033822e07242b995db26565742017c01720f2002c2ca800920fa0004175802f0a5200ec787803d009241ec26a8da7089600cc1fe80ed210201cc32381f9200a161c2b98cc719c10126045800a807b11c401e403b805e002c01d846f007b022c83d403b802e01dc01e402f8182005c0178f0f007600f67879079000a003484081a308c226f201dc0051f4e005c83c804f00160034227807b0f2e214484085cd0ac500be004907d002e41e41f3800b001a00bc227847120f6102c840402f805e3f6c01d907505d6005c83c800b0b2a00240028fa7007a045c802809b03f20a948e5907b1c6631942299080807b00bc7ed803b20ea0a3482b80c70182005c83c800b03e2002483e80051f4e0034000803d20e60bd41119077210a34943f696ad0fb6026c04c85c51e96085201ec02f1fb600ec83a82eb002e41e400580051f4e003404e907703fe0a9483d803d00ba420201ec0051f4e071c0e9894b1ed500ee00082ed05e241dc8399085013a1fb2017c0c7001241f400b907907ce00147d3804f001607c404b800d022a568c6c8802f1e1e03547b5803d007641d201ec053051a415c111807e8077002c004907d05da0bc483b9073210a016c2e69080805f45743cb80d0802f00bc7ed80051f4e002c01d95a3244a1f64040800d007a0304b9285c5002e113c004907d000203547b594d30a12142c19d84d902a100f6005802f1fb600ec0028fa7022a002483e84c903e2025c006849b267203e403c403b8a5214c401e402f810200bc787803b200a026c0fc908101f2019c004907d001613240f88097001a00042e68065025e050201dcf0f000a3e9c004907d1a3e002a017c081001241f400584c9000a3e9c84085cd009200ec01790048077016400b844f013604a4047907b07e6515c01d408f801642042e68081001241f426481f1012e0034000806d052641d407f8d4120ee0bc43f69084809314a4295803da6aa41ea00bd0810102002c0f880051f4e00342e680411e1e005c01e8214802f395c3eb83a5002e39540028fa7001607c404085cd00823c3c23b80591bf61f542ba800920fa132414986d920ea566c28480ff09aa41dc024907a802f00147d3800b03e202042e680411e1e15d40ce8f6b011e078404d81f9052200147d38e4f0102415c00b92f123b241d2047c477082e0a44327817f14ad010602096b71b3e1f3a040c0051f4e071c0e98e631ed5002e004907d000a3e9c84190810016131c25f84cb20f641fc842808f01023c3c02096b70f224844050907908d237041f98fdb017e568a050d083001241f400584c720f6132c842808f210200147d380811e1e0104b5b8793107212f400083e7081e12bc2408f6b2a66026480281fd015603b2040d083001241f400584c720f612fc83f84cb210a))) (q (ReplayFast.packedGroup 6 0x597c34995c70d121b1c273811502330fec1fa86510522394c02c4115804e4bd411b804111965e44a8c85830e7a22d4407925920462f2a020c349116e0102085c0ef267d003e00781408213003c1f04107801e45d202ec00f00b904160078d408203003ca3640f7801e4c8207ac00f267103ce0078f0281e3003c97740ef801e1dda071c00f0ee5033e00780ce81ab003c94740d1801e49ca065c00f0ef5032600788b8818f003c1904097812e3ae2062c4e52da5030eb358cfe81832ce405fc40d168502f60bf941281770044a0640b589ce584a04bc13d1ba10256a4181548127189c32c40918e464c6a020d2a906d9003e020800f247225d2020c8b500222084490936b1229003e020800f0b262522007c041001e23da020c00f0122010447240918122024c04a83ab104e233c7ef89650c8e25ca048c96b0ca625ca020c593123d003e4b9802b038e02d405d800f018a024c04b80950b8a1d9c05e961707720304ba193b901220b4c061900703b63eac81680bf215a178422781910082085478887d908ee1ee4aed90a88187585c3b380c92c2e03041dc93b905a65d0cad3857b012a024c06186450d6e0cf480540c387a6584a048d617012258847b780c71ede1d9c06440918ece1774048809701863d4c1dc961701824ee416782c91f0e1c3c098830322261cbc12e40c38772030c0f240c9890a474a061d6170186031e2bd95a681874eac9de91ae81831be48f280c12aa63aa2060c6f9038a025c04a8ddb1d0622744d68e8a817b004405e40bf8ece584c0d7898a817b24540498095120224849c2823d0c9e257a05ac01712e502c60088b2e815700445a140a38d1216541878fd701030ee4106979b0a9101fea3f8eb880ab027404f80dd01be3e4a025cdd11ba61d6a019d26d23062aaa012c5f50c4e450c33840178ca600440129197006602c40258025232e00cc58d80c10ed2491458a802b0cae2c442138017017a5ce2019c02500aa00cc4d74055804a030403f86470ed249148cb865700aa2d940408b4080ab465c3b492450c8e01fc060804b0cae015405180810056009483097848147030434885e5004a1da49228c652bf22d1202ac65703020094060807f0ed2191c92291970c9e2d8c02a8c6a8103060402ac15f084e15540518ff32c163f1a025c06f004b009432980338056012c02a4025804a194c3b486570c9e0304922803329fa31c44ed8555017d00ce1b4807f2cea0094329876901020da403f87430dfa191c92291970b3a02ac0198fbc8157195c63894812262453c4cc8e5305260a2cb0a959d1f62313479b8fc51f963e9417780aa8067055401985808103194c04080250c9e33d2040c60102f10096012865704a101563b49245232e10fc05a4025a32e009402a8081177a418451b40558c9e465c0128657174e01540408b9320c22e3202ac03f0181009632b86470ed2491402a802500ee275cb229217271a3c8423090d680ef00ac83095c2804b015406083690d2231d403f87690c8e49148cb89d7089259142258037004a4864074938902ad01563b486c301820da403f829305160a440008267018601dc02a40c38c8e465c1eb89811a7d01de1a7807f06de03043488813109631d406087690d860a2c00086190d221a241498077248a030ca7e802b00974cb402580b4818740942334055879a3efc85b906700aa3c6481f927f15324ccc7c1901b0396230a060c02b0c8e4184bba40b58ed2177203fc02b00fe04cc05a407f80fe1da43a186ff02663acc32380b32e3101fe3298769248a01fc32b8cd50c9e02fe6688c65007e332a05ec59509ce3b2a03fc02b0ed2193c32b86530e861bfc0998eb320c202d49a28143257201fc7ba8b6e816b1da432b8653034602241b340b3a0c200aa058c64f163101be0088b5880bf00ac05892391166447c45d878b116a2204037805f199e332c649811929b633447628c6480bf154c01580b1247222cc88f88bb10f61ce405a80bd00be02fc0598c70817f00ac762864318d902f65438ec51a0502d601580b1247222cc88f88bb0f1601bc39c86c3023233cc5438649067a33ec2f280b4816301bc0158cf912663354762871b1a16341c651873d116a40243248d0080df02c403797ad02fe08dc05e8cd50e361de4a8a40bd82fe08dc03780b12f5a193491c88b5101e02f4a7a8b5924b22fca05ecb5724b22fc2037d4e92f8e5cf403793dd0c9a53d4a7c406fae7a48e445d878b116a224c38b873929be53a42f391fd095a09149f4806f0c825dda058c0b1017a308c2a98a7d0b2632a205ec0b1017a179c499802126a102f6058893315061934a7a8d14816302c432893f4816b1c6c91c9323117614aca0240b38c9233f2058c29b219229e411b93f0815712d409a40a9829626ea052d24916ad02860088b548137146c41688a32945023e1dc843a81171c749b140818b8a00aa03cc079278100fe01f8fde80ff4ae4227840d0806296c09d8b4280f71c7475f40798e8a02f2039c5f50b5901c60f9963880cb19fc1aa405f8e3e186a02ec0432411016e38e878880b331ac029c64f18ea31cc0bf8237122e2f3a027c3af122d012e26b959a809303fc112403f8bca1a4446488cb119a2204444878b262e433422886c6807b1c9c34894b280771cf445a88bb0ffe1e2c01cd111279651c2019c3b30372) (q (ReplayFast.packedGroup 6 0x41c07083b9011e1d6c092c6b71d85038601a80270e1e293c0928b7b145a2e44070874722c22e12092d10b004d041e0138767149e009c3b3875302862f42029c5e50d224874513947d297e232446588cd01fe04942e9888111121fcc98b90cd10be12ccb474041808202d46388059047a185a020c011016a31c434880410e3e009c58894b3232e2cb2020c041013631ac0088027291a014a078c4b3020d02d632980268083009c01e804080ef009c0088053802e2cb201ac05300ee1d643a58027026a108433f868518e231ac0088b2d163e2d045ab8b37016a00d458880f128d500d601a802681e30c74346872306ae51cc0489379074223248c48223112640240788483298502d609a868500a600445a08759004e1d2c2108c6b18e2185c05a413580a6009c0088a9f1682194c03b805300222cb40138c7106320f3c415911f1fbe02d63238b3e8137193c0134053804e014c3278c6a80a7009c0208053026a2b4c03b8c25004e026c28d8c83114602d488b413580ee04d460d8027008204d40298141159103867ef80e1119d050e0b68fde82830f7409a8691004e191c62e4135804e010409a858f00a6009c0a08647028605140a3c69107b9051601394cd18fd050e01394cd159d05060298acb063208f46d18b8e826b01dc60e405380a600aa01ac72f0069014e02994cd004d014e0298c750eb2009c3a5842118e2570c5c78131179d014e33f8c6e808f040c3cf40418ca631c2013cc73004e00440208c6b064e045445a8881008e28cc5ab404798e6009c0208c6b008e121c374965f15961c5c11b8c6b064e045445d878b116a224c4408c6f2566315cafa84ad18e23a14331404798d60c9c08a88b51102323410292b2808331cc013805300222d5c326843d18e1009e0158c73004e082c0118c73004e01041058115117a20cc63880110282011c5a08b2d22460394a1f83cf0d12165454f830f1fae020459d404798ea31cc0138c6b0416045445a965f028220844078143008e04d49d7912305ae17d414b86890b21050e10583b9022a22d4410880f05ae2f3a0a0cc73004e01040088c710282050c52c8a1d147257ec9d79123076e294a0a1c0110b262cdc2438c6a828331cc013820b022a22f46358011008e05042c98143153e03845614143acbe2cda0a0ca0f2cbe287209dc80326ce17d4b574041804e1cfc02095c2826f008c0154135802231ac63988ff153e2b4c568804715861c5c084404198e6009c02081151166447c45a80110cf62b2c1dc8c7518d62f3c410880f11020b5c06082b10c09010608a88b5002231ac28d8b38804f31cc0088135026e009c3268c70804f045445d878b116a1ffc020817f046e00e401341378c020164639801108822a7a013c027165904d6326813518e204dc6398cbb171d04e67ef80f6826f31cc0088b8f02fe08dc12a8561153d04d66398011171e04d445a880f026e05fc11b93eb167904de5c7817f046e4fac5968b37016e5e0a09acb9518e504c639185572e7504bea0694150a362b7a096c237041904a630c8000824734440b940218042496208dc02d24fd03de9da918d09a20d3c41988150f1a0f3c1e893eb22e203fc0f880f68233048c61d863d27c200ac61c8c27023604a4620811511761e2c45a88930232048c61d8c3f025a30cc38d8011025e30f48fe95f5035104be6218b2f01620ee408c8c3f023604a4620811511761e2c45a8821101e048c61d8bc7122e49b411b8133253e0a5ca498e7e825b30e40088119187e309c08d81291882045445d878b116a214c410880f1102048c61d892b165e30d444d881d1c565ef46218bc713762eec0d2847f183a156448b926d026e4dec73f928709e2102496b84ba8253048c3238c3a8163048c61d8647025230e45628c412cbe02c2094c1230c7a30ea091c12302523102095c2972791048e5e38c43024630e4008804f165d04a6091864f1871048e6218119187e57ec62081230cae3072092c71f0d22179443c887b20260dec30e41238bca046461f86910245046e0928c3b025230e408d8c1d023230fc613856d09e2220c6214129824e193c6204127823630740928c3b17121c9c39e88b51102309c4a18c39002205fc13d8b2e824b046c60e86471882049461c856d024e2b1444380b0824f046461f81251872046c60e864718822e2438e8c2709e247a4187856d240208dc2268c430e7a22cc88f801b234616541068c34824b02c43238c4109422e22091d5f9184d046e32b8c411886046c3248c3a8237046461f8b890e3a1cf49be88b28233195460e86531882193461c8643187615b495b4115a472045439e871b19a90106020817e822b1cf438c92391a0248e408c874124721ce4a288115289d0466a0b87412472226cbde8248822b05c489585a8814f029c5f64047808e2ad2053c4e91645011e0088bd518d62f5c98c8b1e808308dc0208801114a00e497a965f0d860adc08a829705820b0c189831b0236139c023979102320a02023c027046e010446595190b061cf445a880f06da0dc4376835303b2011c053411b804e096c125867d046e010445286c70d1218f408d83751869046e02088a52a32160c39e88b5101e49645e494311795029e01395190b061cf445d887b070a1b1425b80a70f4236b4134861d0c7a408c6284115846e010440088a50072) (ReplayFast.packedGroup 6 0x27c477784cb246603d40078e0b022600760e381be8013190cb2240078136001c00e84ff0055001e75c8d93003a3a9c0038031006a11d40178009089e01143c891f123f6010c227801f005a3a647288e9707ca0242016c44f2d26025472d83e52c5a22ac975842b1cc214a473584cf013e00b47374009800e00747538d93006200d423a802f089e002404e80450f2247c470c80f9032a3ab47558e3f11564bac26785291d7a00b47604045803e5adcae28e14801300243c8844f2b8a024a004c30708ea113c8f88043001239e473e88ab25d60f94b1685291d1210ac7408203099e027c89380c51d19010e2278e3d1c760f94b1688ab25d610ac72085291c8e133c04f802d1c9500268f88067089e007c11180091d323a5c1f288ab01c614a429781131bba0e4cb534009889e1bc438786f501f6002417682b900fa196c3cc8809063e0f341e086490a8e017c67f403588de0072018c02b000e3a9c00e8043003e1bcc3aa8505006a080c8b3827f0062034c18382948087184469f401d800e007c388870f004e1964308801d1b1e36946c4949f1b32114c6cd84d50c5a362c367898b1af50076003802700b213540218e4508c238ecb63801d0a52018c06540438e221c3c00f86590c22016431684d500fe010cb63801d250214a4031813d0096373a021c0270e221c3c32c861100b2189c316807f08c21bcc3aa80531cb60114b4983d323f619c43c8804280ff135400f8ea11cce1b3c4c58dc680b3009c388805900fd025600f8e992d263972049c44f003e5adc70a40918442033203bc711004e01dc6d2807f9dca115403cc4171db501de013871100b2366c229967e80b3009c38884611da9014e00f8d8f08c23a5a025cdcd0d9e3cda022ce5b0d9e36fa021c70f08c2597476f855f06823412020c02b006b1d3c2ee40318eae007c2ae86f52b161c3c925829b039d00be0188d9900a23622016c74f0616080caac80c4803b1c449024007800e007475540079b2600b41428001000e11bc01384611d71001e00f8e9101f63b0438886f30de21c3c41b8ead089e001a016c01f005a3a446c98ead008a115401395c50c921e4475c91f125d63af43fd8ea6805b1c44387846f0125007e03c801f0e22105c755801f004e00b490a845f1d6900b6756801f004e116475a801f005a00ba018c045008638ea017c6e1129e58a48ec402d8dea26e200fc7570eaa00b400f828f053d007e016809d0eaa1bcc04f86770132007c018830f0e221c3c38982611ce636e471a86550c920b9c15e890d120e235c485402d805a00bc02580350081012e046802e806b0cc432a86490512012c0298034809700bc046802d008300ac3a785dd087e1664aac402f805e00b4387864905260a3c6c98e350086012c4ee804100b1012e6c98e19038e00b418787570e9e1d5489a8091009601dc03f40919c32071c016830f0eae04cc0f1956500ff37843c4933080f30a4c6c9402f8e2605543ab874f0eaa012c388870f0e2600ba03bc7570e260612020cd931c321d5c3a787550e2601040c781f90096048404a40599c321d5c3a787551b2601040c79393009501060488de0805b0a241498077066200b4324802700f2037c074844300b2010203cc07700f249f40d84079805a19240138293016a01dc06d807f030201e45b980e11d6901fe01686492d0e1c3c03f40cb827a372a03bc02d0c8600b437980770c0616d414480cb23b248549e240e1851e18446c980011c6a03f422c8db71d5a1e4431391fb25d23b02065c02d0c92009c1498eb51b26118c75c40779d4e01dc065820303fe1bc437a854481970cac1e4407780ee05d401686f10dee1bd413e83a30406151203bc6f10dee01dc17e82fb073501de03b80b58c8600b203bc02d04fa192403b809b92aa00aa03bc10f00b2037c28640598de61bc48ec829c805b016403b8035005a00aa01ac6f30e1e1d5417e956b05fe28d4768402d8e1e1c4402c828f005a00d4b3e865880ef1c3c3888059051e00b401a82890cb201dc029c6f30de21bdc3aa82fd00a500b6387871100b2196429487570e260cc4016809702aa00aca5b967c805b026c387871100b20cc41498289051e196437886f507da49f408884390a8200b414d409b80b20a3c19883370e221c3c32c87131c6a590c03b40919b26062470c40798eae3baa03bd67d00550166149805880e314a4001809680b31c446c986e10caa3ad4013845f2d19014eab5839b003501066c98eb508b23ab201ac7570eaa0a7c3014027806a191c0134035806a31b2014c011005100d663a807100b2010401a802700222a7c329809b18e231ac03c8053165901c602c807100222c7a038c059008200d4038864d18e21a447ef80911192233c008882110662a7c03b83d104aa599c0e683b9143901c663580b50bca1c7c63886911fbe185c9a494bf012223240358265229a3a7c1f4811f00a203c202cc0270ca60164083834f00821c7c3088c710d223f7c04888c91196203c410889310364fac9368db307160e1c1c4804d03a2045c111826703e600ac070856700e20f7c3e685eb082a032c1f8914c81c329240708acc820f01045658bcd016a31c4348861117a203861dc8035004e1c3c3b3808f024a4ee202cc059016a31c202cc041004e0384556973100a60162070c6910d86184401a80270e1e)))) (q (q (ReplayFast.packedGroup 6 0x6c3a2865b000600ac67c8bed2652001c67a401d80222d4a00ac0b3002a047414d82370ac22e9a00ac02b00ea047410e8b74801f005400b8c350022503400e800f0c9a3362007c00f003a005431c8cd8801f007401a800f282e337c66d803d1745007600e801f001e505c66f814719b5003e015802d001e2bc400a9417003e2bcc00e8af7004a1a442f295f915ad007e3238014801f00b400f800f0cae0052007c027001e00543298027002a505c3238cdf007e5062007c003002a1d9c007808f282e34e45db8cad0e4600e43418d3b0d1a13c44504039802a003c1dc83cd2a7e4ee201ac01f196e00b63278014804b195c013401fa99a005200ec653002b505c012801d2826005400d865b003e19340219238803f000c0129413003a005400d867b0e8a1c5c007802b2652516c00f8ac712062ae455181090c862bca00fc02d001e0094a09801d002a006c3a2867b0056516c01a8b1706ae2cc432d86c30c862dac9f9801f280500d6b2f9412805b504c00e801500360094007802b0e8a19eca2d876b16fe2c9401693ec802b504c00a8035263202ea01ac0250c9a505200ac011001e00541dc8be9169e504c08a88b51042203c16b800e802b00745639413148a045445e8833079e03fc48188b3223e468c0f880250d86448c17880150d42031a00ad413022a22f441988b3223e22ec43d88b510420e1438b80250d86007400781c7006a01145638903157229141e79123234607c417880ff09a200e406a8e0d23ee005411381b707510116a098115001e0094022864d008619ec3a2802b2632516ca064045806a504c08a88bd106622cc88f88bb10f622d4410880f070a1c5c01286c3003a003c0e38c4918022bd452283cf2246468c0f88311062e1344008803916ae0ae492c4043916a203c01286c3003a311c0088bfd16d2010692c8351003d00d6001800f004a00d4a009329005500d601a8011169d00e61d383ab0dda0d6c1ac81b70fa2482c43180c9019e1aa4036861e806b003c1dc80352825009695d802519ba504c01294170e2e007400d81151166447c7794035822a00c62ab88b4804b4aec00e8c35282600c4012965f282e196c01c823b006a240c55c9239117a20cc459911f116a2084adc93af148a468c1e7912303ea0bd407f84d11c1900d6a099417004a48e445a8821101e003c1dc82d717d10096a099417247222f441988b5104200d4008801d001e2cc402083b90cfe009458b966716490096a0b80410cfe0044a0995fb16d617d413e8733004a4492020c01d00222cc4a099239117a20cca1f8aa28063505c018801116d20074623865b28262ff4003c007275d00e6a0980310ac21ba45db8115116a203c92c8bfc806b08dc018801128262d3c37494148063007461a8cdf017a08dca098031006a505c38b803b2826110448b8ab8806b11040088b171546045445a88bb0ffe1e2c1d780388063505ca09800f088200440e38031130a2db457b808b00b620bc465831707a24ed48c681f109a204043ed83af12220d1c0c585cd2e4900c6a09805b28261104008831909422a8a00ec00f003a00c45fe801116d2504ca0b83b30aae22d491c4013a47222d4410912300264452018d413001e0ecc08e802b0ede5e4c46a85c901710076007801d016e00aa00ec0312826003c22086010022505c1d9864d16da2bdc6a2801d247222d441093ad2e8259ba018d413282e0044a7a8b57009e3002017c6890d22030a016c80d223e55cc8c6401f917a20cc45a882107a20f3c34e83a6803b300c3268bfc80271a24009400f992a164c53540098022113414d82370ac22892003c71722464eb448b87890d32013415c87e28007001c00f8003000e003c0468eb900121bc438786f508e619241458ec11d5a151c00e401f800e003c0468eb900121c3c04b852908e619241458ec11d5a00760948f9e801f009c75c8711001e3ab4229968c801f001c0168eb5021a002400e80271d721c44378870f0eaa003c26a8eab05220a2c00f802f2c89007e00f8e911c6a001c14580090de61bc437b87570e1e1d5437a951700e215148d88ea70406459c13f82e11ce6006c15c8aea805b009c75c845708ba3ab40078eaa803b3ae4003874f0e1e51fca6f85290a46025a004c0090055003e00387112d0500264aa800708f61364003810d0a1a1b4475a8eb9001e0024756400f800e54742398eab08ba009a004c4570caa009a003c0090caa001a004c041000e01dc00486430f9100260208007001e0024013801d08c21c440158007005a105c6f380411c3e07bc02986d11dbe0bc40c680fb09c21bc429485ab13e23b5c26580f300ba396c1428e3a805b007c3a787550dca547476c401d803a35f400480270082001c388870f082e366422988dd1b361f2406b853d2c9e017a00ec02d0012009c02080070e221bc43878755293e36642298d9b0da20074898848f005f04fc02f88dc803b007c6c78007005a00240ae86d11b520bc4034804109ae1bc4294802b0b8a5a1c2d58d8513e203fc0c581ef1b3a132c07a9233020a044c00e8d80805b00240138007003e1d3c3aa86e51b42115c22e8d9b2a3a3662004cda50e2201e400f8ea1004e117c0048ef6801f190c898400981f6010402c84e100ce001c37880091c4e1b44294853d1dfe37bc178818903de00ac2e296870b56) (q (ReplayFast.packedGroup 6 0xd8c153804300425ae410680350b5e0192021c00b0cfe09f4399811511761e2c18783390d923fec34482a08083045445a880f10421134005803f07720b5a010c3b9253e08348838020807f002c2268115116a003401597930232162c0078011117a20cc459911f11761e2c5ac8b5d00860f3c89191a301462d5a012c00b089a0ee408a88b51042203c0128bef05ae0282012c44d0022002c1dc8115116a0034015924b0b16003c459911f11761e2c410880f11024adc80984b3046e006cafd96dd0d9a341c187867f05d22f8410680ad00430a9c2d794a680372d645f980331a1500360088115116a220400682372492002c410880f00561dac00d83b90006029416b8bf080371004006c115116a0034007801100160a6c1dc8821101e162c5a182d717b10036005829b07721a0c01f802a8017006c005811d004a00340158011022a22d440780232b022d5c0108abc801b0044012800b023a045445a802b0a360032012c02b0036002c1a2811d022a22d44409249046e4a2c14d401b80362ba400d804700822c340128abc8083002c00d811d022a22ec3c580410d8e1a3457640418036016c57680258082002c08e8115116a006c0238821070a017c029802480bf1c5c08a88b5112622cc2f3868d26ee56cca6185950ad2145423f805d8afe003a02dc0470016047400d8115116a224c44083cd15822af492497170f7a51e2029c27d0002053c6d94047801604dc08e404180160474008801b155257ec552827d00022a74020813716ad010608e811511761e2c45a8893070a0f34a2c9717008e51e200dc00b023a045445a889310422204015851b00360104008802316ae0294959868d0d1e1a2c11f823912362ddc13e800116564ba462d82990fd612b41f38c0f01de122c1ad81b307590106005811d022a22d428d806e8037002c08e8115116a146c037800b0022047408a88bb0f161b243638103116a146c015889311020f340118b57014a2934b1f400b8016597c00d805280172b1400d8053002208bc015844d0016045445a880f104222cc88f8ab700670b5c8d187532ae5002e020801b00a60c9c32d86e904761cf45cc8789116a22cc45e80ff101e208488f803306d62bb4072912303e21344178800b155623f4ba2400b8272002c55f40418e2e1c74559401b80ba2adc02e802b0082006c576404180c2017c08a805d002204644408503004e016c64092b300810176030802b0a360172020c80f0d86010202fc60100bd018630088b5022a017e0038ec500550176008805b80b62d2c02e80c1256e190c5aa405b96ba046402d882f116e0454591800b1625016e02f805b1541017e300800700bb140c00d405b8d86045445a88b31102447c48991a3079e448c522801b09a20c5c18881f10a06034401388631286536c3544053889a014c08a88bd106600445ac8119287e2a82029c601000e00445ac805300b657ec3248b5480b72cd40278b1a80a7507438e873d116a1804008812e803752bc072400b8016003c04588231196560c90f400b8e3a4d8c1c283cd0036208c465921f222a468c81181a5052e165434485812b8e00ac3838009042e09fc3a887590015013e1c2801b0cb6013cafd805b00a6069402f91a30b2a1604383865b00ba1a2403195fb00be468c2ca80610055018e38e830880c30a5c13f87510bb9017e38e88c91196233c410881b10665d6a02ec3572bf61c743af94b3124a2324446937480b7013c38e873d116622f488f813900b3004459140538e3a483c90f404f8e3a2fdc00894530e7a2bb445a83b90aae2d72025c14900c1011634683cf25ee20b441886e711261e2c1e24043912622042f382452565000e001808e807f000c127403d80064ca201cc0032a7100d6001950a804b2c1458595fb161900662b08bb0802b48e412b873c800f00440138007003248e4459911f116a208444080150036009401a8b970cfe4aac1588b7c804b009c0038019247222cc40b88b5101e105c00a80250056171422681c7005a02fc1e190be805b1c5c9f59183048255043c48413173100660038019002a0094226801b04921d0445a88bd104220cc5d88b5d2cbe1ba457682370cfe0ee4b338bf6803300940138007002a060400c8133007200f40168034807b00ac2e2844d038e48e445988bd223e20cc01a83cf264e03949da82f11542244c1e884d1062e07c40824039802a006c0038027004a006415b81330cb600e438b9239116a22cc440880f1042205c01e9183017e4adc6bb8b22807b2c4c5cb836f0dda4aaa01ccbb1005b1c7439e88b5101e460c5ae40198006113400d802d011e5bc482c81a5015e00e438e873d116a208490f8003089a00ac00d874526522fdc38e873d1166447c45e80e5276a00f42ca8689003100f6a068139257500e622683b916262ec491c88b5101e208416b8b7c805b00b401ad495162500b600d865b0e3a1cf445a88b3117a22044108817106600b420692b72556182437680a7079e0e1cb4e9114805b1c7439e88b51686146c56a4025802a046200fc34f116a22cc45e880f223e205c41980f7276a463403d83cf07a21a94353926f03ee0c5c0824007802a00440038009174d001e61c8b530006001c00d802b174e33e45718bed003e20b450d943f234e33d200fc80f1042155c5c091150ea60ae4b0385dc800f) (ReplayFast.packedGroup 6 0x5407480df044201ac77690e10c9e4914520875121a20f9c028833d02164d9c08987c4802b004400a844b2d7a14a40b781eb02ca3f8a010c4e30d7d007e04c801101123bb400f96af027619e41698328803f026404480ed09c2013c0218028803b000c77680dd01ce03ac2258447248a0ffc3a893670d6e0cf4875401b8006439c86c8027008e3c6c86882932166006c327828b05225d2c000906321c20074862830b060643ac84e87250c325a7200ec007003a0e1426390e7004e3c6c14990b300020bbc00a903901fe007c7f190c50a5e48cc1e481fb2029007e00386b92189007600390e7004e3c6c14990b300020bbc1bd8dad218a40e407f839f03d60f1a00dc00321ce009c78d865305263dfc859829120c60a2c00082ef0442594c8e392e721d6006c18590c48037001c1c286bf0033079c86240118006439c005801121b2009c0238f1b21a24b9404182931efe194c14582910cda42cc0009063070243aa008c00300160064008801b1e364b940dd92450ea6058482c401b8006002c77690e7002a01248688bfb298a547406c80e909c24dcc00290eb21d240e420b85cd070617c200cc007207200540548017ac26000a00ad039002e005478d4017802240e40c090e7031606447f18fbb024222ba00ac19521cd004e32b8002801f193c001400da182011c863400b8c8e000a004c6530007000c003c0170055000e01180130022006400a800b005a001c00d80030ee219fc02a801d0772007c0108009001a162c0a18031005e003c46480570049003e00e802f105a2324007402f8772155a007c5f50cfe1d141e7830f004a0e44020803f015e01740078038804b0094199872124c5001e017800700121a34029801e805f008400c8009003a002c00f801506a20ee43428045061e04ac0cc40198042002418c804b001650fc6cb8831047a1e2c01a8006801300b4004400d8096071c016800d001600240098119003200ac2e28033077200ec01e830f063a013414b802f0262006a026c3a7230a208c410804d103620b4aa0818307a100be33f8be1005e231a01ed46b231e021c9fe801b052e11940184033802a0c64a15803280771c8c1dc82b724da203488f88171a8e04c47ef8d768067001c0438032805b00b400a803b004500b6008801d0c9a001c016823d21ba002a016c6550c9a00b201dc01f0056162c01d803c80a7179c02986c7273e228c25694f280a712cc8ff404b8022007201ac63d086a00c2014c04b21c1005e01480172516008a014c01711b60cc41a18023006a24b40d281fd00520f2a027c03f00b900a63b7811b23024a2c0d885b1236e00a2025d0e90ae64052013c45b004d01262308026808f114c01340438ace46ba007c499001d01062d5800e807f1474007403b8e8e003a01ad793086500361a8834f001900ce31e8030800f001c67b402f800e00ba018c00719fd00b60038258804b001c6694023800e4f8a010c0071881007e0038ca0803b001c5ad401b800e341200cc007175d00560038aea8027001c686400d800e2e0a005c00717e900266848007801211040034009800e006c005801d07722fb401881150029001e0158007002200240068115116a203c1d79514801b001c0bf82370012006400d40098036001c00680090232008c0bf8237233a004a006c0070c7a001c326800c8013001c3268009000e18f4006c33d22450026003864d000e05fc11b801b0e2e245c55b803b17e5001e00d800b15c633e44ae8717000e30e40068ba70012071c01585c5003e1cf2006c02b00164fd408a88b3223e22d4410880f0016006c67c80110066029a003c00b15c6006c5f683510056001c08a8023116a33cc4109566800f002c5f68cf90e2e006c5d380072342464c45a8821243e074453783b30aad001e003800b005600849ee801d265a236caa7800c8043001c8308011011a3b1c0258122803b002c9fa401b880a00445ae802b0022006c5ac801d29ea2d5a00ec01100362d6400e8441154202dc05883192e4218f4050401d8022002c5a9401b8016193400e4013a7d649645be400d8b66061a005c021001a1134005832700561d1401e865b023a0adc0098bc3173633144a08c2f0e7a22d445988bd224603944108817106613445f1921f2b620f4488a83cf03da0122009c021001a047400d8b871862002c193867f178a57ec0098c2c80370084006844d00160c9c33f83b90cb60adc00d8b9f0e3a1cf445a88b3117a2204410881710662f946bb8fa12ccd006e91c88bd106622cc40b911f116a2084006844d00160c9c81180e50d1216547eb801b079e0c3c040941c8037003401095fb0e2e002c193865b056e04e46bb801a80430084006811d024e1134005832700561d1401e8015116a22cc45e8821223e20cc2c583cf001e0c3c0128bb1009e342a012c44d00160c9c33f87170562468c897859502590086006844d0056071c2e2811d024e2df45fb871d0e7a22d4459880f102e00b402c401b80222c82006c00d022a22cc88f801b193e328c38b80211de63272010c0250d120082012c01b001a327c65195fb1936002c5ec8115116a2084b3682971b6602aa010c01b2246328a00dc00b089a0ee400681151166447c45d878b116a20844078011004a1ccc2c5800f00561d1c925803f0dd208dc00d804117ee06ac5f885f5253e))) (q (ReplayFast.packedGroup 3 0x54000800b2c8a4304006800f1faa059c00c852f1fb90066666888313c9005e284850d000e06ba002c02b00160044004839d00220054000800b2c8a0014860401589ce005c01540038a1253340014011a6e6000a003c7670005001600383c28003000c32b80030c8e439c0008f1b0092434412880028003001c00d828b00020a448318015070a001400c844a800b000c00d8eed0022491400287510112021400e802121d60cf433880550f8a05ac03940158006006c00886530112021400e802121d60bdc8e387ef22ba00540748023089200dc149833d2166007cb298f7e8047000c00e802121d60bdc8e387ef22ba) (q (ReplayFast.packedGroup 1 0x2400a800100221422002c015000200140868009002d001600a80010012001421f9389000e2dca002d0c7000a002c0be8cc9000f001c2ee400ba18e) (ReplayFast.packedGroup 0 0x13002a00040048003001200148dc8015000226042864005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40615 : (runProg 6 (evenMask 217) (s40615,get4 s40615 0) p40615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h64 h80 h84 h92 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s40615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3530,(R (R Z7303 u80 80) u108 108),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),Z4892,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5562 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R (R Z6256 u28 28) u92 92),Z2560,Z2560⟩⟩,⟨⟨(R Z166 u20 20),Z3776,(R (R (R Z7593 u28 28) u92 92) u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),Z5031,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1873,Z5691,Z1873,Z1873⟩,⟨(R u126 Z2809 126),Z6470,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4215 u42 42) u106 106),(R (R Z7791 u31 31) u108 108),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5299,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2064,(R (R (R Z5782 u42 42) u106 106) u127 127),Z2064,Z2064⟩,⟨(R u121 Z2958 121),(R (R Z6738 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z546,Z4633,Z546,Z546⟩,⟨Z1339,(R Z5425 u93 93),Z1339,Z1339⟩,⟨(R Z2344 u110 110),Z5966,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3325,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7379 u108 108),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z4942 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5590,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u116 Z2640 116),(R Z6324 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z247,Z3826,(R (R Z7651 u28 28) u92 92),Z247⟩,⟨Z1046,(R (R Z5198 u42 42) u106 106),Z1046,Z1046⟩,⟨(R Z1921 u102 102),(R (R (R Z5715 u42 42) u102 102) u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2839,(R Z6518 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1204 u20 20),(R (R Z5329 u93 93) u102 102),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2125 121),Z5799,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),(R (R Z6847 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),(R (R Z4741 u42 42) u106 106),(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨(R Z1392 u92 92),(R (R Z5464 u42 42) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2422,Z6010,Z2422,Z2422⟩,⟨Z3375,(R (R Z7078 u80 80) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R (R Z7453 u31 31) u80 80),(R u1 Z37 1)⟩,⟨Z884,(R Z4975 u93 93),Z884,Z884⟩,⟨Z1805,(R (R Z5615 u42 42) u106 106),Z1805,Z1805⟩,⟨(R u116 Z2698 116),Z6378,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3868,(R (R (R Z7734 u28 28) u31 31) u92 92),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5234 u93 93) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R (R Z5742 u102 102) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u127 127),(R (R Z6566 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4541 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1224,(R Z5362 u127 127),Z1224,Z1224⟩,⟨(R Z2236 u108 108),Z5829,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6908 u31 31),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),Z4842,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1600 u93 93),(R Z5502 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2452 u127 127),Z6076,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3425,(R Z7137 u31 31),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3699,(R (R Z7525 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z915,(R Z5007 u102 102),Z915,Z915⟩,⟨Z1833,(R Z5661 u102 102),Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),Z6426,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4056,(R (R Z7754 u28 28) u92 92),(R u71 Z327 71)⟩,⟨Z1124,(R (R Z5270 u42 42) u106 106),Z1124,Z1124⟩,⟨(R u71 Z2021 71),(R (R Z5766 u42 42) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2923 116),Z6632,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z514,(R (R Z4568 u42 42) u106 106),Z514,Z514⟩,⟨(R u121 Z1271 121),Z5383,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2263 u42 42),(R Z5856 u127 127),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6939 u80 80),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4868,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5538 u93 93) u102 102),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R Z6194 u28 28) u92 92),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3489,(R (R Z7251 u28 28) u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R Z7339 u108 108),(R u1 Z7 1)⟩,⟨Z768,(R Z4897 u127 127),Z768,Z768⟩,⟨Z1715,(R (R Z5571 u93 93) u127 127),Z1715,Z1715⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6276,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z184 84),Z3784,(R (R Z7601 u31 31) u108 108),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5036,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1885,Z5699,Z1885,Z1885⟩,⟨Z2825,Z6482,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4239,Z7811,(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5306 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u102 102),(R (R Z5786 u42 42) u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2962 121),(R (R (R Z6783 u28 28) u80 80) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z551,Z4644,Z551,Z551⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5433 u42 42) u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5974,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3333,(R (R Z7005 u31 31) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7414 u31 31) u80 80),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4951 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5600 u102 102),Z1787,Z1787⟩,⟨(R u116 Z2646 116),(R (R Z6336 u80 80) u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z270,Z3830,Z7661,Z270⟩,⟨Z1056,(R Z5207 u127 127),Z1056,Z1056⟩,⟨(R u46 Z1926 46),(R Z5721 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2848,(R (R (R Z6536 u28 28) u31 31) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),(R Z4416 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1208 u20 20),(R Z5337 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2189,(R Z5815 u127 127),Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R (R Z6852 u31 31) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z603,Z4779,Z603,Z603⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5468 u42 42) u106 106),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2427,Z6026,Z2427,Z2427⟩,⟨Z3382,(R (R Z7108 u28 28) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R (R (R Z7457 u31 31) u80 80) u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R Z4991 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1815,Z5628,Z1815,Z1815⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6392,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3882,(R (R (R Z7738 u28 28) u31 31) u92 92),(R u7 Z314 7)⟩,⟨Z1106,(R Z5247 u102 102),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R (R Z5754 u42 42) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6580 u31 31),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z477,(R (R Z4551 u102 102) u127 127),Z477,Z477⟩,⟨Z1228,(R Z5367 u102 102),Z1228,Z1228⟩,⟨(R Z2240 u108 108),(R Z5834 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3195 126),Z6918,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z653,(R Z4852 u102 102),Z653,Z653⟩,⟨(R Z1604 u127 127),(R Z5516 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u46 Z2458 46),Z6092,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3441,(R Z7159 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3725,(R Z7531 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5012 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1845,(R (R Z5665 u42 42) u106 106),Z1845,Z1845⟩,⟨Z2751,(R Z6436 u108 108),Z2751,Z2751⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4083 u42 42) u106 106),(R (R Z7760 u28 28) u92 92),(R u71 Z331 71)⟩,⟨Z1128,(R (R Z5274 u42 42) u106 106),Z1128,Z1128⟩,⟨Z2032,(R (R Z5770 u42 42) u106 106),Z2032,Z2032⟩,⟨(R u57 Z2941 57),Z6644,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z522,(R (R Z4577 u42 42) u106 106),Z522,Z522⟩,⟨Z1288,Z5391,Z1288,Z1288⟩,⟨(R u46 Z2297 46),Z5863,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3303 126),(R Z6955 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4873,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1668 1),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2515 57),Z6208,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3498,(R (R Z7256 u28 28) u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R (R Z7355 u28 28) u92 92),(R u1 Z13 1)⟩,⟨Z777,(R Z4926 u102 102),Z777,Z777⟩,⟨Z1735,(R Z5578 u93 93),Z1735,Z1735⟩,⟨Z2613,(R Z6300 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R Z7623 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5045,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1897,(R Z5706 u127 127),Z1897,Z1897⟩,⟨Z2830,(R (R Z6494 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z386 u80 80),(R Z4252 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1184,Z5315,Z1184,Z1184⟩,⟨Z2081,Z5790,Z2081,Z2081⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6823,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z559,Z4693,Z559,Z559⟩,⟨Z1381,Z5446,Z1381,Z1381⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5988,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3351,(R Z7049 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R (R Z7430 u80 80) u108 108),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z4956 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R (R Z5607 u102 102) u127 127),Z1791,Z1791⟩,⟨Z2656,Z6356,Z2656,Z2656⟩⟩,⟨⟨Z294,Z3854,(R (R Z7691 u28 28) u92 92),Z294⟩,⟨(R Z1073 u93 93),Z5218,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u46 Z1933 46),(R Z5728 u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2855,(R (R Z6546 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z431 65),Z4485,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z5344,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,Z5819,Z2207,Z2207⟩,⟨(R u121 Z3058 121),(R Z6865 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z615,(R Z4802 u102 102),Z615,Z615⟩,⟨(R u126 Z1541 126),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2432,Z6048,Z2432,Z2432⟩,⟨Z3388,(R Z7124 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R (R Z7479 u80 80) u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),Z4996,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R Z5646 u127 127),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6406,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3898,(R (R Z7743 u28 28) u92 92),(R u71 Z318 71)⟩,⟨Z1110,Z5253,Z1110,Z1110⟩,⟨(R u7 Z1997 7),(R (R Z5758 u42 42) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2910 116),(R Z6598 u31 31),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z487,(R (R Z4556 u42 42) u106 106),Z487,Z487⟩,⟨(R u57 Z1242 57),(R (R Z5375 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,Z5844,Z2249,Z2249⟩,⟨(R u126 Z3201 126),(R Z6923 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4860 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5525 u93 93),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u46 Z2467 46),(R (R Z6130 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3447,(R Z7179 u31 31),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3732,(R Z7557 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R (R Z5016 u42 42) u106 106),Z943,Z943⟩,⟨Z1851,(R (R Z5669 u42 42) u106 106),Z1851,Z1851⟩,⟨Z2766,Z6452,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z335 7),Z4104,(R Z7769 u31 31),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5286,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,(R (R Z5774 u42 42) u106 106),Z2042,Z2042⟩,⟨(R u121 Z2949 121),(R Z6660 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z529,(R (R Z4582 u42 42) u106 106),Z529,Z529⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5396 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),(R Z5868 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3315 u127 127),(R Z6978 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4879,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1677 1),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),(R Z6220 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z7268 u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R (R Z7359 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z782,Z4935,Z782,Z782⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5585 u93 93) u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2632,(R (R (R Z6310 u28 28) u80 80) u92 92),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,(R (R Z7645 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5050 u127 127),Z1032,Z1032⟩,⟨Z1914,(R (R (R Z5711 u42 42) u102 102) u106 106),Z1914,Z1914⟩,⟨Z2834,Z6506,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z396 1),Z4308,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,Z5321,Z1197,Z1197⟩,⟨(R u57 Z2099 57),Z5794,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R (R Z6842 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4712,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1388 u92 92),(R Z5460 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2404,Z5998,Z2404,Z2404⟩,⟨Z3357,(R Z7064 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R (R (R Z7448 u28 28) u80 80) u92 92),(R u65 Z33 65)⟩,⟨Z871,(R Z4967 u93 93),Z871,Z871⟩,⟨Z1796,(R (R Z5611 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u116 Z2694 116),(R Z6368 u31 31),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z298 u102 102),Z3861,(R Z7697 u31 31),(R Z298 u102 102)⟩,⟨Z1077,(R Z5227 u93 93),Z1077,Z1077⟩,⟨(R u46 Z1942 46),(R Z5734 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2873 u127 127),(R (R (R Z6554 u28 28) u92 92) u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z446,(R Z4510 u127 127),Z446,Z446⟩,⟨(R u84 Z1220 84),(R (R Z5353 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2230,Z5824,Z2230,Z2230⟩,⟨Z3071,(R Z6892 u31 31),Z3071,Z3071⟩⟩,⟨⟨Z629,(R Z4817 u93 93),Z629,Z629⟩,⟨(R u126 Z1546 126),Z5486,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2448 u127 127),(R (R Z6062 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3415,(R (R Z7131 u28 28) u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R (R Z7502 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R Z5001 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,(R Z5655 u102 102),Z1825,Z1825⟩,⟨(R u116 Z2713 116),(R Z6416 u31 31),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4012 u42 42) u106 106),(R (R Z7749 u28 28) u92 92),(R u71 Z322 71)⟩,⟨Z1118,(R Z5261 u102 102),Z1118,Z1118⟩,⟨(R u71 Z2013 71),(R (R Z5762 u42 42) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2916 116),Z6610,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4563 u42 42) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1253 57),(R (R Z5379 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2259,(R Z5851 u127 127),Z2259,Z2259⟩,⟨(R u126 Z3208 126),(R Z6933 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4864 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1654 u92 92),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6184,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3471,(R Z7197 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3754,(R (R Z7589 u28 28) u92 92),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R (R (R Z5020 u42 42) u106 106) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1860 116),Z5678,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2771,Z6462,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z339 7),(R Z4120 u127 127),(R Z7777 u31 31),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5290,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,(R (R (R Z5778 u42 42) u106 106) u127 127),Z2053,Z2053⟩,⟨(R u121 Z2954 121),(R Z6676 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z541,Z4595,Z541,Z541⟩,⟨Z1331,(R Z5416 u127 127),Z1331,Z1331⟩,⟨Z2334,(R Z5872 u127 127),Z2334,Z2334⟩,⟨Z3320,(R (R (R Z6992 u28 28) u31 31) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z742 71),Z4886,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5551 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6240,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,(R Z7293 u80 80),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R Z7316 u108 108),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z4893 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5563 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,(R Z6260 u31 31),Z2570,Z2570⟩⟩,⟨⟨(R u84 Z179 84),Z3778,(R (R Z7594 u28 28) u92 92),(R u84 Z179 84)⟩,⟨(R u84 Z999 84),Z5033,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1874,(R Z5692 u127 127),Z1874,Z1874⟩,⟨(R u126 Z2813 126),Z6472,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4221,(R (R Z7793 u31 31) u108 108),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z5302 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2073,(R (R Z5783 u42 42) u106 106),Z2073,Z2073⟩,⟨(R u121 Z2959 121),(R (R Z6754 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z547,Z4636,Z547,Z547⟩,⟨(R Z1340 u92 92),(R Z5429 u93 93),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2345 u110 110),Z5968,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3326,(R (R Z7000 u28 28) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7384 u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4945,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5591,Z1765,Z1765⟩,⟨(R u116 Z2642 116),(R Z6328 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z267,Z3827,(R Z7652 u31 31),Z267⟩,⟨Z1047,Z5200,Z1047,Z1047⟩,⟨(R Z1922 u102 102),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2840,(R Z6520 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R (R (R Z5330 u42 42) u93 93) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),Z5800,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),(R Z6848 u31 31),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),Z4749,(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨Z1393,(R (R Z5465 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2423,Z6012,Z2423,Z2423⟩,⟨Z3376,(R (R Z7085 u28 28) u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R (R Z7454 u31 31) u80 80),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),(R Z4980 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1808,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1808,Z1808⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6380,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3875,(R (R (R Z7735 u28 28) u31 31) u92 92),(R u7 Z306 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5235,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5750 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,(R (R Z6568 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z467,(R Z4542 u102 102),Z467,Z467⟩,⟨(R u84 Z1225 84),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2237 u108 108),(R Z5831 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6910,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R Z650 u93 93),Z4847,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5507 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),Z6080,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3427,(R (R Z7141 u31 31) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,(R (R Z7526 u28 28) u92 92),(R u65 Z70 65)⟩,⟨Z917,(R Z5009 u102 102),Z917,Z917⟩,⟨Z1836,(R (R Z5662 u102 102) u127 127),Z1836,Z1836⟩,⟨(R (R Z2744 u54 54) u61 61),Z6428,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4060,(R (R (R Z7755 u28 28) u92 92) u108 108),(R u71 Z328 71)⟩,⟨Z1125,(R (R Z5271 u42 42) u106 106),Z1125,Z1125⟩,⟨(R u71 Z2022 71),(R (R (R Z5767 u42 42) u106 106) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2924,Z6636,Z2924,Z2924⟩⟩,⟨⟨Z515,(R (R Z4569 u42 42) u106 106),Z515,Z515⟩,⟨(R u121 Z1276 121),Z5384,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u42 42),Z5857,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6941 u80 80),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4869,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1659,(R (R Z5539 u93 93) u102 102),Z1659,Z1659⟩,⟨Z2507,(R (R Z6196 u28 28) u92 92),Z2507,Z2507⟩,⟨Z3491,(R (R Z7252 u28 28) u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3551,Z7342,(R u1 Z9 1)⟩,⟨Z770,Z4901,Z770,Z770⟩,⟨Z1718,(R Z5573 u93 93),Z1718,Z1718⟩,⟨(R u116 Z2598 116),(R Z6278 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u84 Z186 84),Z3786,(R Z7604 u31 31),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5040,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1893,(R Z5701 u127 127),Z1893,Z1893⟩,⟨Z2826,Z6484,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),Z4240,Z7818,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5307,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2078 u102 102),(R (R (R Z5787 u42 42) u106 106) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2963 121),(R (R Z6784 u31 31) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z553,(R Z4648 u127 127),Z553,Z553⟩,⟨(R Z1365 u28 28),Z5439,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5978,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3335,(R Z7008 u31 31),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7418 u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4952 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5601 u102 102),Z1788,Z1788⟩,⟨(R u116 Z2647 116),(R Z6340 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z271,Z3833,(R Z7663 u108 108),Z271⟩,⟨Z1062,(R Z5208 u93 93),Z1062,Z1062⟩,⟨Z1928,(R (R Z5724 u102 102) u127 127),Z1928,Z1928⟩,⟨Z2851,(R (R Z6538 u28 28) u92 92),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4429 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2194,(R Z5816 u127 127),Z2194,Z2194⟩,⟨(R u121 Z3046 121),(R Z6855 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z605,Z4782,Z605,Z605⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5469 u42 42) u106 106),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2428,Z6036,Z2428,Z2428⟩,⟨Z3384,Z7112,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R (R Z7460 u31 31) u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R (R Z4992 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1816,Z5640,Z1816,Z1816⟩,⟨(R u116 Z2704 116),Z6398,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3883,(R (R (R Z7740 u28 28) u31 31) u92 92),(R u7 Z315 7)⟩,⟨Z1107,(R (R Z5248 u42 42) u106 106),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R (R Z5755 u42 42) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6584 u31 31),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z478,(R (R Z4553 u42 42) u106 106),Z478,Z478⟩,⟨Z1232,(R (R Z5372 u102 102) u127 127),Z1232,Z1232⟩,⟨Z2241,(R Z5836 u127 127),Z2241,Z2241⟩,⟨(R u126 Z3197 126),Z6919,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z654,(R Z4856 u102 102),Z654,Z654⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5520 u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2459,Z6114,Z2459,Z2459⟩,⟨Z3443,(R Z7163 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3726,(R (R Z7535 u31 31) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5013 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1847 116),(R (R Z5666 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2757,Z6438,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4084 u42 42) u106 106),(R (R Z7762 u28 28) u92 92),(R u71 Z332 71)⟩,⟨Z1129,(R (R Z5275 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2033,(R (R Z5771 u42 42) u106 106),Z2033,Z2033⟩,⟨(R u57 Z2945 57),Z6652,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z523,(R (R Z4579 u42 42) u106 106),Z523,Z523⟩,⟨Z1296,Z5392,Z1296,Z1296⟩,⟨(R u46 Z2299 46),Z5864,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 Z3304 126),(R (R Z6961 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z705,Z4874,Z705,Z705⟩,⟨(R u1 Z1672 1),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6212,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,(R Z7259 u31 31),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,(R (R Z7356 u28 28) u92 92),(R u1 Z14 1)⟩,⟨Z779,(R (R Z4927 u42 42) u106 106),Z779,Z779⟩,⟨Z1741,(R (R Z5580 u93 93) u127 127),Z1741,Z1741⟩,⟨Z2625,(R Z6304 u80 80),Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R (R Z7633 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5046 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1908,(R (R (R Z5708 u42 42) u102 102) u106 106),Z1908,Z1908⟩,⟨Z2831,(R (R Z6496 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z387,(R (R Z4273 u42 42) u106 106),Z387,Z387⟩,⟨Z1186,(R (R Z5317 u42 42) u106 106),Z1186,Z1186⟩,⟨(R Z2082 u102 102),Z5791,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z6839 u28 28) u31 31) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z561,Z4696,Z561,Z561⟩,⟨Z1384,Z5447,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5990 u28 28) u92 92),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3352,Z7054,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R (R (R (R Z7444 u28 28) u31 31) u80 80) u92 92),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4962,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,(R (R Z5608 u42 42) u106 106),Z1792,Z1792⟩,⟨Z2658,Z6360,Z2658,Z2658⟩⟩,⟨⟨(R Z295 u102 102),Z3858,(R (R Z7692 u28 28) u92 92),(R Z295 u102 102)⟩,⟨(R Z1074 u93 93),(R Z5221 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u46 Z1935 46),(R Z5729 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2863,(R (R Z6548 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨Z440,Z4492,Z440,Z440⟩,⟨(R u84 Z1215 84),Z5347,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2210,Z5820,Z2210,Z2210⟩,⟨(R u121 Z3059 121),(R Z6874 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,(R (R Z4803 u42 42) u106 106),Z618,Z618⟩,⟨(R u126 Z1542 126),Z5476,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2434,Z6052,Z2434,Z2434⟩,⟨Z3390,(R (R (R Z7128 u28 28) u31 31) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R Z7482 u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z4997,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,(R Z5649 u127 127),Z1820,Z1820⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6408,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3976,(R (R (R Z7744 u28 28) u92 92) u108 108),(R u71 Z319 71)⟩,⟨Z1112,(R Z5257 u127 127),Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R (R Z5759 u42 42) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2911 116),(R Z6600 u31 31),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4560 u42 42) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u57 Z1244 57),(R (R Z5376 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2250,(R Z5846 u127 127),Z2250,Z2250⟩,⟨(R u126 Z3203 126),Z6926,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z663,(R (R Z4861 u42 42) u106 106),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5529 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),(R (R Z6132 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3449,(R Z7184 u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R (R Z7568 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),(R (R Z5017 u42 42) u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u116 Z1854 116),(R (R Z5670 u42 42) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2767,(R (R Z6454 u28 28) u92 92),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z336 7),Z4112,(R Z7771 u31 31),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5287,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R (R Z5775 u42 42) u106 106),Z2044,Z2044⟩,⟨(R u121 Z2951 121),Z6664,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,(R (R Z4583 u42 42) u106 106),Z535,Z535⟩,⟨Z1319,(R Z5402 u127 127),Z1319,Z1319⟩,⟨Z2310,Z5869,Z2310,Z2310⟩,⟨Z3317,(R (R Z6982 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R Z4882 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6224,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,(R Z7274 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z7361 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z783,Z4937,Z783,Z783⟩,⟨(R Z1761 u102 102),(R Z5587 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2634 u52 52),(R (R (R Z6312 u28 28) u80 80) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3821,(R (R Z7646 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R Z5056 u127 127),Z1038,Z1038⟩,⟨(R Z1918 u102 102),(R (R (R Z5712 u42 42) u102 102) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2836,Z6508,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),(R Z4309 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R Z5326 u127 127),Z1198,Z1198⟩,⟨(R Z2105 u42 42),(R Z5795 u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z3021 57),(R (R Z6843 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4716,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1389 u92 92),(R Z5461 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2407,Z6002,Z2407,Z2407⟩,⟨Z3359,(R Z7068 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R (R (R (R Z7449 u28 28) u80 80) u92 92) u108 108),(R u65 Z34 65)⟩,⟨Z873,(R (R Z4968 u93 93) u102 102),Z873,Z873⟩,⟨Z1799,(R (R Z5612 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u116 Z2695 116),Z6370,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3862,(R (R Z7701 u31 31) u108 108),(R u7 Z302 7)⟩,⟨Z1079,(R Z5230 u93 93),Z1079,Z1079⟩,⟨(R Z1947 u54 54),(R Z5736 u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2874,(R (R (R Z6556 u28 28) u92 92) u108 108),Z2874,Z2874⟩⟩,⟨⟨Z452,(R (R (R Z4516 u42 42) u102 102) u106 106),Z452,Z452⟩,⟨(R u84 Z1221 84),Z5355,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2232,Z5825,Z2232,Z2232⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6897 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z632,(R (R Z4828 u42 42) u106 106),Z632,Z632⟩,⟨(R Z1547 u93 93),(R Z5487 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2449,(R (R Z6064 u28 28) u92 92),Z2449,Z2449⟩,⟨Z3417,(R (R Z7132 u28 28) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,(R Z7508 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5002 u42 42) u102 102) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,(R Z5656 u102 102),Z1827,Z1827⟩,⟨Z2719,Z6418,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z324 71),Z4014,(R (R (R Z7750 u28 28) u92 92) u108 108),(R u71 Z324 71)⟩,⟨Z1119,(R (R Z5267 u102 102) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R (R Z5763 u42 42) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2917 116),(R Z6614 u108 108),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4564 u42 42) u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u57 Z1254 57),(R (R Z5380 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2260,(R Z5852 u127 127),Z2260,Z2260⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6934 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z683,(R (R Z4865 u42 42) u106 106),Z683,Z683⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5534 u93 93) u102 102),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6188,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3472,(R (R Z7217 u28 28) u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z163,Z3756,(R (R Z7590 u28 28) u92 92),Z163⟩,⟨(R u84 Z950 84),Z5021,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u116 Z1863 116),Z5685,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2800 126),Z6464,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4192,(R (R Z7778 u31 31) u108 108),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5291 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,(R (R Z5779 u42 42) u106 106),Z2054,Z2054⟩,⟨(R u121 Z2955 121),Z6680,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z543,Z4624,Z543,Z543⟩,⟨(R Z1336 u92 92),(R Z5419 u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2336,Z5954,Z2336,Z2336⟩,⟨Z3321,(R (R Z6993 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z745 71),Z4887,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5559 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6244,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3522,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R (R Z7322 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z759,Z4894,Z759,Z759⟩,⟨Z1706,(R (R Z5565 u93 93) u127 127),Z1706,Z1706⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6268,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z181 84),Z3780,(R (R Z7596 u28 28) u92 92),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5034,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1876,(R Z5697 u127 127),Z1876,Z1876⟩,⟨(R u126 Z2816 126),Z6476,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4224,(R Z7799 u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5303,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R (R Z5784 u42 42) u106 106),Z2074,Z2074⟩,⟨(R u121 Z2960 121),(R Z6755 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z548,Z4637,Z548,Z548⟩,⟨Z1341,Z5431,Z1341,Z1341⟩,⟨(R Z2346 u110 110),(R Z5970 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3327,(R Z7001 u31 31),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7394 u108 108),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4946,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,(R Z5597 u127 127),Z1771,Z1771⟩,⟨(R u116 Z2644 116),(R Z6332 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z268,Z3828,(R (R Z7656 u31 31) u108 108),Z268⟩,⟨Z1049,Z5203,Z1049,Z1049⟩,⟨Z1923,(R Z5717 u102 102),Z1923,Z1923⟩,⟨Z2842,Z6524,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z421 65),(R Z4408 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1206,(R Z5332 u93 93),Z1206,Z1206⟩,⟨(R u121 Z2128 121),(R Z5806 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),(R Z6849 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,(R (R Z4774 u42 42) u106 106),Z599,Z599⟩,⟨Z1464,(R (R Z5466 u42 42) u106 106),Z1464,Z1464⟩,⟨Z2425,(R Z6014 u108 108),Z2425,Z2425⟩,⟨Z3378,(R Z7091 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R (R Z7455 u31 31) u80 80),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R (R Z4981 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1813,(R Z5624 u127 127),Z1813,Z1813⟩,⟨(R u116 Z2700 116),(R Z6386 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3880,(R (R (R Z7736 u28 28) u31 31) u92 92),(R u7 Z308 7)⟩,⟨Z1103,(R (R Z5237 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R Z5751 u102 102) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,(R Z6572 u31 31),Z2888,Z2888⟩⟩,⟨⟨Z469,(R Z4544 u102 102),Z469,Z469⟩,⟨(R u84 Z1226 84),(R Z5364 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2238 u108 108),Z5832,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6916,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4848 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5510 u93 93) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2454,Z6084,Z2454,Z2454⟩,⟨Z3428,(R Z7148 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,(R (R (R Z7527 u28 28) u92 92) u108 108),(R u65 Z71 65)⟩,⟨Z932,(R Z5010 u102 102),Z932,Z932⟩,⟨(R Z1839 u52 52),(R (R Z5663 u42 42) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2746,Z6432,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z329 71),(R Z4067 u93 93),(R (R Z7758 u28 28) u92 92),(R u71 Z329 71)⟩,⟨Z1126,(R (R Z5272 u42 42) u106 106),Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R (R Z5768 u42 42) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2928,(R Z6638 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z518,(R (R Z4571 u42 42) u106 106),Z518,Z518⟩,⟨(R u121 Z1277 121),(R Z5389 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2267,(R Z5859 u127 127),Z2267,Z2267⟩,⟨(R u126 Z3301 126),(R (R Z6942 u80 80) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4870,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1663 1),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6200 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3493,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R Z7349 u108 108),(R u1 Z11 1)⟩,⟨Z771,(R Z4903 u127 127),Z771,Z771⟩,⟨Z1724,(R (R Z5576 u93 93) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2602 116),Z6284,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u84 Z187 84),Z3787,(R Z7608 u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z1008 84),(R Z5041 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,(R Z5704 u127 127),Z1894,Z1894⟩,⟨Z2827,Z6490,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z367 71),Z4244,(R Z7843 u108 108),(R u71 Z367 71)⟩,⟨Z1177,(R Z5309 u127 127),Z1177,Z1177⟩,⟨(R Z2079 u102 102),(R (R (R Z5788 u42 42) u106 106) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2964 121),(R Z6802 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z555,Z4684,Z555,Z555⟩,⟨Z1378,(R Z5443 u102 102),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5984,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3339,(R Z7018 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7428 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4954,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,(R Z5603 u102 102),Z1789,Z1789⟩,⟨(R u116 Z2649 116),(R Z6348 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z287,Z3835,(R Z7674 u108 108),Z287⟩,⟨(R Z1070 u93 93),Z5210,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 Z1929 46),(R Z5726 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2852,(R (R Z6542 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4432 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,Z5340,Z1210,Z1210⟩,⟨Z2196,Z5817,Z2196,Z2196⟩,⟨(R u121 Z3047 121),Z6858,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z606,(R Z4785 u93 93),Z606,Z606⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5470 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,Z6040,Z2429,Z2429⟩,⟨Z3385,(R Z7114 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R (R Z7475 u80 80) u108 108),(R u1 Z43 1)⟩,⟨Z895,Z4994,Z895,Z895⟩,⟨Z1817,(R Z5642 u127 127),Z1817,Z1817⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6400,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3884,(R (R Z7741 u28 28) u92 92),(R u7 Z316 7)⟩,⟨Z1108,Z5250,Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5756 u42 42) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6588 u31 31) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4554 u42 42) u106 106),Z480,Z480⟩,⟨Z1235,(R (R Z5373 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2247,(R Z5837 u127 127),Z2247,Z2247⟩,⟨(R u126 Z3199 126),Z6920,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4857 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1606,(R (R Z5521 u93 93) u102 102),Z1606,Z1606⟩,⟨Z2461,Z6118,Z2461,Z2461⟩,⟨Z3445,(R Z7169 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3727,(R Z7538 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5014 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1848,(R (R Z5667 u42 42) u106 106),Z1848,Z1848⟩,⟨Z2758,Z6440,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z333 71),Z4092,(R (R (R Z7763 u28 28) u92 92) u108 108),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,(R (R Z5772 u42 42) u106 106),Z2036,Z2036⟩,⟨(R u57 Z2946 57),Z6656,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z525,(R (R Z4580 u42 42) u106 106),Z525,Z525⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5394,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2300 46),Z5866,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u126 Z3305 126),(R (R Z6972 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4875 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z6216,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,(R Z7260 u31 31),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R (R Z7357 u28 28) u92 92),(R u1 Z15 1)⟩,⟨Z780,Z4929,Z780,Z780⟩,⟨Z1754,(R Z5581 u93 93),Z1754,Z1754⟩,⟨Z2626,(R Z6306 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R Z7639 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5047,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1909,(R (R (R Z5709 u42 42) u102 102) u106 106),Z1909,Z1909⟩,⟨Z2832,(R Z6500 u31 31),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4275 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,Z5318,Z1191,Z1191⟩,⟨Z2083,Z5792,Z2083,Z2083⟩,⟨Z3018,(R (R Z6840 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z564,Z4704,Z564,Z564⟩,⟨Z1385,(R Z5453 u127 127),Z1385,Z1385⟩,⟨Z2401,(R (R Z5992 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3353,(R (R Z7058 u28 28) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R (R Z7446 u28 28) u80 80) u92 92),(R u65 Z31 65)⟩,⟨Z859,Z4964,Z859,Z859⟩,⟨Z1793,(R (R Z5609 u42 42) u106 106),Z1793,Z1793⟩,⟨Z2665,(R (R Z6362 u28 28) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R Z296 u102 102),Z3859,(R (R (R Z7693 u28 28) u92 92) u108 108),(R Z296 u102 102)⟩,⟨(R Z1075 u93 93),(R Z5223 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1937,(R (R Z5731 u102 102) u127 127),Z1937,Z1937⟩,⟨Z2864,(R (R Z6550 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨Z441,Z4500,Z441,Z441⟩,⟨Z1217,(R Z5351 u127 127),Z1217,Z1217⟩,⟨Z2226,Z5821,Z2226,Z2226⟩,⟨(R u121 Z3060 121),Z6887,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,Z4804,Z620,Z620⟩,⟨(R u126 Z1544 126),(R Z5480 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2438,Z6056,Z2438,Z2438⟩,⟨Z3412,(R (R Z7129 u28 28) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R (R Z7485 u80 80) u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),Z4998,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R Z5651 u127 127),Z1822,Z1822⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6410 u28 28) u92 92),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3996 u93 93),(R (R Z7745 u28 28) u92 92),(R u71 Z320 71)⟩,⟨Z1114,(R (R (R Z5258 u42 42) u102 102) u106 106),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2912,Z6602,Z2912,Z2912⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4561 u42 42) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u57 Z1245 57),(R (R Z5377 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2251,Z5847,Z2251,Z2251⟩,⟨(R u126 Z3204 126),(R Z6928 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4862 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1634,(R Z5530 u93 93),Z1634,Z1634⟩,⟨Z2472,Z6172,Z2472,Z2472⟩,⟨Z3469,(R (R (R Z7192 u28 28) u80 80) u92 92),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3752,(R (R Z7578 u28 28) u92 92),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5018 u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1856 116),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2769,(R (R Z6456 u28 28) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z337 7),Z4116,(R (R Z7772 u31 31) u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5288,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,(R (R Z5776 u42 42) u106 106),Z2047,Z2047⟩,⟨(R u121 Z2952 121),Z6672,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z538,(R (R (R Z4587 u42 42) u106 106) u127 127),Z538,Z538⟩,⟨Z1320,(R Z5407 u127 127),Z1320,Z1320⟩,⟨Z2313,(R Z5870 u127 127),Z2313,Z2313⟩,⟨Z3318,Z6987,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),Z4884,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6232,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,Z7278,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z7362 u31 31),(R u65 Z19 65)⟩,⟨Z784,Z4940,Z784,Z784⟩,⟨(R Z1762 u106 106),(R (R Z5588 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2635 u52 52),(R (R Z6316 u31 31) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,(R (R Z7647 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,(R Z5194 u93 93),Z1041,Z1041⟩,⟨(R Z1919 u102 102),(R (R (R Z5713 u42 42) u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2837,Z6512,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4332 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1202,(R Z5327 u93 93),Z1202,Z1202⟩,⟨(R u121 Z2121 121),Z5796,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),Z4724,(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨(R Z1390 u92 92),(R Z5462 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2413,Z6006,Z2413,Z2413⟩,⟨Z3372,(R (R (R Z7072 u28 28) u80 80) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R (R (R Z7450 u28 28) u80 80) u92 92),Z35⟩,⟨Z882,(R (R (R Z4969 u42 42) u93 93) u106 106),Z882,Z882⟩,⟨Z1802,(R (R Z5613 u42 42) u106 106),Z1802,Z1802⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6374,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3864,(R Z7704 u31 31),(R u7 Z303 7)⟩,⟨Z1082,(R Z5231 u93 93),Z1082,Z1082⟩,⟨Z1977,(R (R Z5737 u102 102) u127 127),Z1977,Z1977⟩,⟨(R Z2875 u127 127),(R (R Z6558 u28 28) u92 92),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z454,(R Z4525 u102 102),Z454,Z454⟩,⟨Z1222,Z5356,Z1222,Z1222⟩,⟨Z2233,(R Z5827 u127 127),Z2233,Z2233⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6902 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4839 u42 42) u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1584,(R Z5493 u127 127),Z1584,Z1584⟩,⟨(R Z2450 u127 127),(R Z6068 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3422,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R Z7518 u108 108),(R u65 Z67 65)⟩,⟨Z908,(R Z5003 u102 102),Z908,Z908⟩,⟨Z1829,(R Z5658 u102 102),Z1829,Z1829⟩,⟨Z2735,Z6422,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),Z4028,(R (R Z7751 u28 28) u92 92),(R u71 Z325 71)⟩,⟨Z1121,(R (R Z5268 u42 42) u106 106),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R (R Z5764 u42 42) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2920,(R Z6616 u108 108),Z2920,Z2920⟩⟩,⟨⟨Z493,(R (R Z4565 u42 42) u106 106),Z493,Z493⟩,⟨(R u121 Z1265 121),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,Z5853,Z2261,Z2261⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z6936 u28 28) u80 80) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z684,(R (R Z4866 u42 42) u106 106),Z684,Z684⟩,⟨(R Z1656 u80 80),(R (R Z5535 u93 93) u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6190,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3475,(R (R (R Z7248 u28 28) u31 31) u92 92),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3757,(R (R Z7591 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),Z5025,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1866 u108 108),(R Z5686 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2803 126),Z6466,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4193,(R (R Z7787 u31 31) u108 108),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2055,(R (R Z5780 u42 42) u106 106),Z2055,Z2055⟩,⟨(R u121 Z2956 121),Z6688,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z544,Z4630,Z544,Z544⟩,⟨(R Z1337 u92 92),(R (R (R Z5421 u42 42) u93 93) u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2339,Z5962,Z2339,Z2339⟩,⟨Z3322,(R (R Z6995 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z746 71),(R Z4888 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5560 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6248,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,(R (R Z7298 u31 31) u80 80),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,Z7337,(R u1 Z6 1)⟩,⟨Z761,Z4896,Z761,Z761⟩,⟨Z1712,(R Z5567 u93 93),Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6272,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z183 84),Z3783,(R Z7597 u31 31),(R u84 Z183 84)⟩,⟨(R u84 Z1002 84),(R Z5035 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1879,Z5698,Z1879,Z1879⟩,⟨(R Z2821 u102 102),(R Z6480 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z363 71),Z4236,(R Z7808 u108 108),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5304,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,(R (R (R Z5785 u42 42) u106 106) u127 127),Z2076,Z2076⟩,⟨(R u121 Z2961 121),(R Z6760 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z550,Z4640,Z550,Z550⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5432 u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2347,(R Z5972 u80 80),Z2347,Z2347⟩,⟨Z3328,(R Z7003 u31 31),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,(R (R (R Z7413 u28 28) u80 80) u92 92),(R u65 Z24 65)⟩,⟨(R u1 Z828 1),Z4950,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1773,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1773,Z1773⟩,⟨(R u116 Z2645 116),(R (R Z6334 u80 80) u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z269,Z3829,(R Z7659 u31 31),Z269⟩,⟨Z1053,Z5205,Z1053,Z1053⟩,⟨Z1925,(R Z5720 u102 102),Z1925,Z1925⟩,⟨Z2843,(R (R (R Z6534 u28 28) u31 31) u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z422 65),(R Z4412 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R Z5335 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2131 u106 106),(R Z5810 u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3033 57),(R Z6851 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z602,Z4775,Z602,Z602⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5467 u42 42) u106 106),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2426,(R Z6016 u108 108),Z2426,Z2426⟩,⟨Z3380,(R (R Z7097 u28 28) u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R (R Z7456 u31 31) u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z4984,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1814,Z5626,Z1814,Z1814⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6390,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3881,(R (R (R (R Z7737 u28 28) u31 31) u92 92) u108 108),(R u7 Z312 7)⟩,⟨Z1105,Z5239,Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R Z5753 u42 42) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6576 u31 31),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z472,(R Z4548 u102 102),Z472,Z472⟩,⟨(R u84 Z1227 84),(R Z5366 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2239 u108 108),Z5833,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6917 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z652,(R (R (R Z4849 u42 42) u102 102) u106 106),Z652,Z652⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5511 u42 42) u93 93) u106 106),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u46 Z2456 46),(R Z6086 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3430,(R Z7154 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R (R Z7530 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R (R Z5011 u102 102) u127 127),Z935,Z935⟩,⟨(R Z1843 u52 52),(R (R Z5664 u42 42) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2749,(R Z6434 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4081 u42 42) u106 106),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u71 Z330 71)⟩,⟨Z1127,(R (R Z5273 u42 42) u106 106),Z1127,Z1127⟩,⟨Z2030,(R (R Z5769 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R Z6640 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,(R (R Z4572 u42 42) u106 106),Z519,Z519⟩,⟨(R Z1282 u93 93),Z5390,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2295,(R Z5861 u127 127),Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z6945 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4872,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6202,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3495,(R (R Z7254 u28 28) u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R (R (R Z7353 u28 28) u31 31) u92 92),(R u1 Z12 1)⟩,⟨Z774,Z4925,Z774,Z774⟩,⟨(R Z1734 u42 42),(R Z5577 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2611,Z6292,Z2611,Z2611⟩⟩,⟨⟨Z189,Z3789,(R Z7614 u108 108),Z189⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5044,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1895,Z5705,Z1895,Z1895⟩,⟨Z2828,Z6492,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5311 u127 127),Z1182,Z1182⟩,⟨(R Z2080 u102 102),Z5789,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6808 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z557,Z4688,Z557,Z557⟩,⟨Z1379,(R (R Z5444 u42 42) u106 106),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5986,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3341,(R (R Z7043 u28 28) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7429 u80 80),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4955 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5605 u102 102),Z1790,Z1790⟩,⟨Z2651,Z6352,Z2651,Z2651⟩⟩,⟨⟨Z290,Z3839,(R (R Z7690 u28 28) u92 92),Z290⟩,⟨Z1072,(R (R Z5212 u42 42) u106 106),Z1072,Z1072⟩,⟨Z1931,(R Z5727 u102 102),Z1931,Z1931⟩,⟨Z2854,(R (R Z6544 u28 28) u92 92),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z430 65),Z4478,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R (R Z5342 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2198,Z5818,Z2198,Z2198⟩,⟨(R u121 Z3048 121),(R Z6859 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,(R (R Z4789 u42 42) u106 106),Z609,Z609⟩,⟨(R u126 Z1539 126),(R (R Z5471 u42 42) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2431,(R Z6044 u80 80),Z2431,Z2431⟩,⟨Z3386,(R (R Z7118 u28 28) u92 92),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R Z7478 u80 80),(R u1 Z44 1)⟩,⟨Z899,Z4995,Z899,Z899⟩,⟨Z1818,Z5643,Z1818,Z1818⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6404,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3886,(R (R Z7742 u28 28) u92 92),(R u7 Z317 7)⟩,⟨Z1109,Z5251,Z1109,Z1109⟩,⟨(R u7 Z1996 7),(R (R Z5757 u42 42) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2905 116),(R Z6592 u31 31),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z483,(R (R Z4555 u42 42) u106 106),Z483,Z483⟩,⟨(R u57 Z1239 57),(R (R Z5374 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z5842 u127 127),Z2248,Z2248⟩,⟨(R u126 Z3200 126),(R (R Z6922 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z657,(R (R Z4859 u42 42) u106 106),Z657,Z657⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R Z5522 u42 42) u93 93) u106 106),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2463,Z6126,Z2463,Z2463⟩,⟨Z3446,(R (R Z7178 u28 28) u92 92),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3729,(R Z7548 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5015 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 Z1850 116),(R (R Z5668 u42 42) u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2761,Z6446,Z2761,Z2761⟩⟩,⟨⟨Z334,Z4100,(R (R (R Z7765 u28 28) u92 92) u108 108),Z334⟩,⟨(R u7 Z1135 7),Z5285,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R (R (R Z5773 u42 42) u106 106) u127 127),Z2041,Z2041⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6658 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z526,(R (R Z4581 u42 42) u106 106),Z526,Z526⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5395,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2302 46),(R Z5867 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u126 Z3306 126),Z6976,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4876,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2538 121),(R Z6218 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,(R (R Z7261 u31 31) u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R (R (R Z7358 u28 28) u92 92) u108 108),(R u1 Z16 1)⟩,⟨Z781,Z4932,Z781,Z781⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5583 u93 93) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2631,(R Z6308 u80 80),Z2631,Z2631⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R (R (R Z7643 u28 28) u31 31) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5048,Z1023,Z1023⟩,⟨Z1911,(R (R (R Z5710 u42 42) u102 102) u106 106),Z1911,Z1911⟩,⟨Z2833,Z6502,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4276 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,Z5319,Z1196,Z1196⟩,⟨(R u57 Z2097 57),Z5793,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),(R (R Z6841 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z574,Z4709,Z574,Z574⟩,⟨Z1386,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1386,Z1386⟩,⟨Z2402,(R Z5996 u31 31),Z2402,Z2402⟩,⟨Z3355,(R Z7059 u31 31),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R (R (R Z7447 u28 28) u80 80) u92 92),(R u65 Z32 65)⟩,⟨Z864,(R Z4965 u127 127),Z864,Z864⟩,⟨Z1794,(R (R Z5610 u42 42) u106 106),Z1794,Z1794⟩,⟨(R u116 Z2693 116),(R (R Z6364 u28 28) u92 92),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z297 u102 102),Z3860,(R (R Z7696 u28 28) u92 92),(R Z297 u102 102)⟩,⟨Z1076,(R (R (R Z5225 u42 42) u93 93) u106 106),Z1076,Z1076⟩,⟨(R u46 Z1939 46),(R Z5732 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2872 u127 127),(R (R Z6552 u28 28) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z443,Z4506,Z443,Z443⟩,⟨(R u84 Z1219 84),(R Z5352 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2228,(R Z5822 u127 127),Z2228,Z2228⟩,⟨(R Z3069 u127 127),(R (R Z6891 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z621,(R (R (R Z4816 u42 42) u93 93) u106 106),Z621,Z621⟩,⟨(R u126 Z1545 126),Z5482,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2440,Z6060,Z2440,Z2440⟩,⟨Z3413,(R (R Z7130 u28 28) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R (R Z7491 u28 28) u92 92),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z5000,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,(R (R (R Z5653 u42 42) u102 102) u106 106),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6412 u28 28) u92 92),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4010 u42 42) u106 106),(R (R Z7747 u28 28) u92 92),(R u71 Z321 71)⟩,⟨Z1116,(R Z5260 u102 102),Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R (R Z5761 u42 42) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2914,Z6606,Z2914,Z2914⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4562 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z5378 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,Z5850,Z2252,Z2252⟩,⟨(R u126 Z3206 126),(R Z6932 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4863 u42 42) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5531 u93 93) u127 127),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2488,(R Z6176 u80 80),Z2488,Z2488⟩,⟨Z3470,(R (R Z7193 u31 31) u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3753,(R (R (R Z7588 u28 28) u31 31) u92 92),Z141⟩,⟨(R u84 Z947 84),(R (R Z5019 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1857,Z5673,Z1857,Z1857⟩,⟨Z2770,(R Z6460 u31 31),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z338 7),(R Z4119 u127 127),(R Z7775 u31 31),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5289,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R (R Z5777 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u121 Z2953 121),(R Z6674 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z540,(R (R (R Z4588 u42 42) u106 106) u127 127),Z540,Z540⟩,⟨Z1322,(R Z5411 u127 127),Z1322,Z1322⟩,⟨Z2332,(R Z5871 u127 127),Z2332,Z2332⟩,⟨Z3319,(R Z6988 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),Z4885,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6236 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,(R Z7283 u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7366 u31 31) u108 108),(R u65 Z20 65)⟩,⟨Z811,(R Z4941 u102 102),Z811,Z811⟩,⟨(R (R Z1763 u102 102) u106 106),Z5589,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2637 u52 52),(R Z6318 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,(R (R (R Z7648 u28 28) u92 92) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z5196,Z1044,Z1044⟩,⟨(R Z1920 u102 102),(R (R (R Z5714 u42 42) u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2838,Z6516,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4379 u93 93) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1203 u20 20),(R Z5328 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),Z5797,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),(R (R Z6845 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4732 u127 127),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1391 u92 92),(R (R Z5463 u102 102) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2420,Z6008,Z2420,Z2420⟩,⟨Z3373,(R (R Z7073 u31 31) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R (R (R Z7452 u28 28) u80 80) u92 92),(R u1 Z36 1)⟩,⟨Z883,(R Z4972 u93 93),Z883,Z883⟩,⟨Z1803,(R (R Z5614 u42 42) u106 106),Z1803,Z1803⟩,⟨(R u116 Z2697 116),Z6376,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3866,(R (R (R Z7733 u28 28) u31 31) u92 92),(R u7 Z304 7)⟩,⟨Z1088,(R Z5232 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z5741 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2876 u127 127),(R (R Z6560 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z461,(R Z4527 u102 102),Z461,Z461⟩,⟨Z1223,Z5358,Z1223,Z1223⟩,⟨Z2234,Z5828,Z2234,Z2234⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6904,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z647,Z4840,Z647,Z647⟩,⟨Z1585,Z5500,Z1585,Z1585⟩,⟨(R Z2451 u127 127),Z6070,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,(R (R Z7136 u28 28) u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R (R (R Z7522 u28 28) u31 31) u92 92),(R u65 Z68 65)⟩,⟨Z910,(R Z5006 u102 102),Z910,Z910⟩,⟨Z1831,(R Z5659 u102 102),Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),Z6424,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4036,(R (R Z7753 u28 28) u92 92),(R u71 Z326 71)⟩,⟨Z1123,(R (R Z5269 u42 42) u106 106),Z1123,Z1123⟩,⟨(R u71 Z2019 71),(R (R Z5765 u42 42) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2921 116),Z6626,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z503,(R (R Z4567 u42 42) u106 106),Z503,Z503⟩,⟨(R u121 Z1270 121),Z5382,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2262,Z5854,Z2262,Z2262⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z6937 u31 31) u80 80),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z695,(R (R (R Z4867 u42 42) u106 106) u127 127),Z695,Z695⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5537 u93 93) u102 102),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6192,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3488,(R (R Z7250 u28 28) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3775,(R (R Z7592 u28 28) u92 92),(R Z165 u20 20)⟩,⟨Z969,Z5030,Z969,Z969⟩,⟨Z1871,Z5688,Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z6468,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4205,(R Z7790 u31 31),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5297 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,(R (R Z5781 u42 42) u106 106),Z2061,Z2061⟩,⟨(R u121 Z2957 121),(R Z6698 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,Z4632,Z545,Z545⟩,⟨(R Z1338 u92 92),(R Z5423 u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2342 u110 110),Z5964,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3323,(R (R Z6996 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z748 71),Z4891,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5561 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,Z6252,Z2556,Z2556⟩,⟨Z3528,(R Z7302 u80 80),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40615 ok40615)
