import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s36250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328481308) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 7084369473998944649260) (lf 15235113123) (lf 15235113123)) (node (lf 4362469408) (lf 1144039658134208608) (lf 4362469408) (lf 4362469408)) (node (lf 2040039) (lf 7231862355198526914592) (lf 2040039) (lf 2040039))) (node (node (lf 9731907717) (lf 1144019867797536832) (lf 9731907717) (lf 9731907717)) (node (lf 129205167038635) (lf 8486403092794760036404) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399367) (lf 7969732104954111623176) (lf 14027399367) (lf 14027399367)) (node (lf 7584202832) (lf 882806693443436586) (lf 7584202832) (lf 7584202832))) (node (node (lf 9731940489) (lf 1144008871808172056) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1116992771199860790) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395921) (lf 6125012663782550487052) (lf 53331750395921) (lf 53331750395921)) (lf 3318163)) (node (node (lf 18143888236565) (lf 1117019159478976536) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184567) (lf 9372062987713613070400) (lf 136902151184567) (lf 136902151184567)) (node (lf 139652943691934) (lf 972878684514615316) (lf 139652943691934) (lf 139652943691934)) (lf 3227973))) (node (node (node (lf 1335429) (lf 810742500255236140) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 9150449846254446313516) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 9372063010803357253738) (lf 15235326147) (lf 15235326147)) (node (lf 60480320782378) (lf 7305703374689027883040) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 42334217805837) (lf 136348770959436) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 1026919677798645812) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 936849886690279432) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 909831590682116158) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 1053942375476805656) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 9150449853951027707962) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 828753600296828940) (lf 6107586579) (lf 6107586579)) (lf 3244303)) (node (node (lf 6375596059) (lf 100060658843676) (lf 6375596059) (lf 6375596059)) (node (lf 104466155454634) (lf 1144024264971386952) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504023779) (lf 8781370837496880168982) (lf 15504023779) (lf 15504023779)) (lf 3293521))) (node (node (node (lf 1409392645) (lf 1116991672963498036) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1026915279752134700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 828743704423596040) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574799) (lf 7305793446681575456800) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647179) (lf 1080989262411497483) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 9150666023434607001652) (lf 4228243495) (lf 4228243495)) (node (lf 43985633099844) (lf 8781541966586139164680) (lf 43985633099844) (lf 43985633099844)) (node (lf 17114783927) (lf 1071971072872398928) (lf 17114783927) (lf 17114783927))) (node (node (lf 12147925139) (lf 1026926274868150296) (lf 12147925139) (lf 12147925139)) (node (lf 101167217918116) (lf 1116994970223116346) (lf 101167217918116) (lf 101167217918116)) (node (lf 135254830153926) (lf 7231799298206673846292) (lf 135254830153926) (lf 135254830153926)) (lf 3244315)) (node (node (lf 35736342749213) (lf 1116998268757737500) (lf 35736342749213) (lf 35736342749213)) (node (lf 69823216705591) (lf 6443188300) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909316706469) (lf 972878684648833046) (lf 125909316706469) (lf 125909316706469)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 900822189384204346) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515697) (lf 7379535397975390371892) (lf 1515697) (lf 1515697)) (node (lf 44535120453701) (lf 7305604282303086018568) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735727) (lf 828755801064947750) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695879) (lf 125351036682264) (lf 1695879) (lf 1695879)) (node (lf 62126769446959) (lf 8486403093894271664182) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 7231790286609372577804) (lf 14966989007) (lf 14966989007)) (lf 69826371108926)) (node (node (lf 48930482233367) (lf 136347495530520) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091735) (lf 1026926274868248640) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 7010483405318030360596) (lf 50033349713947) (lf 50033349713947)) (lf 3162411)) (node (node (lf 105563922088080) (lf 128649974726684) (lf 105563922088080) (lf 105563922088080)) (node (lf 140200551866551) (lf 136347495694426) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577781959) (lf 7305631313796454940698) (lf 16577781959) (lf 16577781959)) (lf 109960491499544)))) (node (node (node (node (lf 548869) (lf 105557411463179) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 1144050653250650208) (lf 106115288670369) (lf 106115288670369)) (node (lf 1974501) (lf 828753601639006240) (lf 1974501) (lf 1974501))) (node (node (lf 1138699) (lf 109957605818379) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810634) (lf 9371846808334429126708) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490512009) (lf 7674593206973476683784) (lf 13490512009) (lf 13490512009)) (node (lf 16175194321) (lf 882806693846089776) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805715081) (lf 1026919677798285336) (lf 10805715081) (lf 10805715081)) (node (lf 16174817457) (lf 9150611981338590085174) (lf 16174817457) (lf 16174817457)) (node (lf 101553901283135817486237712) (lf 7231817308207136849932) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227913)) (node (node (lf 144131132739452940) (lf 1117024657037197336) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 16711688377) (lf 1144024264971223112) (lf 16711688377) (lf 16711688377)) (node (lf 53332287299617) (lf 7674737328758622568468) (lf 53332287299617) (lf 53332287299617)) (lf 3227975))) (node (node (node (lf 1204363) (lf 864785690750451723) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 1017924579749298371) (lf 5903588682303826657288) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 131407411765419) (lf 855785095008075808) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017453136398098442) (lf 128652189450330) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768634470564) (lf 1116991671688233012) (lf 96768634470564) (lf 96768634470564)) (node (lf 99739700883462732043010058) (lf 7231979435594699227144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 1071961177267748926) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 900822184887795736) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8486403096093294919738) (lf 12282388627) (lf 12282388627)) (node (lf 1613973) (lf 7969759128750899150860) (lf 1613973) (lf 1613973)) (lf 3178773)) (node (node (lf 10805829787) (lf 1116992771199516700) (lf 10805829787) (lf 10805829787)) (node (lf 855786745484361882) (lf 9150611991234194735176) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772475619) (lf 828753600967917590) (lf 15772475619) (lf 15772475619)) (lf 3277145))) (node (node (node (lf 4630683653) (lf 864791188308672523) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 9150611975841031946284) (lf 12416589991) (lf 12416589991)) (node (lf 98531217785703672605851654) (lf 7969660047360073564168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291503) (lf 7674737335355692335136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647215) (lf 1117019160485757030) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 837769592691966006) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 8191291192222633558024) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 8781532989073698357310) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 109957203165208) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101167217803412) (lf 9371972912422530613306) (lf 101167217803412) (lf 101167217803412)) (node (lf 135254830006422) (lf 8191029990041315360788) (lf 135254830006422) (lf 135254830006422)) (lf 3178785)) (node (node (lf 35736342732817) (lf 1026930672914726940) (lf 35736342732817) (lf 35736342732817)) (node (lf 96114251527134608588390430) (lf 136347495694412) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 56631493189671) (lf 7453367393773962166294) (lf 56631493189671) (lf 56631493189671)) (lf 9059926027))) (node (node (node (lf 319495) (lf 1053944576715079738) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8633913994989921583156) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 6272613635771236352008) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485263) (lf 891813892429758502) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600842271574581133446) (lf 139646432673816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 9371846809433940754486) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 7969660049559096819724) (lf 16040714443) (lf 16040714443)) (lf 140203773386943)) (node (node (lf 48929945329673) (lf 139646433181720) (lf 48929945329673) (lf 48929945329673)) (node (lf 100617327796375) (lf 1026926274868363328) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033282596890) (lf 7674566191972782178324) (lf 50033282596890) (lf 50033282596890)) (lf 3309867)) (node (node (lf 2617548835) (lf 126450683084828) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833759) (lf 1080989262411497562) (lf 140200551833759) (lf 140200551833759)) (node (lf 127008828350631) (lf 828753601236353050) (lf 127008828350631) (lf 127008828350631)) (lf 6442647563)))) (node (node (node (node (lf 548875) (lf 125353654517788) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 7379535393577343860780) (lf 12148056227) (lf 12148056227)) (node (lf 106115624206496) (lf 9371999957110039068772) (lf 106115624206496) (lf 106115624206496)) (node (lf 2040049) (lf 7674593220167616217120) (lf 2040049) (lf 2040049))) (node (node (lf 614411) (lf 1117002666804314119) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1080962874132234292) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270277) (lf 7231916385199915925512) (lf 14564270277) (lf 14564270277)) (node (lf 132507124760752) (lf 8781505959779352690736) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14027071633) (lf 1116991671687872536) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 9150639002936354357302) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 6051252709085342334988) (lf 132505178546321) (lf 132505178546321)) (lf 3178765)) (node (node (lf 17594132365324) (lf 1116987273641295900) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293674) (lf 1053952271081750600) (lf 34088820293674) (lf 34088820293674)) (node (lf 436900846807679008) (lf 6051252714582900473878) (lf 436900846807679008) (lf 436900846807679008)) (lf 3162443))) (node (node (node (lf 1597587) (lf 1053936877918584843) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 9150485875051465343020) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953832472922519257092) (lf 828739306377019400) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130857655943338) (lf 936849888300892192) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 94567664820362) (lf 139647305891930) (lf 94567664820362) (lf 94567664820362)) (node (lf 1433647) (lf 9150611980239078457396) (lf 1433647) (lf 1433647)) (node (lf 113263322349706) (lf 7305793433487435923464) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800679) (lf 972885284000301124) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 1035930175722176536) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 9371846811632964010042) (lf 1482805) (lf 1482805)) (node (lf 14967054487) (lf 882806691430170636) (lf 14967054487) (lf 14967054487)) (lf 3162391)) (node (node (lf 10671579287) (lf 102260621656092) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244511) (lf 9150620998433449492552) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442787) (lf 7969759134248457289750) (lf 15772442787) (lf 15772442787)) (lf 3277151))) (node (node (node (lf 11074084997) (lf 100064887046198) (lf 11074084997) (lf 11074084997)) (node (lf 1368201) (lf 9150666019036560490540) (lf 1368201) (lf 1368201)) (node (lf 13490512067) (lf 828744803935240200) (lf 13490512067) (lf 13490512067)) (node (lf 110621361574202983892762670) (lf 7969930276531855818784) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302673) (lf 1117024658312331376) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 7379562420672666271798) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 5682263784414951669772) (lf 5302214727) (lf 5302214727)) (node (lf 991320) (lf 8781587032269226901566) (lf 991320) (lf 991320))) (node (node (lf 10256632915856606773254) (lf 1053952271081603096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 9372062984415078187066) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769369) (lf 828747003763834900) (lf 66526963769369) (lf 66526963769369)) (lf 3195173)) (node (node (lf 53330676293657) (lf 1117002666804314140) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200686117051) (lf 1117019159478976588) (lf 140200686117051) (lf 140200686117051)) (node (lf 531485236082262086) (lf 7674755344256643710998) (lf 531485236082262086) (lf 531485236082262086)) (lf 9059926040))) (node (node (node (lf 1368199) (lf 1144016568389681163) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 8412580087702768582708) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933166948361) (lf 7305631303900850290696) (lf 48933166948361) (lf 48933166948361)) (node (lf 9372026984762366017742) (lf 999900283486847014) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288473613) (lf 900814488306286616) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 1026920777310224438) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 6051207673089068548108) (lf 1712209) (lf 1712209)) (lf 140203706269886)) (node (node (lf 50031738740763) (lf 131948912312344) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 1026926274868412480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 828753600833699860) (lf 69825498701903) (lf 69825498701903)) (lf 3260721)) (node (node (lf 11208532131) (lf 1144039658134208540) (lf 11208532131) (lf 11208532131)) (node (lf 9371810785588751483038) (lf 1144040757645852762) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 135805189808295) (lf 7305676349792728727578) (lf 135805189808295) (lf 135805189808295)) (lf 128652189450264)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495137291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 9371783753541599313964) (lf 15369347237) (lf 15369347237)) (node (lf 5033730115) (lf 9150639029324633423974) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 7305676353091263610912) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 1144024265844047944) (lf 1663115) (lf 1663115)) (node (lf 26391299309580) (lf 1053941275965472820) (lf 26391299309580) (lf 26391299309580)) (node (lf 119311039013001) (lf 855785093397463048) (lf 119311039013001) (lf 119311039013001)) (node (lf 811091) (lf 7674737344151785357360) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 100060658843672) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 7379562422871689527354) (lf 3557187603) (lf 3557187603)) (node (lf 131955422773392) (lf 7231844329804901122060) (lf 131955422773392) (lf 131955422773392)) (lf 3293453)) (node (node (lf 4228128799) (lf 1116991671687872540) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 1035937872303882312) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 7231844335302459260950) (lf 7181475939) (lf 7181475939)) (lf 3178833))) (node (node (node (lf 872488965) (lf 864790088797028363) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 1026915279752085548) (lf 15503515811) (lf 15503515811)) (node (lf 15369543875) (lf 7674476113383164837896) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929895) (lf 7305766425083811184672) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 131950724382816) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 9371981916323250487348) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 8191237149027105013768) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040055) (lf 1071965575314260038) (lf 2040055) (lf 2040055))) (node (node (lf 29139004497941) (lf 1144016568389681176) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557064724) (lf 1080966172667232314) (lf 3557064724) (lf 3557064724)) (node (lf 16577716423) (lf 999900281742016524) (lf 16577716423) (lf 16577716423)) (lf 3293463)) (node (node (lf 14966579351) (lf 900825483422728220) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956079) (lf 9371999941716876279880) (lf 69823350956079) (lf 69823350956079)) (node (lf 6778798116) (lf 855785094336987158) (lf 6778798116) (lf 6778798116)) (lf 3260783))) (node (node (node (lf 13221601413) (lf 1116992771199516683) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 819754094268170292) (lf 12416491657) (lf 12416491657)) (node (lf 15503777987) (lf 7969669054559328321544) (lf 15503777987) (lf 15503777987)) (node (lf 132507192090799) (lf 7969759141945038684196) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433739) (lf 98959536390168) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 9150449851752004452406) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 6272559594774731063308) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 7674755369545411149892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768341) (lf 6443073560) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091763) (lf 8633977051981774651456) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987383320) (lf 7674539170375017906196) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3227943)) (node (node (lf 87046201075363972919787536) (lf 136347495530524) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200686117039) (lf 125351037239386) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007335) (lf 6493974574551758274586) (lf 15504007335) (lf 15504007335)) (lf 98965375057944))) (node (node (node (lf 79791760533807327459983364) (lf 1026926274868150283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 900818886621462580) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 8781370829800298774536) (lf 119310502125765) (lf 119310502125765)) (node (lf 9372026984762097385646) (lf 7674737338654227218470) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5435957257) (lf 1026915279751708696) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607919) (lf 1116992771199811638) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192783) (lf 7453160222693544607756) (lf 62128917192783) (lf 62128917192783)) (lf 3195139)) (node (node (lf 86871821664394) (lf 1080989262411497496) (lf 86871821664394) (lf 86871821664394)) (node (lf 9076653868811560468630) (lf 9371972915721065496640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357932668928030) (lf 855785094202769428) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309887)) (node (node (lf 11476983971) (lf 1144050653250650140) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 1144046255204073562) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892581) (lf 855785094605422618) (lf 1892581) (lf 1892581)) (lf 136348770959384))))) (node (node (node (node (node (lf 90117) (lf 98965375057948) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 7379517379178834346028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389105) (lf 1117019159478976608) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892553) (lf 7305649331493499338784) (lf 1892553) (lf 1892553))) (node (node (lf 13490004101) (lf 109960491532360) (lf 13490004101) (lf 13490004101)) (node (lf 129205167022243) (lf 8633977045384704884788) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912455614601) (lf 828753600028393480) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584202800) (lf 909828291207708714) (lf 7584202800) (lf 7584202800))) (node (node (lf 10805715085) (lf 900818886352863256) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607917) (lf 1144014369366736950) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 6272586616372495335436) (lf 62128917192777) (lf 62128917192777)) (lf 3350935)) (node (node (lf 18143888236557) (lf 1144040757645852696) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 109957203198024) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018385) (lf 7305793440084505690132) (lf 53332690018385) (lf 53332690018385)) (lf 3342661))) (node (node (node (lf 1597573) (lf 819749693805658123) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 9371810775139363586092) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 9372063014101892137072) (lf 13624729795) (lf 13624729795)) (node (lf 58830449360938) (lf 7453277327278972731424) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 80999653353768227677749252) (lf 6443188231) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1035926877187604532) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033081294923) (lf 972878683709308936) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 936853188446388286) (lf 2023603) (lf 2023603))) (node (node (lf 3422740499) (lf 1116992771199516696) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 900822186095870010) (lf 12148170899) (lf 12148170899)) (node (lf 1777861) (lf 7453232280287582666764) (lf 1777861) (lf 1777861)) (lf 3260687)) (node (node (lf 4228112407) (lf 100061598367772) (lf 4228112407) (lf 4228112407)) (node (lf 104466155454618) (lf 8486529204579442917448) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772459235) (lf 6272631657866327261206) (lf 15772459235) (lf 15772459235)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 1144013269854748683) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 1035922479141093420) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 7231790284410349322248) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 7674728328156437577760) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385031) (lf 1117018061242564708) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 9372062981116543303732) (lf 7449468967) (lf 7449468967)) (node (lf 43985633099788) (lf 7674755336560062316552) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023655) (lf 1071975470918910040) (lf 2023655) (lf 2023655))) (node (node (lf 12147925125) (lf 1116998268757737496) (lf 12147925125) (lf 12147925125)) (node (lf 101167217918100) (lf 1144016568389992506) (lf 101167217918100) (lf 101167217918100)) (node (lf 122060287819926) (lf 7305586274501646270484) (lf 122060287819926) (lf 122060287819926)) (lf 3277083)) (node (node (lf 53330676293663) (lf 1144019866924613660) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216672815) (lf 136347495645260) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369543845) (lf 999900282413105174) (lf 15369543845) (lf 15369543845)) (lf 3187075))) (node (node (node (lf 1105927) (lf 102260621656075) (lf 1105927) (lf 1105927)) (node (lf 1450121) (lf 837768492777685044) (lf 1450121) (lf 1450121)) (node (lf 48933166964805) (lf 7674539163777948139528) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773485287) (lf 828759099599880230) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433759) (lf 126450682527768) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 8633977046484216512566) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 7305577262904345001996) (lf 16040730831) (lf 16040730831)) (lf 140204310388959)) (node (node (lf 48929945346057) (lf 125351037190168) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 1116998268757835840) (lf 101717107859607) (lf 101717107859607)) (node (lf 51683154083914) (lf 7231844334202947633172) (lf 51683154083914) (lf 51683154083914)) (lf 3195179)) (node (node (lf 105563922088080) (lf 131948912263196) (lf 105563922088080) (lf 105563922088080)) (node (lf 140200551866543) (lf 139646433230938) (lf 140200551866543) (lf 140200551866543)) (node (lf 15503777959) (lf 7674566195271317061658) (lf 15503777959) (lf 15503777959)) (lf 9328754712)))) (node (node (node (node (lf 155655) (lf 6040027147) (lf 155655) (lf 155655)) (node (lf 10773132750418740527108) (lf 9150404810258172526636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 869299194036617376) (lf 8855473108646722584676) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2040037) (lf 7231871362397781671968) (lf 2040037) (lf 2040037))) (node (node (lf 106507) (lf 109960491696200) (lf 106507) (lf 106507)) (node (lf 8633913990596238000266) (lf 98962489573428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013061) (lf 6494019600652427411464) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175194289) (lf 891813893100847152) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456905) (lf 1035926877187244056) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 9371972910223507357750) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298487312) (lf 7305604284502109274124) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260681)) (node (node (lf 17594132414484) (lf 1144050653250650136) (lf 17594132414484) (lf 17594132414484)) (node (lf 1116998273120780468) (lf 109957605965896) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332622901328) (lf 7674755343157132083220) (lf 53332622901328) (lf 53332622901328)) (lf 3260743))) (node (node (node (lf 1335435) (lf 900814488306286599) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 8486403088396713525292) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 6051162634893771505672) (lf 1613893) (lf 1613893)) (node (lf 129207851638955) (lf 882806692772347936) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95117487743109) (lf 136347495645191) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768634470540) (lf 1144013269855109172) (lf 96768634470540) (lf 96768634470540)) (node (lf 99740291179273090748661770) (lf 7305766411889671651336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523817079) (lf 891820490707484740) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 102259682131992) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 8633977048683239768122) (lf 12550824099) (lf 12550824099)) (node (lf 14497120404) (lf 828759097855049740) (lf 14497120404) (lf 14497120404)) (lf 3195157)) (node (node (lf 10805829783) (lf 1144014369366392860) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 9371972920119112007752) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 7305658333195195957270) (lf 15504007363) (lf 15504007363)) (lf 3342681))) (node (node (node (lf 4630814725) (lf 864791193341919286) (lf 4630814725) (lf 4630814725)) (node (lf 1450151) (lf 9371972904725949218860) (lf 1450151) (lf 1450151)) (node (lf 12027736542807803314182) (lf 5903633718300100444168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110620845065368920025317422) (lf 7969885240535582031904) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723245044590002182) (lf 1117021359777448042) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 8412553067204515938358) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 8781587002582412951560) (lf 5436465223) (lf 5436465223)) (node (lf 8121139288) (lf 7674737351848366751806) (lf 8121139288) (lf 8121139288))) (node (node (lf 10256524826167014998022) (lf 109957605818392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1499191) (lf 9150620990736868098106) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 6051225691885624573972) (lf 1777753) (lf 1777753)) (lf 3211553)) (node (node (lf 53328528777233) (lf 1035937872303685660) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251522628260181950494) (lf 1035953265466703948) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 65428391780423) (lf 7674728322658879438870) (lf 65428391780423) (lf 65428391780423)) (lf 100064618266635))) (node (node (node (lf 581639) (lf 1080966174479351866) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 9150422829054728552500) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964745) (lf 6493974564656153624584) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485231) (lf 909828290939273254) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187857) (lf 810742494416699416) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 1026920777310109750) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972615) (lf 8191020978444014092300) (lf 14966972615) (lf 14966972615)) (lf 140204243271902)) (node (node (lf 48930482233353) (lf 125351037239320) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 1080969471202115648) (lf 105015642742935) (lf 105015642742935)) (node (lf 423388398255423514) (lf 7969714097152671875092) (lf 423388398255423514) (lf 423388398255423514)) (lf 3178801)) (node (node (lf 2885984291) (lf 136347495694364) (lf 2885984291) (lf 2885984291)) (node (lf 7084410014100092207262) (lf 1117018059967332442) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805726941383) (lf 7453232287984164061210) (lf 135805726941383) (lf 135805726941383)) (lf 9328918552)))) (node (node (node (node (lf 286739) (lf 126450682527755) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 837764094731173932) (lf 15369281699) (lf 15369281699)) (node (lf 106115221553312) (lf 9150666049822886068324) (lf 106115221553312) (lf 106115221553312)) (node (lf 1974473) (lf 7969741125347505913888) (lf 1974473) (lf 1974473))) (node (node (lf 1155211) (lf 1117002667811340360) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 1116991671688069172) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 7305703361494888349704) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 7674728336952530599984) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 837769590141796376) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 9150666024534118629430) (lf 3691421747) (lf 3691421747)) (node (lf 131955422773448) (lf 6272613637970259607564) (lf 131955422773448) (lf 131955422773448)) (lf 3195149)) (node (node (lf 1302559) (lf 98962086723612) (lf 1302559) (lf 1302559)) (node (lf 34088820293658) (lf 1117002666804461640) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332220182560) (lf 6272613643467817746454) (lf 53332220182560) (lf 53332220182560)) (lf 3195211))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 9371846803936382615596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 7231754255613330292744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129207784521898) (lf 972878685319921696) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 94567463469188) (lf 125351037239307) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288719403) (lf 8634112153373526245428) (lf 3288719403) (lf 3288719403)) (node (lf 128656686538890) (lf 7453367386077380771848) (lf 128656686538890) (lf 128656686538890)) (node (lf 8523800631) (lf 1071964475802632260) (lf 8523800631) (lf 8523800631))) (node (node (lf 801725406134829203) (lf 1053944574500093976) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3557179428) (lf 102261024456762) (lf 3557179428) (lf 3557179428)) (node (lf 16577667271) (lf 891813890684928012) (lf 16577667271) (lf 16577667271)) (lf 3211543)) (node (node (lf 12819095707) (lf 1026922976333217820) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956091) (lf 9371981927318366765128) (lf 69823350956091) (lf 69823350956091)) (node (lf 8634112179769926238370) (lf 7231916392896497319958) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 1026920777309929483) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 9372062976718496792620) (lf 12416589989) (lf 12416589989)) (node (lf 13893181639) (lf 7231799291609604079624) (lf 13893181639) (lf 13893181639)) (node (lf 132507192090855) (lf 8781623044573571514400) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433745) (lf 1144046255204073483) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 864791190053584950) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 5903624713299868942348) (lf 6375989323) (lf 6375989323)) (node (lf 16711884985) (lf 8191327250706466537534) (lf 16711884985) (lf 16711884985))) (node (node (lf 12282159251) (lf 1080973869248479256) (lf 12282159251) (lf 12282159251)) (node (lf 65424633159703) (lf 900825485033406528) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426767385) (lf 7010456383720266088468) (lf 66526426767385) (lf 66526426767385)) (lf 3309861)) (node (node (lf 87045020344130017658339344) (lf 1144024264971190300) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691372719) (lf 1117021358502264908) (lf 106115691372719) (lf 106115691372719)) (node (lf 531485236082262054) (lf 7969930271034297679894) (lf 531485236082262054) (lf 531485236082262054)) (lf 9328361496))) (node (node (node (lf 1630343) (lf 1144016569262653498) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 8486367063997741006900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 7453205256490795139080) (lf 48933703852041) (lf 48933703852041)) (node (lf 9372026984762366017710) (lf 1071957877524906022) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5435957261) (lf 94563100622872) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 1035927976699183158) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412365) (lf 6272568601973985820684) (lf 53331750412365) (lf 53331750412365)) (lf 1148553160883421374)) (node (node (lf 85231410240267290920763402) (lf 136347495694360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 1116998268757999680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701855) (lf 6494019607249497178132) (lf 69825498701855) (lf 69825498701855)) (lf 3309873)) (node (node (lf 11476967587) (lf 1117019159478976540) (lf 11476967587) (lf 11476967587)) (node (lf 9371810785588483047582) (lf 1080992560946430042) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870067985174806694) (lf 7453250302382673575962) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 131950724382744)))) (node (node (node (node (lf 1106053) (lf 136348770959388) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 7379562415175108132908) (lf 12148056197) (lf 12148056197)) (node (lf 5033746499) (lf 9150666050922397696102) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 7969759139746015428640) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 125353654517836) (lf 1155085) (lf 1155085)) (node (lf 24741830492172) (lf 1080962874132348980) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027399305) (lf 882806691161735176) (lf 14027399305) (lf 14027399305)) (node (lf 811059) (lf 7969903263730184568880) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 100062001020952) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 864793389076840506) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823360086160) (lf 7305631306099873546252) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3326221)) (node (node (lf 6375612447) (lf 837769590141796380) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 1053952271081799752) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 7305631311597431685142) (lf 7181492323) (lf 7181492323)) (lf 3211601))) (node (node (node (lf 1409359877) (lf 98962086723595) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 1035922479141044268) (lf 12282355879) (lf 12282355879)) (node (lf 15369576645) (lf 5534689829625983565832) (lf 15369576645) (lf 15369576645)) (node (lf 69826572574827) (lf 7674701306558673305632) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647185) (lf 136348502524000) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 8855491096656953032756) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 8781532959386884407304) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 936859785516154954) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465157) (lf 900825483422728216) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740181) (lf 1116994970223067194) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966907031) (lf 7674755338759085572108) (lf 14966907031) (lf 14966907031)) (lf 3326231)) (node (node (lf 14966841503) (lf 105559156588572) (lf 14966841503) (lf 14966841503)) (node (lf 69823350956063) (lf 9150666034429723279432) (lf 69823350956063) (lf 69823350956063)) (node (lf 55531914428452) (lf 882806692101259286) (lf 55531914428452) (lf 55531914428452)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1144014369366392843) (lf 11074183301) (lf 11074183301)) (node (lf 1515685) (lf 8486322028001467220020) (lf 1515685) (lf 1515685)) (node (lf 15503843527) (lf 5903651732698609958920) (lf 15503843527) (lf 15503843527)) (node (lf 140203907735783) (lf 7969786163542802956324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695883) (lf 100059182235672) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 900819987072614454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 6493920523659648335884) (lf 7449862223) (lf 7449862223)) (node (lf 69826908110942) (lf 7969930296323065118788) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 13745439023113) (lf 125351037075480) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 8855337980866691924032) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777865) (lf 6051252713483388846100) (lf 1777865) (lf 1777865)) (lf 3260711)) (node (node (lf 105563922088080) (lf 6443188252) (lf 105563922088080) (lf 105563922088080)) (node (lf 140200686117023) (lf 126450683084890) (lf 140200686117023) (lf 140200686117023)) (node (lf 16577847527) (lf 828750302701420570) (lf 16577847527) (lf 16577847527)) (lf 100064886702104))) (node (node (node (lf 9740205138888510980100) (lf 1116998268757737483) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 900818887560986676) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512069) (lf 6272631650169745866760) (lf 13490512069) (lf 13490512069)) (node (lf 9372022478413690945710) (lf 7969930279830390702118) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288604689) (lf 1035922479140667416) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 1026920777310273590) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 7674521151578461880332) (lf 53331750395977) (lf 53331750395977)) (lf 3227907)) (node (node (lf 102265185853578) (lf 1117018059967332376) (lf 102265185853578) (lf 102265185853578)) (node (lf 106115288719541) (lf 9150620994035402981440) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913288357382577569822) (lf 882806691967041556) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3350935)) (node (node (lf 12013854883) (lf 7379508371979579588652) (lf 12013854883) (lf 12013854883)) (node (lf 4362584112) (lf 1144050653250650202) (lf 4362584112) (lf 4362584112)) (node (lf 16712081639) (lf 936849887898239002) (lf 16712081639) (lf 16712081639)) (lf 139647037456408))))) (node (node (node (node (node (lf 155653) (lf 100064886702108) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 819749696221659180) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 1117021358502264928) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712081637) (lf 7969732118148251156512) (lf 16712081637) (lf 16712081637))) (node (node (lf 13490069641) (lf 109957605818375) (lf 13490069641) (lf 13490069641)) (node (lf 6862972516324592599178) (lf 8855337974269622157364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 7231871349203642138632) (lf 14564270279) (lf 14564270279)) (node (lf 62129789599792) (lf 936849888971980842) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 11879456909) (lf 98961147199512) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 8486529194683838267446) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750363153) (lf 828747003226963980) (lf 53331750363153) (lf 53331750363153)) (lf 3178761)) (node (node (lf 15944730714125) (lf 1117021358502264856) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 109957605851208) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018337) (lf 7453367392674450538516) (lf 53332690018337) (lf 53332690018337)) (lf 3162439))) (node (node (node (lf 1204359) (lf 819749699509993516) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 900814489514475564) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235342531) (lf 5460866824533992112136) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962059) (lf 7969786161343779700768) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000833945388945089052676) (lf 9328918618) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1053941275965521972) (lf 97318390243469) (lf 97318390243469)) (node (lf 50032947060803) (lf 999900281473581064) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 972881985465417790) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 1144014369366392856) (lf 5570224147) (lf 5570224147)) (node (lf 12550856883) (lf 900822186498523194) (lf 12550856883) (lf 12550856883)) (node (lf 1777813) (lf 828755799320117260) (lf 1777813) (lf 1777813)) (lf 3293455)) (node (node (lf 6375596055) (lf 1026920777309929500) (lf 6375596055) (lf 6375596055)) (node (lf 104466155389082) (lf 8634103157169387765832) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789635) (lf 6493992586751244533782) (lf 15369789635) (lf 15369789635)) (lf 3178841))) (node (node (node (lf 4630618117) (lf 837769590141796363) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 1116987273641721900) (lf 12416508069) (lf 12416508069)) (node (lf 56630151028807) (lf 7305577260705321746440) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076833839) (lf 7969876233336327274528) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 1144039658134208523) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 7379535399074901999670) (lf 7449600047) (lf 7449600047)) (node (lf 43985633050636) (lf 7969903241739952013320) (lf 43985633050636) (lf 43985633050636)) (node (lf 16577781943) (lf 7305793463174249873470) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 1144019866924613656) (lf 98966046916740) (lf 98966046916740)) (node (lf 828761849185206420) (lf 8855464078357723643962) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135254830153878) (lf 7674521155976508391444) (lf 135254830153878) (lf 135254830153878)) (lf 3293467)) (node (node (lf 35736342732825) (lf 109956263641116) (lf 35736342732825) (lf 35736342732825)) (node (lf 96111964126363120197550110) (lf 139646433181772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909249589412) (lf 1071957876451164182) (lf 125909249589412) (lf 125909249589412)) (lf 3219847))) (node (node (node (lf 73735) (lf 102263910252602) (lf 73735) (lf 73735)) (node (lf 1515657) (lf 837768493180338228) (lf 1515657) (lf 1515657)) (node (lf 40136939708425) (lf 6051252706886319079432) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994831) (lf 855785095410728998) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695903) (lf 131948911755288) (lf 1695903) (lf 1695903)) (node (lf 62126769446929) (lf 8855337975369133785142) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893198023) (lf 7453151215494289850380) (lf 13893198023) (lf 13893198023)) (lf 140204310388927)) (node (node (lf 18143619751945) (lf 128649974726680) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841255) (lf 1144019866924712000) (lf 105015642841255) (lf 105015642841255)) (node (lf 51683154083866) (lf 7305631310497920057364) (lf 51683154083866) (lf 51683154083866)) (lf 3244331)) (node (node (lf 12886220944) (lf 136347495645212) (lf 12886220944) (lf 12886220944)) (node (lf 140200551866527) (lf 1035953265466703962) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143526599) (lf 7453223280784909303834) (lf 131407143526599) (lf 131407143526599)) (lf 9328869400)))) (node (node (node (node (lf 155659) (lf 9328869404) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 9371765739143089799212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115624272048) (lf 9150621013826612281444) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876169) (lf 7305658338692754096160) (lf 1876169) (lf 1876169))) (node (node (lf 221195) (lf 1026930675532202056) (lf 221195) (lf 221195)) (node (lf 8633913991695749628042) (lf 1026919677798481972) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399365) (lf 7305676339897124077576) (lf 14027399365) (lf 14027399365)) (node (lf 132507191877809) (lf 936849889374634032) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940553) (lf 1053941275965161496) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607889) (lf 9150620988537844842550) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298454544) (lf 7453178237092054122508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293449)) (node (node (lf 17594132414476) (lf 900814488306286620) (lf 17594132414476) (lf 17594132414476)) (node (lf 1531963) (lf 1026930672914874440) (lf 1531963) (lf 1531963)) (node (lf 53332622901280) (lf 7969930269934786052116) (lf 53332622901280) (lf 53332622901280)) (lf 3293511))) (node (node (node (lf 1597579) (lf 94564442800139) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 8633977040986658373676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505150531) (lf 6272523563778688778248) (lf 55530505150531) (lf 55530505150531)) (node (lf 130857656139978) (lf 891813892027105312) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 774698310208405636) (lf 136347495645195) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119165653132) (lf 8634103146174271488052) (lf 95119165653132) (lf 95119165653132)) (node (lf 99740291233317385788735498) (lf 7674701293364533772296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 909834889216999492) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 102261024309272) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 8855337977568157040698) (lf 12550824083) (lf 12550824083)) (node (lf 14967054535) (lf 7969786150348663422988) (lf 14967054535) (lf 14967054535)) (lf 3227925)) (node (node (lf 12819112095) (lf 864793387331960860) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 8634112164368642523208) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 6494019608349008805910) (lf 15504007331) (lf 15504007331)) (lf 3162463))) (node (node (node (lf 9463472261) (lf 100061598367755) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 9150620983040286703660) (lf 12416508041) (lf 12416508041)) (node (lf 12027736546106405347334) (lf 6051207670890045292552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 110621361578709332567638062) (lf 7674755349754201849888) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187979) (lf 1144042956669141003) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 8855274924974350483510) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 8191327221019652587528) (lf 6376005711) (lf 6376005711)) (node (lf 991350) (lf 7969930293024530235454) (lf 991350) (lf 991350))) (node (node (lf 10256632912558071889926) (lf 1026930672914726936) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307680295) (lf 9150639005135377612858) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 6272586620770541846548) (lf 66526963769417) (lf 66526963769417)) (lf 3244321)) (node (node (lf 53330676293661) (lf 1053952271081603100) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405495) (lf 1117018059967332428) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 7674737329858134196246) (lf 61029808136231) (lf 61029808136231)) (lf 109960223064075))) (node (node (node (lf 1122439) (lf 1116994970222805003) (lf 1122439) (lf 1122439)) (node (lf 32438613270563) (lf 7379562419573154644020) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933703852101) (lf 828750301493461000) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773452495) (lf 936849888703545382) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1140957193) (lf 819749693805658136) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 1116992771199696950) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714439) (lf 8781316788803793485836) (lf 16040714439) (lf 16040714439)) (lf 140204243271870)) (node (node (lf 1269787) (lf 126450683084824) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 1116998268757950528) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 6272631656766815633428) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 3422855203) (lf 139646433230876) (lf 3422855203) (lf 3422855203)) (node (lf 9371810785588751548590) (lf 1080990361923141722) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 135805726941351) (lf 828755800259641370) (lf 135805726941351) (lf 135805726941351)) (lf 125351036649483)))) (node (node (node (node (lf 548883) (lf 128652189450268) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 8412553061706957799468) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 9372026978707803340900) (lf 1597507) (lf 1597507)) (node (lf 2040009) (lf 6494019613846566944800) (lf 2040009) (lf 2040009))) (node (node (lf 1269899) (lf 1117002666804314123) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1026919677798596660) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 7674638242969750470664) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 7969876242132420296752) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252833928) (lf 864791188308672536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 9372026953419035902006) (lf 3959857203) (lf 3959857203)) (node (lf 114912791167120) (lf 828750301761896460) (lf 114912791167120) (lf 114912791167120)) (lf 3244301)) (node (node (lf 2214846491) (lf 1035926877187244060) (lf 2214846491) (lf 2214846491)) (node (lf 34088820228122) (lf 1144024264971337800) (lf 34088820228122) (lf 34088820228122)) (node (lf 1859683) (lf 6493974572352735019030) (lf 1859683) (lf 1859683)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 819754091852234763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 1116987273641558060) (lf 11745419427) (lf 11745419427)) (node (lf 11953940561512800755716) (lf 7305541231908302716936) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1071985919098699946) (lf 999900283084193824) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 139275) (lf 126452897726560) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 8855473082258443518004) (lf 3288719399) (lf 3288719399)) (node (lf 128656485138570) (lf 7674728314962298044424) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986798647) (lf 936857586492899398) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1080966172666970136) (lf 1220629) (lf 1220629)) (node (lf 3557179412) (lf 1116994970222952506) (lf 3557179412) (lf 3557179412)) (node (lf 14564253847) (lf 909828289194442764) (lf 14564253847) (lf 14564253847)) (lf 3227927)) (node (node (lf 14966579355) (lf 1116994970222805020) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211759) (lf 8855491107652069310536) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 7305703369191469744150) (lf 1876069) (lf 1876069)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 1035927979182309430) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 7379517383576880857140) (lf 11879620745) (lf 11879620745)) (node (lf 15503794375) (lf 7305586267904576503816) (lf 15503794375) (lf 15503794375)) (node (lf 140203907735787) (lf 828753601907441700) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695889) (lf 1144050653854679160) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 864791190456238134) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 6051198665889813790732) (lf 7449731147) (lf 7449731147)) (node (lf 136905708208312) (lf 7674737355146901635140) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12282224791) (lf 1117002666804314136) (lf 12282224791) (lf 12282224791)) (node (lf 531458844581576742) (lf 8412616123096857378880) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1549291054346862616) (lf 7231817312605183361044) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3162407)) (node (node (lf 87046200935750735069642768) (lf 125351037075484) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691372703) (lf 1117024657037197388) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911075) (lf 6051252716781923729434) (lf 16040911075) (lf 16040911075)) (lf 94560952975371))) (node (node (node (lf 1122313) (lf 105559156588555) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8633941016587685855284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 396360752573235268) (lf 7674566185375712411656) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 8855513644349823500462) (lf 8781505954281794551846) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731785) (lf 94564040146968) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 1053942375477100598) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412361) (lf 6493929530858903093260) (lf 53331750412361) (lf 53331750412361)) (lf 3162371)) (node (node (lf 85232590831888008332066826) (lf 139646433230872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 1144019866924875840) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 828755799856988180) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244351)) (node (node (lf 12013838499) (lf 1117021358502264860) (lf 12013838499) (lf 12013838499)) (node (lf 9371806279240076607646) (lf 1117021358502264922) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16175128805) (lf 7674611231267590848538) (lf 16175128805) (lf 16175128805)) (lf 136348502523928)))) (node (node (node (node (lf 1138821) (lf 139646432673803) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 864785692495446060) (lf 15369412773) (lf 15369412773)) (node (lf 13356277955) (lf 9372063008604333998182) (lf 13356277955) (lf 13356277955)) (node (lf 60480320979018) (lf 828759099197227040) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 24740957921293) (lf 128652189450316) (lf 24740957921293) (lf 24740957921293)) (node (lf 26391299260428) (lf 1116991671688183860) (lf 26391299260428) (lf 26391299260428)) (node (lf 14564270217) (lf 891813890416492552) (lf 14564270217) (lf 14564270217)) (node (lf 679987) (lf 7969930285327948841008) (lf 679987) (lf 679987))) (node (node (lf 3422724115) (lf 1026920777309929496) (lf 3422724115) (lf 3422724115)) (node (lf 12282405043) (lf 864793389479493690) (lf 12282405043) (lf 12282405043)) (node (lf 131955422724240) (lf 7674566187574735667212) (lf 131955422724240) (lf 131955422724240)) (lf 3162383)) (node (node (lf 2080595991) (lf 864791188308672540) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 1080973869248675912) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181459523) (lf 7674566193072293806102) (lf 7181459523) (lf 7181459523)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 1080962874132037643) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 1080958476085837868) (lf 15503581351) (lf 15503581351)) (node (lf 13490495621) (lf 5682263782215928414216) (lf 13490495621) (lf 13490495621)) (node (lf 69826572574823) (lf 7969849211738563002400) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253963) (lf 136347495694347) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 9150639001836842729524) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 7674737322161552801800) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783975) (lf 972891881070067792) (lf 17114783975) (lf 17114783975))) (node (node (lf 83417800140907063963435012) (lf 105559156588568) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 1026922976333529146) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577716375) (lf 5903633724897170210836) (lf 16577716375) (lf 16577716375)) (lf 3162395)) (node (node (lf 8191210140627843104918) (lf 1026926274868150300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148527) (lf 9372026963314640552008) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778552356) (lf 891813891356016662) (lf 6778552356) (lf 6778552356)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 1144014370239397942) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 8633895980591412068404) (lf 1351817) (lf 1351817)) (node (lf 8486430125394151096454) (lf 828747002958528520) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058031) (lf 936849888569327652) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302663) (lf 105557411463192) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 900819987475267638) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 828743704692031500) (lf 14027448523) (lf 14027448523)) (node (lf 69826908110910) (lf 7969930297422576746566) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 48929945346069) (lf 126450682920984) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 9150485886046581620800) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040025) (lf 6272613642368306118676) (lf 2040025) (lf 2040025)) (lf 3309863)) (node (node (lf 10805821584) (lf 125351037190172) (lf 10805821584) (lf 10805821584)) (node (lf 105015911309487) (lf 128649974775898) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911047) (lf 7010483408616565243930) (lf 16040911047) (lf 16040911047)) (lf 102263909990424))) (node (node (node (lf 9740205143286557491204) (lf 1116998270033264704) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102815948431523) (lf 900818887963639860) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 6493992579054663139336) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 828759099868315690) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 1080958476085461016) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 1035927976699232310) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418185) (lf 5903651734897633214476) (lf 62127843418185) (lf 62127843418185)) (lf 3252619)) (node (node (lf 102264984453258) (lf 1144039658134208536) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416639157) (lf 9150639008433912496192) (lf 12416639157) (lf 12416639157)) (node (lf 17114587343) (lf 891813891221798932) (lf 17114587343) (lf 17114587343)) (lf 3178821)) (node (node (lf 15235080355) (lf 9150395803058917769260) (lf 15235080355) (lf 15235080355)) (node (lf 4362584096) (lf 1035953265466703968) (lf 4362584096) (lf 4362584096)) (node (lf 16175128777) (lf 972878684917268506) (lf 16175128777) (lf 16175128777)) (lf 139647305891864))))) (node (node (node (node (node (lf 286725) (lf 102263909990428) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 819749696624312364) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691323553) (lf 1117024657037197408) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175112393) (lf 6494001599448057430048) (lf 16175112393) (lf 16175112393))) (node (node (lf 900799099506311300) (lf 109960223260744) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 9150485879449511854132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 7305658325498614562824) (lf 119310502125705) (lf 119310502125705)) (node (lf 7583957040) (lf 972878685991010346) (lf 7583957040) (lf 7583957040))) (node (node (lf 14026940557) (lf 98962489376792) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 8855464076158700388406) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 7010456379322219577356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211529)) (node (node (lf 18143888187405) (lf 1144042956669141016) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 1117002666804346952) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 7674728321559367811092) (lf 53332689952801) (lf 53332689952801)) (lf 3211591))) (node (node (node (lf 1335431) (lf 837764098019508268) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 900814489917128748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235375299) (lf 5682227753418909384712) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 8781442900588476366880) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000834017446539126980612) (lf 125353654517850) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1080962874132398132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829979623499) (lf 1071957875511640072) (lf 58829979623499) (lf 58829979623499)) (node (lf 16510632114) (lf 999903583229689918) (lf 16510632114) (lf 16510632114))) (node (node (lf 10134659219) (lf 864793387331960856) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8412616119798322495546) (lf 12282388643) (lf 12282388643)) (node (lf 14564237461) (lf 7453250294686092181516) (lf 14564237461) (lf 14564237461)) (lf 3326223)) (node (node (lf 6375858207) (lf 1035927976698888220) (lf 6375858207) (lf 6375858207)) (node (lf 102816283967642) (lf 8855464086054305038408) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 7969732112650693017622) (lf 15369789603) (lf 15369789603)) (lf 3227993))) (node (node (node (lf 2483200005) (lf 837769595577647158) (lf 2483200005) (lf 2483200005)) (node (lf 1368229) (lf 1144008871808598060) (lf 1368229) (lf 1368229)) (node (lf 12027628456416746422278) (lf 7674512142180183867400) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438291535) (lf 8781532972581023940640) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 1117019159478976519) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 837769592289312822) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 7969930263337716285448) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 7674728344649111994430) (lf 2023607) (lf 2023607))) (node (node (lf 30238650343447) (lf 109956263641112) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517749035156) (lf 9150611983537613340730) (lf 99517749035156) (lf 99517749035156)) (node (lf 135254427353238) (lf 7969669061156398088212) (lf 135254427353238) (lf 135254427353238)) (lf 3326235)) (node (node (lf 53328528777241) (lf 109957605818396) (lf 53328528777241) (lf 53328528777241)) (node (lf 96114251527134608856825886) (lf 125351037239372) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892455) (lf 7305793441184017317910) (lf 1892455) (lf 1892455)) (lf 9059893259))) (node (node (node (lf 188423) (lf 102263910301754) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 8486340042399976734772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852103) (lf 6125039683181291503624) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411994799) (lf 882806693175001126) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695919) (lf 136347495137304) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 9150485880549023481910) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 7674512144379207122956) (lf 14966972619) (lf 14966972619)) (lf 140204310257855)) (node (node (lf 48930482233365) (lf 136347495645208) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841239) (lf 105559559454784) (lf 105015642841239) (lf 105015642841239)) (node (lf 51683154018330) (lf 7453205263087864905748) (lf 51683154018330) (lf 51683154018330)) (lf 3260715)) (node (node (lf 1335331) (lf 125351037239324) (lf 1335331) (lf 1335331)) (node (lf 140200551833775) (lf 1053967664244621402) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143526567) (lf 6272640667264605274138) (lf 131407143526567) (lf 131407143526567)) (lf 9060483096)))) (node (node (node (node (lf 286731) (lf 6442680331) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 7084387488397454164012) (lf 11611185315) (lf 11611185315)) (node (lf 106115624272032) (lf 9150639028225121796196) (lf 106115624272032) (lf 106115624272032)) (node (lf 16712081609) (lf 7453232291282698944544) (lf 16712081609) (lf 16712081609))) (node (node (lf 352267) (lf 1053952273296474184) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1053941275965358132) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 828759097586614280) (lf 114912455598217) (lf 114912455598217)) (node (lf 16174948529) (lf 972878686393663536) (lf 16174948529) (lf 16174948529))) (node (node (lf 11879587985) (lf 1080962874132037656) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497320592) (lf 9371981917422762115126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178595529) (lf 7674539165976971395084) (lf 132505178595529) (lf 132505178595529)) (lf 3326217)) (node (node (lf 15944663597068) (lf 94564040146972) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638576050203) (lf 1035937872303833160) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332622835744) (lf 7453178242589612261398) (lf 53332622835744) (lf 53332622835744)) (lf 3342663))) (node (node (node (lf 1335443) (lf 94567328907308) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8855337969871575646252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55530505183301) (lf 6493884492663606050824) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857656139946) (lf 909828290536620064) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 79174300680324) (lf 136348770959450) (lf 79174300680324) (lf 79174300680324)) (node (lf 96768634421388) (lf 8855464075059188760628) (lf 96768634421388) (lf 96768634421388)) (node (lf 129206509461699) (lf 8781505937789120135176) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147447) (lf 936856486981271620) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1026922976333217816) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 9150485882748046737466) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577716441) (lf 855785093665898508) (lf 16577716441) (lf 16577716441)) (lf 3277077)) (node (node (lf 14966595743) (lf 900822184887795740) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244527) (lf 8855473093253559795784) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 828755799991205910) (lf 15772442819) (lf 15772442819)) (lf 3211615))) (node (node (node (lf 10000343173) (lf 100064886997046) (lf 10000343173) (lf 10000343173)) (node (lf 1515687) (lf 9150638997438796218412) (lf 1515687) (lf 1515687)) (node (lf 12027736546106338197510) (lf 6272568599774962565128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361578709332299202606) (lf 7969903254934091546656) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187975) (lf 1117024658043895920) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 9150422830154240180278) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 5534689831825006821388) (lf 7449747535) (lf 7449747535)) (node (lf 8121139288) (lf 8191291221909447508030) (lf 8121139288) (lf 8121139288))) (node (node (lf 10256632915856673923078) (lf 1035937872303685656) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638307581975) (lf 9150666026733141884986) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 6493947549655459119124) (lf 53332287234073) (lf 53332287234073)) (lf 3277089)) (node (node (lf 35736342700049) (lf 1080973869248479260) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691405471) (lf 1144039658134208588) (lf 106115691405471) (lf 106115691405471)) (node (lf 65427854647335) (lf 7969885235038023893014) (lf 65427854647335) (lf 65427854647335)) (lf 9060483083))) (node (node (node (lf 1237127) (lf 1116994971498381370) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 864790090541957172) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120437257) (lf 7231844327605877866504) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 972878685722574886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214731789) (lf 837764092583575576) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 100062001315894) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 5682272791614206427148) (lf 16040845519) (lf 16040845519)) (lf 140204243140798)) (node (node (lf 50031738724379) (lf 128649974775832) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 1144019866924826688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 6493992585651732906004) (lf 69825498701915) (lf 69825498701915)) (lf 3244337)) (node (node (lf 2886000675) (lf 1117018059967332380) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588751548574) (lf 1117019159478976602) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 131407143297191) (lf 7231889373497756303386) (lf 131407143297191) (lf 131407143297191)) (lf 126450682494987)))) (node (node (node (node (lf 548899) (lf 131948911755275) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 9150422824656682041388) (lf 11611185285) (lf 11611185285)) (node (lf 4765294659) (lf 9372063007504822370404) (lf 4765294659) (lf 4765294659)) (node (lf 1117024664420122824) (lf 828755800662294560) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1400971) (lf 1117002668079775816) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 1035926877187555380) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 7969786148149640167432) (lf 14564335817) (lf 14564335817)) (node (lf 974899) (lf 8191237171017337569328) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 900819985864507416) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 9372062982216054931510) (lf 3557187619) (lf 3557187619)) (node (lf 1080978823360086160) (lf 7010483400919983849484) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3260685)) (node (node (lf 2214846487) (lf 1053941275965161500) (lf 2214846487) (lf 2214846487)) (node (lf 32438948806682) (lf 1026930672914923592) (lf 32438948806682) (lf 32438948806682)) (node (lf 6913040483) (lf 828750302432985110) (lf 6913040483) (lf 6913040483)) (lf 3342667))) (node (node (node (lf 1089541) (lf 837768496066019380) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 94564443177004) (lf 12282290339) (lf 12282290339)) (node (lf 13490495683) (lf 7453115184498247565320) (lf 13490495683) (lf 13490495683)) (node (lf 1957999) (lf 1071957877122252832) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 126450683084811) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 9150620987438333214772) (lf 4228259887) (lf 4228259887)) (node (lf 1053955576127045770) (lf 7969876220142187741192) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114800375) (lf 972886383511928902) (lf 17114800375) (lf 17114800375))) (node (node (lf 29139004465171) (lf 1116994970222805016) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140413874196) (lf 1026922976333479994) (lf 29140413874196) (lf 29140413874196)) (node (lf 16577667223) (lf 936849886958714892) (lf 16577667223) (lf 16577667223)) (lf 3277079)) (node (node (lf 12819095703) (lf 1144016568389681180) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956087) (lf 9150639012831959007304) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778798148) (lf 7453277321781414592534) (lf 6778798148) (lf 6778798148)) (lf 3162479))) (node (node (node (lf 11074117765) (lf 1080963973643681803) (lf 11074117765) (lf 11074117765)) (node (lf 1450149) (lf 819754093328646196) (lf 1450149) (lf 1450149)) (node (lf 13893165251) (lf 7674521149379438624776) (lf 13893165251) (lf 13893165251)) (node (lf 132507192090831) (lf 828755800930730020) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302667) (lf 1144050653250650123) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 8412580088802280210486) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 6124985642184786214924) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 7969885260326791331908) (lf 2089087) (lf 2089087))) (node (node (lf 819742003734659206) (lf 1144024264971190296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531458844581576726) (lf 8486403099391829803072) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1549304248486395928) (lf 7305604288900155785236) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3211559)) (node (node (lf 87046201075363972919820304) (lf 126450682920988) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117047) (lf 1144050653250650188) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007367) (lf 6272613645666841002010) (lf 15504007367) (lf 15504007367)) (lf 94567328481304))) (node (node (node (lf 9739988966106397196292) (lf 105559559241739) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 9150449850652492824628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614661) (lf 7969714090555602108424) (lf 114912455614661) (lf 114912455614661)) (node (lf 9372026984762365821102) (lf 7674728331454972461094) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288473609) (lf 94564442800152) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 1080963973643976758) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434569) (lf 7231799293808627335180) (lf 62127843434569) (lf 62127843434569)) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 1053967664244621336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 9150611986836148224064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424664121374) (lf 828759098391920660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277119)) (node (node (lf 15235063971) (lf 1117024657037197340) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 1117024657037197402) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 7231916395095520575514) (lf 16711999717) (lf 16711999717)) (lf 136347495104523)))) (node (node (node (node (lf 1204357) (lf 810742494416699403) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 8412580083304722071596) (lf 15369281669) (lf 15369281669)) (node (lf 13624713411) (lf 9150666053121420951658) (lf 13624713411) (lf 13624713411)) (node (lf 60480320978986) (lf 7231916398394055458848) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 42333143932933) (lf 136348502523980) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292645) (lf 1144013269855060020) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 909828288926007304) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 64877763379250) (lf 891817192172601406) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 5570207763) (lf 1035927976698888216) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 8412580091001303466042) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 7969732107153134878732) (lf 6107586627) (lf 6107586627)) (lf 3211535)) (node (node (lf 4228112411) (lf 900819985864507420) (lf 4228112411) (lf 4228112411)) (node (lf 102816351084699) (lf 1117002666804510792) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181459491) (lf 7969714098252183502870) (lf 7181459491) (lf 7181459491)) (lf 3260753))) (node (node (node (lf 4630585349) (lf 1116991671687872523) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 1116987273641672748) (lf 15503646887) (lf 15503646887)) (node (lf 15369543813) (lf 5903624711100845686792) (lf 15369543813) (lf 15369543813)) (node (lf 62129856897071) (lf 8191210140623480274976) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385035) (lf 139647037456480) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 9371999930721760002100) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 7969885227341442498568) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089207) (lf 999913478834339920) (lf 2089207) (lf 2089207))) (node (node (lf 10182728842672787832836) (lf 105559559241752) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716973625493) (lf 1035930175722487866) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577519767) (lf 828744804740546580) (lf 16577519767) (lf 16577519767)) (lf 3195163)) (node (node (lf 1318945) (lf 1035933474257109020) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 9372062992111659581512) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789637) (lf 936849887629803542) (lf 15369789637) (lf 15369789637)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 864793387331960843) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 9150404814656219037748) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 7231817306008113594376) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 8781505953182282924068) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433735) (lf 109955994845208) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 8412616117599299239990) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448519) (lf 7010429357724455305228) (lf 14027448519) (lf 14027448519)) (node (lf 69826907979838) (lf 8191327255104513048646) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 18143619768329) (lf 131948912148504) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 9371846814931498893376) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 828750302298767380) (lf 52232909840411) (lf 52232909840411)) (lf 3326247)) (node (node (lf 12886220958) (lf 126450683035676) (lf 12886220958) (lf 12886220958)) (node (lf 105015911309471) (lf 131948912312410) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 7231844337501482516506) (lf 16040911015) (lf 16040911015)) (lf 105557411430407))) (node (node (node (lf 9740205143287027277830) (lf 1144019866924613643) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129204227498147) (lf 8412616116499787612212) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013063) (lf 7674584199774221926408) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856716849) (lf 7969786166841337839658) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 1116987273641295896) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 1053942375477149750) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 6051225687487578062860) (lf 62128917192781) (lf 62128917192781)) (lf 3260675)) (node (node (lf 837756402512576650) (lf 1080990361923141656) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953526455) (lf 9150666030031676768320) (lf 12953526455) (lf 12953526455)) (node (lf 17114587295) (lf 936849887495585812) (lf 17114587295) (lf 17114587295)) (lf 3195205)) (node (node (lf 12013887651) (lf 6863008545114027376684) (lf 12013887651) (lf 12013887651)) (node (lf 35738289045536) (lf 1117018059967332448) (lf 35738289045536) (lf 35738289045536)) (node (lf 1974503) (lf 7453376403172240179226) (lf 1974503) (lf 1974503)) (lf 94560953008139))))))
set_option maxRecDepth 524288 in
private def p36250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c13b47678caa1bc23a1c7670e851de63d987788eb30b04034819f200e3dc43ac87c10ee91e5e3bd8796a0b31c4439ec7c30e79415e04580f1052e010c0515055812a06d4822505380e206ac1b18156a0a306ac074504f88aa151a7e9cfd304ed3bae04b8eea9de3014c7784f6b85a619ea065c0cb0cfe3daa826c5610d3d412e27585f2845f01a41174fbb80da3eea391c72301954126034834f1f49411e08984df01d14116089904389c203a24d6c703014d266e4cd83b71359410617a80e885ef0bdc074472f8f761cba81fc469207b19fc284503b87f2074a81cc41b1f2940de17e80e8a06b023c37e50338f0a1c12818c73f0f0d3fbe7f781d89f4b3e94065502f85763dc2816c11320551e4e3e28792a057025c16380e889670264259471d80ca032c38e87c30e0a01ec0038f74a0530c140744789821e0772390c0cb0e3a1c843e187c10e0a1e2403c8009088d4086065871d0e421f0c3e087050f12408422344b7813212da813c071059203a2812c46f0a0d01fe03f90239f9e076280ec19f011a4072810c00900f5407e1a7875ca03b04841a786fca03700e405350178992019420d9016a033019480bc469089140563cc85088e4f1c9c06550138db215ea808c6d90795403e065871d0f861c1403d500d80ca057c0a54eff8b0e3bfa805c7090f39402638e80ca9ed73dac1764f759eea08ba7ffc0651ffd401e1c783c4a00b1c243b7500381ea4006032807e9fff00f403b4ffd82be03d415a875c9ff701947d04fb787f20bb27c1c5870a191d760328fb70f661d741168013000e3e0a7dbc0650e1a1ce47db4fa59f4a08c23bbc7bb0eed3e2e0658f8b03b13e4600c80cb1f221be23b4c7b30ed13e5e04b8f968f031f043c04ff9824e3f623c7c77b0f1d1c0e38180ca8e3f1c7c0654eff8196143477f871c9fef019407680a300f23fd6384871484e70e3c1394ff385960fc27f8c08f04e53fbe7d6874c8ecf1eec3b34fed8f461dec38d4fc78ed21ecc38c42a5812604141528fc68e031c043d147258e4a032a7f5c31506693fa612d82ae9fcf0dfc2064fe584c20dc27f1c24306e13f860d983f49fbf0c6c1e083928e571cac3e287069fbb138c0744fdb89de16027b2c0d101ae3d927ecc06f036e0d840ab4fd78212076a7eac31506653f4e0658f910ec51d863e187609fa31f043ac4fcf8e9a1c263e087089f9301a47e446fd80ce1bf239ac0e507e91bf606587210dfa1cd40a84fcd8ec63ec41744fcb809e3c727e4c03b00ed1c4e3e287129edb3db41744fc780ae02b27dec08f00d207bc7de82751f8b1d5c7d4c7c50ec53e967d487588eab01a47de47038e3a1f0c388470181961c0c39346f78eaa1d7437b87010e0a1e347d24fc38e42032a7d2cfa500f53f063e087889f7f1d743d9878c9f7b07bc1174fbb8936021a7dcc41b089d3ede03b800502913ed605182e71f671c4c7d8c7c50ed93ebe04c84dd01d13eae7d580ca9f4f3e9c0654fad8f821cd27d5c7351f531f043904fa78e463c640a447738e021dca7d2c00908911cc63e187309f13019c7c44fa380ce00f407a815f1f4301dc7b4c0cb1ed21c127cfc7bb0e853e7623b84409eff3dfc3aa4f9b833a05227ccc7c30ea91cfe3e2873e9f2f07cc14647858f861e127cac0cb0e421bf43c484469f27032c39f8f918f8a1c7a7c7c40707e13e363a481d49f173da43a4417b812a05ea7c4c1211f0f032c39086fd0e6a052a7c2c12702ad1cde39b87bb0eb53e0e0a480771f031cc47bfc7c30e093df60e9813d0e963dee3e2872a9ee7025c7b94f0d81323c327bcc7010eb93dde2cc861c9eeb1d7406587010e493dce168828882ff02540bf4f7183de08b20bfc12d02fd3dbe1738f6d81963dae3b58f698f861c727b3c25708253d9602a80ac9ec703447b0c0d307e93d7e35586dc9ebb1ac436e4f5b843a3caa7acc09502fd0fbe35586cc87db0fbc07183ec9eaf196c37641fd8aba1b520fdc1fb03fa1a9a7aac1c70b193d4e35686ca9ea305bc0c54f4f85ba0fea7a6c31d06853d2e0fb80349e931acc36f4f4783a20ff27a2c1cd07f93d0e1c486d49e831adc3764f3f8222104a79ec3a3074a0cac143430d9e761a9a17cc30d05f203a279dc02f006216ca79cc20105a60a1a290c2d10509073e17281cf08011476290843100321df43e186f48a27144c06a851c86ab1acc1db83549e6f0e8c1d3809703e60b441434f3587a20e8a799c53b02653cc60ef81dd035a1032797c33d0256051277dc4231df53cb604c84e5084612da795c38506813ca609381449e4f175c3534f2585d23c8e3aa87c30ed53c8606a80e503b93c4678885469e3f01cc361845c9e3b01b408480869e371e2c78cc7bb0e6d3c5e22e8f158bae17843534f13863e0d02788c1af0d7e1602787c0db01c200d20fbc1f503ee1a9a786c4e7096d3c2e27780e89e131a842a24f0782123c160d581dc8f5b04240368493010d07963e187ac83bf079406881de9e071adc36a4f018a0e1e1477fc7c30f313bf616686789df7026427284b09df306bc0ee4eef8132107c7774ef789be01cc23b841d08b93bd627085809de701b426f848308b93bc6036810d091e021a777c4dd09611b3e35785510d9d3bb625385629dd70b4c1444ee983f20a12773c2e30d0d3b9618d83ad07213b8e0fc82cf04813b8627e85031791) (ReplayFast.packedGroup 6 0x465e02f8034a32b16ac36286a68ec70acc17387631fe1464e15981eb052209d27d9cfb305d145fe272917e9a93351c6a4852d1a853eae0cb8fab029d46460d9839d05a20faa8c7c39d0a41463630f83ab04d20e828c5c3cd23130c941d051878b2e16e28c2c2fb0825460e10a8340916f04a47ac48138c761b723f7c8b71026023404587ef0319460616883f28fdf071c3f7517f884611728bec313066545ee35285c4a2f315bc2c65177863e0e9a8a9c08b011e454a8bac31f068d45ce3638548a2e31b1c1b9516f887614aa8b6c21d069145ae18983b706ad45a618e8344a2cf0a041d346218c7618828b2c5a30c59458e2b78566a2c31aac365515f8612104a8aec2d107e1456e0e88592a2b31a4c2db51578b4e169401a502985e640a28aac66101d1454e1718298a2a31afc377514f850218ba8a6c2810741452e1818690a2930c541cb514783e60a1a8a2c091011e44ea8a1c2fb0819450627f84c2a27f0234045913d839a063289dc5990c453f86168839d1fc144e635f86f2a26f01a43c68fc11ef23f0c007822ea26b024426a87b6a267024c08180e8a2630164057512f871e0f2a896c449225740cc03d5129835e0444821512780ce3ee478d8150a24b061c05151238b5218b2890d03300f1447e02680aea23b04b482d417f836205fa88dc6bf0dd94466098831f1eb1445e0d88156a22b068c1a78148a22704a4888c1a91eb1443e0798045097e029a7e6c29103d63f32886c1ab080e078a82fc5b120bd442e2f285eb0d4d44262d986a6a20f043c882c055015d440e21286a6a2031e3c2234fd3811e0af41c78fd29eff3dfc11750ff869e04648178737029143f626f845ca1f7197c37550f983d23ffc7bf822ca1ef0c741a050f5890e021a879c47b08b943c626687b6a1df01bc0db80e8a1db01e4875cff5014943a60dc8156a1cf100c1f550e58cfa192a7c6c7311f19438e32a8630a1370aec0f7808f00d23f0c3928fd10ed2426a828c06f20a143862cb85baa1bf03b401c8076a1bb0afc7e150db81ce145286cc1bb07d5435e1c7819f02e543561f990d3864a0e9a868c2cb03764112867c1bb1e1543362d48632a197162428350c9882e111a832c1b700de4192863c5c708b942fe27790bea18b0db41b386a69e170b6478550c38b4618ca860c72d0e293f3e7e781d4a17f1ba485150a7a14e04f285ec4bf014942ee3989084a17316240ea50b782963c6400c50b589be1452859c315072142c608380aea15f00cc22050ad88e64002855c31b072542a60048446a14f1cc439450a58f6e3e3280ac7b72029428e16c8678a1431ec4326509f851e02b284ec1ef1f321d8484dc22d04ee0d2c84cc38d07d5411e8239000a12f0e340b9509583ee089a849c70900f54246276841d08b9419e07b847320cd423e0d6908d880a078a845c4170891422635f86eaa10f06dc7c25085833a04840a54fcd85663f3413a50838f32141a840cf19029541fe37482d907e541f6017812f0686089a83dc3ab07f941e61c683f707d541de3848076a0eb041c056507380ee41c638287310f8941be7d6814aa0db04440ee506b9f0201da210c4210d4d41a60d087b6a0cf19fc2678508a08f1c14398814a9f4b03c402182971f4940fe0888514a04b13f4260501d9f5a054280dc75b1e3205421bbc15f1f350dbe1b786a306ed40667df84489f6b04840a8407f80ca01fa7d2c08b1f6926b604589ac9eeb01a47ba451f80d23e9228ec51f0a393c5e0398f16a02703fc81f46f780d61bda7d1c1971f4509ce0478272a01b03e48124f83899a3e0a7dbc2b71f6d402626d90129ffb0b0480e4fb989a63ee27fbc08b1fed3ef603990468f8b065c80647c3832e3ff23e0c4cb20311efe045901a8f7b0aec7de407b80ca01ea03bc06500ed01f6032807c80f3019403c4173811a05ca116c0690459029e04580a684eb023c13a4175811a05d20bbc08d02ed112e035844a889301ac22440a38116028a255c0910955111e0358446889f01ac227444d80d61132119c069046508c6034823082a3019c0a8414b80ce052a0a6c0670299053e033814e8293019c0a444a9812212a2052c08b014902a604580a88f7713fc2604277811e09da256c09109591bee3e086fa8f4f1f043d3472d8f821cb23dbc7c320111bd63e186f48f6b1f0c3db47918f861e423bdc77b0f7d1ece3bd87b48f571dec3d547a38ef61e8a3c1c77b0f051ec63d987bc8ea71ecc3a947a98f761ec23bfc7bb0f511d3e3dd874e8df31f1437c47518f8a1dfa37fc7c50ea1006637f80188df71bec00c46f98df2006237ac6f500310f161c7819f057a0f12817c069205d3e6e09080671f3541860ca906083fb1ae40fe4f39812e3ce2290c0970a413cbe02d8f2e8963026425840b3812602ca25ac099096909060388240851b025c1464285812e0a12143c097050d0a2604b82889dd3025c774428b812e0a2a22ec07308b9055e0378156810f01b404340af812602ba056c093015902c604980b082f302540bc417d812a05f23d6c0530f593b8e0388ee2a0cb0b647ee506383563e160378f84a0c3023408d818102e501fe2c4847300fd417e2d78034a0bb0e2c12d83468ae315c436d4fc981ee3f2282dc06f0356055a7d8c2b701f60fe417347639f621d8a3a1c08d0e85401e344851a9ee33eb43ba474382ee)) (q (ReplayFast.packedGroup 6 0x1042912cdbd193a057c7164e47a2f60d02705ce471c161734720522381c2033c80352218e161e2c2348447001201e290fcf81029d487615a9136a4370ad47ba46f78dee08ba82cc32507453dfe07981a1030a157c85e90591efd486620b8463088d485e0f49215858608ba909c5072127424c3ce5211809a0404043520f9e1e1172906c4ed08b9482e2d48634a09f035406986e90cf5404620f84b09eff046c0c281748e8b1b043764273857203c47e14173871e0a4c1398173000a004c7bf42738e8a3e7c3b4871704e6001c0514fc78abe05da7dac1a7058a40427bfc2b31f8d3d5e0ce8fb49d73019c0d287249d07109c3534e5d857608ca70dc6d70dd232b41fc83c69bb3068c0a84db19b261a9a6d7c1c507f9364e27486251abb109c25b4d51814206426a7c65b1a9b1af43754d258d8e1a9a689c6bb07061b52683c69b066d34062cc85b699fb1b041eb86ee99f710bc2db4cf78b721a4c3664cef8d2e1b32634c1ad2345227644e86990c39313e2cb85b69163028426248a98d8e1502453c32302820d1a44ec56f0ac5226e31c859b0c3922061db83fc90d701640594855881a0b7434148519d66329c2328eb8909f320c73384651cd1211e7308e6b0c3639ca417c82f011120de049809704460ab2417c093012e0bec10a82a68faf08541a4408981121f5c43791fb108d209e7bf807a904b15b42c747d78112072c308882710d6219c06d80cd0c2a218428d85030126025c69b8e8505260a5474682571cb9022604487d7039622bc419881b1142024c04a80a102de3412410c6bd1ead201618d83c123d9200614b8d248b1713ec2c547d7839607f2252c4fd0d010efe1df8cfb097233da1dfc4bb097a372a1dec5030d01022604491fb10a1022640281cb0112213c0b780d7019a025440087da81131b3c18d8089077a0e4a044c6cf01120ef60b787e4813b165c2e840898d9e1f9490181cb0fae027404483c107561b3c3fe87d706360e5c90180d9012600ac04a86bf0dda1bbc331856d048215946808699052a16e204ec0890d9e1fc418d826f0b3247b41cb861f075605bc31b911b1161022604c80930112025c04a86cf013a129486188a702de226c0508d04813b0c6c13791ed1bda36bc6928e83077e0ef404e81831f121324269858e894b024c04a88a9094a3412401cd5f1aa2060c66e47d78fae2092400c1dd038e376a3ebc82f0d9e1f5a0e5c1cb100647f4412838510421f5c18d87e31001205618987e290230c4c19a41cb8396200e4018846900f1b0c8274803870a1f7441b8313100e1f8e09c83348fb3193c3d887248397035c06681dd03951296050889c83970e149018099012e072c40184a504de205486188110fa708247ea44a590063fac3e980cd003a025c2528d9302b60574634826d1c3512960ac816502ce313c6d8826d8ab6021a0e5c3891a9a0e140e5426b9ab6060c66a41cb805200740a2888104da09ac13792030132025c0e588a90c6616a4251c8550d99072e014801d028a220404c8093011202546838d131a1a33bc67e919d00ce065c0ac87eb0fc61f640e5813b0fca128c2528f909a270a4c14a81871bb2094c6ea4d07812602546688293052a353c1298d4a9a0333bc680834f1a0d215635786ad10a9220604b88811a26060c0c28d5c9a272204049809719b2060468948a991522052904c4a70c3935364378d4d103605bc4574d4d9a9a206a903c2051fa948160498097055548060498097055935369009205012600a400e8097012a0e143fc8145108204e46688d4b052a3532902c0930052007404b809504a60e143fc8145108204e46688d4f05263532900c8330126025c90088330126025c12982aaa407035c0148156a4030bec15345d58baa1a9a6ebc26f072d22060498097012a340c6eb81871a9921761378dd69097220442e83b3109522061d683c1110122c645883c1109d47fe2d086a6a3fb025c0498ddc900b20148fdc6af0d9947be049809706060aaa454c16f1151377617d82aa9ac316642dc4d53842a0ab268bcd171aa50d5e35783569a2f47bc6b081851a2d354e6a98ddca3f30c6c0b78392a3ef00e403c8ff50f7d47d618d8334a3e70eb41fe4d0f830e060468751f18caa1a426a9cd53030e341a8f7c1810306337a2b0c5610b2a1a7a432c56f10c947b61378390a3d707fc10086a6a3d31a9c10083a6a3cf023c1598724a3cb044c28c46f580d207a437a50f3883a43ca8f1c4d50836173422751e18b9a11328efc09109a61eda8eec1e90415476e0b1814ea3b3160c2bc51d7820a0a8405651d583660e747ac51d38c320a1a8e8c10f239f06b407451cd821e06bc0744eb19d6211bc75e51cb9afe11bc6bd51c9858e0a7c8e3c1f3050947160288086a387308c52991bd170147062288034a37301bc8dc51bf897612e467051bd85c60fea890d121088d46ee6748163199d46e60398542a36f13b437551b58222040c67351b38a5a109437585e508b93f3630d8fcca36300e425d80a4a35f157c2544fc78526028c7e38ff0a35b17bc12051ab821e078a8d4c40503bd41de83b8714a34f3fd40514c7f84b631fa8d2c049027d468e04b82d101d146863178f2ca33f11c43958078873704c41cd8f58a33b04640908cd08e571cac09f4f8780ce3e1a8cdc29303de3fc28ccc119030a0674837874102e5) (q (ReplayFast.packedGroup 6 0xec039807100de0594092850509ee13d40628197033236f46d58dcd1b6a11cc7e48dcf0e0a1c1c3698f991ef604fc009811d045a0d5c3fa44f580c6048c0b2807300e201bc27a8e791b9a3a6408c87ca89eb018c091816501ea00ec27a87c689ef141403180f5024600ec039806f18c213d413084f71b7931860928063024601bc0398dcd186b04640b280f5007641ca3e7c1c105cd141609192530a091f2e8388fc88a0b01cc067801b015e233a27bc1970f95018e036807300de31540918c4518e2065c08c815902963eb43a6845f245632f407e84f503aa061c0318c3489eb161c282406381fa01b4039806f18aa065c08c815902961ce43b98f1900e2321c0678063003602b414784f5191a4964150850309ee324c3e782b50e4513d607e806d00e601bc62a8197023205640a58fad0e9a1ccc7d48071190e0374012808f057607bc7c38ff109ea0e340ea8f590302318292cc0cf003602b4147807100e601b464382a119260ad407d82e8a4af061c07780a4a4ab033c00d80aea4a7037401281789eff01040c2813e9c831cb43a04c5b80923dfa3fdc04101de316a091c12524a6048c3fd85251c813f3e039806d1ba731bc63a846118e1360e037806d18a6315e2308c568ff701b46c18c468247038409180cf06a7117c28a4123824611bc1a98e4100e614946c447e7869e1f0a3e5c15f0f8f3f3c03b4475852e029a091c35324a6048c23a80731daa01bc6e38c45116a161c0af87e688eb0d4c72084f10a9611d21a9c1230ada11a423284d724a639042a5845f00e601c4037922b1d5e372c73b86d3034a152436386bf1ba6018c07a815f0f8e1fd43e583530ff5494e2918e40a4a31c9c2bac7b30ae9493e0f4822ca48f09bc77252418c7a48761db8f5ca4371cec3d985789f571a8c2a44e7b839a164a720c1230ada46e270dc0f7056a36363db8f870e0a001403b435386a63d7a63fc07318fe36342358de188d23af26c6ceb7199711cc75a4cc983de3dd2661c209067132ee15d875498ff01cc0368c9d1946119c6504c638dfe1db261ecfd1045d30e666184bd1871232671884691c5922d672084691c85048e45a92290246152c36888ba917f1a5c19a48b5824648a445d8c3d07de22fa3e4c8b50b9f1ab436643538b9a0b0c7e18fc1089e005437e83530d95048e03685051192048c0928c468b931e2c7e08f191f8600340a541238b922324039806d024632ea2e4c0e101ba01cc037854b0b23150c61e8580824748a490e85910a0a2324091845f00da48ac63f45918a0a23242c8845f01c2033c038806f00da32846418c511946146c0cb852724461a3c64d8ca7191e105c26c85cd01f63782091c5050246163a222c6a10a8d048e4648123024b117c91541238a0a01b40918cc708c614a465a412380da14146648ca10a4e32d420b804b024a048c1308c94824701bc0368c57032e01c464481e901f6111409141258f8e071c3e44123856a018c38f921b0df2173c2e48123024a1a7a222c07100da322415a806f18ae065c07080dd00c6009406084d9088a332c11787570eb61be43bb812118c616047ac838d1c3523266c685251191374e06e80cf03ba390a464cfab08d61b4446448d58582407a464cfab08d6141422f922901c2033c464851b0fea01bc6e980dd019e057c0ee8e5091933eac28292290bfe232473d8c3d247e235435486da9cf711ac22f80e1019e01c42e685151cf53eae9148fab243b15342a787f49f5748a406e80cf00e61b447d581dd1c953eae039806f1b9e057c3fa4d8d8a0a117c07080cf00e6363428a8d889b1b141422f846508d648ac6c385231b19378690e844e913f152c44f4d499d6a342e2328eae98b7061c86048cf919e37840c28d1a919f061c0c08d0a8a0b1414237847318b601cc03788cf1a92311492385271b8e057c7204d4998b61414467806f08e635246228cc09a9305940af8d48998301cc0378d9b02b63592622c0dd019e0772467c50508e648a444fc6d10fe9141627d92290a0a153444f450580e6316c03680dd019e14140ee8c708a0b01b462d807300de31540cb8071190e13d428288cf1f56311408c8159249e0b0c15a8cc10d16324a7d5c07300da32ee2928cbe919f48a428186d1119d317e0f4921a98b7118423484f50a0a140c07080dd00da009462d8cb90b0232ec0bc8c5e99771b5c036806f18a601c46428063011a06747fe8ca90dd232ec16185cd0fb13e2620d84a8999b06747c44c5b88ce148c6669241187b1afc91f47cb80c60d3c16087cb1f5530a66138c3f184a060c61e4c27984e30a40c28c5a984f061c0c08c26a1830294860813ea49f1f1c7c3524d9d563272896c017000e44b2219c4330ea21c1a925c303082549260368c9a9b7711bc0ad8dba9b0701cc924846908de360a924c07300da310e622846118853aae234846f1d553b7e3828785088d3336039806d199a11a476f524780e601bc2348dcf02be392a922cfff0e0a08ac3db5243a00a0ba2914c6b9245248fa920c0e101ba160291fc07300de151a91ec751086148ee1c481fca4731ac431e86daa46f328c0b08c50a46b05646285233a466057c0b28d3ea467357c0ad8d96a037406c119523198ae0564623522f82b636fa916c15f1c6948ae06780e10a293d261db8f48a4531b4c0fe4d4582be05946a2522787a2) (ReplayFast.packedGroup 6 0x4d440848bf917e1b2a98dc6c30d4d4c661db83faa62f0fcc1d043a9864a0ea298ac32d07414bb611f92eca62705e4988c02f050d4c3e14383a09a73028469c50d582f243541d2530d87a2488a985c6bb07020dc2984c8111611296e3568a5a9e9f0eac7a7530786121032982c6c506e94c0e1028338a3ff1b1c8ff42f786160bda980c1cd038a241a97fc1cd227a0a4c1ff46b78d6e1baa97ec6b50d99438610490e0a5f7204457652f980ae02ca97bc2091ac14bd6104917ca5e71b0c8ff52f18b36190c30e52ef864a0f341d152ed8d8a474a975c0a105354ba602b80aea5bb0c4c96e52e7839a2202972c20525c70b7415452e190222c0296fc1cd074e0e840b683ab227a0ffc04d82dd05554b761028332a517137494552db8d463cd296cc09b055d4b5e2e78ab2a5ab1b0437752d3839a4b4627d8592a59f086415450d582f24352911d2230ddd4b361d392cb874206cc0bc52c987f21b6443f512da25a150a963c6bf0d4d4b167f5833506262b2a961c1cd038a25aa960c1c70b2549f693e89bca57f4af45cb855312d54af62a6855112994aee07283f2a5730dfc1b748938036224a95bc0e502ad4ad60178f58a5670c4c19b52b185fe0aba957c6b3076e1b72954c3e125514ab636185f2a5571ae42a052a98d821bca952c4e905a64a922b4c5690c454a9e35e85f2a54b0a3401984b6a5471a842a052a187561b7294fc373253b06c40968178a4ef0f4493b529b917e1b3294cc16d07454a5e0e68190a4ff0bec93f5295a39631025d7c63b0c862eba949c035065a1a9a948c15322e54a3e602856f17e9405607f90149d633ac4651528d8606096c206528b89d21a42944c3ab216536d617d82ae976b36d45da4225844a1712943c261055d4a1631e8f5ca50706a407452818432171293fc219055d49f60e38940a4f7140c2c95279839a062a0fcc1f9059e0a3293bc6f10dde1af471c52758d6e1bba939c1cd16fd49c63098e38a4df085c157526d85a619da909c0f9242505ce15b8172a4d7154436851b38a6646ca7e9c19f1fa501fe07c807ea0fb049c83e526989d2321a091c0fb0245488607c922084e7022c1395267885e313a8ecc4cd23b149960dd839aa24f0694893512f857a44ba87fc1a321fd404e26790129b37024c6cd5263835205e2886c10f22193dfe08d8f7e88eb010c23a489d8c7622727e3c1a11f8d477601e91dca3c313648f050bd81e642f28e8c2cb23a1449602091249f0703f47c14fb781f63eda804c1a720113ee60358fb89fef00e47fb4cc189923302930c1b51889497e0da8178a4af010492b51ad85ae46b283fc1bb20fd445e0969116a2db0e148b647bf81da1efa92ec31f074142c602a90b09e73189c79c4ee9859e3ba292dc5ff0c26117292cc5cd0ded15a634c8568a4ab02340479148a4a713bc924c2d301d148be2cd8622a4471a8c1d0521584120a6a8e9c32506e1469e0df919b85ba104a896c8a920c5447e1eb87448e431c8400180112241427e3db90738022111a7e7c15f11a93eee07b86f69e173e0403c4e99863e0e8a740c417089539e608380b09cbb0a447d84e3989d20b4c31486748def44b437b41c38f3a19fc15c8fc30a1a070c84f82ea9c3313bc0dd86e90b01373e0f78e5c9b7b36d45d98639177136d631e863b175936ae1d3829f1e6d318601c8c609b3701b40808f0a9b0712649084d4983d20b041164d2b8202447a691c1b5116d346e2d680349983106425c84a899270e9c1fa4c8d8bba4832643c629096d31fe0868fba98c303b48d38076988b139c2c0489f825a3f62339c31d028907c60f882408ce319c4073867290a30a0415446ff8dfe1d5a3e8c46d097e01142658417243248f43c3469f882e132c887871509ef3f0422344f580a61254043406386261a7a013c5cd2429006e2c8801b00c6117c07080cf0a2a148c0134123830e13da013c06f1b0611942348dca80371644013801b0da613d4091401b90a2048c00d815908be038406e80cf03ba14547e7401b82460374067806d004a006c0ee87d102f202bc61348518a461642092c19702491fd61a591908f97022c0488d228f8f0ae43db459181c20374039806f0b21049607d8f86804f048c0368027024a1f1c0ad815d19451f1e092806300de01b4628846b1b810496091802700da018c22f806f024a3144234922b245d0496091802702b6148c036806308be4924230922b1941009e0368027024a31fc650806308c2148c64d4027804e03dc07687c724aa34aa3e3c45f01c2033c3e3868f0a2d1f1e031846900e631fc2918d48804f048c01d8077004e04942918c7e8f6b065c3aac119029514160d2814a804f018c23280711cce11a4757870d0ee61c143da8f9908be038406f80cf00e601b4013851b244619f434788511d1213642e682b905d21d54325828f23a63a02031cc4500c513de14b80a289eb056c44f43578a961b4208ec2e30801018e039811d1c5a018c1308e2080c7048c039806f023a366c08c80711c1a04d40318cc101ba00947e482b50e0a1d8439891151c720d5c27a8d1b119e47547ac8e19071a466a27ac12300c60474039806f1b36046409a8cc100e238347e487050e6244543868773056a03dc067801b015a0a3c1fe82e686af01cc0378d9b023204d466080711c1a3f243838f7b007604fa08ec12300c6)))) (q (q (ReplayFast.packedGroup 6 0x134420d8446a8df046c0ca8174a1db11c425e90eca8db0a2414282010c5951ae096925ea33f00ec8cf5469834a0542936c62924d9519e08384dd015e519601184b0a8c7168c317546189fe163aa2fc6550c5d369e0af8da6a8bb39bc1a78ea4a8b703dc03d522d8e1601e28dcc5a9229d370e6e1922d1949406626c81e9203122ee250862c910f08248c34591862a0e4a06ec0dd0d72224c070c55b0b21037636386c30d7e038406e85812372152c9e447c9a45222ec3e4801b0c06221aa2cd38d040a09a41545457815e0abaa2ac2dd0819514e8a782812649048e0208122a443132c910512f833e44ba3dac1590f694a9631492a49b3706ec6cd447581e211d2892c0ef2249070e3b781c2a48b01a4922506f82ba41ba7d3c0671f4d427615d909c8b93019c2e44fbf8b9a478c7df8230a033173480c8026a8a311bc01f8078a89f1d6c3858077000e08ba890c15f244211a478c87c5002a0014890544d811a3332178c30105e203a2a25d211246551261e8841106024d82a23c1391fd551160278086a8871af433786eca8830c8c1a1543f897239429afc1111fb9455637682d326be0e94098817887ff0b8c1ff465f8cbe4552a1ec2cd239950ee1ed83d901d136066c08ca302b63702a1cc0d301aa19daa1bc62f1dd217caa1ac1530a8e505c2a2543382a60dd2a18c6a3026505ce078817291170ecc53047e1911615342a887e091171fac2a9888aa85f09241bc542d8d4a1a841b9542b8e7e1c1a2f6c5ed0d4d244e1d98912a853137428a542786523d62a0ad415170150969c18580a5e34fe434852b5855a0abc179828ca46b09bc8a45233a46631b491a8c409cff129c9784e7d85220fea72dc6530c5d395e04a8097074d200673e88011cad396695a82849a8f02646a34d2d8b024984694c1bb0745347e68f8e7f1a5a0a5472d4d1f9a3e0a4414b8d289a3f347c1498e5893ff0edc1d989fea70703449c150bd808a42f2a11c1f30515508618f8342a51716044544d6b83663d626a3c41f0069316620f928b0961312662c8d6b1892057c6a34d9f86060aba62cd41f18b205946cf541f82b2056c63b541d85a20a32a0dc61b04e94f3635293cca8330b6433d541789d61172a02d40514a545ae359916aa82b2d441d68b16a8270ecc1fe48c9919231b2a08d28b09654fc636293f50d4d4fa69f493f0a81f04640cb8f86a81b1074907540b883a5002a04c0d301a20fc2a03ca6b04de2af2a02cc2104de2d42a01c6330cb20a12a00c321064600d29fac32727e941d602c9074a7ff0d7435353fd81ca11729fdc5370d4d4fe606980d50cf54fde2718514a7eb0ca401a53f389c2145270dc0691c354fc659083c115b14fbe4538347064200d29f6c6c706521a9a9f5cea51d1e0fe47194939875a24e2390c06b0e414fa61db83b3159d4f9e0aa9172a7cb2db42b78b72a7c704ac35341e381aa03940f153e1825e151a7e9c1ef1fa54f7e1d99284a7bb13f434353698d9a0fbc9b44a91952213ec54253db87de2afa6e5c20919ed371e6e58c5308d2371a9ecc41d27af151c8748540962b1aac3578b14a7ab0a5c63053d396ba10bc5b153d181a603441f953cf949a082455b53cd88520caa9e5c4b924254f2658786caa78f0e148af53c5a7620d027f6cfed0a154f0e528820915814f061238374a77f0edc8de53bd87c6198437653a18c724e829afc3e326be0e829ddd1fb15f54ee62cd861ea56f4e0495b53b785f2104a9dac6c30d4e346e2d58d1aa7670dfc98353b18422086c01a53af8aa245829d6c63b27414eae3599332a7533fb428353a78f221c429d2c6cb0d2616e29d1c57d0dd54e866b0868305224e329cfc3ab26ba1bb29cec60117b51b7e2b686dea73718ec36d53998d2a15929cbc4ff0b254e56171936ea72718ec9c651e9a3d24c9a9c8c209271f0ccc34d85b8a71b166430f538b8afa114c2a14f77894e3dda9c4c2090665130625384c0a70f108422053858a8a151c2758580a707039428a46b78c6e15b435b538189ce12ca9bfc4dd09654df62b683ab24e94dee27d915aa6f318ec9575181874e46041d153778c724cda9bac56d24e94dce31d93718d661b6a9b0c3d126c14dbe0e88400a6db1afc9ad534d879a4d322b4c4a70ad14dae2a686d099df33bc19953698d5a2ae29b3c32b07412c3e35586af0d5a2c3a769c09b098929e627f850314f13b3e2cd86390c3d3b361d183a5012e0caa71fc095012e0e9271dce3b1d9e162471f4e3b8b0a160c71d4e3d9c7a3b342c38ed286570cac1968034a6c30e941d180970d464d8295bcf2d09664adc2a452dba5b64d6a9b2c3d1081d4d8e1638286a6c30f4479e83a526bf0b4c376535d87423ce679c86a6a6b70f443775359883e12da9abcf0f01ae16029aac32b0b4e1a9a9a9c4a71139456e2a7915aa31b166c321918d1eb94d4627f8680a69f182c5fb534d8d8e474a9a5c6711d8117de2fb8bdaa69318f434053478c76187434986dca68b05b49a1c32507c20e8a9a0c32507c20e8299fc3ab20b14cf627f80a109854cee27f8686a67318f499bc2e30d054cd62ae8c20a61b107c25a5277a4ee4c32999c56f0dbd4cc60e3818aa5571574955532fa5ea2be2996caf916da0edc5fd532b8d8a4ca62d686a6a64f0e9c1d182d1050d4c9635283a0a64704e40c75321883e4c7e02e8440a63b) (ReplayFast.packedGroup 6 0x14c400f8ce908ce11ac6738c7f1849550616c86e92a525062a0ad41519a6416c0968cd1033e46a466f5415832a445c6684edb804e338a6d2c26519b91ee616284cf08ba14ec29a85c719d633a436c81a70c9e47643d487b89a0b173420b84d9089d17562ed85d496f311ec6464acb81d2197c87d84e10d21288e5118cb708d23b6a511c46108ca331a50cc2ff2a29200e6828802941f2c2c5bc83ad169128365068ad707822c7a506c3b707662b2a500c5330d4d27fe4ff8a01141e0f0451149ff93fe28341d68a18928b14e40fd4939922624e44a249139226249269ece3318da058c6cb4b1da7d2505256acad507822c7267ac16302d205ac69e4cf199e20a541488cf499e333c41498da4aa7f14fc353553d82aa54ee36385449aef35dc6828d5e9aef0fe46828d76aa7346fc6c35537aa6e362c25e8ce6aa6f12fc25c8ce4a9230e3c13b509381f2424ca48553589b61eda8fbc0ed23ed54ce25c94910c361e6c3c984aaa92312e4a484dd59baa0ab2a98c0f908e614348058078aa5f3e1c2e4952d802a111aa95c3a703660e82489c913122954a635286271925549e102885095930ecc1db8ac8aa4b0434a22520b8b3648226a9c1cd1ea121a613788689a07024c04b8d5290d302640498097012a02846938d03094e05bc43448bf827222fa6eac01d005637520e5c4050395434e2b68cfc9bab0bfc1134d6f84de4e326adc295052635ba417cc8b105d355e04c80972415352e10282a69a2338a40af8db884d709ac6a54c7d9a2237540c28d5a985f07342004c2d812e025486948cf919e355a615cc2d18fa30ac1488c2e98fb0a4c14a8c7ca98b09bc40043a9812e02541f083a8a2ef026404b8632a063060c0ea4fb98f1e53120e5c097012a0dfc1d281ca9917025c04a917698f73ee48188fc6985b30b463d82971915548e0198031065d4ca635e9328aa43168c0188281229e430ca8fc4e90961547604b80992185089621f8224aa370a044289519855a545e08280aeaa2b08541544319863204dc19a551392e613fc4b0551182124712a87c5f30c2d54362038370aa17101483f550982320532a83c7850f4954168199470aa07041ca80c4dd0a2d53fe125840ca9fb005c11754fb8e26495aa7cc7850ef953de1208266a9eb068c3aa54f381f25142a78c4bb242553be2be90faa9db2444104897aa9d7055c0178240819703fc06554e78a9215142ad920ca9cb16a431752db835e06a496d54d7873e4d72944c38922851f26944860112e61f24a73893ea06f16a4331862e8f931f24300897329ae4a223e4c3f70bf225ac300897325121af43f587c9120e0e2c6e5823f11ee539449683e1064a4d041408379206e25baa72c5f912d618044b98cf7040a372c47b86bd29ca1bb41d592e3a5c642caa6bc37d29ad53a61d68ee525c70fec13492e2a9cf0dfca6b54e58bfe25c42fc896b0c6e198c341896f28b30b74a2c54e385a24362944d2890c0225ca944c6bd29ca25bc2d49289120e47ec48d831d0d4d4a26a6b94e512de198c2d4862f04d217e44b58dcb11ee0a044969289047e198c2d494e306dd53962fc896b1a02180c4a5842f12b1538e35e85f30a761bca81bc6bd0dda1bbc31b866d0cde06e481b9458a9c30f5c8a154df87a21032a6ed1eb050d42be01090aea9b7015405954d98cc6447aa6bd1fb1235535608481dca9a711bc74a543d89de50f2694c6bf0afe1bba631c1b51a51082e07b82b303d600f414882e718c6082a0ebc58703ad534603280f705661c8a7d2c3f9056e3e92a55d4ab1ffd533e31d861ea9930a041d283a1297b04c492f523789de48da72dc5a91cb53416a6494bd1a0953363458e38a9970df487b46538ca6448a9afc09705a64d7aa64c1871a09496626c9258886700fc20c84bd0866531e076807aa98b066407e8726a98719c433a84ef0ddd4e66169828c9bbf15bc9cc86da9a3350ec3774d099a1206140c08d189a1334240c38dde9aaf355c67154c184c6104aa5fcd550306358a6abcd650306355a682cd1503023412a5ec1851bb5210646188330412210219fc33f082552ee01e8078a46f0b6433b4da78e9e1dc2640d23702d6057c6e04c4d989a05ac6d34c4d9902058462654b9805e0512a5bc02d088152d601c80a2a9674f8c0a254b1a3d60a12a57c4e7202152b68f58520a957401417354a9856e3e2aa53c74f03b15296385877f0aa9528e01c8078a6b313749ac54a1814223faa4ec01f2939527e39f874a81970ae4065476383d60a443b1549d806211027f7c1971fdd526e0cb90b91fdf3fbc0a450b982b233724f4c1e9045d26fe3c1871a91c727a447181d1137d3bd60dc8ef49c7b03f485c4e3b9c7638f2a4cc04f1e51525e89b8449292b0044a49c0171ee923a64748b75128a071c4e148e991d227b40e2897491d307440e688e8a197119c8654641a422099a2b8c6410ae1490e07b924300f552462648508a91f017c113548d8d7e1baca45c4e70961515640983ab28a952261d58854a90f0dec7a6548586f643da7b7c0ff099a3dbaa2cc59928b216e2a41c3030821520602f8d469f770ad47dd503d81fe40f27c7c1ad1f1d51fe29c91eaa01f0194807547d8bc643caa3dc03b0236060407a8175285601e2a3cc1a50ea951de26b9218a8eb132c90c5043821a01b40dd9042a8e7025c16780e8a8e3)) (q (ReplayFast.packedGroup 6 0x1ea407280e30b8e19e436b85770abe33948079011007e33828f0d54319ae01a43a58ce72a6a333c0d58cd301fa132c0d88cd1011a064c0db8cdf05823f0c7e080d123c2021c0298ce12b4f118486451e18e96339c2659535199e06c4668808d0326550c66b80690356334c07e81b719be0b0439187a91f863f040dc8ceb01ca038c22f8eff0cfa127467491d9089a478436b85c70cf233b2ab7c265217154d63a58ce72a6a334c26580fd224256caa9ac74b19ce132caa18cd71b4a06a40d68c2519a2337c07c8ffca00f55bc6124e1b89ae401c671474bab661d2c66f81ad036e06cc6698ccf233a386ca48cf190f89386e3a58cdf037633acadf81b7199e06cc8ce81ad19a603d4a488e1b19c6401c668808d2a86335c03481930e163ffc66a95350e45401e26d84d319da401c6725535aa86335c15a95c29c371d2c66f81b319a202340d68cd301ea06ec67581b7199e4674adf954319ae064c26b85051c363c6466d870b1ffe5722a48c45f091a338401f8f0b0a091d2e3a59568a00f108c646474bab4e401c66781ab19a603d40d88cd1011a06e4675819301ca03441fc874b03b252442c2851b092e33a2a48d54319ae0b0403481930cfa1a247db8ced2a6a1daa3a5d5a7200e333c0d58cd301ea06c4668808d037233acaa18cd7058201a40c9874b0e921d3c7d487b7289e56ec26b85c719da524467155a7a00e333c0d58cd301ea06c4668808d037233acaa18cd7058213c4034819329fa569c66e853519c6135c3db876b04c2336cadac6811f6d401e07280d12b6a53f4ad38ced092e401aadad54319ae0d3c16095c72b6a334c07a87e721f25712ae4c25719a9571e39c8f792a86335c1a7819311aa352407b95c599aa570e12b8cdaab831a3428d4f819f024002adfc1ad036e334c0af8cceab73569caa18cd700d2064c7d0808d19a206c40d995b8ab7b47ac1464fcfaa86335c0c981b9037606bc6678fcf19bd56ee05d80c92a86335c0c984db2b5a33ac0dc81bb2b73407c66f4fcf9f9e334aa48c0bb0192550c66b819301ca134c672917f084611fc80f81b119a212dc934861919b207bca4855b781ee56caadac1ab0352333c7cd8cd086ef06b40db81b319a60ddc6675563aac6337a740ce8119c156ce6d28c24ab5f06acad78cd2ab631ea43c555af99ba05ac1328c24a9fb53f4ad3cce9237605ac0d58cd2a9fb56bca7e8cd3035606a40d68ccf19a2337caa18cdd19ae0984ad38ffca9fb3374a7e95ab849e335aa7ed5af02be333c29a8ce301ea064c03281b719be0b140d88cd1011a3f0c7e88fc12b5653f422755ab8b9a56aaad7c4db2b5a33ac0dc91baab5b136426d8ce30a5a33aaad5c53519c556a624b851aab4f03dc66d437786ee3342ad2cfff19a9568e1248cdcab4303e4807559f807a561aacec2b7058a336c676811309c6409aacdc10f20a1566626484190955565e1258cdaab2b0b5c2768674aad3336ca5dc26119b91ee6676867f099e03fc2e382b101ce11543dc8ccf00ce068c80d8cd7059e17a466c91e70f62192c30d91a119c9406e0d18067069e40547e186fd1fa2004c1195015801a003c80d4f238cfe03fc15882d505a2335c66c955519aa32ec79195688f7311643dc49e985620b241658cd719be07bc1a782330e6e3d5a3dec67f2029199e67684d909aa338c67294e51e59037e667819d19a2171c0f78ce913d2337c1658cdb05b233b436180e701be03642a384590cce3cb4672861b0f7a33540fb803502623c5a4f4c2b101a6068c1a782330eb63c648ed80871849199e134866729c908f62e38ce90562014c02f8c2519aa46ec07c847329761c147cc823d19b20b3c4f48cd6847b33542e39595047a335aacac1eb057608baac9c11319ce132c266954f19c5564626584cd19c62514675558f880641fa83cc15f1fe3055c667429185660a44a5590791fe1563616a802f026256343538d250d860902ac6c02f05aa179cab182409dff133477f558b88be03ac67391b5021a11fc6698c2519d256260b5900085d319fc17450e7a1ce3372ac3ccdd048a3352ac2c52d19d1560e30c828c84b3096466a5581802608ba036c06d021603a2abfc199056e1edaa66ce39299a1a2408a502d856a0aec66d902d19b1465e2109196aafb33741b18cceaaf714c4674511d83d20ad4265806b01fe035427784e919d63394048911d19a6066c7e18fc128e2118427a8ce0a23b0244265806b2ada51c43c68fc11ef23f0c11681a503420d2c667911d19a155e6ab68cdb01fe00f403d87050f0a551c67684e928e23392abbc29119b155d608491b5184a55b401e9572a087135c8218ceaa42f34142e6878d1ef2485aab9c0f900f555c666d956f84be3372ab6c46908ce11846128ce90f5a3382ab5c4e90c5212caab4c29105d1559e1b18cdcaacb1364226556386be3372664c08f1991558666c955fa3223342aaec531199d5556aab9554aab7173426c8fc11fa21124aacc017004d555e07f82c308d249623dec2910f79410e26884cb19ca339c04c90429eeb0ad40348f750e4a3db40f381ef0f620a3c66c864b231e148430c8399264d5556612825984b23372aa9c7b10f415546667954f8a7633aaaa6c89f19b9407e66791bb203d552ea0a8cdcaa93091466e554799b60ae407f846924b2551666b9543849e337263fc1b702ae) (q (ReplayFast.packedGroup 6 0x3e7c1d58117005e33acab18ce50abe3f1c1c78cd92936189c30c86a7095a106c29f8ce2aac7334425b954d80d218643148fd39fa63362824d54d19d6135c2698ce319ca4124a9f554d8a76338caa684d119c955366c9853d0d4d1dc68049535025a33440cf900719ae01a4046812f0aea00c4012802904561c2c39184c701d2558c6758771099614ec6714771806204bc804870b025a33440cf808d0aea401c66b80692a6a1c8c01480250456131c074956319d61dc43ad83ab005e339c8da904519a6336c1fc82ed0cfa553467184d119ca55c42e38cbb19b218a4a4d55718cea19e431286e30d4d558e26684d719c65536885958b241954d60128029045603ac1bb80e909c6339a804c12d19a2401c66b8025005208ac676953501d60ddc0748ce709be138426e8ce319d633942af9008aa8f1864a4d8cd8a013478cad89008aa6b33b40968cd1033e401c66b8069011a15d4a6887231f861ea47e0953519c61734a49d493089d54d60968cd10a7633ac804855f29fb3bec67254d1825e04b426d84d919d63ccc671549b87460a32803d567200d17c612595468bd317a42f886a6a83712b48f0c38d2b05401e097802f04821b0c2ec86a68aeb0ac48038ced005e15d48f085df048147862ba95a319b60adcab1519d805e46b431293eca00f401c2ba502d873a3342803c2b92b2d3f767e38ce49b5711a4ad945ed861619d22f3c5e70bd915d61588031003e0094014802f0456335c16182b5057633b466d8cd91b56401c1958575050e40a42ea86748aeb335c15d8cd90582337c803839d006200a4012801f06560b0c676802f0c4e15d467592930a7a04ca2baccd7057633641618ced0c5233941608cdf200e0e74668838d056a336c0148dab004a47446698fdd19ce032406281170b0e157c7e385750e8d401e66b82b519b608ac01482b11b560b0466f802501d20aec66c82c319da00bc14685210c4e0c049f683ea9b57009466b8fdd19ce0aec66c82b519b60b0466f82c319da02e41588117005e08ac2778ceb205a36ac1fa8f8f07e20a341a5832919a60fdc20186270b0e1a9c1b6949b199d36ae1618ced09d233942768ce3083613bc67580250576336415a8cdb0582337c06480c3017e045c018801f00520e34195839d19a2157c7e387410e8e1e5c25686191b5633540f486fb007a401a816c2c319da13a467284ed19c6106c2778ceb0576336415a8cdb0582337c06180bf0562045c0178669050e0a3414f838d073a335466881e91f8e1d0437d803d2b653f761618ced0456138c816489f8dca189c353424985621334115889f06c23f646688117025e14d429b8ce30d4e11a41248ce50abe51c43c3878b0e7e1ea47e3857b071a1b5c1fa42499fb200c47ee8cdb209233b4161824919ad41262748fef8c4a12da7eec2b9056633b49348cd88f5f01942668377045633a48dd816b2a9a33746698cd106c210147ec808d0062045c84780d3021e4f441f58cdb0dae0e348ec87af0f521cfc39194d11f8e0ae466c8ce524d233b27e7c1a50342069c6678cd12a9a337a7afc0650b0613341bb87b70f323bec7af4eff83363bfa3bac4cf09b213546738ce319ca02647de43c98dae334c0cb834b01d6033466d822b00ea057c08a8cdd06be337cace83f907921dd438482452b493e0626782c51f853d7e1bb84f119ca54dc26485069e170b347ee47ab81ea05ac03c474b857e506a2e4c5c9088d15de7bc8dce845756cc115845f0e96339c1bb857719c6550c66b80e508e611bc6748ce121e614b42e385dd0a6a33ac6768ccf1c3653f4161901b289a337c0d98cd084571d2c67383770456133467587ab1f9e30923d5c74b19ce08ac2668ceb0aee338cac2954319ae1d2c673822b099a33ac0dd8cdf0372333c1a781af19a606d48ce83770b120584ad78fee84571d2c67383772a86335c0c9822b1f02334c7858c2523c2412466f81b7036606ec667919d19d6161ca9a957119d23e1c0a582c30e761eac3d985591ebe4762ab8cf0b184a15dc67184870e96339c1bb822b23c2550c66b819301a2471466a8c5f2ae154d68f0874b19ce0ddc2bb8ce32a86335c0c980d102c242e46748487238a097c66a8c5f19b541263a58ce706ee08ac7858c2523c23e04669857719c6550c66b806903260b04391874f2092333c0dc8ceb0b0e56bc0ec85352a6956e60118086ab5f0fe4ab85535ab5e33a2824d54319ae1d2c673837723c2064c1609048a3c31d2c67383772a86335c04680bf19a206c40d98ccf2036337a785cf8119a61d2c67383772a86335c8f0808d0006003466881b10366333c66f815f1e1644528f0cf8119a61d2c67383770456550c66b81931f9e1c7467582c1056a161c66f95bf20021c2c3a783fb03b13e063a58ce706ee08acaa18cd7032636940d481ad184a334466f808d05821c721bbc0f92b6508aead985c70aee338c0c980e5045654d422e917f083a3394670809123c108aeaa18cd7058208ac66f95bf1f020ddaa9ac5c70aee338c07295352b7256ee8798ce0ab7300fcadc55358aee121467151e1807e403a2bbd54319ae54d466781b719be0b043a58ce70356334c07e91e1184a11a426586f70b9a33b43a58ce72a6a333c0d58cd301fa132c0d88cd1011a064caa18cd700d206dc66f82c1037233ac2c391e1184a11a477f867d0e46) (ReplayFast.packedGroup 6 0x1d8a12cc2f904b2336c16382c919b2335c1a6875706a2171c65d4351869a1d5c17c825919b60b2466b82c719b207bc76d82f904b2336c1648cd700d20d440968cd1011a15d41a694d10e3e0ddc67380e70062120422e434d825a334417c825919b60b2c66f82c719b20e3c1648cd703de039c2ba80311f5209dc30c861b096e339212cc25919ae04b466882f905aa337c1678cd9071e034c115834d08930fdc1fc81db19a50d36adb87632b0d0966adb835105f2039c0968cd1011a00c41a68ceb09b61124612856119c609642e386e38912117212cd5b704b11586adb85cd04b3317c12c444986a201a40968cd1011a15d47e18fc10e4a3de42248ce30b9a009e2b0802688930d440968cd1011a15d417c80e7025e00c4224865188be3c5a224c71d201e171c01f95ba869b5344adb95b306a201a40968cd1011a15d47e1853b19c60d34aad435185f2034c0968cd10aea009401480b70342067c6758cdf219e369416a8ced184a335c29d8ce324b20d36235957a85f304b466886e319c60be40d0954e85f300a4012822b06a203a42248cd3236a0be4676959b19b619fc26780eb069a337c8038cd7025a334404687711ee9112617c8ced29a204b466881950ee2112467282f919da00a4012822b06a203a4075900719ae01a4046857500621c943d887430ca2186425b47718dc6338c1a8812d19a2023409785750062171c22e85351e66117c8798481091233a46758ce119ce3d7c6124743825a33440ca808d0aea00a4012822b06a203a4075900719ae01a439387a30dc6338c17c8ced025e00c43a185c70c7a1174799845f090233ac7c18ce68e87401c66b857500520094115835101d203ac3718ce30892339409780311992336425b862b2a7d1b8e17c8ced00520094115835101d203ac8038cd7025a334404685750b9a13643718cd3032a44dca494561802e113a224c2f919da00a4012822b06a203a4075834d19be401c66b8069025a33440468575022e00bc26a84490dae158467185cd0dc6334c0ca87230e4a1dc46648f9f0f6233ac66c8fc723c21942371c0eb1b4a46d4312d56d24b230922b0c4490dae0be467684d500520094115835101d203ac8038cd700d204b4668808d025e15d47998ceb03421582224c2f919da1354014802504560d4407480eb069a337c8038cd700d204b4668808d025e15d408b844919c6054c79983f519d60e340d08f931f8d112617c8ced200e335c2e6874285f308ac1a68cdf025a04bc371877705f21a9c0a9952885f31b8c1a886250cf219f4115812d025e0d3466f877708923394014802501d203ac6688575022e0db41fa83f3071a0fdc17c8cdb05da1db439f8fc70a7a33aa312c22b025a04bc1a68cdf0eee112467286e30b8e442c3a18ce28893189431484490d4d1dde3718351069a337c09785d528311d0e014802504560d4407480eb069a337c8038cd7025a33442ba811709a21d0c6758771032a334c6d291b52ada1bdc6124771811a147ca4b834b18fd1d0e034808d0342147c391834b1f3e0fd41c68fc68dc700a4012822b06a203a4075834d19be401c66b8069025a3344046812f0aea00c436b86e50dd21a9c67581a11fde339426985618abe1c8c3d4857a88931b941b68c9286a3401c66b877106a233640f784c7069a337c034812d19a202342ba81170456112467184eb09ca13b46758ce519da06842af91350c361c9439386e30e0a1d0c84d8f790f2e40bc2b0916d23ea2a62224c77719ce401c66b877106a233642638069025a33440468575089233b427784e919d633940d08dab20711ebe7e09470889307bc263812d19a215d400f80270b9a1d7c664878f03421124675841b09ce33923bbc77106a2336426380d5069a337c8038cd7025a33442ba802909be41942708ce319da33ac2e681a119911dc66d28c2501ee55a21a8c34d19be0d4466e836128290d46263900719ae01a40968cd1011a15d400f87230e4a3f0c3938f9f1ef23f043cb835119da1ddc27284dd19c6339c2e695590893131c06a84490f821dc23bbc12d19a202342ba84c7200e335c03487231f3e1c9c3cb835119da3f0c7e080d5069a337c08b801f005e3394371828d071a3f1c67584eb09c2338c67385cd0836405c2248771984a117c04346e399ca33b4263808d0aea01a439387971f861c247e087250f6218648b285610abe33ac27584e119c6339c2e6841b0c96112427e84aa8ac3131c018801f095a106c20c8ce319c213ac26f844119d6339c22f847d08f230943d7900086a3131c08b802f09da13bc2748ce319d633942af8fc70836506a1a6d00719ae01a40968cd1011a04bc2ba8117005e0eac0cf90092a6a1dc47cf834d098e13b427784e90e4e338c6758ce50f2e157c7e3841b071e551c256434da01254d40968cd10756401c66b812f005e0d342e3910b19c615841a88cd88ac3067c2ba803103de0e3c6648cbb09a21d5c6728fa9096e186413b4351a936189c98d434da01254d40968cd1200e335c09780312092558c1a68ce52a9a3c321a6c0312012558ca9a812d19a2067c8038cd7025e41243b887771f3e0eac08b802f1fa6526c33d8cd90dae1b8c1c7912f0d4e05dc1a8834d0ac13f4e03486190a7a1a9c3138fd2aac74024a9a812d19a202342ba819f200e335c0348031025e412439387970ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x338c033857519b656dc37187270f1e052427484e319ca339c3abc41b1b56111a0a4ccdb2b6e0964667819d0aea023403386e30e4e1eccaa18cd702920d3c66f834b0bd2009c676816d286200c400f8025005208ac3ab8ceb0eee194412c8ccf033a00c436b857b0abe1ea62588ce48eef0964667822b02da50c40138ced19b617a40a4834b2a86335c1a78cdf0eae33ac014802501d256dc0ce8575011a019c37187270f661c7c39f811700621ddc36b857b0abe321c672477784564fe41fa8629071a3f723abc029004a00c400f802f0dd2550494983f48dc70964667954319ae05241a78cdf0696336c2f4802719da05b40038ce30062007c01280290456131c26b84d101d233ac67286e9209e18a4328c3f50656324a0a4ccdb0bd2550c66b800719c609646678025005208ac2f58cdf0292131c265904301d246d461287c319a5052666d95b7029117ae2f495b72a86335c12c8ccf1ffa001c6718259199e0094014822b098e132c0748ce7021a46d461287e719a517a6adb802719da550c66b8259199e001c67180310456039c16c8cdf069e052426b84d119d6339425b866b1fb5009eaa18cd704b2333c0ce800719c615d42e684d9004e17a466d95b70bd60d3c3ab8cde8bd3009c0038ce32a86335c2e68259199e0b1c4f48cd8804f001c671954319ae173412c8ccf022e0094014822b0bd2009c07583772b6e11240748ce719b60d3c27084dd19be33746758ce50806426463d4027800e338c26c954319ae173412c8ccf033a023403385750e4a1c9c7bc878f004d17ae0038ce309b20964667819d0aea0234aa18cd70b9a147a2f4c00719c61364aa18cd70b9a0964667819d011a15d41a5851f0893001c6718259199e045c0128029045603ac1bb80e919ce138426e8ceb224e33920a4c259199e02340ce81170aea1bf2003c1490892369461281490b8e001c1a58259199e00c41a785e919be337405b81a5032e06740a38ceb19a6334427584050262464466c8cbb1f321c1432890008bd300c40148025003e09646678007069e337c2ba81490b8e17a43ab834b045633742f58cdb08060fac1958fbd19ce0ddc6648cd9232204ca2f5c259199e001c66e834f19be369461281490b8e15d408b95b70bd61014669815f2102513a2f5c1490eee17942f585750bd2171c12c8ccf000e0d3c66f8757069600c400f8025005200bc11586e28eef15d4adb85e90292171c6648cd904b2333c003834f19be0d2c67687a91eea1ddc04683f72abd1ea6676867d0cfe339c24085128eef56dc7ba82ed001e30f43b7475785960b4466d8cd92b6e33222f4d5b30292001c1a58259199e00c400f8025005200bc11585e92376057cad68cdd19a633b48d685eb0bca335c1a78cdf05b21014371d29307d517a605d80c70292171c12c8ccf0aea045c3ab814a829b09646678025005208ac0a6407d9e321c2c03e414da1a2044c66f9027069e335a0a4c031029a11740a4848119cd0526018814d08ba117c12c8ccf004a00a42788377029233ac29685e9184a46ec37180c7032e068c6698cdf23a2336c23d8ce128a21c3c3d187710a123beca9b47718cfa19fc85f8cec8e3b424ca7e46e3806205340a48ceb0a5a09642f48c2523760ddc22e845f199e045c82345e980620534371414986ee00c40a6845d04b2333c0d284cd0292122461241498062053422e845f04b2333c2ba81170292052c7c38f19000648b20a4c031029a117412c8148829b001c1a58259199e15d408b801f005e039c06a84c709d6139426f824119d633946738cd7034a02441bb834f19be33747c38149010e423c612815f19a505266d287711849001e12c8ccf0aea045c00384c709d6139426f8ceb19ca339c0d2809106ee1bf2003d5b30292336c0038ce700621c7422e8259199e045c0a6852d19d606940a88f190bd2057c66991b50a2917a6adb85c704b2333c2ba944f19ae17a42f7813119da334426d944c829b052466d95b700621c7422e85c71e3e09642ba8545237605343abcf19289e11262f18cd68293001c67380310e3a11740128029045605240898f0b2056199a003c0310e3a11742e382590aea0ddc3ab8ceb0a5a33a46d28c250eee05348dd847319b61ce478c84491ef21c2c66b8079000e08ca3bbc75719d614b46748259029a3c648dd84730e161d8a3abc37700621c7422e85c704b2333c2ba8117034a133437e808d202a334466b81310bd11c7612c845f0e3a3c643858da5184a1d5c66b844919b61d8c3b8c48523751d8eadb9000889300a411581490592409c7de87750892339a3abcda5184a1c7478c870b0e723de422f85750e861d5c66d80bb02911d5e22f85750e6f1cdc03d4743a8b61cde003822c8e3b0964667871d034a33ac6d28c25029b096466781170a5a46ec0a6471d84b2333c08b81508293096466780670aea045c018814905920b2c1638cd719be33640d1808f203a3f0c1bb8ce7090211742e38dd90bdb1cdc6e7414984b2333c2ba811700620094014822b01d201b4075810f184a334c0af819702923e9c78c808d00061c2c6688079026219422b0d5a319ad11262648ced19ca17bc8ce85ec86a313ac2728ceb0abe33921a6c24106963d5a17cc34f0459096617c825919da0b4c66c80d3059a336c16c8cdf19ba04b4668838f2b6e08ac12d8cd50892) (ReplayFast.packedGroup 6 0x52467540c9821a309466a80d30036334c34484e3092e1b4c06485370892338a29bc5dd21e6323430b84250b89112636982b52b6e001c11584490b8e19d430b85a30a6e333c0af8fa31ffe0034838453782ae14dc9ff444983d20ad4adb8007045608bc7cc87051ffe057c83c8ccf06c2337c0cc806c8193032467580252ab9097e2ee8ce30b8e09640868c252976336c2718cdd0036093c66b82b519a656dc31b84f102d60b1c8008fbb0e0a1c340648f990ee6097c675823107ee0fe41a5907f19bd096666e95ab2976336c66e801b19a656dc344863709e208ac03482b504ca096c6128cd503d21124674816b21f23ffc1a587050e1a1d847cc8773045e0964ada85c719be42fc1488ceb19b2052471c8ce487934754668425f8d020bb212cc63705b256d466f401b8aea33a408895b70d12138c00d83c919b21c143b0825f19ae0b5c12c45758222112634484e32b510f266d28c2502221a2427182c700f600fc67082c9891a146a163c47108d6338467185dd21e5097e003822b1f3232ec81785c70696416c667834f19be0b6420286750c32427200dcda5184a044434484e30456025c169935f20a201cc00d8ce3058e46ec800903304bd0b1e24b922a84bf51c46728e390c52171c9ac8e8084b308ac03885df28e6091c33a8cd919aa18648c9424d883a2de20f8c0651dc607c466c8cd5011e0af401e8fa08293066c8ef40c989ae338c2408e1a8177044c785402599a630940af80bb018e032401280710292335c66d8cdd049a337cac7834b0eb9093605d80c700e2235466b4025829a08ac01282cd20890536003802b003a00b404c8ce509a2338c2ee8481241d0526038814919ad00966698c2519b60094263822b01d2052466b8e19029a0f24263822b0b01053666f83f9184a057c05d80c92a9233542ef94ab1dc655da0a4c7e71c32337a013c5c7289d009616b82d919ae1f9c66f40078062001c6718025098e13443d44025804e334412c8ccf0aea045c012802904560524675814d058e33b42f484ef01d2093467391b520aa04346698cdb184a057c092424d829a052467582c719da17a412f800719c609646678575022e0934669819722423e1cab78c24849b05341638ced0bd20524675825f049a335c0038ce304b2333c0338575004a00a46d2943d2ada309466d902105921e343c78f790e1e1d0c0a390008593001c671956d058e33b40a48ceb09de00c4a3887a8858f05340a48ceb004a009c66882c719b64154673800719c6093466b85cd04be0964667857500da065c6698da50c490b1e0038ce3049a335c2e6814919d6053412f8259199e15d4012802900da065c6698da522523094aab8ce6829b093466b800719c609646678575029a0b2467685cd2036337c16582d119b633647918cbb19ce1d7c3c791e31a0a11220a6c0e7049a335c0a48ceb000e338c12c8ccf022e02dc1bb95b719ce336c0a682cd058e05446768cd90e7217342bb42c9849a335c12c8ccf0aea045c16c82d319be33640d1834f206909362f382cf19b2023c2ba82c919b656dc12c8ccf00ce0b5466f81a31f863eb408b85ed19a63e1c3e290b9049a30922f6c5e701a6052477c8cea8bcf0524675802719a204c412c8ccf0aea045c017825f0bda33b42f385e904820d2c37e81a32b1a337a2f6c5ed04a2309400385f119c517b60a48ceb04be09646678025005208ac673912909c2334c0748197021a30940af800719c609646678575022e3e1c390809108ca11266728eef19c1097e0128029045603ac1bb80e909c2339a0a4d5450892334c0a48cdb000e338c3718ced0b9a0964667857519ba17b407a825e8bdb069403644498292336c0038ce30dc633b42e685ed04b2333c11587770eae11241a5834f21ce337a2f6c259199e045c16382cb19b2337c1a785ed28d11dde3718ced0292336c12c8ccf022e0e343bb82cb19be0d3c7da8f7128d11dde0a48cdb021e001c67186e319da173412c8ccf04561d5c224834f19be337420181da8eaf001c67186e319da173412c8ccf034a15d403646e38292336c12c8ccf034a15d408b822b059a54d42f486fd0dc60d3c6698cdf080e46aa2f4c0310bd11b8e0a48cdb059a54d412c8ccf034a15d408b8f8702be42e412fc25f184905260a495b28ca318a49cc45eb8b9a01b20a4d5b704b2333c0d2800719c615d4018806d0b9a33b40a485e9811e024466c926919c9052612c8ccf0aea069466e802719a204c408b8f870dfa057c8dd834b069e334c3698cdf080a4172036d137292a113a013c00719c6096466780670aea02340ce954319ae01b466d81492b6e171c0138ceb09ae1c9c3c79492804f17ac66f802900da336c2f48025045656dc37180e9004e33b4aa18cd704b205b40038ce3199e00c400f86e90eae1344265904319ca339c8da8c2519a61f0c344834b24da19423abc02719da17ac66f86e9005201b466d85e9004a08ac12c816d0062007c3ab834b07ea0cac0994757811a550c66b8259199e06740368cdb2b6e05242e385750a3d17ae03685eb19b501b60138ced04b2333c046800719c615d4012802904560b34a9a86e301d201b40878113184a334c673815f09963332371c02719da0964667819d011a001c67180670aea131c27484e30e4e3394673878f0ead05260138ced04b2333c0ce808d000e)) (q (ReplayFast.packedGroup 6 0x6c67180cb01be13ac7e78cea81bf08c4673801b19c601cc6d28c252ad2550c66b95b7045605dc66f91a319b205342e38cbb1f321c1406f853519d217a485640df9b4a3094aa18cd70462339c115801b19c601cc0bb8cdf234633640a685c719763e64382835f19c211540658ccf033a06946688ceb012a14b4074823d01bd05360bb8cdf019608c4673801b19c636946129569029a333c0d28ceb0a5a33a487982c6829b08c4673814d0036338caa18cd72ad256dc6d28c250a6a14ec6748ceb08e6160c77d85e719ca1e742838449237d05de065801b0592338a065c23119ce053400d8ce300e655a4aa18cd7056a369461295b7000e08ac0658cd902ee338401f846f06be403c3828091001e3e64672822d09ca0d2c8d182d719bd05de0658cd9012e08c4673814d0036338c03995692a86335c15a8da5184a56dc032822b083a05dc7e1809119ca13948d180e919be0b4c3dc801b19c6024467284e521e505de0658cd9012e08c4673801b19c601ccab4822b08f205dc22e91a301d2337c16987b882ef3f446d28c2500ca55a4adb814d2a86335c15a801b19c6139467280910e3e1cfc2758ceb23be1dac1188ce709da33b433f82ed07ee039c0658cd9045609dc66f84ad0dae0fcc8ae834b071a0e741168cd100260d440bb44adaad2550c66b82b52b6e36946128065029a006c67184e519ca0244393877b0f6608c467384ed19da19fc7b6828f09d633ac07380cb19b247643268ce90c3214cca6e4277aad2550c66b82b52b6e369461280650036338c2728ce509d633ac8ef876b0462339c2768ced0cfe0bb41fb8fb703c6334a065c23119ce053400d8ce32ad2550c66b82b51b4a3094adb80650456023c0f78cc923ce3f0c2e387690f621c241af8ce1083a11e48bf920d08ba339467680e70c3619fc06582770c9a0fdc1d9909b19bd11e66d28c252ad2550c66b823119ce1c241af8ce10036338c22f84790bcd0d7e01f846f2ae508c6118801b216a338a1a9c67d0a2d0b5e1a78ff08593068c0d395508463006c2408ce282e3001c115815706ba33720a6c01b19c605c4673814d05ae33b426a8ce5090245fa0b8c2c919d655a4aa18cd7056a56dc6d28c2502e208c412f8cdf0036338c03984cf099233b46728099219d0b5e115801b19c601cc0a684c72ad2550c66b82b52b6e369461281710462097c66f91a30ccd05361648ceb2ad2550c66b82b52b6e369461281710462097c66f801b19c601cc0a690ce859355a4aa18cd7056a56dc6d28c2502e208c412f8cdf0036338c039822b099a136c2698ce719da339416c8fae8463131c00d8ce300e608acad68ced046233ac26684d319ce339423f8faf22fe197428d423180360d7a0b8c01b19c614ec67584cd09b612b4673401b86a6001c115801b06963fc416b801b0e42337c115819719a6423466e41478696001c11581471fe1006e0b88ce71b4a3094ab495b72a86335c15a85eb003633b437b846519c208c43af877b1f7e339426e93590592186487245eb8b9a12b21a9c4d719d605c467384e106a605c467395692a86335c15a8da5184a56dc92c84ad803633b216bd5692a86335c15a95b705ae33b426c85ea85af05c400d8ce682e3110cab4954319ae0ad46d28c252b6e08acaab82d708d2132c67686f70b8e05c466c809705a603a40378ccf0ec61d4c04887cd24e233920b8d54319ae36946129569056a132cadb84690dee171caab8ced08860b5c0f7873719be0b643ab8763199e43bc04a809919a233940d0841b19d61ba429894190bce18643b2879504ee05c42564763800e08ac0ce817919a11d5eaa18cd7011e132c6d28c2508d255a415a95b70ea701948104737aa86335c0f7808f0996369461284692ad20ad4adb80652042132c6d28c2508d255a4aa18cd7056a1c84116875f1f321c14a2d800922011c860d18ccf0696552a38ec03f08de424a37ec4692ae51b8e83c8cd28c4b1d4c386457780e603a4016845c86ef0ae47e1435f8a5a338a1a6c4cb08c2422a16bcce319ae0d3466a82d719da555cad9434d856a01ac1bb84c72aaa33b427484ef19ca33ac048841b1b563e54003822b034a333c6d28c2528e21e343c78f790e1e15dc39b42d7856a0b742748ce509de33ac6d5809106ee131c88e8c25007a55e480782cf8336334a0a7d5a30a5a33a423984eb00e201941158cdb0a76251466791bb0ec61c143848731059e0d346688095029e03a2167c37705aa0b3c16b8cdf19b233b40d1808f1f0107c60af957c829f18942a580070456336c66e814f23760d8c0ab414f848a335438687730e0a1d84003835f19be053c667836320a607c40cc8cd2829f1c143b0835f19be091466a870d0ee61cc40d181f10696053a0f8c0eb01a607c41208ee32b2233648da8e5d19a50d7e069824519aa03ac115835f04823b8c0f3829119b11896ac385f1807a17b6075807a8bd3152c00391bb1fb233722f3c2b52b6e001c11587091fa240043a191bb0aef0d2c0ab4449883a56dc286867f16f233b2163cce1007e11cc3b8871c84bf333c0d1901e84b311ac2388ce31dee3382064c5a30b89006e278863709c61a24a5d8cdb2b6e337400d8cd304b2034c0868c2500ca093c66b82b504b633540648ce902d60b1c12f90010cea1c1438686190ec21dcc8c995b519b2337ca6690bf19ca) (q (ReplayFast.packedGroup 6 0x288c2378cbe846316a42d18616845f53fc985422b81160acc1498f6c8443320469e41f1862a082491a826f242a061419b419d887210fc29493ee82ef18e43404175807a209a0b8c2810c65053e1108143068d05360e282e31c46389c30d8e14828f06a472c942101bf04a40bc40cf899a069c3db40c585b2473a01bc0fb06ed009e4898939076e0f044934025809e43d200dc4cd01e612ec2af81750e8e3e7c3cb8717095200240524017859a1a34187401381fa43c2006c6710cf213a43194007aa8a337400382b504c2336a003c017003603ac6d28c25000e00946718037001a46d426684cf004e33ac6768cd70a5a097c66e950b19bd00360038da5019e006c08a801319ca334c0128ce3002e333c612800d19ae031438287311f3212048bf85c72b021f12009c017199e369426a84d300250316669800d19ae005c6678da5184a057c067801b022a00dc003802519c603ac03b80c5000a338477b85c72922513a006d587002e333c6d28c2502be033c66d8037003603ac069822b1ffe1c1438687610ee6037c66c8e5d001a337a06fc037000e009467185e31dc5033e01b8007018e005c667801b01d6034c6d28c250456044c087877519ce334c67684cd004e057c6758cd719ba563c46a8cde806f001c1a5803719ae033c2668ceb004a338c0638017199e006c0758da5184a1d7429691ba819f005c667801b1b4a309467391b50226334c3e18cda806f0d2c0638017199e006c0758da5184a552466a8027236a334c0af921f1ffd009e0128ce31b4a309426684cf19d633b42f7814e804b005c667801b1b4a132c26c84d719ce46d4009cced004a33aa003c0072a8900360f58290800f003400b8ccf003603ac0698da5184a001c11580cf19aa07a406f87050ec23e64116834b19ba00dc0098cdb05223364013840519a63e8c04683c8804f3694612822b019e33540f4801b01d6034c00680df0e0a3e64116834b006e1d840098cdb052233641178017199e009c8c89245033a334201bc017199e033c66a81e901be1c147cc822d19ba003400d80eb1b4a3094032815f028e334c3db8405006d037e0678cd51b4a309401e800d002e333c00d80eb00ee057c66e91a919a5033e12d8cdc806f023c046800f19b233443fa822c804f005c667801b01d63694612808f011a02f466c8cd10fea1d72009c00d002e333c00d80eb1b4a30940878cd3032e1d7466e834b0806004c047808d2ac1004e00b8ccf0036043c669819701d6369461280651b19003600d80eb1b4a30940328017199e337c0d1800d1f863f447d6802719ae0d3c17c80131bb1009e6d28c252b3e009c00b8ccf19be068c6d28c2500ca006c075800d0f6e1c140628ce1000e08ac7d0907919a63374122803719a903166d28c25007e0312006c02719be005c667801b019e001c04780910006003c66c8ce5001a33540f9948119c203143828f9905f2552466b40c5803603ac6d28c25000e08ac1af8077236a1b8a006c00d002e333c66f954319ae0d3c6a4875b1e323762013c0272a8900de00d80d52aea51f467140278036005c667822919be03ac003822b0d8e3ff41bc8cd1064a3d6200bc01b01d636946128065000e08ac00b8113021e339c66980270f0a037c01b907902d607c466e8ce919ae0d8429a8cdf19c606641608469213d00de0138f990036005c01b834b0d8e053466b830705fa40bc0628cd9064a05c41618f3919d905c60a68cd7004e3e6401b834b205e336400d8017060e031436380df021e334c0758da5184a019487c822d19aa003c12987b723a6065481640df8036564c00b40c5829a335c0138f99006e0d2c8178cd903ca006c00b810f19a6044c67380eb1b4a30948e48cd521f23524ac980c50586337c67694090dd21b5c67580cb8b0e15e201bc22b000e055a013c0170ac21c1400d8017021e334c0898ce701d63694612802719d214d42988ce319d6132c0cd80df058233741248cde804f11ccac440179b4a309466d801719c614d429f853b19d233ac01387050f3200dc67384cd08e6160c1af844919c100de00d80eb019e03346d28c25000e0444669816b20023ffc03b825919aa00dc22c8f4a804f005c671853519d2336c0a68cd7056a3694612801b01d605c42398ce7236a032c66982590e9e05ac0134171802e338c29d8ceb0a6a33a46d28c2519b6053466b801b01d6179c3a6879d0196339c26685830a0e11248df94fc8197079400b8ce30a7633ac29a8ce919b6053466b82b51b4a309400d80eb00ca0444669816b033616140a481d919ca33741fb83f919be0d849e886d70af2136c2408ced22fe198c796401799b6053466b82b502e21c143c28f99019605dc2f5822f002e112a0bbc1710e0a1e140658cdb029a335c15a8da500363e640038ce7022a132c2238017045a0d2c82d40cb82e21c1466d814d19ae0ad46d28c2508d211ac6738ce90bd614c40658cea82e3001c11581571b4a309466d814d19ae006c07580cf019a001c1a586c702ee33ac2988ce908d617c403d8cd5007e05c40fb919719c105de15a8da5184a006c26b80df0336334c8da956d0dfa1d0c00491010ebd037e00d80eb1b4a3094032806d0bd6339c23480de829b001c115956702ad037e81080030df9032e26b8785003603ac6d28c2500ca11342278469002246d416787b68037) (ReplayFast.packedGroup 6 0x30d60cc8119027a3df439483f90e623a3488a82431cd91b8e0818e311afe040465081650076041474680eb28420cc461a8dbf02fe37ec08d8181032a04f47be872f07ee0fe43858ea31f921b8c7364e5980f239643824c35820604047188d7f186a32827b6c03b01ea059403b4f5f823203c4020813d0e521cb4398871501460a4c7428ee9295a39b488a8ea29903023c1598fc298ff044c28d475b990231fa1bdccfd07ae0dec3ad4f578b62080a7a5c3ab1e893d0e09c8d529e7b182c5ec4f398272071c7a84f338a0605da791c17d02f64a7401880e508ba1522786c1b502f53c2e35f841d1a7a11726a5c09b1a952976368854b14b93bde20e94169dbb06b46944edba7ea00d42d88d249db3198c30b4ed7803a52da76ac9b9027224ea6ecc0f31bb13a061d584789cbb26bc09c89289cb31cc43da4e2382de3f7a61dc16118750a9e04982a68267054c0994e1b85ae1b3270ad4170889369e77d8546933726744cd49c3841e085c01a49ab81f60b9c6d381d8933b26ac4e183c11339376625d84c91359373e0b7813903150a4614889889b930eb485549ab87660eb44d54acd9fd620445664dc586ba151a6dcc47b0b8936b66bc8e2902b236e26d5c24b03f20a9a6d2ca93027227626d1c2c1057a39826c6cc0724e627da6c0c8df137207444e34a0f8302504a506ca0d141d359e1d985909a7f1a8cade4d3d8afa46da696ce3f1e792af60ca8abc94d304445344769832a1da2346c1270d193446267903c82e7067c0b94d0589a23e22666c47f199933ce25c9598987b044c61e4cf18996569a371c36b0dc517be2f79594802f044c00b4ced8dd248da675c37f29c133a607694a299cf0c0c1544ce58072531a671c2cb1f1d33860c0946e80e301c4a394cdf8ab645ba66ec4992a49336e35f94ee99b3041c89841c381f6070a1f1c3e322a91a7e230869e99af04648374cd589ce34b203fc16b00fd334e00f907c99a30574a0f4ccf864e4caa666c4df207d32f6316863309da492265ac103226132c602d8f4a957b03bc8184abb852652d2559c059083e1102552c1b323452a660da80de951f0b4c3149146944703c47d980a28fb3069c36c87d8847b08f4511846b08ce118c65a423d847a2a3c238846d19792a3e76a8473196108f611e8ed69507493475a4a75883a3e7252ec6cd0d261a5c2db83350856265e09a852a921b15447aa45fd85c218fc34145fb921a17ec55e926b154917ee2fd8a5d154a2a3c55d84ff0bfa29d473d899694bb2434552854f0c2a2a0a32dc37f0f9917f62fe8aa50cb62af42a8890c8cb717f42a5860f8d723d0a2fec997154a24340e385fd1576164c27f8a8e8bfb2acc6668a830c1e2af466785fd0cb64b5a2fecccf132e446c88f83ab07a229742fe8a98999f2acc6668a830c1e4f6c55e4ab38c222acc55e4abf890a3232559d1610d963d4c55f86af1566297432d911e999b2a942a7890c99931e3c1a64cbf86e64a741d14cbb8d824d0c19283e1253d32ce0b78564955b1154361854094d3138c06245fda3f229a22fdca8f0bfa2a0c30285fb155a499c55945fd8c1e2af42fe92d6847b08f476e4c9385f64b3a643c2d51dc60e82640cc811836190c60f4c818c7618f460c4c7f983a308c31c8c2098f7344464c4c519c6e37140af8ca6987b138cae04c2781420a72612c66322452e2e2d485ad05192de6097832e93d318cc31689bf85a619e23a3c74719e233ca4a2c547024e4f5a49cc2830405249e7048da902be320a1c7ce61071e3992489c26705ab0b5412048d583660fca413c3ad1e8d1fd60e28f508fcf0f5c16447cd8eb61bba3e2c3d10eb64d6a3e1c3ab21551ee69208a0a8f5318dc33f88250de51e5e2c283fc8f1b011421889bf01491dee24b85128eef132c8904775832e07523b8c16723491da60b2947a8ecb0b1c2d98f3b004205123b1d43b1a52197a336c66d0dd51d76a9d88a902a647023adc40f081a50f4376407380e6502a3abccb5097632ca3a9c3bf1b911d1e04d8cf11b460a5c6d64743820602c239fc655223d1cde26b8585088e541c2aa47218d7a1bba37bcefb0cce127a371c1b705aa0faa346cff91a52055a333c4dd0961197624090b48c9b046c8cf45f1858256822f3c4650bcd17ae26991ae8bd31bf42658ede8bcf44aca3845e384de3b3a2bcc2812a424b322b0cf6b28320e8229fc12924c5145e081910489530d5c28b853f0952129c2ae8bfa89530d5c29f84a90a4614942a5855d1812156c4c58bbf09f615842bc8f21096640fc6c58ed9027210bc561916d182d15e6604898b038e2efc2f185790965178e604898b038e359c72681390a264f1c561457981ca035479684b509ba00c40118d691c8639240bc80af010e11946134561981239ec5c0453f8aba2f5a28bc357266912b6111819c89530d5c2ae89f8833b06748bd834688f3195488d444b8c6613a48084449991e3a342378e88884f0a0415643c9884e12d21c8c21725610dde32a86ec86a3521402d948685af1b443568bdb0c062e2c16b83378aa61f2217cc26907210b5e35589690da21aac3568bf10aa6180c5ca42cf842a532a164c31d290a0dec7f1840c858f00c40118144852327dc09c8ac084ef36fc6bf815b1941097e0d494d484b30c94a1342499b02092469f816918a109260b1815d18810916181840c847b)))) (q (q (ReplayFast.packedGroup 6 0x22545dd8955173e07147a28c2f1cf60ec41d782e509f2185c2e3823f0a3e38222bdce45070639142a58e4f1d5a1b5c74c86d1112a22445dd8955173e07147a2858d185e39ec1d883af05ca13e4393837d0f662a1c7a1857a9d5b1b445ae4e4f8da22cba722c55d104f152c7224591904e0eb418a83fd066a36040c085909c8b1b4469acb5d173e274469a8f449b230bbc17e80e89a6b2cbc5ae83ad15cd331eade82aa998b15f40744c4d989a331470281631b2133166268c64996f101c1a74c73996e058c0b08c7318de12e463a4cb79a6a057c65b8cc70972331269ace45287e393a61cd0d7186f30dc25d84b91a6130de75684bf1a691d5e3ab8c39097212fc61b50d79a6e3aec25e8eae8cdb1afc2be866c9eb335ac6948f58a1a72ea4868cb97257a1b42867c55d1a25209e53e8a55104e240a85cd0b90aa2297448150b994ba29f2856c11d1461427e84f8a86a14f19d4379509f841228c23b1ccdb0ec5427635f87cca0830c1c8204fbf82f20cb49ae4e998da227420a3c3d11d323efc18f838529be4d948c182f5028d3a362c6937d1e8902c608280b081bb03747464f9381ba3e4a7d1c0dd1f451f1606e87c49f3703747cd4edb81ba3b6a658c0dd19610d3e06e834e938703744e14cbd81ba32f2534c0dd14d12a9606e8aa48f9b03743e642f781ba0bda256c0dd0959346e06e8d1aa13703749da475d81ba1d720cec0dd03391d8e06e87629f5f03747d7509981ba465a849c0dd290102ee06e80ba818b03740624acb81ba2b2a847c0dd27e1423606e9156a1170374949504181ba410268cc0dd1a31420e06e936685e30374178508181ba50ea32fc0dd0cbd41fe06e943ca0fb03749e64d4781ba351a83cc0dd280141c606e93f4a0df03749db506981ba4ec2195c0dd06553b3606e8ecc98d30374634502b81ba40aa82fc0dd2399417606e91a2a0ab03748e8502981ba40a2829c0dd2265413e06e9128a0930374867504581ba4112074c0dd01d100d606e8034a08f19541408fcf0dd5410e1d58311253140f609c929a8d6f163c35b8680a07318044a750358b5e4b1a819c1cd063e047451892df050209a49c68bb6a06307349cb4395a5fe0e52816c2e3185d196e360865aa04f0b8c1678a26a043434c659501f8da22ea280ec28d27320b44376501b8ada353c7a98b56a03316a4a1b4b298b1a15b47a98b28a02f4bd44785009838a252232dc0dd07ae196a3f3c6c10fcd401ea2c8682a00345643664fcfa1c63f3ca2f437b81ba1b041bd4fff82de028467f4ffd8142063a7f8c3871e053fbe2d486630c693f8e352832520fe18ba7efc281264a05c27eec6a71faf037482f4fd38cc646e27e8c0dd27893f3e2d7948a9a9b198c6a64b299a9e2ca27e4c3f7080207146c049b7873a05ea3abc75718650b0e16189b6993f105c2184c5d882e406262dcc4118ba30c464d8c9f18b63292280c5011f213f1e2328e489f7f0c7c6714d9598d636540b18e249f7730ac68f81630e8d3ed626584469cfb096c8ba40e1875a39f477240b7816e01e206ec0e101b937060cd81d4912751746e040dda452224c06e8fb49f6f08148c34fb586ae48fa7d9c5a90cc64a9a7d3c6a7073e52c23e2c3d11c7e1f127d1d43b0f993e86123950e9f3f18b431982d329613e761688d3e9ab718e46ad86809f374d549494f0b8d7e3c2c2a34f9987d234a23b1c7632876446a7cac3e106ed31f625d87be84d731f41354d1d9a3a06140c18d689a3b001c0c08d1c9f2702549414c7d98fa061c0c08cfe9f1f1bac1fa45c9aa5e00442e44d0d811602446864ec384b20e847ac4e158b0e3852747c0d719160fc2327cf892aa6133c15c867f0c9d070e26781c29ba3023c04580911a4d22765ff8c171826303c44e8bea99f33b0c33f8e8e8ea72c4c5bf83ad169d0efe1df875319f212fc6e84f89899e19fc2864f7d821e101c1874f7582e213a48a742bb8b464a0213acb5b139e07345ce41ef83de0aec13a4f7199c250ac7b64f5f8b6209fc3174ee982c6411a729c1631ca53a8e14082aa9d1b025c9294e85811a41a270ac4c901fa05248414dbf83660e6a4dbc0ed24b1266e4cd899d136d356e25c861c99c70f441d04c359c2a3c223dec6910dd6043424d93f28dc70dac16a413d899e1ef2037cd5b000d015e6bf9421027a05fc6fd806f1e9a0d241a192030646015c74682a52392090c69b8e851cda01040c281ef00d21b8c20a93b08dc7046c04686fb0e82435c37140579e9a0d0c191813d00ae1b8e7518173836e055a02bc34306460d247a68d7f284204f40bf8dfb0fae015c69b818502e63a148e380e302ad04f609e8f5f06910d3e376943d0ddd04f61a482151afe30d46df9421027a3a348e482431d0a39b41a786e321fe3a8a371c1ad080e0b2c67183eb063a1b041ba434f84aa09da09ecd7f1a6e010461a8dbf28420cc416e813d03e63ba48e385211cda038c751834f1ee237ec0c28f75081a1b8a7bac119214e3e6a7b8d119068504f669b8d7f186a50841988e85027a06146fd911102620d0a371cfd704ed04f614980f11afe01046df811901461c54396813d04ee0574a88849d1d79015e02b86e3015930d66bf8dbf1c625084198834906861a8c61a8d371ebf015c3718215015930d60cb8159023201040c380ef027a3df461a872d0e2a028c1478f5f07f5) (ReplayFast.packedGroup 6 0x27160a0803493730f341bf92ec935f0adc067490d863a521c486812706e9267e1ea80e8931b41c4692490da0d2521245fd2f5145d22561c29421063e3cac10d888d8282426a430ccf91d79209e18f838523051f0e0e288808f6716a498d46b7828e147c5df8ae7165e2e7c5c983c187824eaa34ec51f165e2b9c0a38bbf16ba2e7c4e883c11e89188e0d68f6103b9164617d86411b69159e1c287d68a3f0fbc0a391fb15d114761f78b3089f347ac14543cb864a06d41d142c9a53a0de2138c1cd1aa105d68818f16828f05d4308814683e30b447e7414782ea09d40f8827107a22e1c1648a3113a2028423c936102da051c1d7ca87264625521c9c3d10d820e4c88f414784e2051c13a42c983e205d413a827107a22ea4181948308f24b6c5db8d61040a0abc08181dc84e307c41388a3113a22e1c0508b9f165e25540e38b9302de0632138c1f1112e09d40ba830319d62b9c138948308f21afc3b180d30206331a138cb2f172627440b787c283e309d40f883d1059209c4360911f25de0e4ea6b918a84e309d40f8817507a220841648393075e173c3118270875f09d40a381f0872709d45cb89c90726164453f43938a3e1b3c4a642c982ea09d40f883d119d620848fd82718b9e2b820f8c39304ea05d413884f90d821cfc1eb8ceb05920f2c1d78a2514f607c45c843cb82ea09d41eb882113961ab41e586ca89f309c41cb43af964a24a42a881c716510e5e8fd8ada84e30e4c13a8175075e13e439f83d719fa447c410856d0c6e33ac35b87e702de32cc34e8567072e02441388dd70bf6221c5d642718d3220ac5168a2b04e24824627851d009616e235bc17504ea33ac88f86370e7e26346b789cc8c472a0497a8a2a89f305d48fd84f88af7195435f81e988f207a437544f9933e2b7448b8551038e16342b68f531a9e2b821d7c39304ea05d443083af0e7e2cac1bd8a6125ee33ac50843afa3f62b121c9cb2704ea13e453f857b145227245c6831502ea05bc91a83af072516464a683b1117d15ee18a817506062e344e4816f229209a41c98ce705560eac9748103082113e613a851f0d5e0ec436543959faa2cba13ac275072a25521d7ce8117490e561ca817504ea24ec4a58f450b9e0eac410894e872b05d42e785ff139509d60ba8275072a15ec5ae8b9f075e13e454343af973e071418f86bf258e16541d7939f07f90ebe5c98b87208e2edc253862304d24b7a1cac2750af62cbc1d782750af62e7c5ae81c503be05d42c88a3119b62cbc44b8b9302de3d446e4913d026a2b9c04d8f9906fa05ec17b8d770729164613a857b165e2d745c9816f1b920b3c573457b84ea05d42bd8b53038e154480d858c8af705d413a81c50d7e0ff41d585cf10421bbc5cc856d121907a6a568fce82eb05d491d81e88acb1d1c0b18c2a8a3f22341bd8ade83d307a40ba82750a3e15944aa8a870272205419c8ae719d6427a2b2c6cd0d2a1aa435785910d6e15ec9ad856d0f664d142b247b394ba295235bd021104d164653d903d129115ee52e8a608a3f09d42bd851f165e05d444b837b15ce16441d5838502ea225c84e4591a15605bc5c9457b82ea07a436886cd0d261abc2dc8205290a245c2a88adc8a3f051c0ba4357a9861bb213ac9d107961b420f4c9c9175207a453f903d129907a60ba888d06f62b7c4a686cf172d05d613a817503d23c0c4dc835714da0e0c49d881515a10d5e13a8ff103d305d42c841cfa3f629520bac27502ea3c0c0e78953139e0e1c542881507062b920e7c1cf04ea0d5c0ba8f030af61ecc300838304b609840f48851055e0aa404d82690a3e253c76789508a3f071428f86b7032204e453c41e983d2245c80b890283d3071408e81e88f67271c6c086b709fe27122bdc9c9129a0e1c1c18a7f102a2b7a0f4c9fb102a280a0e7c2751fe205d62bd827506ae05d486986d703d2073c85c8955150e2e7c27cc1391e8e0cd4821927883d30d5c645831f21a609d40ba86d7039e4b1c2ca85b70b7210ac102852b114e050c7eb909b03d22e1c5db8d5b176107a68fd85cf09f2253a0bac1df139e36041e58e330c2e096c127826104ca171c7028e131c4a31dc15a81e905ca05d21abc35716321ecc5368ed51fd51ece13a8ff106ae164649d8b5d24d62d4a1abc27506ae3c0c1c188950f6626bc2c8899e912b09d47f883568f671ecc41383ad1b920ff40b79008904f245ca238a548f6729845628e5d10210d5e1ab857b97762e74935895286af09d41ab83b1079615ec393cb2f12aa34d40e2811d14620b3c1d7457ba3f61b3434985b7085614ac09a90b909f224a44a58d53129113e62a88fc9204e2b721e5c9d111be15444e343b197524af45cb43579d321b441d889551a6a0714167835687631b445978955075f511c54343578da242b213ac2750aba0d5c5ae4275875e15ec1e5854b09f209d41d8894b0a3f07141fe83ab023a3d0493a8a270c6e53245cd938d04d24d0492e8add102a29f227cc51f07971c9c2bd83af0a960f2c3688bba87971b5c0e7c38d0da222544488955173e071473d8f551e8a073c20084f90cfe069c15b90330e4a2a1c3bc881507951c9e2a58e988af715742a5901e875f15741d7427584ea3a345ce43b1839a0ec228fc54b138e36041d8c58d26fa0ff21d7c54b1d5a152c2bd81df1c9e209c1a58e990da2)) (q (ReplayFast.packedGroup 6 0x11cc2368c8499473adc6f08ca28c4b18948ee51019cd211a4736400d801a18ba87ac62f0c6202647eb5005a9a63a727c5d0f51c613afe2378d369d1703bc7c542959caa348414a8e609d1303dc176900500ed37367458e8908ca323a6dec0d301c6077263fc4df18fd342e01d8039000d2ebe6de8bae999711bc2328dcc9227244c2064c9ba38a021c0a1834895072a0c64d8d0b194132766658ca108ce3272665c46b1995391e8b6821d21da391a652cebf08e632922d5c6a50b5616b487fc9c5068543e64c58c09038e27e25d7cbaf17793aae27d8bd499373aac2308c9a8e6b039c39a50f588de38aa878c1110a3143b62e18e250681439e28192c0976b2ed45dc50e5a11a263286bc9bd02de2da2865d1951a36423a6b3c1471511283e6b38a0f1fd542e631b9336a15b17e4587cb0f0d9942ae1028cf6a13f10ac26247a9839a3d149a884010a030eac3d4442d885a140284ec32115fd375604b80931baa0aaa57fc6a327323e743764add8c761292492c3a72a56037a490c6d1124a47ec490855115fd24968fd8add0da242742a586cd07de1ab4492891f066e245c21d8ea6a13b47ec56e86d1123a1b342a586ad0d56247c4928337122e3a9c2158d0095bb1b442a8855323f6152c84e8add08763a9c36686ad15f9427636885510aa647ec2a58afb15ba3404366842b0d5a3a9c57e4ffd887241e250fc9bd143e3ff45b0430581a60c1469f82a8a1073cec96350818ab6410e3518e9908a241e2662c57f1989408617f9020a0673b8c13346418c820aba813c20520430aa41578ee30c81334e66992c324fa2dc2747c0ed1d1d34f669e91b2972316845c843cb87be0f2a44acc8b112928b63518a2c9f1303fc7c44abb81da2aea71fc0bf1c7d032e26680ca99db03f467641d781fa075a3bbc0f50eed407e0d989b69efb0b2c7be4d3d8d7e34f25d5c147175534360468d0c9f3b0e647ce5017873a535a225c44b0c5d08be1c0822e8be300f42f85015899254ca115c0f1045514de2768536827b0ae409e43e381c60f8a747c04521d917a623485e88bcf00fc2f3464d82d2193271fc0bd202936ae07d957e8027066c00940cb8336032a00dc1a1003533b626590ca83af066c0eb44ad906e12b237fce3f2105083637f820c99a726f447081d113cd305627e8ee69823050c84d4b49aa564c5a58ac055009e36ac13348138d861a944099078930f0abc15682ef05190d161a285f9059e180c28f8f710a3e0fbc36886cd0aa61abc492496f8aa61b42486c6bd12dd22e60a793868fe31b0c22a86c58ab64f5a1a2c5f90bfe0d121a8c6030a3d0d163f8890d0d8a0c7411f837d06ea0d14a428cd3290a081418e86c506fa08fc1b883d706a21b2c8b086930b7230521a8c6030a961f841a847f38c06051a1a2c90d0fe21b1418e837d047e0dd469285ab02a60d143019016868b0d143f9926b117124363f8890d162a1b324b7cd1b0d4d2236645831f111a5082486c6031ee2147a44cc5ab258d223e06c8e8e8fe325bc18e86c506fa08fc1ba8fbf0c06226480b948519a61fc48b0481388b217ca3f8c31d0d8a0df411f83710d560eac2a58351111e154c40987f0911f204c447435186a20c74362837d047e0dc44868d1b08b222a467692ac91330c74362837d047e0dc41d59017290a26e41028899130e1b2c9d2869714962d248f68c10930f154c4be8d61130d2266a4288992035405e1be90171916406c7895017863a1b141be823f06e20dd40db8ff328120fc406c901720370c74362837d047e0dd40a9919520d1405e1be9169288a099a804c073213525be301851f1f7e1b442a6855312ea23dc4b793ad12d50d1683483449fe3086c02e83489f9f271483483489f93116474c4fbf8c06051c7b8c3370da10d1698d9329068a16ac4e243378a9a0cda7b0c63b28aa1a0a753c4550d8625142954403a23615f4840423985ea100c98742038472080a556c55b0d86115474c8945068509f62ad8aac840709f4101472187a21c8232fc2e3184d144627186768a1f143c288865e9d430ad49214a23856a288a6fcc57f21112c1635786ad160935e66fc8ea119323a9c7148d791eab157c7b8420f8042083ca2b465f8ab6197c7a3c6bf01d243bc2bf85449e7f3cac0bc4f37a6ca537c96d87888cbf34a432f911a9e570f946944a5b8d5e296a45bcdbf036622dc1a14ed586863af621e843720f13ab601893d69d330c8c9eb464f81fe193a3ecc4db0fb13a3618f8f131d1a235479b4e8d863e3c4c8a383a09d031e5c8b04b9997320aa273dccd9055d397608182aa9c9f10e401a47979e920edc3cb4e45836a3efa712c43906422712709c31f029e426a693c4a704de02846934e0584b20de26ebd4632186372633484b08cc30f9c33087449b0304d49814d77843a532a6b7c3252319087e10f82130069356e06980e70a3134d68f28f3f0a312eb62ad8bad0a8933e62d193ec998f06ec2c04bad83764e125cdc6c72869238e47181c5039a25b25ccd2e905552e462d28c34971b3cec9f64b5385fe2142594c3cd27652c66a368630837b05540de4adb81a203542c04ad18ab614aa562c50f0a2203a2530c055055d28be1ee83df01d128b61b48548938b050c4e24a2b827207146af4a27888214aa508c1bb01d1280e094817c939b0c941e6929f25dd272e83894330289) (q (ReplayFast.packedGroup 6 0x1a74018821b067a224c069830b050a045434490f491270fb4476802711252456a01862c912716bc2148893188523b62d782211402149c2148a83112712bc28a41218b5e00c40ef815701c603440728285015a18cc090851512e208f4417833d27f51b169f5889312290e1604180890422086c73b85af043a0e1418f888d0d8923960bc91808fcf445c84383a2870b39dc018820503be1f9c1a180b300e613f49198c9b01a6034406a8285070913f601383ed03be05f44768d1711ba237c47284fd1dcd01ce73b80b30a260d0c0188157222e43a40688c9b133601cc29a852a93370fb40ef92ab0d3a20bc6a38d79105e10ac2de8a0c905f0fb46a0899b18851f9e73b85af067a1ecc362c6a70d72185a187c30f29ed18d60ab85810a910e162c086a50d46152421184590cf218d2044c34906820c844e283410d4a1a8c789808908463e7a044c3410d460d242928e98810702243f380890d7e02244178083070a084410d821d00ae1b1401a9079258e180c79d46c580ae00c422886c4928f1afc33493a2870b0e14044882f00ae020c108821b10a9240683c92c690ab156c73b90432069201660b863b181d14865eb92eb13f100362d78633001a108c20f8d5b093d090658989f717ee47e45a7408980ae184c1c2824106860c8c0418215290e022410d94210422015c82186150a961a9442a86230a421cd430190a321ea4f24402875b23361a0a42ac6150a96240430193c9100a1d6c42a49019202180c47b490185ea2ed247bc285001923d612e849e848716bc87a8f0f0cf1090612080830436084402b855b11ea3c8412183d503ba03342c0875c84870e14041833d0d8e1034121950c91eb0e147b348ef9ac2461c60c433f9106294a120c241067d220e4fc90f91aa22f5a19fc083105e08441c2805702823f3c2ad8451081a0cfc8438f211e2244b2120c2570107015c1c28341290a20bc1208083093a410a120c057070a0d04a4283211106099c3018240900b294460f8b4f162620146114883870a0d0417a8057290a20bc1a488831e42418c82f86a3116d23b647688ef11ee23d41e0890091070e1417a8307290a20bc1a086a30692521402b840f210e220c7de81bb116f1514242854891073e8c229857d0a91015e1c2805704ba220a44ad1030a8d220e02b83491f9653022f3c0f70bcd209e04c80931872220a2b3cc39178d0bb687f8b1080af0e140fe82ed00ae35dc2b386168cef033406b81dc8acf35dca428205063a406c3d983451196358446142ed870a07f417644b3a1f61512176c2ed00ae0e144178e470c2d0bb61c282ed105e11642d5931b06460c847e742ed85da095c41783850b564c6c3618e99112a015c28983490a4e17e462b42ed80ae0e14176916d0ace12cc30b45679e42104a259c349043620bc1088567048e0d0c83c83230d4a1a8ca108349102612cc84988270f9a102c7cf8dbd0ced209e83c832302e63fc2259c4590852103425984130cc6188a176c057070a0bb4190833d04ce209c12042d581a20fd2120c2d5176a0902413c05705da0c7c1c28143105e41e435181410a2617e422c86b727ae149c54142ed8282050c4178f5b2136185a02bc6110612015a090cf2d1cb645fa02bc12100ae1494a4340578242148c1c284131b7a10340d6882707ea1afc02b81fb1b8d015e1c2840d104e22dc0908413035a36f41fa86bf05da07740668f21207e414c33e83f70c12099c35b821b03ee085473b857b1aaa2a0c2969103067a251c02b8ccb1cd5015e68580570892472c15a8dbb1d11251e62d8056904f0e14090852528410dee01f85e882430e142068413035a07740668f2102425214a43831d0d8e0dec41381531a4a32c4212928a904f1b1c9e04121870a103420981ad1b7a04841fa82ed0d7e3c8481f85451c321a42176d0632882055a090c385284214a41c284131e4240fc348840d035a07740668f130422091c41380eb1b7a414c0df867d070a5084789805b1f0a3cdc18f83f7028239dc0bc8581082a0e9c5478d0d02422e0c1768c39170e251c2a88b8485db321415a82ed0ee6314c23884731d5d314e650846d18a632e42668eb897073ac461c8b82991f34e438ec94912ae15bc4a5412199221c746478c951d2e36cc6fb81a502423ba264ac03f00f61c1c3a88c3908611c7674a8c971d3a1c7474d4c919b0a324423884731d25324664a846d192136168028c969aab4adc01884b48037046c00d4ca98bae280264ec6c31e4e251262ac41d1e3d310e6218c9d08ca11bc7654c439d8e32a42348ec482bf31540af8dd302b2310a6a0c8cf1852119468480071a82060c6aa4d6589722e120afc15b02be35025c1cb85171245e45c14c439886311a6a1d5372a7236126a0cd6308ca35920afc16502be35042328d42a1f703947c24ff18d46204c22c8e190a913ef6a428f1307e932b65dd8b8709fe2e7a655c4b3270243ea651d3831f7932766558461195925c67f88099083e39da4afcc9d194513f64af897109fa256269cc8f1128e34e446f50ff984227d45a68e2317e93ade8808c829b8f17fc16a4ccb9cce39b438e8c8298ab371c6658c548113322c0444c5795061ada62acc5718a92ed66de840a975f2ebc5da4e77a0f243fa4afc4fb0a06257a0b1ce6f02c636a26f0d5a1201e03b469b4c85990a32242388e76990b) (ReplayFast.packedGroup 6 0x24843ad85ab18362dfc589921d184516ae2d589211272308460e8a5326ee2e0249cc9210eb624844c187e7266e1ee23f3cb7d274228823edc7e71292020c00683870fb6085449c899b13fe28065a88b8129d22c5a4ffcb1d250a2dfc58994e9169d266e5bd8b0d29d22d2a3edc00d070e1f9c4a480831272038658e91c3163a1f6c4c1928514a22dfc5898b4f01c2461a4c1cb7b18362c349df8a4c92732524587423592720a0c11a8b4892e32dec4f987c3161925be88b9181036e0e8a3f3c31f1916009c006808304b6093c8ba87e7114e050c7eb8939138a156c22887dc840716b4101475792422d445c08b17280a3b922d5c9210b562c2460b92af16ed0efe6a1875702b60efa4acc437138925263018026922b45fc848862c91db2bb45b183b717ad1f6e52487db11732ddc58483b7182d21ce5be83b716212016073884b261d1d1e3a3815b18551f6e60991bd16ed19964f78daf16ed16ae4028c12804f00341c380270c2d13f62d588e685db07344b94027801a099427e800d04b6229c13083870106009c6458e12804f0fb434e8027114e144c3618665068e0bb476b8523055e3a6402c900885db0fb4621852b0bba3bec3ed9123124212a4176863b180e27dc7a28b7e8ccb1b0c19d8c9d117232a46214027963a25bc01344fd801a096c0418387114e13f43328c8b063e30448ba466592421a7417688731a0210bc41744fd8a2613f418f87b289fb16a434e84fd0a520d1c3518f9f20223bec332901889fb0fb42d486c30f663e7c19d852b1df6152c27e8c428cf719ec34847eba2fe048401987ea848716c41214883887e3ff2439cbcd1826292460a8b7684df2d1c1378a4884873f5c121809721e920be4178b3490cf31ac71084651c3d0c3e636830f1c5521964c0863d1315212e07392ba905f2d8c5768a35248e2f4a409c21d01911ff65a18b75075a2c0a33cc0d301aa19e2121c6711fae189c06c82428fd716bc48a47e58dba1b6c99693e50ade4abc58047dd8062150c631925f23011f6e6578ec908de3b4236ac263055d1b16a8c82a88c6b34ac8194567a3f62c2a299c9210eb630745bd92af161914867708cac86870d0c35286a30a5625c47cf433d8a42294a044c5cf130501ce0e381c516e5003603986130ace09742998567042a08440398083067a0d0c0a0800d1916271421b88e501a2039428c845111e9003604489c5086e2ab4228849f128a356c3508285085200349bf433d863e0cf40448ebd0a5516ae4b981cd1285159e03983410a660d240a186a32086035c901938481130fb404445338ab601ca0bac53302e913f63688b1c87ff30e41ff89d8861f11947164073810601cc0668c8b111e326c044d20301b6035c0ef8581011231ec6e1884b10ce219443940898fb61fac3fe87dd07821f92039c07323060854351882f06421f5c4e28089127e1b5430b86a31f91022631a8073811201cc041830e80e713f40398349068614ac10d86a306464f6483c4073828201cc27e86110112020c0ef85ab2a4a159c9c18157044116ae0a08135010601cc27e8611011224840ef86c50ace16ac12e82208d8b01cc27e808906821b1464d80d10282055c35193848acf248449b89230636159a2d5c3ed03be43a40fe88831c762d042d589728d8b050409a808307da24840ef8341062218442b38883044243a471d8b410b572f845b987f513d513f604180730112077c4768211043639dc018852506860c4405986110ace13f49c181572466043464d44fd8106086c10e821104ba077c27e92328acf248401388ff126e47b44c244fd8062081488b85310a6a266a1ffcb3517861fd45b140738112020c039830f863e5084746814101c62392039c30f04ba0c3c108821b1cee00c403983ff068614ac35193d887ff086c10e833d0062426c30b86b92206159a039c30f0422086c73b8031043a020c0ef807307fe48cc05984fc87ff0c3c10e83ff0d861b121ffc30f067a087436285ab0d4d01ce102852500e50c3e041808903be0d241a088a702861a8c1908fcf11da24fc1ff830f193650e440986d50c2d0c3e1878220927f1a9471285c487ff1b54013892111fe239c4c48973128607341ff430f9f0a251407180d108b20c3a441c9ff27d2220a409c251102523b629283488d8b157430b408981121b14417c2150bfe4082362c08923060c843eb81431cee1a8c35286c5105d223608582ae905f2514211845708b227a2362c0890c6b14943eb45678d722512090c45d241a45fc0738b188113022412e8120870b25ec95e896a82430e14044821b042239dc09086112842020c018831f11ca3d9463185af0d4e1aa4108821b111a321c3f3821d03be4e0c31a8423140210741108c8f03be088412b85670d8a0eac758854d13164ccc4b346c59922077c11086c5105e38ea2b3c56712b2499c4b6482f83be329444988e907f220ba449cf8b18d920be49e856f127d18d601888e527063d9463187e70b5e077c2a1854b0a4e10a45418635105e34e44a5856f129120be6318dc3124e20bc0d983a70c52314444985cd2449224e8b08bb0905f0e8463d956b0db2314231acbbf17664bf45744121870a07f40448211043639dc2d78031043a020c0ef869d02fa048448a8971095e108c0598893068620bc35193830c69224e10885af122a108c041821d03fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185c12d83470d4a3e7c04c89719d7a2b424b7c5a312de0cec353496f84b654740ce494987fa047450b83ad14151fd640d87f910de21f43fa88ae927327045b187c31aa123b65108a1711fe26443fa8a3e91cb1fd45fb42418ea609023fecfd90ddd06ce0bd81b3036a1bba31ac37d0d7e009a1a0c937075a248a016c02d059e24840138635184a16a4331834104961ff21a0c02d042a0b3c49086350bf2340c01385ff0c06147c47283410fae198c61285a90d7a0abca818ab300aa41e421185f304a22a0a472c02d059e2484013863511c730942d48663049e1ff6953845929191a7601a81270a8918d6016863505fe1ff4016821506820c843eb869d059e248468180270d9221560a188550c2d18d63fe802d059e085415786352a2922e6a8d8055084d1ff63fe802d059e248468188b58cca009a439c6c50c6618bc0118dc88ffb00b410a83470d4a1a8c8ba8083059e248401387fd0caa0ddca2f94e30dd51ff63fe852b0ab621ca441d0d90dd521ce34e86c90c2d1ff60168215068e1a941678921004e1ff432a82ff18b218b23fec02d042a1b2434e83471a063af430b469d805a0b3c49088130d3a1ff468190ec8ffb00b416789211026340c130951504fe1ff234ec4ad005b00b46bb869c8dfb00f437e47fd8872271234ec02d1242168c409951d004e0d4644192c6868b01bc6b6402d8d3a0c7401686c91a4a165436894cb040a184c2dc838485b70b6c8284243848e0c7404186c71a4a0dd41b885af02a6223c834402d8d3a0c741a2869d063a1ff41a886d1299608441218873005a16cc69248739e9a08440a086c7063a271484c82050d8e152c18e86c91a4a22548818595254616e477a88f50709090e1a8869d0ffa3d340a08143063a090c69247fd8d3a0d4418e80830d8234942ca87fd040a32ec7a68247026a16e41b88cd307560ff458f90d7143d201636083e704760dc23fed4cb0d390d161a285a91a491f7611486cf8b2e174a1bdcb050d990d2620b837a86870d2410883428d3b020c49086c90d9e009c1a887dd155a3dc434e47dd8da2128e36691fb0d5a2bf42a8891e86a30df4490802706a21b3c2bd435186fa020c3688921004e1b3c251833706a1128e2a589210d7e128c332852b0856251c8088f9f0b2a1a941a382050b76334c07083fd0fba0eb448e855115f5199619d81410cc91f9677d8c2483d319540f447dd925e2c7c5a28b3d272a2852367c31f1916009c3678f130422086c3edd0351ced1b3e013825b22ea322c18f88a70ccb050c7eb92c681c32dc456b86cf1281009e013860901c119660e881c513d50cf63fe8ac915a9038600683870106038401386130d3a17fc5878b1d0fb61994933833c876301cc3e181d113d50cf64c0897118390a0e6078bcd181a305c73f8bea81c3038410a9175004e0bfc157805501060c7c45380af01a22392070c0e101060a0c19e831f0ac20394402802f11c90cf60708b0f06790e161d8855307090cf6013828301060c7c32c8b490c4e09a431b800d070e1f7410286a70d521f9419e47dd863e45d409a86a7067e1aa43f246658cca25ea3edcbc913b23d145b14665917219923abc9250402082a141c083001a0e1c01380e10c26182412d8265050645d418f896f041600bc01988e501ca318c92d85250a85082e993820b01bd189645381431fb90a0e0ef9175063e25bc64588a7028643d47eb86a7050618b435489c50846351c3ee88e50a964e0c365831b0eae43e43e188e30c4a499c4768bc926662f0a3e1c94300e627023abc23507db2d745df888115cd0c6e0ef8cd3175208d66e988b508de3f1a105c0e3050e54aa070c5ff004f082c006838701060384490802716fe308c589875b255d009e041800d070e03844908235004e0874105831b1402020c11a800d070e03844908b1d07d90c6e4908b1d06361d5a3dcc2691d9d14ce5db8b87094e2e4a11ac235001a0e1c07089210a66262c4fc81c51842082c3ad8c1d0b360474529898304d2187a312c9550b572b9c3e189d08a6703840418921001a0e1c105875b046a0c7c29983ab10e60edc1d08b0d04d24ee2299c00d01c2020c1c383ed84160c6e9428532846b020c0708921001a0e1c5be820b16f6166c5c08ad90d6618ec18f86dd07560e8413494ce841717e401340e1810600341c3820b01c208d417cc98916fe308c5a79413038a27da070c083041600341308387046a2c740708b5117022c5c18d91bd14a60be4a8a40e1810600341c3820b046a2c7401385f910260fb429484ad237a03821f6cb1d250a2dea11ad0ad004d082e0138813043a45d402e80830b460c7c11a951d0282393a070c7b91499009e041800d070e25243ed89210eb616ac58e802718363d7461140279292020c3ed8921001a0e1c3ad85ab07da2c74338802701c2085472f828f08be0cc41058261049e09947488e75195e0b9401e862500f5082e1c3808306622df45bb938d04c20994748820b195d038649080e08b57252404187db124200341c3875b0b56260c1348939183e4e346094939810600341c389490fb616ac4c1826912421d6c49c8c21271a305a49cc083001a0e1c4a487db0b56260c134831f12421d6c49c899b13fe2484920938d162127fe9c68c189337303c9bc8b089307085418f808316920bbc154493992422df48c68b7a8b57) (ReplayFast.packedGroup 6 0xbb62108202859f175c22242838d820de429886ee83df40bc7e281ee84e3259c253896084df45fc906863084874a742a24241979a2fac2538c0e84370a041c39046842b2d8c5be84a716d908461d18a990ddd080e0fb910883e318e490441db8caa1afc23c837703e21baa0a1d1eb203904561ec9442816309a425090c28107034c17982d1173101ce0e39396805b11e432a83d907b62b148a54027816239e4348400d801a00b46458115001a00b418f80271132322c0398083042a080c4e24083805a0c7c00686bd0ea616a43534073805a39f4a10402d801a1804039837d063a003411f930502fe05543618371059e00b40418143012e0264066888f103620cc437887d0ff222bc7f781db038a05bc42e88ca8287003408ac31d06fa08fc982919502a63f42039c0830286085408a8135005a01ca0a1c083001a17fc0168143155a08441214115828608443eb800d005a020c55686b70bfe04520a1c21b067604d4013800d005a020c0a081430fea243210dc00d0bfe00b4006826f0bf209c410a821b0d6e020c0138241042a0d1c190800d0d8600b4770868705ba4074a8a4271804e238c006426f84b6003401680830422086c121c1150d6d086e45387f0842317e4006420b80b2261a0dec281124905360748cc507d206f2039c97100e60bb416e92d8822b04544e0894316e62dfc2a790e6822b1a340a640d9819a021a06bc8651311003606c80d728420c7c8c18f130422082c08a82430019045606c80d71e260844645942104360c7c8c187db0415035e06c8115001a1b1c18e802d0106035c2ad86151e9a04d40a081430fea09bca658fd10422114444a875d1dea23d2137c00d1e9a256410894ca81af03640fe80d701b204540068083059e00b47a681351aee0a0c31a8271067e196417b859706a209ba17bcb4b13e63d445f7426f976e06765c38e7f1725035e06c8115001a020c167831d005a35dc0ce8d25026a05040a185950b5e16c47eb8441241e3c3c06680d70b02145404392ab0636225c1a88634843b1a24541419d81b23d34006411581b204548c18321033a087457f8a18843b036408a87d7026a460c10a82cf005a020c3e181430fea24fc8408616833b045468182cf01b2460c352821510e609ec04186bf06ee1f5c19085690f86215208ac19d005a15ec30887570c12336c06c8083043a536c0ef8343063a20147cc82f701d209bc0a3850f010a0452137c343063a34942ca8083043a00b40ce86110af604d4304826f06a22dec9338b6286a333ec5e489d9166a354c5e14343810600b40ce86110af6182413787470647184c0a3421d81b23d340ce802d0af618443ab860901b208740a380830e8e09ba0cec0d90f8600b41a1808301b21d5c0ce860d04de0c8c10e813506a2532c10288ee86a323b44c188e4843b156c76a852a833b00b41a1875701b2067418e8d250b2a0874137814719f62f545e48bd11e662f4a10ec21d0b4a169c4e29168833b144c0168343010603640ce866504dd06760168757010608740ce8141028642341a894db026a1afc6aa83ff04e10d0e40986150fce0c7481a80d9005a020c69283430b621ff2409c0d90fce35dc3e186168ffb04d43fa89c48d1b196434647e78d7e036401680830ad21f0c30b855b068604d40a08143128a1fd47eb845112010d0e2ad83428f87157478145698b46204ca8e835086ef1954441837684df2f346078b4713de2fac137816f0ad109be1378c0e8eaf232c40d886f1066228443488ae8c4b021424f40738c4a053403984008ea71d5c963468d87fa25243a946658e8e051a2b2cd09297e001a256cd45246109c61388942870f1a84a2f427191fe2584473827112e503662b280d9095a0df401386bf06764b1c1c386130d1a149444a8c34870f05040a1833b06fa009c96387c30d7e09841c386650c2e156c45b88950a8e16cca3f95148f8720dc846456586fa009c06c802d095a0e1c19d826504c2096c04194db0d7e1a3409a92c70eae0d044768565029a250a2b2c5650a4a347a3a3c82f19f6499c2cc8c188ccb3e147fc812721d2038c07290a686472dfc5bb87e716f50366256825b06fa009c8ba80d90646286484e834686470df401380d90d7e096c256834706461d1c8ba826504c20e1c01680830cc91d1e87487fc8ccb1afc1a08cdb0c12184c0a387c30a56152c3a381df0c12184c0a388b50756199473c80b302be008c92d48b58dda1bbc344852d02bd1f0e2918f0a8e8f250c4b988e725a62582332c665144227045b187c30e8e3542332c65907f913e685784210b650d067758f730dd905364b988e706823d1206cc37d04b603641a3802722ea12b4130832115fe545206cc08303be12b41be825b068e45d435184f9005a0e1c1308d5501b2067433240d981b2036c40d87f910fa20cc46588d10cea0532176c625032219641764625936a53a44d444ad86fa098431284ad240a22d24b8c9c116422db43e18f5092df0d044a144ad84b618941a386a504c20abc1be8027095a24e632a869128ce18b2256c625070e12b412d834704c24814332c9710c2d12b625686248c6b24e4510462584b6199431a9175063e322c312466586fa009c1c3802d010625bc09a87f50cc9260e8de8983129123964fb8b4f131223945bf49838cb20d024b7c38706fa009c31a81e912de)) (q (ReplayFast.packedGroup 6 0x25de29e81f6869b12fc780834c81e303c46404975899212e480649718c16051a4b5c7310f0a135ca96850492bb00fc03c94f301ea38424adcbcf15d60edc5b04959989233d44ac8cd102ce312a4acccf5187630fa4a4c27b0559250674184b0927f034c86d491f9ad231d40ad8d9c923b34cc61884651a6124665ae89d112aa28ac543490d9afa31042328d7a92030b1c4e548fd8346403a47dc329061923e610c859091e73cc420948efa9da23fa476c4ef2095239673484d71ce122768ae8ff305550906120889c8447088c87b48e3885231142a448e1aa2626222b2c565119e118445acd1d1bc634746878d58881f22d42074407880e232a468c2c70a55232e72e8b98847707dc43242378c1a08642c8823b046e324c10c86c706ee273414648978d8e225a099c329026522ee5d88a4d183630545e841418282304245bc269272522d63c4840c80df001c03782971ae522be1ea815506dd229e4c8813911fd22660b78a9c912f0ca4a1945e99a1617a2117c325079a08ba447c2ab055e07cc1be4883864e08dc0fb91eb1ead21f6194812710a921ce192914c90d316bc61a45218a42301c7558bba90cb47ac362485d864a0f848a64855847e4c1241bc05b044d20be21e8ad0904f0c9486547fda9f2327a3d4cd610bf50a9e04b82a68f2f0aa40fc82668cf7010451142f38b620bca2b3cff519c9109e7518257084d0fae68385b88107195423c8df901060faa1c2c3d10d190c66018817884eb42bca4741dba156022600680890af609d454689d5253604e44ad4089801a209c04487fd0af609d41f7867b03b6248494d813912d63d141d586c70d9a1a54377856d12ee3bb44b141db84ea15ec18c4089904e09d42bd87fd01124a6c1f7813503b60c6409c896b039a3d1420083ab05ba11e41c288f9055e0aa4902809b04fe1b442a5854d227a14ac5d5816d086e016401a907102650e1608e89788633279c368855111c1076e4f8813912f9022641382750af6022418c8665070a076c2b391fb0d7e2bec3d48b068a030ff428086808acf2694a7489b2870b199413a857b011221545068f4515f620dc6004319904e09d42bd8319070a159c8fd8a08870b0e1413a857b039a4eea2b3c3fd023a0eac23c91fb160d0e1613a857b105d0c6642a8319148228249738a4a8633159c8b08319275e1e5c48e4319863222cc57d881511024c648b58f49255e0b7c1c2485593ce269474089f0906f199413a857b167a388c5ec47fd84ea15ec3fe86d0905f47ec4d24827801a02242bd8275137a29c481e894085ef0bdc4c34275801a09d452e8a8b0da2154448248138d823e523f8c1471711128e8a68f4f10a109d600687f10946400421582750da2152c108c3e10d820c94108852a8fe3128c13a83250af629741f79001085e359c36686950d5a2ae413e87b3153e15b477685fa84eb297413a47478b52423a13ac57b01121d1c3f888130d92400436686d1085610bc2a582750c061ab44ca8aa3152e14ac09a8d5290271b24800842f04ea1b34356860314cd1fc61f79001085e4da43018d668e8f022480086d10d9a10ac217854b0d5a1d1c4cb929a8e8f29b43018a7289471d1c00684a323f6268494d813912311d1e8fd857b200210bc28f87472536173c3f881390c06247a3f8c603134d1d1e00686030fcd128e8fd8a56870b136c092435187564cca19fc54d277502262bd80891f7e15ec19f80890d920d4488f86370da20e1430985cf0e8d0d462bd837b067f1b4419f857b01120cdc3f9433f81121b4419f8ceb09450cfe19f86d1011200341a8911f0c6e204c2a888270fe2257444388f28fe34d443f84827921e4d4448248139026372c2e78a4290270034287c5cf15450d461a888130aa2372c2e788fa86a30d44366433f8612022428786d1011215ec19f854d06450cfe4098dcb067d204e00687e6900b1ab455a47fd9212154455043ff9da636d2044c6d107de022400683ff0ffa1544301895681130fbc368800d0ffa154404447fd93da2aac81e89748ff3165419d47f58b2e18f42e947f192fe221c47e47e794b61b323f0c03117351f6e02d8b148fb3003484a47d7858a1f623aec0fd1dfd1d6620c901487270e4c977475787323f8a3a9c3ef0acd1d1e5fe8c0b26a22f2a346c2812992488a33dcc010da215444be46658502546c00f80230cca1a9496591668ccb05c47ba84b0848b492c1228f21020631a216ac0d305aa104232ccfb9088d18d601781788baf2a0c413457b8bf20892252c57d1b21112e3308f9901d10cee25290250c6e22ea112c2250da218342a5800d0fc2112c295813525361b34356833a85ef015417b456982fe3812287c3d71fcd0ffe2a683fe889710e45cd83e887ff154c4ba43e9887e10e487243db9bfa3a1c3ac8ea487b300d422c8548870f36f4790903f0cf50df61e6941c86ef168c06484392a3a10fc4c643518d5a1abc57e434387a211e219fd1fb140d08962fc8225161d0cee540854d15450c86140844a863f0adc1fc89aa844b0c7c49080c90da2152c21c843b1242168c112951d1bae17e413f8915006a1afc9f092c6863f17e45878921063e032421f951d08720cac35185a31f3e375c25880e729610c7e18f8b0e8637128418d431f9242168c963431b8c6e459217bc6c5220a034c14642c985920e8a179c27f0895) (q (ReplayFast.packedGroup 6 0x10cc6b88187024644940e98abb1caa0a3c1fc8e61238e07cc732838d231e41846f444338e0e1c4c1218e73021a320c0838d210072044470481131cc603ac06884330e1a028c82b8abb051e17b2386c18301be37a22f6ce55151e3982219ce6b2a0a39a42408e6b2a0a39a473582431ce6043464181071a42093434485dd1cce19e421985b5028d08062938e6681e304346418065020e348401c808b022238240898e6301a203340b5892702ca22ec7378d71024e14d42988e6911ca39c40cd870d0bda1c1438487851b5603c486484471cca39847338415218a080402e80348e1b043464181111c1205ac737892702ca35c429a8527109d090e0868c83020e348401c811101d6090c3868e6f149639c4526884f12ee01e452dc531124d25de5268e6909b2292c73881131cc60ae40868c8300ca041c690808b02223824075870512ee1edc0ca8de8949b1c347378a4b0a5a39c2525c70d1cde090c0898e63057218dc0868c8300ca041c69080390116044470480eb09b6066c1398fc10e1211344278ffb021a044429a8926889b320c67489270a6a1134734470d8486399c0898e63057204346418065020e348401c808b0222382407584710f561c143868e7109b6066c3db470d81d6044c08681071a42044470482431cce320c01c84710f561c34385874f0e0e1c4c384816b00ca398c06a80d312ee37a40c181951d1e2aec05181d304e639ac730828f07f213648e38e651cd20e6421184811e2d25de38281131cc60ae40868c8300ca041c690808b0222382407589770f6e065c515d46b1b5127ce053829323aa39824bbc4d909aa39a43e7cefb1cd51c3638687730e0e1c4c3848e630572320c0328e550246415c14b8d7103060b9c6f481c1025209cc92f84db1ce1090e0898e63057204346418065020e348401c808b0222382407582431cd213644f98e6f08d61eac38287070e1a36ac3db87130ee639940cd8195032e39c46f48da912ee395482b82970f9d25de09680cd21d21b1c1b38977213127ce0888e0913e6066c511c1971ce2287e2988da893e7090c73484d90226398c0868c8300ca041c69081111c1209cc3848f6d1303149c6b84477a4ae35c2121c1131cc60ae40868c83020e348401c808b0222382407582430a5a14d4738892709b6066c7fd424388ee035420e8f1f0226398c15c810d1906041c6908039011604447048e6f02d6090c29d8da9130213547778e6a9303065c0758ffa8487043464181111c1239bc0b581131cc60ae403281071a42022c0758e710b0a136c0cd90a50306090c6f448c7990639b475b846f21e6399a45dce091906249c0b28f851ae1223e30a8a7c8db3223c2064699843215ea30ec199033e376a276c219130d09e67a59058813f09e460e8a2b11760a3c5bd89f314962d2c4638bd1180607342768c0d1e8a22041d583b907762c3482c832510e605b496f8c19227a09a404f913b271a37642b1c6d90b1d13b62768a2b16f6300c5e88607176213ec8ad898089db306c5e88c0309fe28ac5bd89f3039a09e460e858f0ade2fba13cca2b16f627cc2768c1b180609e42a5903117a113b65158c0313e62fbc45d8b7b14962d2c5e8821b1832129c7a283ab0d7e446c37786370ada187434c856284f32f4433e8a2b16f627cc60181cd14962d2c45d84ff1e8a163c1d5856d0d7e44e42a0854509da3bec94e8fdf074a09e433a48bb94562dec52688bb05c6306c50f800d156e27cc9e78a23067122ee5e8800d149a28ac5bd89f3184e4f3c606860d0c1222ea318ce1919aa18c2525cc0313e6292c5f74a579faa08149714a4b94562dec0068ab71e862602521c28128a63f7ca64927709d219e477e8b988d671acc2b7939a9457003455b89f314562c3440a898094830dfc8c24a2b801a2adc1258b4b062a27cc19a8a2382722602510c37f2859287e3048c0c9433414c6cf4a1586fe450a508c5f90ce11816302814691f31ad447c4a0d926e262ca09894291f31ac458b48f7801a17ea2f5c419097a17ac9d380a4868b1384508406f80de0d12457c0212971173604790dc88d317342348c7508ce31da234c46908d639422e6ce4918e211cc72542378c8a12aa10fc21f06fe08da10fc5a304961b1c67c8f9f2a3a18341bb821f095e091ca8e837f0c1217e42e688af20820dbc1bf85a3218a10322e6c3d307ae168c1bf824b0066349447b836511f11136864844d1d6617347334a0798722282125c37f079a1034125934c93ff409c8c348bf93fe22fc5dd89cf8112254e1028cee917f273c4a988bf00ae2a1409c8811066a2b9418a8a06917f2e744a98b5b03a222fc1fe4a07845e2cb245fc60b174e25c45de90cf15ca0edc5ad8057150a22fc4b88bbd219e2b941db8a068643168c19080c8940f0eac9448b5a94030e040fe49ff801a2a124f8c38325d9036600e80d893ab1b341f789d493db26647ea89b4872b0e5454349e7977e2d741d98b2e93ab1ab45d949cd85024352445c88b14d9272e6858078937b1a84352942f285926ce0fa8b789357040c97449a780d602442688fc293430ad4927499b824e10846584997972e07445aa420b80be082a413cc2d104d265649f86908587399464c8e9f1a5e0b0c754498383e600341134171a2ce1a940b8497f8ade1b6a31cc639200d25f621c843f1f3525e6104800d14bd) (ReplayFast.packedGroup 6 0x11dc0544237897e49a420f8e668023048c0788e6d01d6141c28684bb0cfa0044735422b81e239b4266812301d603540f2879d0a0e12ec25f820189ee39aa0f2c039024603c47368fc10e1233a43d581651cde35c46788200819701ac0788e6d099a048c0758e730456398c0878e09019639ac20d84bb0a0e38543ce879b089a1e4c11b40cb9ce608ac731810b021e3824035812301e239b41b6834d1f061e743cc844d03ca1924065434d81e239b4266812301d6035431f834d09ef4044733444d82463f04ab2436d990600e4704819b011603c473684cd024603ac0098fc30e0a3f0467487ab02ca39bc6b88527089908ae045806b01e239b4266812301d6034415c867f1f121d743ce879b0f32382438487130f6e033c7428109082e06947328de91906142c6d480391cd604b44f984bf02ae399c1b681f7212500260428e691ce200247358101190603c47368e71024613dc1158e6689ef133401f93ca845739ac20d81031c12066c0828e6300d603c473684cd024603ac1158e6109ee3202115c0591cd604040788e6d0456105c15184b78b86260a20bcc830dfa3952115c41b01e239b426681231dbd00260818e0903360414731806b01e239b4266812301d60024382870f0e121e143d18c81096e3e24730841524d239ca004c1031c12066c0828e6300d603c473684cd024603ac115850d1f1219f473980111cc20acc64080091f8212da008d2691c72176c7414009820638240828e630202320c035812301d603540088009082e1c7c3d58e671f5239bc02c84910ce912de09180f11cda1334223422b8206382403580f11cda1334091879d0f323f041159073002508ae0828e630202320c0788e6d01aa0adc15c82b31cca39cc7308629096e00cc20a8e830ca21f0437285c70ac10216738822b010917863848ce4845708ac3e74477830637a2115c0f11cda1334091822b0f3a1e6c38487930e2611dc7318105021e042c6908e09190600e467487ab0f9511de09180f11cda0adc15c82b31cca39cc73085e11a4212ec23a8e5503e62214733805f19ca320c08485e508ee3822442ccc10abe407c6f445e581aa033420e847d006a117478f85e527c517860808c831ce603c4736824d06be399a115c12301e239b40758507097612e46908e67020a398c15c85e0810b03c47368e71024602146908101020a040c6418e6304563e2477d8e731cd609344ba8e668457320c70480f11cda048c075822b02d61f2e49387038a6a39ba115c0650f3a1e643848013000601e2042c0f11cda39c4266812301d6022c0428da900ce0694115408581e239b473884cd024603ac06a80d3019a021470481092b36320c731803900f6484c38784bf0f46399c7c485e1849a39ca285cc83007203c473684cd024653c2042ce710336022c0788e6d099a048c075808504571edc3cc850709761f3a042c12300ca320c0428884824703c473680d508be048c737846d08ce399c734841d0a1608ac78b450b81e239b40918e6f08e6320c0858e6308ce39a42368e67049a39cc15c84cf021238242c481011a42022c07580d10a7636a40338161032e1f5c852833d8e1a35c2115c0f11cda048c737846d1cce11cc641805308ce39a420e80cd20e20cac0848e090b12035487985e1049a042c381840b1cca44e419e41238a16117c0788e6d01aa048c12685dd1cce14d429688c722fe36a4738810b020204247358c370f96019c7318d211c1210cc388879103ca004c67980cb0566186436b8f6b1cc1048e285845f01e239b407580d51ce626b47388a231cce43cc20e85c71952178429a8da900ce0694091822b1cc604140878d211c12249c2c389810faf061c7c687b48e07034406980cd065641c47c7422b80ce39c473980f11cda03ac06880d3019a0b7433f822b1a420164081832b20e238247c7840b1cca44e496487d6845703c47368e730cfe0ae473881a500ce133c075808b1d721f5c3d88e650c9618647ce822b1cc1048e0788e6d099e03ac08581010212398c6908e090572022c3818122944726b473880f11cda133c075846f1906042c08081091cc63484704867f097e10cc2c38fec935b14b4285c45f01e239b40758eb71cd2042c080810900d6132c2308e631a423824733808b02461c4438982431ce60ae438f80131445090e0858e6300d603c473684cb021238240808d210116048c3888dab1cca090c70c8e708487042c73181011a42014c0788e6d0212382409187110ec226b438d87a3099603ac2c3819b0a1619f412149ad81e239b406a84bb1cd619d620f9269096e110473086190b86464c72a412380a610cc25d8e6b083e048c4c0443388ea097472a424381e239b4265806b048610cc73541238882048c2e18e5488670404690808b021238240858e6304ba395414b84330e2244944c04433883e03ac3db82b324d23982121c1011a42022c0848e090216398c0788e6d099601ac07580d501a612ec20d825d1caa010c23a82970e2226b43c88dab056612ac7328e610c3219d47ce85d481e3041c0868d21190603c486f82431ce604342198c8312ee39bc344877a9457260c730497788e211ac733873d849a39a2219c1111c1210cc0cd8195032e39c45158de88bdb14ec73444338e161d3c38387130e0a1cf4078810d1906044470481071a42044c73180eb01a6)))) (q (q (ReplayFast.packedGroup 6 0x39b4004803d1cde14b42988e691b5202140ba8c8324423c640654175810a39a409180eb021604242498e631c12065c2e482b90485021603f8109010a382203fcc8302b6260201ec009000a152c03f8c83007a05ac0b181691c120d9c8318d7080ff152c00286a3024603c473680cd021604240298e631c12162403f8547083a11f41959071282e3d8c2e386d70dd2193c739407f800a1a8c1b3812f0a764f5a01ec009000a320c03f803d1b5101fe03f8e09024605d478c870b200505d6002908524ca37a203fc0050246035406880d320a6348467487050e6201fc6d480cba10a36fc6f4407f800a00f61b3812f21d10026002812301e239b406a80d3019a399403f8d2100123824084905f1906398c15b803d1cde032c0cf81a31bd236a429d8e6902ea33a438287851f6a51c420a948b1cd505d60b491171ae20c9488940cb990600e4045812301d6403a01ece65019a035406980091c12417c73182b700fe34840848c830072022c09180eb0a6223f46d440099cca048c07581bf03320024641810b00a6398c20582b7007a39bc29685311cd236a42e4808582b2260201ec0091906042c73183f9056e066403f8d210116001409180f11cda03440668589007a059c0b08d711b5214ec7c28e6920e201ac20a8658807b022c3ef8e8a8013066403f8d210116001409180f11cda03ac0328039007a39bc2c4816b00121eac382870b0e621edc3a78da3076a2af48ed8de91b520e7c0bf407f81e239b408081050206320c7318e0907f2066401e807f1cdd00f629681751cd100262c4816b20461eaa002c12301e239b40758009010a39bc1a68c830456348408281031cc638242c4816b0196001401e87ab1cca1c2c1fc8199294d032e26784cb099239cc7348e6b0a7236c201ec22b1a420214737834d1906040c704816b01e239b42c481051cc6002400295310cfa19fc73985d5217d00160658e67045634840818e09069a320c00480f11cda0334002803b007a35c472a833d1cd21ddc6d4853d13350cf61158d21020638241a68c83010a39bc004812301d614ec6d481971dd1032e0428e6f069a320c1158d21020638240b580f11cda162409180cb12ba1c3c3d189750f9d08ae1a68c83010a39bc00480f11cda08ac733833d02c61f442f6433d8456399c1b680cd01aa0024069833d1c12417c731834d19060214737812301e239b467491f70e0a1c3c147829705261e443d18e551cc2419c8a38e730c3218a46798e6a84570db406680d50012034c19e8e0920be398c1a68c830246105c11591f6882f0db406680d50012034c19e8e0920be0d3464180851cde03c4736816302d235c4093853d0a76108465884171cd10db62428008867b0d346418039010a39bc004812301e239b43d587070e260cf473384f706d90cf61a68c83010a39bc01c81230f561c1c38980f11cda034425f90bd24ae0cf21a6c0d1020204246908e09069a061c19e434d820234840788e6d08ee399c25f834d1cd2021473781091c121624004812301d642f438b871b0e9e1e8c28380c71c7a058425bc53b1b5111de1a68e6901aa107423e8f16869b040469080851cde00240788e6d069a399c27b80f11cda132c0848e09010a39bc0918ced0f3a1e6c7e0871321520404690810906da38221a6c1091c12040469080f11cda12fc676879d1f8251d2042c009010a39a41a68d2108ee12dc733843381e239b425f810b1cc6048c2858e731a221e6c38984328a1701ac0788e6d099612fc2858e191cc9142e0848e090216398c0458dab0e2210ca25bc34d1a4203c47368009096e13de25d844c896f11dc249810b1cc60d3469080f11cda02147348123096e395423a871b0f463444121c2431ce512de23b80090926014c29784210d4e17042204477869a34840428e690012320c23b84b701e239b4265854b0ada048c0758ce50e1e1e8c2c68506882f398c72a84171fea11d225bc009069a3484242c0f11cda12ec73584bf295e399a23bcc8301e205d4736444da95e39aa1b6c0eb01a2495c19e80a4869b03c47368009010a39a40808c83020638240bac5310eee36a2065c101190639a409180eb007e01e438280f11cda1e1467840858a5a00260788e6d01aa39c400485831cde0044734848502e9004606880d301aa03c47368e710b0e38248298d21002239ac065808484570a3c14b82931caa398402f84b6810b004473580d101a603540788e6d0b0e38248298d21011604246418065021e398c2668123010a0a3c14b82931caa398454791471ce6186415c867f027a404c2b990a10f41021606880d301aa03c473685871c12414c69081091906048c2b387be802303c473685871c12043c73180d101a603548298d210212320c26681230836004463e87af0e2900460788e6d0976048c069828f052e0a4c72a8e61228e186425585e10f29002673880851cd2002469080111c1204240f2850b1cd507960848c83007203c473684cd0246484c065c0f11cda035425f84f68023032c045806b01e239b4266812301d603540cd801100263f0c38f879903ca3ea42838c83097612fc0858e6b1cce398c02984950ce9004606580f11cda1334091822b1906042c73182b70566399473080110f3a1e6c7e08713069a51c4735434d81e239b407580d30c5208dc23a8e5503e6451c328828f073a) (ReplayFast.packedGroup 6 0x33c402284bf0ff901d622f8e6d000a0004244847b1906399c01f94f31df644143838e6b18721d4403a40258ab6021473680cb010a39b42938e67004a0014000894b288a320c01f94f30e0a1c1c3988751193e10c421a8e69002a16d40a3852d12ae14d47388573029636a2012c00108c211bc73480251905032e2938e67000212fc8828d20814b53cc25c8419247a1c1a042c005000214a473380851cd6106405290b50a2614549f98e71019633744278cdb0e39032e7388e69000a39bc2318737225a3822054d4711cd1029629480851cd6117c7338419000a42c46908045097a10c43be87830f0a1c3ca388ce91cd2120c64140858002137428a80850ab639ba042c00109ba145428c85291df642c46908e6908be399c002849b0d12320c7398ce909b21c143c2921880ff541c2ab400988d6106c2688edf19d100160048e09000a320c03f80011e0a058a03fc00519060024704800103ba06ac6d4815b0a4a35c2021c6090a2500160028e6d00123824000804309324e0c0ee4043800a39b40218d7109365492028d06d03be3c840d693071a69010e73780091c1205747838da8800b00140218d2b1905010e0048e090002077400280091c1206b40d58da903be056c20691071ae100e600084f4800b00e40028e670002010c00080051cce00e46d484f500fd010e0b184f5190500e601c80091c1206ac3c44039800a399c00084f5000a399c0068c8304ce017c01c8e6f02c605a47948d70807300147338c830012382400085271ae2056c7828da8800b34840798001097e001422f846108de39a4641825d010e098c72a80231cc60a5c23a8c8d0e3239cc3b982b905d1001669084bf008a010c0288005007202647358075883210c201cc2dd1906019425f80f301160024704803906be1c1c38787090e261e8c3df8509051e19f43c48f7d032639947c08682800b010c6418d210f060012028c0431906398c69085e1097e1c543ca879d0f7e11d4688828f052639547398e6103e62a3c16982871cd61864acc40439a4201d401180511caa12fc02182631cc611d438a871b1f821e8c6888e73191a33c473440759a4200040438043893a122473787d11cd100e626784cd1ce641fc73840098002002464180391b5205840ac8e6f1ae2013c136403d897e1e3201cc009190600e4096803d1cda010c73781671ae2013c0084043800213d47338535093a09741318e69242239547318d21052e1a7a01ec039012a0024641800109360974a92921104c639546b88d211cc6059c04580ef030e3e9482b8e6f1cca1c4429a853120ca39a473888e51ce601ac0cd87c6807300246418001007235c40b38e6f007a007c136403d893a14c47388d71000213d473380491bd206048e292111caa348407785eb1cd6098c7318fa520ae399438881b702ae14d48628e6911ca364c0358e85057239ca01cc0091906013c009c127002300340a24009837e01d40b589271cde14d403a81bf02d639bc52d88e51cd205946b880f50a4e399c427803f22564322002c70f19c9000606680d1000a1a8c0088e09000234840808c830012059445d8d71063a01544804009800234840808c8300ca041473180091ce20044704819b01e239b42c384cd000a048c07580d100723984009828f20060c7c382870b0e1e39943a787a3073607647c18de905c23a1201cc0650336133464087092005004e0008d210202320c03281051cc6002473880111c12066c0788e6d0b0e133400286a50d4603ac06981ff050a3e9c1cc8de91cca02341fc94a88003002473880111c1203c47368587099a048c075808b007a141c3cd87990f3e1c4c3a7808503ae029400080430072004c72a8c8304aa398c16f80a8810b02146b880111c120344386403d81e239b425f803d1ccd02160788e6d001239c40088e090b0e133409180eb0082061c0428e67007a4ea4052403d81e239b406a84bb019500460048e71000a035406880d320a6043c6908e63021635c4008874102ea0a3c149803d1cc237a40d081ff050a061408d909682eb004438a80d101a603548298d210212320c0788e6d221e31f410040cba02239aa008c10b1ae2034406980d520a634840848c83001239c40918fc10e1233a40ad81691b5239bc29a8e69002251c4065410b801239c429f8de90342001408581f501a2034c06a90531a42022c0848c830072043c73180f11cda002473884cd024633946f08707056e0ae415987131cca39cc7308f9d07320a14314828f18fa39aa085c0d101a603548298d21011604246418039021e398c0788e6d001239c4266812301d639546728de1052e1c1c15c82b30e2639cc7308c7d014e08dc73540cb83ca39aa042c4bf275242f201ec0050d4a1a8c069828f052600f2004c00501e239b40048e67010a032c64194f30e0a1e143988cf11cd214ec6d49085297a37a2065c0850012399c09180f11cda03ac08581010212032c7318d211c1239a404584bf0a5a14ec7378da90b12019c0cb87d7027a35c473981750e2a1e9c2aa4175800a1a8c0788e6d217a443c0c1828f052637a473090171a45021604281091c12032c734852d0a7639bc0b08da881970024733810108663482042c0091cce03c47368c83010a0d2473440858a5a14ec0b1400981e239b400484cf09961cf4739403d9f4e3982004c00501e2)) (q (ReplayFast.packedGroup 6 0xf47384085804a35c40c38014807b14b473480371cd6009401e8d7080ff14b473480371cd600946b8845f007b14c4a3880851b5100de01e8d2100fe38240128d71030e00dc00a40859e361ed201ec0371cda00f473380051a56320ca7980850e0900de0d0803680ff00dc03f84dd092e40fa03fce6d007a399c00280850e0a53cc03f8c82810b00f473380370f0a1cc46788e690a5a052c738407f80fe348401b849d242101fe01b80251ae201fc0428015030a097c6f4408589ba126481f407f8136022c01b80251ae200140008c8301da01fc0c28de9010a1394211852d0a6a3e4c7388da9056204640d28f8709b62afc7394085990600f47338037004a35c40028e69109e272c38287850e62432406388e50eaa287a03fcc83004a35c401e8e67009200dc002801500fe213c0788497010901fe00a8ccd006d00f601b80cf018a348201bc0371a4200f4026816a807b05d473880371a4239bc2508c83007a058c07b8e6d1cc63bec1528e6908d6001466c80891cce01fca3b417589ce519401b8d2102d700040574167819e34820b1cc8301f200f201bc1631c12075473880371bd251ac93086bf1b4d00de0b18e0903aa39c40128d71030e00547378167037200dc3968174806f1d3401b41639cde00946b88163190603b40f28de9030a19340b5801483cb12840b181e51ce23bec273946b1e21058e77d81ff08be126c7348e6f004a35c40028e6d1e0e36a41158e710b06058a115c4e71e21058e26581a512d6058c3d283ef0ab107fe0128001010e014c29541d5804a35c4737800501de066c0c38585002a0754777874d1cce3f04a3b823683cb320c076803c827f03d407d810b990601de1318e62807b39bc73580251ae2320c01d8005007a39b42398583294a01e201ec0251ae2320c01d80050002137428a845f00f21c143c2848d000239bc73394770cba39a201cd50500f1005603b8e630072320c01e801500be00946b8813f023236a400285c302163fdc1478293145501de12b801580720054641800518c100560f28c83004a35c409f81191b52046c6f481b1002a39b40798041013600140008295205601dc38287070f0a1c4c8d88e6b03fe13947da8e68827f39b40128d710082001409f8e6f0456090c01c8c830e5633a2136c60d12a9090e23382379df639a2115ce6d01e600946b88041000a39ac25d90c0827f39b407980251ae201040028039190604fc7359077236104fe062803c807300e401ece6d1cce00f4230846d1cd204fc737403d9cda399c00280251ae242f438a872d01e6469400a803c840317fc8bf413f804a35c402080050a5a14d47388da90296046409f414b804a35c40028535029507fe22f80011df63adc347950083cb320c72a800527aa398a067c001226103162488efb018a068473640cba07e3822062c0c503ea320a062c0f303ca39a426580251ae2010420f8005244201e439787050f0a111c00a81ff1b5214c473880cb1c1203147bf8de8819700946b881870b0e032a062c41f1cd207940798005004a35c4020807909961c143c28447002a07fc6d481b10a6239c4035808b0132000488b820109d203a406282b1019e3992100ce69099600140128d71008203cc03c870500d6022c73982011cca0b140674201800a00946b8804101e601e438787a30e1244348628e630b7e3e2413981470ae6255a0ffc00524423c64282948b1ce107d60008053010d0796278800109ea3ada0eccda903af00946b88119030e010400287b5027f1ccc7bd813e836f1ed46d441a189ba000424b8514833f00947b68d7082eb00946b88181023600148d2816a806f00047d784dd004a35c43a09061006e398c81582cb071d00de0ca80011f5e05d4739800501f605940ea8e6505a2067c73780371cd2108c23f8f2d234216a487e4037832a023403584d9006d067e7778e67004a35c408d800502ce46942c287291ce21e1429d8e6909b248620bac005059a0b6473181651cc9059e0128d7102ce320c07a864d02d73bbc7334167804a36a46b8811b000a3bc473391a521761ca20b2c0fb2075058e08c921b0a0905860008097209239c40128d71000a29a42718e09154a03ec0cd8de90302157c0ea949f19c1052ea3c8da8824700946b88005037206bc0da8da91c1237a40c08774821f53cc8058974807f00fc3d540cb81da001467480cb0e1639c43a78dc0821739b464184730e063ada080ce730572398a078cce901da43aa066c4ef01d1032e07e800519d21c1c38991b10899021600084bd270624fc7d78e6a80eb16fc9f140258a5201d464180851cda009473780cd1b5203c40028e6729e61c1439880cb0b120402065c005294a53ca03ac0851cda00947378075019639a40668da901e2019c7e58e0901fa16240cb8889021e399c08584231aca39aa087c0851cda00947378075019639a40668da901e23f2c70485891112065c07e8067083a042e1318c8d1cc639cc7c484cf05721c02066c0251cde021473680cd01e311b42948e66819b009473780851cda01d40658e690a7639c42c180cc8197009473780851cda000406580f082033824842853f1bd103c60128e6f010a39b42338075019b00144a54075810a009403a8e6908be39bc73680050002441469080451cce125464192210efe1554065c5890b06382477c8e70808b) (q (ReplayFast.packedGroup 6 0x134404880050002122c28993f31ce2069401e8f868033005c66c8e6c802f00dc735800b1c1212ec25c8d21196a399a005c017010a34840638019002e0214690800b1cda161c01b8e6b000a043c9088c828033002c00b8e6d0b0e03f401b8e6b09a600946b8845f0032399c02484190972141c3ce87810861006600b808502cd005e01f80171cce002c01b8e6b004a35c400c8d21097a495c38a87131f5a01940a58e68803300fc00b80191cd201dc6c1884e803300fc01c80371cd6005c7338419004a35c4024800b09a6066c04880050a6a052c6d48f1900ce04643918019024a03d4731804d190501de01c800b033600dc735813f0f5e269a032c039006e39ac00584d303360244035813f0e3d00fe01c80371cd6005c733800b09a6066c04880251ae239bc01f8c8300ca37a403b929d00fd01de01b8e6b0122005c733800b09a6066c01c803f19061064002845f09061cdc7344065823606042af87711c82338201cc0b9004a35c400b8e67009200dc735800500ca36a403b8c83014602a429a8e69109e00e2054cc831cce002c0028e6f0b0a11c44a540a3804a35c400b8e67009200dc735800b09a6001422f80790e0a1c2c3c2877f219239a423f8e6f0b0a155203bc0651b5201dc00082b705660ae47328e611ce6025c8324065818600dc73580171cce10640128d710092002c0cd8091000a04643da90b700ca320c0eb8d21009a398c01e80a2809b013412a8e5503d6475c73040a3801600dc7358001056e0acc15c8e651cc239cc0b084e30b0a146c24c8e6e80cb3c64385819e807b1a3c3448100802f00f46d48065002e117c00081d71a4241d4289851505fe138c0804065801600f46d480251ae2046401b8e6b09a6066c04880051f0e049407a810a807b005c7788c83007a37a40d8809501ea00946b8803b08be00dc735800b09a6066c048800500023fec15880e909c639cc28982b90d1e398a01ecc83004a35c401b8e6b1eaa002a00bc0171bd2025401e81b102ea00dc735800b004a35c4002800100ca00ec07a80790e0a1e140a482b101d2137c054403d804a35c40028da91de2320c01d80f51cb1005e00580371cd600946b8855f0ed205d2005c0371cd600946b88e71007a39bc00584d109aa39a473980170146320c01d87ab0e0a1cc429d81b6814739c401b8e6b0016134473484c91cda120c7788e670a7601fe0128d71006e39ac0028da9023248440b18d20802f39bc000845f12ee320cadc8c8c801700f4737800b1ce6005c4bb8c830146021403f8d208147002c739803d1cde005c4bb8c8301463bc473340a3801639cc01e8e6f002e25dc6418e7108c639a403f8d210a76076200bc00b1ce6028c7328199007a39bc73880371cd602440128d71000202b4641803b01ea1eac07887070e160adc6d187130e9e398c06e8017024606d469085891bd20a8473681810c9a41d473340ad8146399409680cf015a0adc03b40cf9ce201ac7348067096d02b6738800b1ce613bc0518e65033200dc7358091004a35c4000871f0e4a1edc38987730e92005c6908093009a033c0c080ad1bd20a3c0da80e9059a3ec473140cf833200dc73580910f6e1d24002816500ed005e0cc80251ae200140c38085224a05940e9828f1cc60fdc00b400b814639940cc803d1cde00dc7358091004a35c4162800b1cce033c690804101de02140b580f102eb3bc464140f180ca03c20b5c0251ae2033c69080ef014639941628199007a39bc73880371cd602440b58c8300ca11ac7e18e6919ae12da0b5c45f001607d473340f19ed21eaa067c00b018f033c733400b814639941628199007a39bc01b8e6b012200946b88005007e320c078800b018e058e25e87fa81e300dc7358091007a39bc0518e6503320b1401f8c83004a35c4078807f1a4203bc25e94fb0e3d03c601b8e6b012200f473780a31cca0664162803f190603c4096c0fb00ed03c601b8e6b01220664162803f190610640128d7100923f0c3c08431097a031e6958d20807f019423880f51ed200fa051c03d1cde39c401b8e6b004a35c400081bb018e138482e8e610146399c024841901e2320c032847101ea00fc38387090ea210c425e8d210126412473985cd032a065c6f48da902fe04b451790e881e339c406384e10002126c28a40a39ce2031c0518c83091e06ec00084e120ba398401b825d04c6395473180f11ce61a2416c86e90a22433485f40f181f600dc735800106a63f32051ce710376000406384e120ba398401e8e6f006e39ac04880251ae2001407a80a308d625dc7348e730a760afca078da8814703d40128d71007639c40dd8001018e138482e8e61007a39bc3d587070e263364690818701462aec14a82571cc5031e01e8e6f1ce200dc73580251ae200140008e6d010a16246908093209239cc0638c830076043c23987ab2a62399c382867f00b21d8473180ad23ae0a941478e611caa07ac3a540c784c600f40428d211ce239b407e8e6f0b1201fc0638e6900d601340008093209239cc01b8e6b0122398c3d781c2818f000404990491ce606ec01b8e6b09d603c4074905d05620b2c7308e631f1219fc3d087590f62399c325841d08fa431a03fc45f242100f6738852d00fe00f406380851d6e484469040f1806e00046cd81bb20ba211a063ce7100fe031600093f2807b) (ReplayFast.packedGroup 6 0x25c407782090309059e4b88917127600344ab816712520ecc52b802482cf059c4a888730756237c7a2894a82cf059c3058167028e255c0c383890c0218444a788bf0d623d820c3c14712ae059c0c386b12071061e0a38957020224ec0ba88bf26f2245c31d86dd271a0eac1d98269231224a20c2d187207105d6308816682d7051c1f7895682cf2554006802507de255c0b2c14702c7043c677407580ba0b1c0a28075263d046e1db931907fa0b9408d404588c20112063c5a910d100ee01d80c682c3011c560414b89e610b20a4c6c307b104fe7228f0c825b3c3479141238ab63a9a085c139266103be080810b01de182c2fc89d5177e2edc0ce809e81df03bc2d183251a4903be30580ee821f08142bd40ef8c1222fc091812d177e2cbc5db863b13a203bc087412d8bf22752091c21f02462e7c4e88b5d13ce3d12091c57b040a3f5428e410f87de283c5ae410b82022ba430583ef15cd0406869861121a6042c56f810114022d52085c9c902022d5402b8a7f102204e44a6410182162eac56f88bf021e042c28f8100821f49045d1410b972e048c08581cd1391042e5d588bf021e0c9408e8a29074245341348ba507de3b3c0858ba882472c9c5d583b307ee0ff44cb894c821f0eac5d588bf250a043c5d1411b86264abc7a4917d06aa136c0cd8c5e821f4344080410b93e22e8a080c601175103f667d842f0ff103e607c8aa9111e03f455180f91552182c5509267151503f607c8601155103e628785f903b62a8207ac37f047e1642078c20905c60a7419c8187023903be1bf85f90a2614849a540ed8d7e539c06ed5232069033e6c6840116fd032e0678b410c2a032a067c00d139e2992065c0cb0bf22cfc06e8b411ea6033c5a080dd8c16032a067cb250aa624b2065c0cb16822cf430080ce81972c9459980cb1679033e59f86151666499c59240cb885e4002063c041009230ca062d5270665030e54e89e5102a2be2035c06b141502e609c89ea815b003401240379faa24ba012c037004a242201bc0370c12243a01bc0ad0c162442012c1db1222009401b9267120902de6a5913c815b15ec10c8905120e13fc46c857b040a23ac34092eb0c6e09a4a31933d0c3617ea054c9f513ca129c4ec40a584e22612051c00d150d021619282c880ff3a9474f846b193101f62d285c480f32584a5088e680ef0414978406b92f22c22032d4890db9013610c8320808f0224102804719ee2aba023c0470c1a22fa023caa70a9a17e440286ca807b05b499f403980aa04a40a240378c02242a012c615120500660198023044d005e903857a802b06b4a6a400ba71e1ea2004c4032111001635688f880030004004800508f6399a002c0251ae2001400a8c83006e39ac00480010076117c05284811cd9000600a8c83001200dc7358091004a35c400280010016399c00b8e7109a60064238846f1cde39b429a84df1b52146c08c81a5007a1a3c7c380f71cc5006600b8e71004a35c400a8c8300760024002801900fa052a00cc00b0071005e0058009004a14b4295400b804a35c400a8c830076002400280191cda03e402380191cda00dc7358009049a39cc26a8015190639bc239800b1ce2160c00b400b801638240008ef8808f14b4738906b0295006600c8008802b002400a847d03e9005600a8039804a14aa00ac0390012002c70480251ae2121c78e9211003e348400a818524c637a201cc0090906006626f800b019500260058e09001206ac00081dc802f002c70480371cd600946b88005007603e408780791cce1c3c3d18507097632d46904009802e00246d480371cd639a401c947100321ccc3c98d05008e39c42af8de9001638240d4845f02f2007c78e40479cd200dc735841b09a236a40048039089e006439987930956166c30c87390ef2171c0058e09000206bc02380dd1cc201940268e6500d637a40bc93151e1901ae1fb8637078a1ad42e9404d89de1ba4a0c40479cd200dc735841b09a236a40048039089e006439987930956166c68287390ef251c400b80251ae2046403580911ce6211c32285cb0c86097472a80470df207b4026904d1bd101960058e09035e00040f0404d80d600dc7358091004a35c408c841b008e1be40f3800b1c1206bc26887930956186422f8001007e39940d181e107ee0f1c1c69111003e021a01fc39d2839006601b8e6b1cd236a4004841b09a2005c0128d71023201ac04880050eaa5424282908529ea064c1a58e711bd2399412e8e55008e006425587950df607ac4db8e608033000404a9049006e186400c4039804a35c408c80371cd6106c268800500021e1c3c587931e3212aca848505210a53d430c834b1ce237a47328095209200664238fe1073a1b9c0a140179b5239a401b8e6b004a35c40028c830076006400b9470803300946b88c83007600246d48119006e39ac734841b09a201ac0058e090122001422f8eb708d639bc2ba8e73018a39c40d28505216e1ccc39d81e70f261e3c255844f0c32211c3228f8701ee03b47318d2105424d8a004c0251ae236a401b8e6b1cd2134400280091cce12f46908d2b1906213c02490c9002f1e2c3c78f190e1e02dc3aa40099b52005c7368e690016382400080191a42002464187ad091e4fcc2a14009806e39ac0028039001239ba01cc0ed004a35c408c80371cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x14d422b862d02b6195429b415b811209c44f482ff055e48440578103148207fc506815b033e10bc0d1c1a313b1067e60b8bff22f22faa0b3d2010d4a10a49f38fab145a12bc6c8835d0c8103de192808904e21b14194817d064e480401a86a50d8e14b4298842909ce4a940b38adb010e03da0b3d2010d8e37e467586ed1b22077c0ff8359055e0526908830e81ef10a427388e3284a2b6c0d7815f015e1594473403b80721a948bb898d0076031e21b8ad0807700e4063800d00760524295855d057603da096ca83246601c207bc6a5064e0ca401a852d0852139c2a580f703be06bc32d858081ef0c9c3528329006a10a420a8205064a059c0689383010e4ba409680f682cf139c35286c7051e16046c88147033e19f48f8816704b624e408682470002200c6e6891d0cf624320cfc6a51db23e820a4c039064e0ca401a86a500761b1c1f48d47083a18b42918d130a8e05547ed86551db104b661488b50bd2233a01dc039064e0ca401a800d0076152c468841d115100ee01c803b06d20d7400081fd06ce04b40638325001a186420781df040a0d2c14781ef01ee200c1518d751c2e06046f640f78da227b201dc12d018e00e41938329006a1a9400686c72a7615240a4855d083a108c22b8cbd0c5a18cc075829f054608bc4f4803b048e067a01dc67d064a0a3c1b2835922ba005400083f720de40fc07b8c39252a112401d82b505d61db438980a71a623afc618422f8d8e195467e86ef0a26077c1ac88031872275c2e789d8825b00e41938329006a0c94352800d01a20554a9e93e7010e4ba40a4854b0aba10742118f990c5a18dc9c186d1025a08bc1df8b3515262f244ec8f39178508be04f86b112e625fc4b3412d97ae0efc4c540f78da209c2063c03906520c9c19286c7012a031c0da81552a7a05242ad812c818f096401ccd250f6616c42d7825f018e156c01c8e5722ce217414088732a5609bc07b803504864a4207bc01f02f100e607b80c70aba156c01c8d250f660034363812d0266085c2d785a30b6200d46ea861681ef031c2ad80390f661b1c90080f71fba04cca8d812c81ef031c2ae855b04be00e469287b3001a08bc0ef866501ee484436a40f7811209c40ff85af00c203dc154826f046a1a3c28940f78b5e0a3c313862b054203dc348823081ef022404f81ff0a2643f433e80f7049e0c3c48c40f78696382c07b839518ca119470140f7846e03dc7038e0f0bce383207bc0f71c42389c4338c5c81ef03dc15a8f25134108de6338c6f18f2485c638422f8aba156c02c822f055d031e01c8d250b5e16c4363852b018e054c11b9201006a10f402c83911a2608c211bd09904ae4812063c03904be077c2958d250b5e16c400686c70a8e54ec063847d03da10f44ac8fdd046e0ea490082050455097e01c8d250b5e168c142852b04be017c51381ed04e5097e01c82850a561b1c900825f03da10f47ee425f850a1ecc3f0825e850b1ecc69285a31402156c142828706fe0bec6da82a9048a185a143c37f048e225a142cd250b5e097c139c2fb240a270a12fc6c724023f741bf82fb1b6a02ac479422f85fe08c201cc6c7001a34942d7825f045e0b7401c8273028a016c867808903fe10045b68b2113822dcc53b8f39128509ce363800d04be0bec1174271972601c45438b2f173e3ce44e8425f9a4a054c29280c704be285436383d71759097e0a98d250a4a031ca9d85290d8e151c27580290b46065c4de82cb175a0bf47a340399cae459c1408129007232c4156424384860a04318424383760fc40738cc6846f4d5c7ee422fa40a0b1c6588a61028908ae0ba81bd9faa00920cbc3291a4a14ac09a81532a7615b4363854709d6433c01882cf1e2e122492d8b8d037a08ac1bc90bf032d08ae0ef824f048e0884044817511ce259c0ff8f50832f077c0a983290d8e225c1bc825b075602240ff819907fa065c6ca8b7316fe19fc2c741ed89221b1c0a981ec83ff0ec427e41f586fe21f20f6c47b0a8d00260bb86bf1a3200243358cc4802b103400a841283d7229c4fe40cd835e03320f3cfd502e9075e0ec852b0387070c0f2949d215e075a0ecc1d91289070e9eb8547025e070a0ebc1d72819070e018801f038614aa0eac12f2a4607549eb41e58a56151c77b854483b30b1c22e94170965075e00f802303ab4ff40ab41d38822489c66341c38d4e16fc51341b7825e4c6a0d8c02f003e3cec84541a392c22a4c5e18dcf1669068682a834e833f096c1b7407f80fe0b0a0cecc4f013d06661fe894281b7036c68d88ec832f31e47298da082b73664637815b1ac5065602f87d883272f345f58c0f1cfe305a0bbc0d501b619a40044175819602b40c98197032a24d4499850302ee05d44984197815a065c305892e832f02b430a892b00e2065407e8934832b184405641938c2a01c20bac601015905ae006838a815b24dc05681db125d059e66d844a815b24dc0068163004901c60388175117d01c6056807112aa05ac038895512a601c42bd895480e3059c0c98917045e24a41c08057004a3f54102860b020208244788db51482285417d8591035a040c79080710551064e1a58167071218044a7819311e2182c17d89ff0201064e0b38601129e015c0128187910e0616305810082cf24ec0b3897112ae1804920894e82cf059c478800d004a) (ReplayFast.packedGroup 6 0xfc049803504b6225a01fc03900ba01fc0059195019a1104295823f0d8e07dc04b8253240a0aac01f8034812f002c8ca80cd088208fc363885506e2225c0aa85350a62426c413889d1a9e036428985d680ff29041bf82fb13561b6202ec05d00fe156c066800b00721b1c29492011a4a00ec1088097020b00343b240978ab6201c22a827d02823bd4a4c849e80ff033400580390d8e031c5688d25087a07b4900909b00c101760a6800b1a4a176402e90cf0d8e01fc15682a9020a0bec04b83ab1fc9025e04491310a56152c0ff83fd16e62d749688b6280ff48040a6800b1a4a17642ca8f15199e0334867805d007200fc84d8097029e022403f414f8d8e3f9204bc595029a002c02e8347019a433c01c86c7055e484402c80ab011201fc1bc80851e0a2e2c1388411127e025a03fc3ab06fa07fc1fe807f27a616da01fc6c702a604cc01f8378829b002c06690cf00721b1c30b82ff05520abc5c6814d1f32050c0bc9342829b1b1c69291eb0b66008c057810700ed03de36384f91a49025e0ff823480bb025c07b805d0016349401c80cd1e2a16ca02ec05d0016349404b85ad0a4a30d207bc05d0d8e14942a3409780160174363852511290176066800b0d8e025c02e9386807700ec17b409782aa4804867803901be036c0108055009e261c157905925de1e241d58361011207fc1fe809716b9036e0a98010819b002c69285a5019a086490080db02a6439407b8055250d03de0058d250c1a086490080db02a60fa42d290e5029e03347ec836302aa169c97990cf00721b1c29582250a6a02144c38271242202ac0ee8a4103fe18243bd823481b7002c9798d250c1a08641128b91019a433c01c83c90d8e093c1bf860906f2077c0ff877b0a420eac72683fd0429033630680cd087e002c69286090446433c01c86990a260f242908ebb1d5e02a429980a501b64a746fd80f70a4a013c7588471194103de2958d7f0a960a4409c818124f603e206dc6c717220dd4292825104ed033610c9201001634942d285a725e600e487281530fc245c429286c5007e04ca030c5b3040600ee010886480171a94005928100160ca41938325063a00e4867803b0ab62b4403081448177060c054409791260c3c49f8ca28077002c01d8327064a0c7401c80970176033429585351482036c10b8089130e09c40ff9211015642d444940db864a0c74193831101b6081412e92330666009206dc19f130e545c3cb40cd819a04d401c8097063a0c940058f2d01760c4410b87db00aa0bfc63f8c3901120cd454940bb84c2096c153837f06b2025c1938325007202ec18282a9216a4e6434840bb864e0c9401c86c70c2e11642ee907100c2152c29686f3011202ec29081ff0b25025e04b826104b61b1c1ad8327064a1a9401c82a92b7a4e6449f92ad0d22185a04bc00b06520c9c192831d0d4a00e436380971baa0bfc06d92110f2e270ca08842881b70bfc15595bd2732265204bc327064a1a9401c86c70c2e08fc2f99399012e056a066c3290ce5025e0058513064a0c7401c92111506051ca1c80af042e0224138407f80fe0402005c0cd064e0ca40058093006a10dc20e921107d2336405785230d8e15042a38adb06ba257c0a3407f96ee2ffc5e6937b12f5002e3638523019a0c9c1948097006a10742a3835d06d203dc01c831d086e053403f800b04ba0aba005c51312be099c0808205001501fe3638523019a0c9c1948097006a10742a3835d06ce0da40aa80f7007210dc2898541029a351c215803b00020ca419286c705fa36441778087098e15f406d84ef1a7e257c03f8ec3175e3744080861d1d82329c2f885bc812f00e41928327012e056e1558257130d05361938325007213b207bc039064a0c9c95a8219064e00e419292b5063a0ca429186c71baa270c17f841d055615042a395bd02aa039c3308580819b0c9c1928039041502ee6028c091792301c56e8b9e80c3082c2958f2f05ed00ee0ef832500720dfc6de8d3f080e450a01cc00d00720ca401d8145219e00ec02a8391007600e4192805d00b61a9402a8a03055a0abc4a4804f0046007436380610ab61bdc31680bb08aa114c4df81a105fa053205dc6c70a8e127c0aa80ba80c3003401c83250076017402d86a50112013c011827100c23bec07b40618a2618b42928c8d047900ee03080390d4a3bec316824d00c200e4352803b1df618b40118abf0a55018601d821700721a9401d802301ea09ec0b38325003a00340448061015634ac02c8ad104e20a8407b862d27ee1b1c541835d06b215240668235082207fa07bd48b0cce3eac1ae8a8281eb18bca8f863280c300ec01c808902ce00344a482af01ea098c03040f5803a0c94363843d00a6148c13888a90a8e05541ae904512bd00ee01c8327065200ec900803501ee10740b386a51a8e18cc31680c706ee0c94006808901ea077c13881ff02b5059e363855d1b8a07f207ac039064e0ca401d9201006a03dc3528d470c6618b406380f482b707bc044819f0c6e232423486d301ea056c0b341ef987a39ea0b3c1670c2d067e908888d010d059e3458523055e4844234415b984a194c290868105f103d607a92011b6a196c1bf9131048a19e207bc039064e0ca401d9201006a031c1bb800d0a56157407b83250a960c9c1949201006a1a940b3842308b2)) (q (ReplayFast.packedGroup 6 0x1ee0388b5d0b562efa03bc4ad123d01766278192809701ec02e87b30156002c04e80bb009648142d486631ebe00d40db80771df6448a03bc6632246522c7d5405d813a01ec02592050156002c03f80830176018435f800d005a05ac0ef80dd04624b1ca59805d006a04bc03b85230a2604b44a3845c80bb002c03d809d01760172025c00b013a01ec03f808300c2003401680cf01b60bcc11892c7065e00a403d802d258e2454097804b1f55037605d86bf001a076451381e50b46075496340db815601fc005807b013a02ec03086bf005a198c81b8d570f6616a47af8269053e0a8401a81b702624f8c0b581df033e48cc401817511ba3b9446d40cf8156002c04e807b00fe020c05d80610d7e00b411892c7019e198c81b8d571ebe0a7c1508035033e06dc09893e302d6077c91988030112239a067c00b005a01ec030809d017601fc0418231258e02ac35f800d02d6077ca598513047603d4197829f128e04bc0cf845d025903360ff81db19a502ae016800b013a01ec03f808300c20034010801f065e033203fc07b23fa0024180807f015649ba03fc00b00f6027405d8177005a12c4612806100fe375c87186168177003406e407f817601ec8fe800900fe05dc04e8061005a002c2588035184a033c0068e19113e04bc07640cf984a0c048b2862d019e0abc08391f10c2d033e18080d104b6461483691f1046102ee03d91fd02ee1afc88d8d290cd60bc43e6841120a63fa204ec07b070a01ec030802d0436027405d80cd84624b1a05dc07b1b7e1a3204ec00b00f6027414086bf22ce05c41d28efb0eae152204ec281253a459c1d2832d07ca055a030c00b005a018203dc02d001600ec030c60b00a3157435f800d0c02075a01dc03b0112086401d81db005a4afc368404b8afe129201dc6bf0076014402581431bba02ac17d8b9880a3012c00e803b0d7e4db42bf857d042e0f8c07480ab1b69012e01d86bf001a002c02582fb00a2489c9b683d125b6077408181cb2702446c93f805500c23cd4766807b083a148c756407ba0fa14b446840618d7e05e41cf80310baa06c202ac6ff06320e92028c04b0d7e050c12d86c4809700ec35f802d00161f140a181b31aaa014402a85210a26104ca8b8dfb1d76012c05d8d3680ab3b743c488ca80a30c0c465924a80771afc016800b02d6077c028911700c201540948d55007648cc03bc25d033d018600f80559e7e3d62028c1ff03be002c0b586bf001a376c02880551abe01846aa803b1c5e02a409c807a80ab0074010802d00b6015402592b51e56336c81482ae80c3014400e81ff03be002c0b586bf005a35540258e2f19b63cac9de80a920522b2c055880280a307fc0ef800b02d61afc006802d00a21a94a598061065a355401d8e2f1e5602a40ab944b10050186006800b02d601440ff81df1bb600b46af8061242201dc03d813912de066203dc89914d501de0b588e7135227044da9233075a04bc0b98e2880c3200c4d489c123e626d2028d2c700161afc006802d00a207fc0ef816b1aaa012c71785330152182427c876500c2200c881814880a317fc016800b02d6077c0ff804b8a261484718402d8c06012c0ed804b0c2a00b4215819c80971854016843b001a002c1bd8037956225ec5848313066a04e44f7402d801a2b442ad802d00b605140938129058e012c005861502d6077c10281350c1a0144333849b006d0146016855b11ea12242ad802d11ea3bec3068ad100b6051409381290096002c30a816b03be081409a80378442009401d817107d600da025c00d0c262b442ad802d00b6051409388af058e012c9028f2f00a21afc9c589410d3a36049c5860f04b6104c2068d350a2e1ba461c807715250146568855b005a016c0a28127058e183c025800b04b6104c20680150a2e01445d686f718721aa4366809c80ef009407c81610aa22182025c2fb15a2156c0168f2f053e249412a805b040a002c0ef861502d600340a28127044208aa01dc16b03be248405281ff1c5d00b630a800b15a200b401d80890ab60bfc0b582dd019e003417e8263058e441437b8687186e027201dc2fb005b480456881350016048c2ad845f051e0aa41578ee30136015469590b1220a145c24f80d301a203ac2218efb08a23e1413380cd07ee183c208803b00fe032445c8035138a0fd408b812b005a4b1c2ca8089013e027403d80db01be012c62792c51561012e03b804b0832130a06fcc4d0455036e2e893510d6a2c0203dcacd02c1012e025863f00ee1a1c26182e701221dbc3b587090dea01ec644409d93b22a4c4b0881515d901de47084b90cfe31cc6db403b855e145c044860f013e441406880df0886035401d944903a6001403b8f090eb636e404e8240819b18540b5403b855e00ec88285170d7e0b5203fc03300bb16c413f80f48093313c461400b80ba00e400580cd007e0124363860305d90126568805b1a4a04142ad80db100d00fe01f805d019a433c00580390d8e01fc692820305da10940a0800d0eca234412e81df0d8e0a3c123861704ae0dd4000867d0a62012404b8147043a1baa024c30f1c5631b46af8e1d00923a820a0c25b00b901fe02e803900fd00fe02e8217007d025e0ff83ef11d100fe0059195019a110402e803f0a4a004443e81f504a6065a01fc00b232a1b1c11f805d03ee) (q (ReplayFast.packedGroup 6 0x3d6409885470062115478b408b8fda154445940818bfe0202030c05f0d9a017c030808d01221a5435786ab01160274006883b012e210a04ec00d1069022e02f86ad0fde1aac357869500c202340489255013a213442d884501161c8204ed25500be1ab43f780611372018402f86ab0d2a0234048887110c6025e67e808b8ada15aa03dc6af00f5020e2fc88c48103173c3f7407b8d9a017a030c08100f620a402f8dcb10f20184041832500be1b3435692f30fdd01ee005806080cf47ec02f406180be47ec424405f80be019c0308829013a022c047800d1072485404b406780c2019c03d800d103d01ee03380ab00c2023404587d5038a04e40c4406780f60274045808f22a64854033407b801a02748a9807a8157017c40480610ffe02748a98611102d018604e80610156033402f8877011a022c0c681c50fd1033640780ab811a0244055881d22c6202a055c05f015644fc43f40aba27e017c046809122c621d2054c00d1085029e048808f0c41027640c805f10f644fc45e40978c1621e2041c08d011e217c8a48081801a20e203dc6111079019e308860b1181017e91d87f7001a017c91d88ad107e019c46b807f1032205479c8859072621b2033c08d0122458a02fd23b1179014e6e586d1001a014c2a8802480a700346e580f8805348340af4015802a014c3049307079e457c59486110c26017c0ee8f2129aa040c2918067005e00cc457815724b609dc54184b1186e00a2033d15f260e0f3c0ee810329aa3c8430986110bfe014c304830929be2ca44898387084e006492d84b11506019a02fc5ff0c2600540298609260e0f3c8af8b290612077479094d5020601ec857949d1226055c02f8145049101ee309861111a2496c258895f00cf30e40144053a60e0f3c836915e802b019c029873f043e17fc18480150826103479081ad20da184c363800b0b021fac44188a922e61b8c29190c504ce2a0c2ca82050b720402033c0530612104c20688f3022247c47b1405380a6457c33b85ff0c260c2432d838680a7457c30880530c263c8430486b70bfe0c249838623207e1afc01d8067003209d492d8a8280cf099c0fd891280a7457c12e86132422367c084808700420a2c27a8fcb0c22182402986b706120224033807b13fa28d452488a7085e35ea03dc80100de04e4a03406793ea2644a6289b480a7184c12e85ff0c1201ec0108023010216cc03380970d1213a48af81bf2422014c61c8082812f4c1c18490c50d8e039c06c86911de60d142a4406784ba184c9088d9f061201ec010828b010203641288067012e0f4c4cf409788160b6c1b740678bfe019c98340838112068a03dc0d9010e034406a810920dd019e1eb941880cb18f4032405da34e4cea02cc0ef150d006e0ef800b02d6006a022d2e101f1006e066801a808327645b181cd1791006e00d8059009600b40058041008a04040ed83ec808b00b49908d150096002c147804509ba144c28a810d04020c3a022c0451c61010602c8d150036012c016800b051e38bc0208e31097600a4022c0451c5a119c34f8e330a4e38aa022ce3101e6022c0228e2b1126443c23687111c66511429a852d04c64f446cb8e351c3a38a403389ae808b107498f40419c5e016468a801b009600b400580411c5a42d408993d1021a0abc7148c6d00b629d471584bd12b6076c5c38b630a4a11c49f540419c5e016468a801b005a549422185291c560c3c25e80298202076c5c3401b801600b4025805d02d6077c0668d5f00b2345400d8e2d008238bc01480450a4638aa022cd15097a01147189383127e0fcc0bc8e291006256c0ed89d8805303340b581df005e00a400f8031293a39dc71584bd008a38c49c1893f07e638a44ad81db1b4a2582020c00b00ba03340ef816b00b2006c7168d15005a0104018949d0cce38ac0228e308083002c016804b00ba03340ef816b00b2006c7168d15008238ac0228e3128524dfc9c1893f021a273418786b6808342bc6a39011261a3bbc02980e701ca273446486b68037077c025802d00160a3c29a852d1df6365c71a81a51abe046468a808b1c5e134c00d90b501d6044c9e8810d1c3a38a491982b71f0d006e7178d971c6a06946af811900ce3454020801b1c6203cc6ec84bb0562029c38a8fad0eaa054403d88d51b5901ee1e183b516c9017602c804b005a002c295949d00f6025c0bc809d0a860174041409d805a14aca4e800b00b201ec04b815680bb212c0f1842b083a116c77d84df0882017c044809f013a2c747ef805c813b345c71d89ea812f03949c190110106445c06681ab02d6006e4018d5f1c6238d468a8ddb003638ba041c54318aa151203dc0590096002c03d81b9035e06d40dd816b100603346af8e331a2a376c7148d9702ba26748cc407b805a012c56d93f30a5652bc857949d00b2002c0bc81e10b023f6c2758083270a1114351862d230224844c3825b00f5020e005802d0a565274874407b900602a44e889d913d613ec75d40599a56012c016800b00b2145c88290b101a2020c7c28097019a224c08081db00f5025e293931f044210744af80708107002c0b54059801605ac025802d001634ac0ef8059019a020c35b81012842076c48c408391260c3c08390b480b3077c6958093293a42bc66c8059226200d4068841d02ae48cc03880971191) (ReplayFast.packedGroup 6 0x3ce079825b011103ce364861701e60f5c98340f383b62c1495f86ca81db2e64107939881d7011c3f340e98ac61a02066d2af1e92136c1db831307f60ff48be835501f6066c066405d80ba4e5a073c3890029037e07f84cd018102c6358863d0b2e461c4d085d280a710e403e404780160fbc02380b100a615ec10280ec808f02c4023800b0496032c36886cd0d5a1a542a582d701ea33f42b6800d0d5232cc073860d138d02c6006800b0da2152c36686a90a9a1544038860d01cd011e006800b01d61b44074860d01e6011c07c854d0162037c77389fa81eb15342a9833712d903ce0b180e98016003407440ed801a33bc07c40539802014c52340eb801a002c30480e98d9a1aa4368854b01cf0224071c1f7032a20dc29540df801a183453640dd85c64dbc03040558d7e4db49b083d107c615fc0bc931100a9000e001811a81b7000c0a540d98006494206bc003027903560018f90819f000c7b740cd8006317a061c003024903060018724817f30e40d140bd96be274c09c83351fd60c442518b30816b077c11040b194f22a42056d2dd010102aea72809e81531b5c02840a78c162a5204ec60b12c50246028860b17d101460fe83830b6a005c22f805100f5005e03d8017012202745fb8615117d027603d80170122027419140a597c230bc5b6409d8c0e18145c94091801a012c048816514f502463068613147a014c5f4408f8c12051a046c4ff0b1e06fc34282dd244d022e061806081070f447e98a42802f01ec025807b0106005c0468b930c1a020c51f8b6d011e022c5f5932f07c21d1485c8a3e811b01ec00b808f011602346e58091013a18dc306933716d1027604e83e10e8902766e5860d012d02360468a24811f020c045809d0c1a023c0448205014a33dc51c40a59b963f5459b408f8c1a28fc0478bea813b020c5c98091828e173c2fc8b8e802f01ec045808301222e4c0a3809d002e2c8a04ec0831726092c1cb40918c1a02445f586030b9e2f9204bd1fb15e102460ed8a3f011f08248c38603013d023630185cf1475022e041800d14f62a7404586ad0c062a5a045c00d01061b3454e40838c2a25c203dc08317f601ec30a8b94810701ec5ca86030b9e2fc203dc08317f601ec368408392d22f8c2ae860f16de07443088be317f201ec9cb8bc480f725a42a78be280f30d74097905a80ab05ec0bc801f00a901864b9806d13122584030898512ce02949a9898b228200ec03c4061801a0184102802500f6079a030c97300c225ec036898912c2020627f80c908561eec18d868080f725cc473806112f625840368989009a01ec47f8079040a4cf4058829a80f7168c064860d08560cec038406180c2250c00680250b6a01ec4c580811246020c05683d10d1a23bc8be408380f6262c04186bd0cc61bb41d5800d004a40dc13490b28107027c006802500f6262c443804b11fd020603d898b00c2250c006802529b2027c4438ceb11fd01ee4b0806d13121b5c04788e10c06035c340406d8c1225ec4b085ff013e184c933807080c30034012808300c20204036808300f501b60418985014a226c03640838106027c006808b015a02344bd9187040a1994477408d92c202344c4808b015a013430688ff182a01c2041c083011a26244b08603011f03f4038408d8bfe027c04580ad12c20234026897b24ce0242046c60911fe0034012896112f623bc93390e106722554215813515a1022e4b0808b12f6023c04f808d24ce2624048c61312a9023e006802501163f54477820529d2295c49183b3047e262c3f28fb2811b0034012808b1faa23bc04f93df0096262a045c9610b46022c10280c9085618244c4833b04d9022e00681bc810717e44bd40818c12262203dc00d004a01861fb806080db17e404f406785024b7a030c97b130a25841988599003623bc19c85bb026a10ac2178ad112a9017e5498999014227f2007c5fb1526266454e8a6b1a4e27f2001c05f0d9a1ab43f785f90006017c1f7800f118a372c054400380be1b44001882d0aa21f52007c05f0d9a1ab43f7800f0fe5000e0058002801f017c36886cd0d5a0cdc3f7400380be47ec033800f000601840368853009a454c411406d83b6017a033c05f00ce020442b400f80be003c03d8844801f017c8fd808d011e00348a488348007000c007805f1242014c0058830801f4514001c05f0006003c1f788cc801f000c00787ef00da029c041406d80be000c00787ef00da17d41f788c480db017c00183ef11a5003e048808f245d000e02f89210d9a1b4435687ef00060c9402f800f0c1a022a007d2f3257d000e02f89210d9a1ab43f78003047e017c36686ad012e017c490834b001e02fc0468091011e37cc6f3930d1e5a4dfc1198def1be237d4664875e8007017c49086c103f2000c03680e307ce15a2036c17f03f20a3469f802f1ad60de2001c1f9013a017c49086cd0d5a1fbc1a5806d05122e2c0018f2d254a4ab2001c28f001e000c05f808d012237946f5820d046501b602f89210d9a1ab43f7834b016a030405e80bf011a024407383e70cde44e40558deb1c7e363c036853b1bfd027602f89210d9a1ab43f786c1013a07cc0fc94231f2e4e64a0e82a301c6039c2b48d0d01573cb46ae92ac813b0234047809704b637b204bc05f12421b4436686ad0fde19b42a586c102fe)))) (q (q (ReplayFast.packedGroup 6 0x20c5fb8b3b011618245f5408b947e00343e98a9c8107020c03d801700e2447c31b83bd17c1020e51f800d153a01c40418beb043e2fd42fc809f0bc635bc59d40838412461c7ea809f13722cea038c00d247601a4045406f83b6025a034c00107de01ea032c60b13b9018e0548f3c80bb184c01cc039219e020c02e8ae101762d5c04c8bb3001a0334540405d80c601a403286b100ba02642e380390c224a245d792a080d3017404c85c700de22fc5d7807104d24ee4034806500ba2b8c9208b5880e3018c04c805d0b8e2ebc45f80390c1604048c392e50d0501a6032805d00de22fc038806916b24f7c5958325013201742e38baf00ca1ac436e83ab013201742e38baf00721aec1a580650d620e0c07787dd06e101a6038809900ba171c0378baf117e0d2c03286b10b36187c36d86dd057a069c07786cf1ac24d2434180691a923de406f4071813201742e3806f175e003403286b10bf635bc44586dc80cf144c7604065813201940068a8880cb02640328ae913a6204409c807080cb02641a5800d151203bc04c805d1772018c01c86110c7222fa02ec06501320174033810100c6461c102800d151202f4038405d80ce019404c87f10072183c2a58611071222fc02e8ba080cb019405d806f117e18f43588063001a29b492086dd14aa0eac439888a80cb01bc04688bf0c7a1ac4031828f230e4d2436e86db040e069c367868300d20b0405c80df00063de4116406380ce040404c80a300c6221c5194063820202b441580a300ca00e40318611117e023c31e8683250a17f417280b107763de406040638d62165c03192af10220edc8b583fd2632047c324864702b2030a056c101110e028e032800d01322a244fd80390c224ce445f4065813200e40518057015a2a2435883890c22019445f40bba47600e2056c0a30072015c03880e7030a22fc056882b013228cc05cc63d0d621b7434086db034e1b3c34182c1019d02b60c380388147286c0338101001a221c536409992e200e2047c5970c7a1ac42e884d72471023603381008107180401c406f8c2200e2033c60b00710166087917c8073016401c851f008e00e202cc039008e00e4006805902c6295202cd1fb0073028c01c89d080074904001403980b20e3401c8b5d00ce1c9c45f405980ce22fc597806f15ce020c518805910ba4d045db8269011a3b3c04f408d965e01640a3806f15ce0c948ff4059965e2e7c02c8101177e020c518806f15ce0c9401c8b5d00ce22fc7a283ab10e60e8445b8bb680b301bc19885b500b1020e01c8b5d00ce020c45f406f80ce00e445f8b5d00de28c4041d02d173d01be01c8b5d00de051c5df83b71e8a2e7a037c313173e00e45ae8067117e0734199820508020c8416e8bb70bf201bc154403993a200e45188b870142020c5978b9302de015c1d7408380ce22fc01c8a3100ae2a1c4e880830202092c5738b87173e4cf405685328107015c5438039272228c201ccb9f01062edc4e88057150e00e403c8ae68107019c45f808d177e020c0a3408d80ce22fc0058ae726e615bc5c940838bf2324c037c7b9013d019e03780831652020c5ae806f064a2e4c4488b9f13a207340468609028e2efc2b78067176e09e47a2858f02da0eec6ef91630802129c06b408d811e28c45ae8b9f13a22e4c041800d150e0d2c4488bbf0ade01640e682091e8a163c19c833307760ee409d81370d361a5c18b84010b761b6c06d80d68107028c57389d100f32054030406f801a09c202ac6a10d462144140952b1eea3642004c0090093012c02a400980121804000806100121af433186ed07a2355c65b8d4d022a413c8f8856d29b206fc000800d013200340df81a323e202e400681bf28c201d2004c049071200040308409080a072c1bf81bf001a1afc004847922361bbc06981090206044431b856d00de020c03c809925f60004970808d01732c4c40a89f68133058407c9461152501e6000800d080a1afc377911b00c2027c09a829103d604fc9ae83a50d4a01e471c807f01322a4c02f83bf09fe427a04cc1350272221c4ec89ef12fa0efa03fc0b901f101be03081bf001a01bc03acbe1019603e46e789ea80df01d400681bf03461afc03086d7009602eca588dd701c601fc2a7801701323eec615906302d201ba04cca17132207ac7a8407f9a3e4e5c52840758d7e012c2ad80bb2962375c30b4049928e01d491d800d0002018400a8617013e43c42ad80990856012403a923b001a000403080150c2e251c878855b013211ec24a86bf1dba002465b80d300fe151c071826729d60dac2064099817e026477d8625001102fe35f87c5037e000400680fb0012040c05f40fb8126281a075cb47041229aa03ac60d0c16087c3048001001a018407580d301a20c1c084810302221484a6f927f0d7e02ec0908075150609c203ac60d001a170c03a826729d609da075d51d00110006023800101f615ec2d0800d040a33bc07540fb8002183435f8001001a15ec10980fb0d4e0cbc9f189b3040a1b4407e8cef039d03f62a585530a9a1f240f240fb800215ec35f825b0f89000602380010c06076c1bd40f3a6c2537c3e2936505ea1a8c96d931319c500060a383f701e6045407d834b07ae33f488f94d90bbe4ae41bf89b919d614c494e800105120cdc1ed40fb83b6051c07ac33f0da1) (ReplayFast.packedGroup 6 0x44da4089800227e2042c00113f901e60008c2080db00044cc4049800226a2023c0010092011c5a64067800201e2024c24b11ee0004588831313ea1f8c030403b800200ec5be804700922d3201dc03b001600040338c1f13ea30148168a4e80cf019c01d86c107c24b541e58821064a0e8c30488fb02f100ee0008b11180a00ec000800d0bf6293c041800100d9020e00083132712005a033c001180a000404180670076293a033c00100cd020e000800d0bf62d3418a801700764e24527406d949e019e30480dd183d011e0008c05000627d400685fb1e72018201bc60d0bf2000410f837f06120bd436383570eb619c4012c0010a42019a000c04700da000402380248003011c0448205010600040ed91fb006e26945838a090cbe2baa03dc3250d4d009630680248003011c012860d000201ea041c00b005a009203dc1db0ea501b6309806c806f076c0704017806e01840068ab113de04e40418b77038a005c030800d156227bc09c807a806f003401b408393de00340308ab10272020c0068ab1049601ea041c1392611005e00b83fc80f73fac5a34071847a127c01c406f82d602d2034c021004616ca02cc6c71b8a1a9a012c6d1001a01a401c85530a9a009402c891a80db1824034c1db01ea00e2032c54f0071018e104805186660ce434d81350b760136215842f15a200e201ec6370c7a02aa018d3dd0071005e01e818a8007005c3088002802f000c304801717d600c451f8069003500c60018017001a2a744f28209067204e4036401780061824023806e80070034018804d00062a6c59c801717ee3f54102857b03b62fa200bcb3900d22dac4f181cd28260242001c069006200340018b1b137629bc0428fea80070134006800313260734028807b002e01c454e800d0152029a028c04d001a000c4c981cd0062504c5314003809a00c400189b100a20ecc03189e50c02020a031c3ef00a300c40268003002e01449b589e480a301ec018804d011a000e0e6800300a201ec00b850300e2018c2c9854f0139018e816804b147d01460e69413205a284c973800b158d000e0e6800300a20ff404b850301d1000e0e680630006504c56380471675018e0e6807b002e140c0ed8b3b23e6018c3608af880c707342808686809b00c40348b67019601345ec80631c362f82031cbdf00a24f7c9ce404d801a03e4034803101962d9c5ef89db141e005c0268a3705c64f745e0404d8c1608642bd8be08063018c0268f3d00c601340188bdf00d22d9c00680f900060142031c06300620134034800d01160194537408b80d201944088085827224f2032c1cd1e8a0eac1db807b002e024493a8503104900c60268063006201a40068a5915a62bbc57b81cd00ca2bd48168f45080228141d582dd010a09a4767860115e502161d083a5062205b405b833280cb003452c806915a62bdc0e68f45205a0eac502914d08020c4416e80c4809b013403480630062248457c8b6d17c22fdc04c81cd147e220401d807a809b018c018804d15ee47ec5fb404d80d201345b691fb15a50136032804d076e47ec7a28be0809b2bbc57c902d03b628140268af080cb005c0328aef15f20734038c5030a9a164a032c01700f601c403291fb17d62f84281868705ba0b8c51f8fd310a23edc04f4071801a47ec54e406580b22f840e6804d023a28fa031c0311346018c8fd89e480c700c44d1800d132601a44dd89e3000601440324031808e01c401889e50d76022c1928cbe806301c402389e5010a018c03d83ab0062278431d86dd0d6218044ef4031875601c403489bb010a018c01891bd131d00c61ef83dd075601a4406807b139a007c018874701074a144ef4071810a018c034804700e2020c0058a1c8107011c192808317c21aec05680850106011c0318071146e2294034807b07560f741ef808f17ba273400f80310e8e4a145ed408f914618ec1fe934707f607240e082e10dc2134c06c40838162011c031808500e201ec0348325039a020c04785791e8a0eac1dd83b907460e840b68269014622ac5fa863b0c3e062c05286930b3a167c09d813705ca15c406a40a3864a0e8c94e86bb0145023e51f85b5011d020e0e6807b010628fc51c86bb07fa0eac1c189f123a628ec11486b10fe9020e0e6807b064a020c05c83fd07560e8c1d0816d04d2042c9c98964817307345f58be707fa0eac6b789f117c902c6034800d14de03e40238a9d0d760c947a283ab015b0e8c94e80a387060dca038c07b00d2003403880f9205a29ba038c06901324e44038902d267217dc5ec409996da40b45f04085801a2a6c0428a3d01324e445f44099808e4d3a04bc615007102160348b6b17be278c0e6804717ee0e0c042907b25d902160238bf7070601a45b58bdf13c60734031807b17da02145f986710c86077c71b408580d22dac5ef89e30107073483d887280c7011c36b806301222fda031c0470106018c5f04083808e0214041408f8c1628e2046c0a900c9021636b80170a060f84042808d039a27944c78f4105c618dc342408d8dae005c281811d0b1e4dd451f40858dae005c28186c107c24d0c42e808519764a7404581cd0b26163c2a5856d255217bc2a1408b87062792041c06916da02a4038c60b16d101a60388069010501c650080708107020c0058070810701c40418bf71652)) (q (ReplayFast.packedGroup 6 0x20dc568854b00c2002c01a800700aa00a403f402b80160004015816d006a013402cc061020206340c5813900bd0136026824b02fa05fc51093ec809b0f341ea817a8057002c000802b0e8602cc43594db0a56152c0308ad1001600d402680ad01b600a601492c0809b00d4001806100c60164026406381b20154661404d80a2013407c81c71c0100d600580628057002c00080350056018e0368063018100ae00580030002008c01f802b00b3082405080f9010a04d402684c5105e00a201ac0010006016401a806d00c7018c06640358006007400580590002008c01f8209014203e40428135009a04cc01a84c5018e00a2042c18f252e05bc05e92ef01750166005802b815a02140158feb066a0264188869726860e8c1a880a88057002c0814023801600040018023010a014406d40238056016419283a325de0e9c1d5826925d6008a02cc0bb019601840e3813900b100ae0b78cff1faa017a00ec00300160254015801d012630b411390cf014e024407380ef1ffe0382052c0ad198603e2051c0eb013102761bf80148113164c04480ac812f018496080c08117022c04f40418082033a045c01701ea4ee2044c0df023a0292041c0b9076e02f203dc0ad110e03e203cc0d3019e037435980a280eb036c66180d880d3129c00b40599ea201640c8405d800217fc01e40598132028404e405581b204e4066404782724bd40244007800e0ce402f401f803e006a020c8b1015900ee06c939101b5003e01d8085001e05848de803b010a003c0b082e300be0a6413483ab22a2023c1d983b70176462405c400f8076017c0368009011e01040c683fd02da0eac1d983b7001e02ea020d30100d900f6627809e8077012c013403988ca00e2018c471007100560068014804f009c01d8160804f03e4001808f007a15bc00b9239013e00c431b86db0d2a009a018c08f237202ec1e08040804f01b42b7803d1966005c05d8027006202f2020c00b017100f69a980d8806315bc140824b007a4dc405c40278ade01b40e6946101b1003e82c80b88013184430485ff0c2600e404f8001001e0eac0049267004500662178038801f454423c86bf003201740078041277a34b200cc4790c12003c02081b502f20cb42ff90828013003c020805d06860f449b080190012489c34586ed0de21a8c0da86350471006602e800f00820d0c079400f8c26017430486610d8217fc0068cdb1f32003c22e85770032440c013874506b20d9418587bd04cd009e2ff86c100ea0174304800f19b61174212807b000618dc3088030801f01a402e85ff1f3201d430486c1008e4d0c001800f0dda18dc01380310aba01643e14031802e00047bb8054804f0034352876501ee14ac1418531049e45c2007c07900d215b4006805d0bfe3e6403a86090d82011c9a180390dd2009c00786a50eca03dc295855d013e00049338054801f0f5c03a805d0c121b041a0800d1a4a43141ac854703fa152c00b8001001e4bdc01840698d824b5403490c50a9101a696a83ab0d821bac3448cfd00f201d402e86090bfe01a4951917306c202cc291855d1872008a03cc0750d8232aa03ac05d0d82204c0f4405d8c2200ea02ac00d01b602743e980d8808f05e4098830c8083184400680410bfe027c30480010c2600e493380d88083017402580410c1200042ff809f24ce036a020c60900021f4c0418096806300c4056403f81b2082406d403b803e182400d402989f600e2011c04107fa035200fc613007e011c3098057007247bc1818061002a101403c82d100ea367c90885ff003e1a4401d8b530caa195c7b190ef226202bc8828023005100ee18186910c6e09a43048001271a005a00fc0470c26015c030801500f201d46cf92110bfe027c16884050756000c8f78107068a42c49c18515015e42d400f815712b21d8c2a48735000a015401d9333095101d6309805700c2096c00a4047a906011c6de807480f3096c6734075a9064a347908a18808f520c309830301a203940d48075074a40fc14086910bfe011a03ac613290601840d780d1037e000c02b830300f201d404580890de21d9c076408b81723ce402440898782023c79c808880f3015c05d8097102a022a023c0ed173200247b5403b802e182400080cf0b3200b467d8038806316342c58040802f005c02380b7007601e40748f49001602c200bc047016e02ac00b80b5017e00c400080f111ed00c630680d70156011c05b8017016a0b8c0184017815600342fd8609272200060008016807b000401e4075800201d2075c00101d501fe000807e801f0004007405f8002017a081c00103d50186000806080830004020404580020112035c00100d5040600081fe813f000404f40ff80024f0a07ec0010a4103ee000829081eb00043ad40ef80022102074c001251d039e00088a081c3000440d40df80022dca06ec00115d9036e0008a3481b3000454940d780022f4a06ac00116c5034e0008bd4819f00045e440cd80022762062c00113d5030e00089f6818300044c840bf800227d205ec00114ed02ee0008a6a8173000452f40b780022df205ac001183d02c60008b10815b000452240ab8002293a054c00114a5029e0008832814b000460340a380022f5a04ec001166902660008a16812f00045674091800221ba047c001158502360008b128117) (q (ReplayFast.packedGroup 5 0x122009c0110016000c000801907fd000e00580110026182407e85130006170c295825d00c2096c13b85350041000e001800b0022004c30480fd0a26014c006801d004a00a40158023019249fc00b84b5094e350c69d80a1020500ae005800d000e037403380d8804700a400e8025001600343048007004602340338160804710ac00580110c1203f401180410d0e0b7415740238016000c04080228053002c00880030c1203f406680c3018a00a421580810982005a012c0030016004430480fd0136009406680c3213e00a62e280c90bf2165400b81f1013d00960098d2b001600340298609004a14ac2e280c90a96018400b84b5005203ec03f807300a900a6009852b0006002c008860901fa144c0038c471b0e362c01c84a71b1234f403c402580161824003843f10d632d4898951700961b1420882691ec60e6433292f30115007600580110c1203f428980070039008e03487ba803b05ac0ef81011c61004e00880070a52149400e80130b8a01f435085a70b42480c4e281d88027007402d8012803b14a42928011172217143048513003a015c12d825d04ae01c42098f2f058e3c8478b401d8016001c0088525172214a42e2806104ba01ba007c08f017a020c36f800e8023184c301860d001a007435f800b005a000404f8011026a001c03d8023230e01d4035935109fe18dc375856d0b1e009403681c700c1009698e80108047008c000401d801600b4000809f002204d4003807b003a008e07f81612566023200ec09f000201d49a8863d0152221c04740118016156c66f852b000210ac301803c8017004430a86010015004630a800d0d721574003860103b1002e2ae852b0c161ae40e18007800e182c0058061013a0074003860d00220dfc50885f901ea009200ec00b043e001a008c37f07ae00dc206400b800e002c0088029009e0074011810103be182421f85131c8631d4018808880530044003843f15a2077c08080290046182413285131c6100a60038011087e04040ef852b15a2018402180231c8631d403b80390a6a3922008c007001a007400881df020200a430480610a2603f46b48c7500aa01fc07d8169272d00a6003810103be0074043810d0c1203f41328e308023001c2fc8011003a14943f040238c1203f2010ceaf194200e475a401d8c1a001e00690cf003a000c363800b0002001c010802f00660c9c0fb8edb004600d401080b3115e01640ef816d02de09ac8f480a28047001c017801d004200cc76d8017199e027c00580b30d8e07dc8f580010006462c0be8035004600fc1bf865b2416018400a80f4800f002c00086c70056081497c819501c6) (ReplayFast.packedGroup 3 0x580050096001c0088057004e004c1028003271e0002003c00b000a000c00d4005800a096c0094005802e002c2ff809f0016001c00b8009000a018400a8003002600340058001002e00241028007001e014401d4017801a000c00580130002004428980fd04ea005c00c825b1d5d005e005800300760002009c0170026004400580fc802f00340058003003e0004008805d003200ea009c00d0016000c00980010022001c00e8017003201d200bc061014a019404b8cc3002e036200ec06100aa040c00c8047002f22c40364013801601840018011000e006c02580170026015200bc027008a019402288112582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36250 : (runProg 6 (evenMask 217) (s36250,get4 s36250 0) p36250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4056 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z5209,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5842 u112 112),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7403,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u84 Z179 84),Z4468,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1058,Z5358,Z1058,Z1058⟩,⟨(R u116 Z1850 116),Z6802,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7644 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4783 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R Z5492 u112 112),Z1222,Z1222⟩,⟨Z2045,Z6919,Z2045,Z2045⟩,Z3326⟩,⟨⟨Z653,(R Z4896 u76 76),Z653,Z653⟩,⟨Z1427,Z5652,Z1427,Z1427⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7133 u28 28),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4192,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z5245,Z907,Z907⟩,⟨(R u65 Z1695 65),Z5871,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7437,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,(R Z4548 u102 102),Z267,Z267⟩,⟨Z1105,(R Z5397 u112 112),Z1105,Z1105⟩,⟨Z1871,(R Z6843 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z7735 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4809 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5519,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),(R Z6961 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3385⟩,⟨⟨(R u7 Z720 7),(R (R Z4955 u78 78) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5692 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z7201,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4308,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z5292 u112 112),Z969,Z969⟩,⟨(R Z1761 u102 102),(R Z6738 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2833,Z7461,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z310 7),Z4683,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),Z5415,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6868,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3057 121),(R Z7762 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4832 u76 76),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5570 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u107 (R Z2236 u105 105) 107),Z7045,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,Z3445⟩,⟨⟨Z761,(R Z4989 u78 78),Z761,Z761⟩,⟨Z1566,(R (R (R Z5725 u102 102) u109 109) u112 112),Z1566,Z1566⟩,⟨Z2596,(R Z7253 u28 28),Z2596,Z2596⟩,Z3854⟩⟩,⟨⟨⟨Z87,Z4376,Z87,Z87⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5328,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1819,Z6772,Z1819,Z1819⟩,⟨Z2860,(R Z7568 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4745 u76 76) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1191,Z5449,Z1191,Z1191⟩,⟨(R u71 Z2012 71),Z6893,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z553,(R (R Z4857 u76 76) u102 102),Z553,Z553⟩,⟨Z1373,(R Z5602 u102 102),Z1373,Z1373⟩,⟨Z2313,Z7073,Z2313,Z2313⟩,Z3517⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z5032 u78 78) u109 109),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1592,(R (R Z5821 u109 109) u112 112),Z1592,Z1592⟩,⟨(R u116 Z2647 116),Z7300,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4071 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z5216,Z882,Z882⟩,⟨Z1649,(R Z5852 u112 112),Z1649,Z1649⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7413 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z194,(R Z4487 u112 112),Z194,Z194⟩,⟨Z1073,Z5362,Z1073,Z1073⟩,⟨(R u116 Z1854 116),Z6813,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2910 116),(R Z7689 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4793 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1226 84),Z5497,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2053,Z6924,Z2053,Z2053⟩,Z3353⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4901 u76 76),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5662 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2472,Z7153,Z2472,Z2472⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4203,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5252,Z917,Z917⟩,⟨(R Z1706 u105 105),Z6716,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2761,(R Z7444 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z271,(R Z4636 u109 109),Z271,Z271⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5401 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1893,Z6848,Z1893,Z1893⟩,⟨Z3018,(R Z7740 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4814 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5527,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6978,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3412⟩,⟨⟨(R u71 Z733 71),(R Z4964 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1499 u125 125),Z5696,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2544 121),(R Z7217 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z5301,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1788,Z6744,Z1788,Z1788⟩,⟨Z2843,Z7469,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z316 7),Z4702,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5424 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z6875,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z7775,Z3071,Z3071⟩⟩,⟨⟨Z514,(R (R Z4841 u76 76) u109 109),Z514,Z514⟩,⟨(R (R Z1340 u94 94) u122 122),Z5576,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7050,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3469⟩,⟨⟨Z772,(R Z4996 u78 78),Z772,Z772⟩,⟨Z1578,(R (R Z5736 u102 102) u112 112),Z1578,Z1578⟩,⟨Z2629,Z7266,Z2629,Z2629⟩,(R Z3899 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4408,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5336,Z1023,Z1023⟩,⟨Z1825,Z6781,Z1825,Z1825⟩,⟨Z2865,(R Z7590 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4750 u76 76) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),Z5453,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2019 71),Z6897,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3257⟩,⟨⟨Z561,(R (R Z4882 u76 76) u109 109),Z561,Z561⟩,⟨Z1381,(R Z5626 u109 109),Z1381,Z1381⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7077,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3524⟩,⟨⟨(R u1 Z814 1),(R (R Z5037 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1598,(R Z5825 u109 109),Z1598,Z1598⟩,⟨Z2655,(R Z7322 u28 28),Z2655,Z2655⟩,(R (R Z4023 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4100 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),Z5223,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5859,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7418,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4505,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5370 u102 102),Z1077,Z1077⟩,⟨(R u116 Z1858 116),Z6831,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7704,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4797 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5504,Z1235,Z1235⟩,⟨Z2075,Z6932,Z2075,Z2075⟩,Z3372⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4935 u78 78),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5683 u109 109),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2479 u64 64) u176 176),Z7188,(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4239,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5256,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1734 u42 42),(R Z6721 u28 28),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7448 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4648 u109 109),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1129,Z5406,Z1129,Z1129⟩,⟨(R (R Z1919 u102 102) u109 109),Z6856,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3029 57),(R Z7744 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4821 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5531,Z1288,Z1288⟩,⟨(R u107 Z2222 107),(R Z6993 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3422⟩,⟨⟨(R u71 Z742 71),(R (R Z4971 u78 78) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1556,Z5700,Z1556,Z1556⟩,⟨(R u121 Z2551 121),Z7234,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4344 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5310,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u107 Z1793 107),(R Z6754 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2851,Z7479,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z320 71),Z4724,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5431,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6885,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7790,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4845 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1359,Z5586,Z1359,Z1359⟩,⟨Z2261,(R Z7058 u28 28),Z2261,Z2261⟩,Z3489⟩,⟨⟨Z777,(R Z5000 u78 78),Z777,Z777⟩,⟨Z1583,(R Z5745 u102 102),Z1583,Z1583⟩,⟨(R (R Z2634 u52 52) u179 179),Z7278,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R (R Z3974 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4419,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z5346,Z1041,Z1041⟩,⟨Z1833,Z6786,Z1833,Z1833⟩,⟨Z2872,(R Z7594 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z337 7),(R Z4772 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z5482 u109 109),Z1210,Z1210⟩,⟨Z2030,Z6903,Z2030,Z2030⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z615,(R (R Z4886 u76 76) u112 112),Z615,Z615⟩,⟨Z1389,(R Z5632 u112 112),Z1389,Z1389⟩,⟨Z2409,(R Z7097 u28 28),Z2409,Z2409⟩,Z3548⟩,⟨⟨(R u65 Z840 65),(R Z5046 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1603,(R Z5831 u109 109),Z1603,Z1603⟩,⟨Z2659,Z7336,Z2659,Z2659⟩,(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4115 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z5234,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1666 1),Z5864,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,Z7427,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4512,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5393 u109 109),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1862,(R Z6839 u28 28),Z1862,Z1862⟩,⟨(R u57 Z2945 57),Z7713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4802 u76 76) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5509,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6938,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3378⟩,⟨⟨(R u7 Z713 7),(R Z4950 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1484,(R Z5688 u112 112),Z1484,Z1484⟩,⟨(R u57 Z2512 57),Z7194,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4263,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R Z5286 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u106 Z1746 106),Z6726,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2826,Z7454,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),(R Z4664 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5411,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,Z6860,Z1925,Z1925⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7753 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z452,(R Z4825 u76 76),Z452,Z452⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5563 u109 109),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2232 107),(R Z6998 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3428⟩,⟨⟨(R u71 Z749 71),(R Z4979 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1562,Z5704,Z1562,Z1562⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7248 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4363,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z5319 u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u107 Z1805 107),Z6760,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2855,Z7508,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4735 u76 76) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5441,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6889,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,Z7803,Z3231,Z3231⟩⟩,⟨⟨Z547,(R (R (R Z4852 u76 76) u102 102) u112 112),Z547,Z547⟩,⟨Z1368,Z5594,Z1368,Z1368⟩,⟨(R Z2267 u43 43),Z7063,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3501⟩,⟨⟨Z783,(R (R Z5010 u78 78) u102 102),Z783,Z783⟩,⟨Z1588,(R (R Z5817 u109 109) u112 112),Z1588,Z1588⟩,⟨(R u116 Z2643 116),Z7296,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨Z163,Z4447,Z163,Z163⟩,⟨Z1051,(R Z5352 u102 102),Z1051,Z1051⟩,⟨Z1846,Z6792,Z1846,Z1846⟩,⟨Z2876,Z7613,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z341 7),(R Z4778 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1217,(R Z5486 u109 109),Z1217,Z1217⟩,⟨Z2038,Z6911,Z2038,Z2038⟩,Z3319⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4891 u76 76),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1393,Z5642,Z1393,Z1393⟩,⟨(R Z2426 u43 43),(R Z7128 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3611⟩,⟨⟨(R u65 Z849 65),(R Z5056 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1614,(R Z5836 u109 109),Z1614,Z1614⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7353 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4060 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,Z5210,Z859,Z859⟩,⟨Z1637,(R Z5845 u112 112),Z1637,Z1637⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7404,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4472 u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1067,Z5359,Z1067,Z1067⟩,⟨Z1851,(R Z6808 u28 28),Z1851,Z1851⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7646 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4787 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1223,(R Z5493 u112 112),Z1223,Z1223⟩,⟨Z2047,Z6920,Z2047,Z2047⟩,Z3328⟩,⟨⟨Z654,(R Z4897 u76 76),Z654,Z654⟩,⟨(R u84 Z1429 84),(R (R Z5655 u102 102) u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2459,Z7145,Z2459,Z2459⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4195,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z5246,Z908,Z908⟩,⟨(R u65 Z1698 65),Z5872,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7438,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,(R (R Z4621 u109 109) u112 112),Z268,Z268⟩,⟨Z1108,(R Z5398 u112 112),Z1108,Z1108⟩,⟨Z1873,(R Z6844 u28 28),Z1873,Z1873⟩,⟨(R u121 Z2957 121),(R Z7736 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4811 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1271 121),(R Z5524 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6965,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3386⟩,⟨⟨(R u7 Z722 7),(R (R Z4958 u78 78) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5693,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z7203,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4311,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R Z5293 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,⟨Z2836,Z7463,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z312 7),Z4688,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),Z5417,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6869,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7765 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4836 u76 76),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5571 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u107 (R Z2237 u105 105) 107),Z7046,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,Z3446⟩,⟨⟨Z768,(R Z4990 u78 78),Z768,Z768⟩,⟨Z1571,(R (R Z5730 u102 102) u109 109),Z1571,Z1571⟩,⟨(R u116 Z2602 116),(R Z7254 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R Z4391 u109 109),Z88,Z88⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5332 u109 109),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1820,Z6774,Z1820,Z1820⟩,⟨Z2862,(R Z7578 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4746 u76 76) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,Z5450,Z1197,Z1197⟩,⟨(R u71 Z2013 71),Z6894,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3254⟩,⟨⟨Z555,(R (R Z4877 u76 76) u109 109),Z555,Z555⟩,⟨Z1375,(R Z5606 u102 102),Z1375,Z1375⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7074,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3519⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5033 u78 78) u109 109),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1594,(R (R Z5822 u109 109) u112 112),Z1594,Z1594⟩,⟨(R u116 Z2649 116),Z7302,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4008 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4091 u78 78) u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z885 u20 20),Z5220,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1653 u94 94),Z5854,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7415,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4488 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,(R (R Z5366 u102 102) u112 112),Z1074,Z1074⟩,⟨Z1855,Z6818,Z1855,Z1855⟩,⟨(R u116 Z2911 116),(R Z7690 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4794 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1227 84),Z5498,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2054,Z6925,Z2054,Z2054⟩,Z3355⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4903 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1443 u76 76),(R (R Z5680 u109 109) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7158,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4205,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,Z5253,Z935,Z935⟩,⟨Z1712,Z6717,Z1712,Z1712⟩,⟨Z2764,(R Z7445 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z285,(R Z4641 u109 109),Z285,Z285⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5402 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1894,Z6849,Z1894,Z1894⟩,⟨(R u57 Z3019 57),(R Z7741 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4815 u76 76) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5528,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z6982 u28 28),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3413⟩,⟨⟨(R u71 Z736 71),(R Z4965 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5697,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z7220,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4320,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5302,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1789 u43 43),Z6749,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2848,Z7470,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z317 7),Z4716,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5425,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z6877,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7777,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4842 u76 76) u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1341,Z5579,Z1341,Z1341⟩,⟨Z2242,Z7054,Z2242,Z2242⟩,Z3470⟩,⟨⟨Z773,(R Z4997 u78 78),Z773,Z773⟩,⟨Z1579,(R Z5738 u102 102),Z1579,Z1579⟩,⟨Z2630,Z7267,Z2630,Z2630⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,Z5338,Z1025,Z1025⟩,⟨Z1827,Z6782,Z1827,Z1827⟩,⟨Z2866,(R Z7591 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z334,(R Z4768 u76 76),Z334,Z334⟩,⟨Z1206,(R Z5458 u102 102),Z1206,Z1206⟩,⟨(R u71 Z2021 71),Z6898,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z564,(R (R Z4883 u76 76) u112 112),Z564,Z564⟩,⟨Z1384,(R Z5629 u109 109),Z1384,Z1384⟩,⟨(R (R Z2321 u61 61) u173 173),Z7078,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3545⟩,⟨⟨(R u1 Z817 1),(R (R Z5040 u78 78) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1600,(R Z5826 u109 109),Z1600,Z1600⟩,⟨Z2656,Z7326,Z2656,Z2656⟩,(R (R Z4024 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4103 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R Z5227 u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5860,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7419,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5371 u102 102),Z1079,Z1079⟩,⟨Z1859,Z6832,Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z7707,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4799 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5506,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6934,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,Z3373⟩,⟨⟨Z705,(R (R Z4944 u78 78) u109 109),Z705,Z705⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5685 u109 109),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7190,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5257,Z943,Z943⟩,⟨Z1735,Z6723,Z1735,Z1735⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7449 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4651 u112 112),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1132 7),Z5408,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1921 u102 102) u109 109),Z6857,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u57 Z3031 57),(R Z7747 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4822 u76 76),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5535 u102 102) u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2223 107),(R Z6994 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3424⟩,⟨⟨(R u71 Z745 71),(R Z4973 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1557,Z5701,Z1557,Z1557⟩,⟨Z2556,Z7240,Z2556,Z2556⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4347,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),Z5312,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1796 107),Z6756,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2852,Z7485,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z321 71),Z4727,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5435 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6886,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3117 116),Z7791,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4846 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1361,(R Z5591 u112 112),Z1361,Z1361⟩,⟨Z2262,Z7059,Z2262,Z2262⟩,Z3495⟩,⟨⟨Z779,(R Z5001 u78 78),Z779,Z779⟩,⟨Z1584,(R Z5748 u102 102),Z1584,Z1584⟩,⟨(R (R Z2635 u52 52) u179 179),Z7283,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4420,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5347,Z1044,Z1044⟩,⟨Z1836,Z6787,Z1836,Z1836⟩,⟨Z2873,(R Z7596 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4773 u76 76) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,(R Z5483 u109 109),Z1212,Z1212⟩,⟨Z2032,Z6905,Z2032,Z2032⟩,(R Z3263 u125 125)⟩,⟨⟨Z620,(R (R Z4887 u76 76) u112 112),Z620,Z620⟩,⟨Z1390,(R Z5636 u112 112),Z1390,Z1390⟩,⟨Z2411,Z7107,Z2411,Z2411⟩,Z3550⟩,⟨⟨(R u65 Z843 65),(R Z5049 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1604,(R Z5832 u109 109),Z1604,Z1604⟩,⟨Z2665,Z7337,Z2665,Z2665⟩,(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4116 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z5235,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1672 1),Z5866,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z7430,Z2735,Z2735⟩⟩,⟨⟨Z247,(R Z4532 u102 102),Z247,Z247⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5394 u109 109),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1863 116),(R Z6840 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2946 57),Z7719,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4806 u76 76) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5513 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u112 112),Z6939,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3380⟩,⟨⟨(R u7 Z714 7),(R Z4952 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,(R Z5689 u112 112),Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z7195,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R Z5287 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z1752 106),Z6731,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2827,Z7456,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z306 7),(R Z4666 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5412,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,Z6862,Z1928,Z1928⟩,⟨(R u121 Z3048 121),(R Z7754 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z457,(R Z4826 u76 76),Z457,Z457⟩,⟨Z1317,(R Z5564 u109 109),Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z7022,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3430⟩,⟨⟨(R u71 Z751 71),(R (R Z4983 u78 78) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1563,Z5705,Z1563,Z1563⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7249 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4367,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5322,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u107 Z1808 107),Z6764,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2856,Z7518,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4736 u76 76) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,(R Z5446 u109 109),Z1177,Z1177⟩,⟨(R u7 Z1997 7),Z6890,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7808,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z548,(R (R Z4853 u76 76) u102 102),Z548,Z548⟩,⟨Z1369,Z5595,Z1369,Z1369⟩,⟨(R u107 (R u106 Z2270 106) 107),Z7068,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,Z3503⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z5029 u78 78) u109 109) u112 112),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1589,(R (R Z5818 u109 109) u112 112),Z1589,Z1589⟩,⟨(R u116 Z2644 116),(R Z7297 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4463,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1053,(R Z5355 u109 109),Z1053,Z1053⟩,⟨(R u116 Z1847 116),Z6794,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2877,Z7623,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z342 7),(R Z4779 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),(R Z5488 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2041,Z6912,Z2041,Z2041⟩,Z3321⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4892 u76 76),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1421,Z5645,Z1421,Z1421⟩,⟨(R Z2427 u43 43),(R Z7129 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3613⟩,⟨⟨(R u65 Z851 65),Z5196,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5837 u109 109),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2697 116),(R Z7357 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4064 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5214 u109 109),Z864,Z864⟩,⟨Z1638,(R Z5848 u112 112),Z1638,Z1638⟩,⟨(R u116 Z2703 116),Z7407,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4485 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1070,Z5360,Z1070,Z1070⟩,⟨(R u116 Z1852 116),Z6810,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7647 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4788 u76 76) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z5494,Z1224,Z1224⟩,⟨Z2048,(R Z6922 u28 28),Z2048,Z2048⟩,Z3351⟩,⟨⟨Z657,(R Z4899 u76 76),Z657,Z657⟩,⟨(R u84 Z1431 84),(R (R Z5656 u102 102) u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2461,Z7146,Z2461,Z2461⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z5250 u109 109),Z909,Z909⟩,⟨(R u65 Z1701 65),Z6713,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2757,Z7440,Z2757,Z2757⟩⟩,⟨⟨Z269,(R (R Z4624 u109 109) u112 112),Z269,Z269⟩,⟨Z1114,(R Z5399 u112 112),Z1114,Z1114⟩,⟨Z1876,(R Z6845 u28 28),Z1876,Z1876⟩,⟨(R u121 Z2962 121),(R Z7737 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4812 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1274 121),(R Z5525 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z6972 u28 28),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3388⟩,⟨⟨(R u7 Z723 7),(R Z4960 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5694,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z7204,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4315,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),(R Z5296 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1771,Z6741,Z1771,Z1771⟩,⟨Z2838,Z7464,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),Z4691,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z5419,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6870,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),Z7769,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4837 u76 76),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R Z1338 u122 122),Z5574,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 (R Z2238 u105 105) 107),Z7048,(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,Z3447⟩,⟨⟨Z770,(R (R Z4991 u78 78) u102 102),Z770,Z770⟩,⟨Z1574,(R (R Z5731 u102 102) u109 109),Z1574,Z1574⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7256 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4392 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5333 u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1822,Z6779,Z1822,Z1822⟩,⟨Z2863,(R Z7588 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4748 u76 76) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1202,Z5451,Z1202,Z1202⟩,⟨(R u71 Z2016 71),Z6895,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3255⟩,⟨⟨Z557,(R (R Z4879 u76 76) u109 109),Z557,Z557⟩,⟨Z1378,(R Z5607 u102 102),Z1378,Z1378⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7075,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3521⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R Z5034 u78 78) u109 109),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1595,(R Z5823 u109 109),Z1595,Z1595⟩,⟨Z2651,Z7314,Z2651,Z2651⟩,(R (R Z4020 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4092 u78 78) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z5221,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5855,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7416,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4492,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R Z5367 u102 102),Z1075,Z1075⟩,⟨(R u116 Z1856 116),Z6822,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2914,(R Z7692 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z367 71),(R Z4795 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1228,Z5501,Z1228,Z1228⟩,⟨Z2055,Z6926,Z2055,Z2055⟩,Z3357⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4925 u78 78),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1447,(R Z5681 u109 109),Z1447,Z1447⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7163,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4227 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z5254,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1718,Z6719,Z1718,Z1718⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7446 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4643 u109 109),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5404,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1897,Z6851,Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z7742 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4819 u76 76) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5529,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2220 107),Z6988,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3415⟩,⟨⟨(R u71 Z739 71),(R Z4966 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,Z5698,Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z7227,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4339 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z5305,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1790 u43 43),Z6750,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2849,Z7474,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z318 71),Z4719,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5428,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z6878,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7787,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4843 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1352,Z5582,Z1352,Z1352⟩,⟨Z2259,Z7056,Z2259,Z2259⟩,Z3471⟩,⟨⟨Z774,(R Z4998 u78 78),Z774,Z774⟩,⟨Z1580,(R Z5741 u102 102),Z1580,Z1580⟩,⟨Z2632,Z7273,Z2632,Z2632⟩,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,Z5340,Z1028,Z1028⟩,⟨Z1829,(R Z6783 u28 28),Z1829,Z1829⟩,⟨Z2868,(R Z7592 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z335 7),(R Z4769 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),(R Z5462 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2022 71),Z6900,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z599,(R (R Z4884 u76 76) u112 112),Z599,Z599⟩,⟨Z1386,(R Z5630 u109 109),Z1386,Z1386⟩,⟨Z2401,Z7083,Z2401,Z2401⟩,Z3546⟩,⟨⟨(R u1 Z819 1),(R (R Z5041 u78 78) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1601,(R Z5829 u109 109),Z1601,Z1601⟩,⟨Z2657,(R Z7333 u28 28),Z2657,Z2657⟩,(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z5229,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1659,Z5861,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7423,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4507,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5391 u109 109),Z1082,Z1082⟩,⟨(R u116 Z1860 116),Z6834,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2940 57),Z7708,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z386,(R Z4800 u76 76),Z386,Z386⟩,⟨(R u57 Z1242 57),Z5507,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6936 u28 28),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3375⟩,⟨⟨(R u7 Z707 7),(R Z4947 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5686 u109 109),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2507,Z7191,Z2507,Z2507⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4255,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z944 84),(R Z5266 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1738 u42 42),Z6724,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2771 u125 125),(R Z7450 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4654 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5409,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1922 u102 102) u109 109),Z6858,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u57 Z3033 57),(R Z7749 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4823 u76 76),Z440,Z440⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5540 u102 102),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2224 107),(R Z6995 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3425⟩,⟨⟨(R u71 Z746 71),(R Z4977 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1558,Z5702,Z1558,Z1558⟩,⟨Z2560,Z7241,Z2560,Z2560⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z5315,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z1799 107),Z6757,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2853,(R Z7491 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z322 71),Z4730,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5436 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6887,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7798,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4847 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5592,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2264 u42 42) u43 43),Z7060,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3498⟩,⟨⟨Z780,(R (R Z5006 u78 78) u102 102),Z780,Z780⟩,⟨Z1585,(R Z5750 u102 102),Z1585,Z1585⟩,⟨(R u116 Z2640 116),Z7293,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4439 u109 109),Z141,Z141⟩,⟨Z1046,Z5348,Z1046,Z1046⟩,⟨(R (R Z1839 u52 52) u164 164),Z6788,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2874,Z7604,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4776 u76 76) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1213 84),(R Z5484 u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2035,Z6906,Z2035,Z2035⟩,Z3317⟩,⟨⟨Z621,(R (R Z4888 u76 76) u112 112),Z621,Z621⟩,⟨Z1391,(R Z5637 u112 112),Z1391,Z1391⟩,⟨(R Z2423 u43 43),(R Z7108 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3609⟩,⟨⟨(R u65 Z845 65),(R Z5052 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1605,(R Z5833 u109 109),Z1605,Z1605⟩,⟨(R u116 Z2693 116),Z7338,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4119 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),(R Z5239 u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1689 65),Z5868,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7434 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z261,(R Z4540 u102 102),Z261,Z261⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5395 u109 109),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1864 116),(R Z6841 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2947 57),Z7723,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4807 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1265 121),(R Z5514 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6941,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3382⟩,⟨⟨(R u7 Z716 7),(R Z4953 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R Z5690 u112 112),Z1487,Z1487⟩,⟨(R u57 Z2524 57),Z7197,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4303,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R Z5289 u109 109),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u106 Z1753 106),Z6732,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2830,Z7457,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z308 7),(R Z4667 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5413,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z6864,Z1931,Z1931⟩,⟨(R u121 Z3055 121),(R Z7759 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z461,(R (R Z4830 u76 76) u109 109),Z461,Z461⟩,⟨Z1322,(R Z5566 u112 112),Z1322,Z1322⟩,⟨(R u107 Z2234 107),Z7038,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3441⟩,⟨⟨Z754,(R Z4985 u78 78),Z754,Z754⟩,⟨Z1564,Z5706,Z1564,Z1564⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7250 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4368,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5323,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1814,(R Z6769 u28 28),Z1814,Z1814⟩,⟨Z2858,(R Z7526 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4738 u76 76) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5447 u112 112),Z1182,Z1182⟩,⟨(R u71 Z2007 71),(R Z6891 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7823,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z550,(R (R Z4854 u76 76) u102 102),Z550,Z550⟩,⟨Z1370,Z5596,Z1370,Z1370⟩,⟨(R u107 (R u106 Z2271 106) 107),Z7070,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,Z3505⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z5030 u78 78) u109 109),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1590,(R (R Z5819 u109 109) u112 112),Z1590,Z1590⟩,⟨(R u116 Z2645 116),Z7298,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4464,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1054,(R Z5356 u112 112),Z1054,Z1054⟩,⟨Z1848,Z6795,Z1848,Z1848⟩,⟨Z2878,(R Z7633 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z343 7),(R Z4781 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R Z5489 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2042,Z6917,Z2042,Z2042⟩,Z3322⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4893 u76 76),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u84 Z1422 84),Z5648,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2444 107),(R Z7130 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3632⟩,⟨⟨(R u65 Z853 65),Z5206,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5838 u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2698 116),(R Z7358 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,(R Z4048 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4068 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R Z5215 u112 112),Z873,Z873⟩,⟨Z1640,(R Z5850 u112 112),Z1640,Z1640⟩,⟨(R u116 Z2704 116),Z7412,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4486 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1072,Z5361,Z1072,Z1072⟩,⟨Z1853,Z6811,Z1853,Z1853⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7648 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4792 u76 76) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),Z5496,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2052,Z6923,Z2052,Z2052⟩,Z3352⟩,⟨⟨Z663,(R Z4900 u76 76),Z663,Z663⟩,⟨(R u84 Z1435 84),(R Z5661 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2463,Z7147,Z2463,Z2463⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4200,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,(R Z5251 u112 112),Z915,Z915⟩,⟨(R u65 Z1704 65),Z6715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,Z7443,Z2758,Z2758⟩⟩,⟨⟨Z270,(R Z4628 u109 109),Z270,Z270⟩,⟨(R Z1123 u94 94),(R Z5400 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1879,(R Z6847 u28 28),Z1879,Z1879⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7738 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4813 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5526,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2177 106),Z6976,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3390⟩,⟨⟨(R u7 Z725 7),(R Z4961 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5695,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z7211,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4316,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5297 u112 112),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1787 u43 43),Z6743,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2842,Z7467,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),Z4701,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5423 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6874,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7771,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z499,(R (R Z4838 u76 76) u102 102),Z499,Z499⟩,⟨(R (R Z1339 u94 94) u122 122),Z5575,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u107 (R Z2239 u105 105) 107),Z7049,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,Z3449⟩,⟨⟨Z771,(R (R Z4995 u78 78) u112 112),Z771,Z771⟩,⟨Z1577,(R (R Z5732 u102 102) u112 112),Z1577,Z1577⟩,⟨Z2613,Z7265,Z2613,Z2613⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4396 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),Z5335,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1823,Z6780,Z1823,Z1823⟩,⟨Z2864,(R Z7589 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4749 u76 76) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),Z5452,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),Z6896,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3256⟩,⟨⟨Z559,(R (R Z4881 u76 76) u109 109),Z559,Z559⟩,⟨Z1379,(R (R Z5625 u109 109) u112 112),Z1379,Z1379⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7076,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3522⟩,⟨⟨Z811,(R (R Z5036 u78 78) u112 112),Z811,Z811⟩,⟨Z1597,(R Z5824 u109 109),Z1597,Z1597⟩,⟨Z2652,Z7320,Z2652,Z2652⟩,(R (R Z4022 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4095 u78 78) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),Z5222,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5858,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2709 116),Z7417,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4500,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5369 u102 102),Z1076,Z1076⟩,⟨Z1857,(R Z6829 u28 28),Z1857,Z1857⟩,⟨(R u116 Z2923 116),(R Z7693 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4796 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1232,Z5502,Z1232,Z1232⟩,⟨Z2062,Z6927,Z2062,Z2062⟩,Z3359⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4929 u78 78) u109 109),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1461,(R Z5682 u109 109),Z1461,Z1461⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7182,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4228 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z5255,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1724,Z6720,Z1724,Z1724⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7447 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4644 u109 109),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5405,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1909,Z6855,Z1909,Z1909⟩,⟨(R u57 Z3022 57),(R Z7743 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4820 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,Z5530,Z1282,Z1282⟩,⟨(R u107 Z2221 107),(R Z6992 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3417⟩,⟨⟨(R u71 Z740 71),(R Z4967 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1555,Z5699,Z1555,Z1555⟩,⟨(R u121 Z2550 121),(R Z7228 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4340 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5308,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1791 u43 43),Z6752,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2850,Z7475,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z319 71),Z4722,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5429,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6884,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7788,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4844 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1358,Z5584,Z1358,Z1358⟩,⟨Z2260,Z7057,Z2260,Z2260⟩,Z3472⟩,⟨⟨Z775,(R Z4999 u78 78),Z775,Z775⟩,⟨Z1582,(R Z5742 u102 102),Z1582,Z1582⟩,⟨Z2633,Z7274,Z2633,Z2633⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4416,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5344 u109 109),Z1032,Z1032⟩,⟨Z1831,Z6785,Z1831,Z1831⟩,⟨Z2869,(R Z7593 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z336 7),(R Z4770 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),(R (R Z5481 u109 109) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),Z6901,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z609,(R (R Z4885 u76 76) u112 112),Z609,Z609⟩,⟨Z1388,(R Z5631 u109 109),Z1388,Z1388⟩,⟨Z2404,Z7084,Z2404,Z2404⟩,Z3547⟩,⟨⟨(R u1 Z823 1),(R Z5045 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1602,(R Z5830 u109 109),Z1602,Z1602⟩,⟨Z2658,Z7335,Z2658,Z2658⟩,(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4111 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z5233,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1663 1),Z5862,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2713 116),(R Z7424 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4508,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5392 u109 109),Z1088,Z1088⟩,⟨(R u116 Z1861 116),Z6835,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z2941 57),Z7709,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R Z4801 u76 76),Z387,Z387⟩,⟨(R u57 Z1244 57),Z5508,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u102 102),Z6937,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3376⟩,⟨⟨(R u7 Z710 7),(R Z4948 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5687 u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),(R Z7192 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩⟩,⟨⟨⟨Z35,Z4260,Z35,Z35⟩,⟨(R u84 Z945 84),(R (R Z5285 u109 109) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1740 106),Z6725,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2825,(R Z7452 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R Z4655 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5410,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1923 u109 109),Z6859,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z3045 121),(R Z7750 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z446,(R Z4824 u76 76),Z446,Z446⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5560 u109 109),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2225 107),(R Z6996 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3427⟩,⟨⟨(R u71 Z748 71),(R Z4978 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1560,Z5703,Z1560,Z1560⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7242,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4359,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5316 u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u107 Z1802 107),Z6759,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2854,(R Z7502 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z324 71),Z4731,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5437,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z6888,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,Z7799,Z3211,Z3211⟩⟩,⟨⟨(R Z540 u76 76),(R Z4848 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5593,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2266 u42 42) u43 43),Z7061,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3500⟩,⟨⟨Z782,(R (R Z5007 u78 78) u102 102),Z782,Z782⟩,⟨Z1586,(R Z5752 u102 102),Z1586,Z1586⟩,⟨(R u116 Z2642 116),Z7295,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4443 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1049,Z5350,Z1049,Z1049⟩,⟨Z1845,Z6789,Z1845,Z1845⟩,⟨Z2875,Z7607,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4777 u76 76) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),(R Z5485 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2036,Z6909,Z2036,Z2036⟩,Z3318⟩,⟨⟨Z625,(R Z4890 u76 76),Z625,Z625⟩,⟨Z1392,Z5641,Z1392,Z1392⟩,⟨Z2425,(R Z7118 u28 28),Z2425,Z2425⟩,Z3610⟩,⟨⟨(R u65 Z847 65),(R Z5054 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1606,(R Z5835 u109 109),Z1606,Z1606⟩,⟨(R u116 Z2694 116),Z7345,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4191,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),Z5241,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1692 65),Z5869,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7436,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z265,(R Z4546 u102 102),Z265,Z265⟩,⟨Z1103,(R Z5396 u109 109),Z1103,Z1103⟩,⟨Z1866,(R Z6842 u28 28),Z1866,Z1866⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7734 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4808 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z5515,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),Z6955,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3384⟩,⟨⟨(R u7 Z719 7),(R Z4954 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1490,(R Z5691 u112 112),Z1490,Z1490⟩,⟨(R u57 Z2525 57),Z7198,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4307,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R Z5290 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z1758 106),Z6733,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2832,Z7458,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z309 7),(R Z4670 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z5414,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,Z6865,Z1937,Z1937⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7760 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4831 u76 76) u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1328,(R Z5567 u112 112),Z1328,Z1328⟩,⟨(R u107 Z2235 107),(R Z7043 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3443⟩,⟨⟨Z758,(R Z4986 u78 78),Z758,Z758⟩,⟨Z1565,Z5707,Z1565,Z1565⟩,⟨(R u116 Z2589 116),(R Z7252 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4371,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),Z5325,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1818,Z6771,Z1818,Z1818⟩,⟨Z2859,Z7538,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4739 u76 76) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,Z5448,Z1184,Z1184⟩,⟨(R u71 Z2010 71),Z6892,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7827,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z551,(R (R Z4856 u76 76) u102 102),Z551,Z551⟩,⟨Z1372,Z5597,Z1372,Z1372⟩,⟨Z2310,(R Z7072 u28 28),Z2310,Z2310⟩,Z3506⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z5031 u78 78) u109 109),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1591,(R (R Z5820 u109 109) u112 112),Z1591,Z1591⟩,⟨(R u116 Z2646 116),Z7299,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z3997 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4467,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1056,Z5357,Z1056,Z1056⟩,⟨Z1849,Z6801,Z1849,Z1849⟩,⟨Z2888,Z7639,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),(R Z4782 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),(R Z5490 u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2044,Z6918,Z2044,Z2044⟩,Z3323⟩,⟨⟨(R Z651 u109 109),(R Z4895 u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u84 Z1425 84),Z5650,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2446 107),(R Z7132 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3633⟩,⟨⟨(R u65 Z854 65),Z5208,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5841 u112 112),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7377,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4055 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36250 ok36250)
