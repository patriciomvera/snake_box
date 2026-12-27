import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486313005409049673752) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 100064014319670) (lf 15503581351) (lf 15503581351)) (node (lf 130305886822541) (lf 1103463281693196296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 114358336749576) (lf 2056439) (lf 2056439))) (node (node (lf 1207006483456303108) (lf 1080947480969691160) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 132503030849709) (lf 112158642372666) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794259) (lf 1103489670912180246) (lf 1794259) (lf 1794259)) (node (lf 3244301) (lf 765693303332274196) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670547) (lf 1117019161894895644) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 136352327614528) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1130514568285077542) (lf 1843297) (lf 1843297)) (node (lf 3277151) (lf 882790194058133530) (lf 3277151) (lf 3277151))) (node (node (lf 86321998758028) (lf 981883680853540916) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670170696942895236) (lf 8855446078252865290324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117024664420122824) (lf 138004682096710) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 981894678989979720) (lf 8781505956480817807402) (lf 981894678989979720) (lf 981894678989979720)))) (node (node (node (lf 1204363) (lf 136349642866712) (lf 1204363) (lf 1204363)) (node (lf 58827831861283) (lf 8486421108292781178934) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 1130517864806744072) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 666609715362562060) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 8855247889082935050268) (lf 1187975) (lf 1187975)) (node (lf 3557187619) (lf 123153758814266) (lf 3557187619) (lf 3557187619)) (node (lf 1826967) (lf 1103489671180615706) (lf 1826967) (lf 1826967)) (node (lf 3277079) (lf 9932685332) (lf 3277079) (lf 3277079))) (node (node (lf 7822230220957885309060) (lf 819749697295401004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362584096) (lf 1117009269242888264) (lf 4362584096) (lf 4362584096)) (node (lf 6913024067) (lf 16443113520) (lf 6913024067) (lf 6913024067)) (node (lf 1008889888475185176) (lf 909831583300042784) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 1297089471455658008) (lf 8265060178308352278580) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 43985364615176) (lf 1008926170412744794) (lf 43985364615176) (lf 43985364615176)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999)) (node (lf 1080980467862077524) (lf 130855037943876) (lf 1080980467862077524) (lf 1080980467862077524)))) (node (node (node (lf 4630814725) (lf 8486403077401597247512) (lf 4630814725) (lf 4630814725)) (node (lf 26391299309580) (lf 8855473083357955145782) (lf 26391299309580) (lf 26391299309580)) (node (lf 53331750395977) (lf 1103492968776024076) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975227999) (lf 76970511826956) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14026940557) (lf 7379562406379015110684) (lf 14026940557) (lf 14026940557)) (node (lf 134152566751396) (lf 900825485704495168) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711852233) (lf 134703328296992) (lf 16711852233) (lf 16711852233)) (node (lf 3227943) (lf 104463671476246) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 7527172396562072010796) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 1035937873914544200) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 2007110) (lf 15369543845) (lf 15369543845)) (node (lf 85771236130844) (lf 111061680865316) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 15235113123) (lf 1117012566435643444) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500821782594) (lf 1080983765792981082) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1080995317645164718) (lf 675614715594063880) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 126452897923174) (lf 999903577189695550) (lf 126452897923174) (lf 126452897923174)))) (node (node (node (lf 145137145552900) (lf 1117009266021662744) (lf 145137145552900) (lf 145137145552900)) (node (lf 16040468655) (lf 136352327270458) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 1130507970007253012) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195139) (lf 7453340366678639755276) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 954848891365916700) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 1117012567240949824) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956382669815962) (lf 1130511269615927332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277119) (lf 747682203089240090) (lf 3277119) (lf 3277119))) (node (node (lf 120407194837147) (lf 1117012565898772524) (lf 120407194837147) (lf 120407194837147)) (node (lf 112713432342723) (lf 1117018065604477004) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 1130525565012131902) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 100064887291958) (lf 130853024677926) (lf 100064887291958) (lf 100064887291958))) (node (node (lf 15369347237) (lf 1080962874132480052) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921869) (lf 136354743533668) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952529) (lf 1071931485487104008) (lf 17248952529) (lf 17248952529)) (lf 1116978479695626264)))) (node (node (node (node (lf 548883) (lf 810731504266543128) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 8412580088802280210486) (lf 11208532105) (lf 11208532105)) (node (lf 1062963875027697804) (lf 137997836353544) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056419) (lf 855758700689211400) (lf 2056419) (lf 2056419))) (node (node (lf 112710479126669) (lf 774704901707366428) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460909) (lf 136353669611578) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1130514567211335702) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 81368558338068) (lf 3162383) (lf 3162383))) (node (node (lf 99516071190661) (lf 1117024659453116444) (lf 99516071190661) (lf 99516071190661)) (node (lf 1432213954964701238) (lf 136352327778368) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 53332622835744) (lf 1130534359494672422) (lf 53332622835744) (lf 53332622835744)) (node (lf 3244399) (lf 11006148640) (lf 3244399) (lf 3244399))) (node (node (lf 10537304204) (lf 8265006135112823734324) (lf 10537304204) (lf 10537304204)) (node (lf 56630151028807) (lf 1117018066141347924) (lf 56630151028807) (lf 56630151028807)) (node (lf 58830516477995) (lf 1130525565817438282) (lf 58830516477995) (lf 58830516477995)) (node (lf 1026930675263766600) (lf 114361021104176) (lf 1026930675263766600) (lf 1026930675263766600)))) (node (node (node (lf 1597587) (lf 8265006119719660945432) (lf 1597587) (lf 1597587)) (node (lf 1342130966965346338) (lf 1117009268034928694) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 16040730831) (lf 1130485979237498892) (lf 16040730831) (lf 16040730831)) (node (lf 2023655) (lf 6125012663782550487052) (lf 2023655) (lf 2023655))) (node (node (lf 1302667) (lf 7084369465202851627036) (lf 1302667) (lf 1302667)) (node (lf 12282405043) (lf 126450951569466) (lf 12282405043) (lf 12282405043)) (node (lf 1745097) (lf 1103492969715548186) (lf 1745097) (lf 1745097)) (node (lf 3195163) (lf 130851816718356) (lf 3195163) (lf 3195163))) (node (node (lf 152833727062034) (lf 900814488306401324) (lf 152833727062034) (lf 152833727062034)) (node (lf 140750441922736) (lf 981894678385999944) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504007363) (lf 1130511270421233712) (lf 15504007363) (lf 15504007363)) (node (lf 136349643530264) (lf 1071964470836232224) (lf 136349643530264) (lf 136349643530264))) (node (node (lf 2617548835) (lf 8043735278220454035508) (lf 2617548835) (lf 2617548835)) (node (lf 1646789) (lf 8486529214475047567450) (lf 1646789) (lf 1646789)) (node (lf 69826572574823) (lf 6124985639985762959368) (lf 69826572574823) (lf 69826572574823)) (node (lf 1035947770123173978) (lf 15972810822) (lf 1035947770123173978) (lf 1035947770123173978)))) (node (node (node (lf 13221568645) (lf 900803496814116888) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 100064014712886) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292552) (lf 1103503963892465676) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826908110942) (lf 7010501415318493364236) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 936845489248239752) (lf 864776897476165660) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 7822338327135587500096) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 138002265882656) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162411) (lf 114359276273686) (lf 3162411) (lf 3162411))) (node (node (lf 10268893333) (lf 1117002670293975084) (lf 10268893333) (lf 10268893333)) (node (lf 15235375299) (lf 1117024662405906504) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 16443375696) (lf 61029808365607) (lf 61029808365607)) (node (lf 136350985707564) (lf 8781505953182282924068) (lf 136350985707564) (lf 136350985707564))) (node (node (lf 55528894275589) (lf 1008905279691817012) (lf 55528894275589) (lf 55528894275589)) (node (lf 113813212455107) (lf 1117018066946654304) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584202832) (lf 6051225685288554807304) (lf 7584202832) (lf 7584202832)) (node (lf 16644137086) (lf 8781560010671462629438) (lf 16644137086) (lf 16644137086)))) (node (node (node (lf 145140366901257) (lf 8855419023669752184856) (lf 145140366901257) (lf 145140366901257)) (node (lf 12819226791) (lf 1008916274136809530) (lf 12819226791) (lf 12819226791)) (node (lf 8855378520966094717072) (lf 1130514567077117972) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3260675) (lf 8191264172823892541452) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 981870487788011548) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8855446067257749012544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701903) (lf 1103496268921569316) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195205) (lf 882790193923620890) (lf 3195205) (lf 3195205))) (node (node (lf 981871590655615114) (lf 1117018063456993324) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377182403) (lf 1035940072937799756) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081639) (lf 1130514570298343492) (lf 16712081639) (lf 16712081639)) (node (lf 119856096297018) (lf 7674728331454972461094) (lf 119856096297018) (lf 119856096297018))) (node (node (lf 125906229502117) (lf 1080962875072053300) (lf 125906229502117) (lf 125906229502117)) (node (lf 43985633099788) (lf 136354743697508) (lf 43985633099788) (lf 43985633099788)) (node (lf 974947) (lf 91268592222216) (lf 974947) (lf 974947)) (lf 8043555118842196099096)))) (node (node (node (node (lf 1138821) (lf 7822239225953552613400) (lf 1138821) (lf 1138821)) (node (lf 1368201) (lf 864791192469504054) (lf 1368201) (lf 1368201)) (node (lf 5436465227) (lf 1130500272620437512) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 936823494653034504) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 8486276978811053899804) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 1035947767908483130) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734747664404) (lf 1130534358420930582) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293455) (lf 7453223277486374420500) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670533) (lf 8264952087519248678956) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935550638) (lf 8855355999663247949896) (lf 105565935550638) (lf 105565935550638)) (node (lf 141302345490641) (lf 1130511270018580522) (lf 141302345490641) (lf 141302345490641)) (node (lf 3187075) (lf 12751192096) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 1116998272784269364) (lf 12819095703) (lf 12819095703)) (node (lf 1468229558850879559) (lf 1035944470984310868) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 58830449360938) (lf 1130534362313244752) (lf 58830449360938) (lf 58830449360938)) (node (lf 136352864723016) (lf 111063425695806) (lf 136352864723016) (lf 136352864723016)))) (node (node (node (lf 872488965) (lf 8855301930079440338968) (lf 872488965) (lf 872488965)) (node (lf 94569476931722) (lf 981884782781349942) (lf 94569476931722) (lf 94569476931722)) (node (lf 1071978771065200842) (lf 1130494775330652172) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2105593) (lf 7231817308207136849932) (lf 2105593) (lf 2105593))) (node (node (lf 1433735) (lf 1116992773615435804) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 131948912394298) (lf 12282388627) (lf 12282388627)) (node (lf 2040033) (lf 1130534358689366042) (lf 2040033) (lf 2040033)) (node (lf 3178785) (lf 8781559987581718446100) (lf 3178785) (lf 3178785))) (node (node (lf 100615985504407) (lf 136350985044012) (lf 100615985504407) (lf 100615985504407)) (node (lf 1597507) (lf 8486529204579442917448) (lf 1597507) (lf 1597507)) (node (lf 6778798148) (lf 1103496269726875696) (lf 6778798148) (lf 6778798148)) (node (lf 900805696709787676) (lf 91270471270436) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 3422904355) (lf 954862084163272756) (lf 3422904355) (lf 3422904355)) (node (lf 14027399305) (lf 1035947768177016922) (lf 14027399305) (lf 14027399305)) (node (lf 61030076833871) (lf 7674512142180183867400) (lf 61030076833871) (lf 61030076833871)) (node (lf 119855828156506) (lf 122059750096976) (lf 119855828156506) (lf 119855828156506)))) (node (node (node (lf 11074183301) (lf 8855355973274968883224) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 918839882200645690) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858317001) (lf 1130488178797658132) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018097) (lf 96766418878476) (lf 17249018097) (lf 17249018097))) (node (node (lf 5570207763) (lf 8265042150715703230492) (lf 5570207763) (lf 5570207763)) (node (lf 531458844581576742) (lf 8265096213702441074752) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 51683154083914) (lf 138004682096672) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309867) (lf 882787995034877974) (lf 3309867) (lf 3309867))) (node (node (lf 1269787) (lf 8412670155297269645356) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 954875278302806092) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 16443621486) (lf 61029808136231) (lf 61029808136231)) (node (lf 864791193341919286) (lf 7453250308979743342630) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 11611185315) (lf 1026919678201331764) (lf 11611185315) (lf 11611185315)) (node (lf 981897982156300482) (lf 136354475098208) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175194349) (lf 7231817306008113594376) (lf 16175194349) (lf 16175194349)) (node (lf 7379400274593406222360) (lf 8781650085962545086532) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 7379382255801213173892) (lf 8486511163792654336024) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450033) (lf 1080973869248479290) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 137998775877654) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 693635708623208468) (lf 3178761) (lf 3178761))) (node (node (lf 46732801155093) (lf 8412724189696705167388) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 8855464081656258527296) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576329145188302926) (lf 1130534359360454692) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3227975) (lf 91269800181786) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 1035922480751755308) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 136353133084748) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712081637) (lf 1103512763743715396) (lf 16712081637) (lf 16712081637)) (node (lf 9060728890) (lf 96768432144426) (lf 9060728890) (lf 9060728890))) (node (node (lf 1368103) (lf 918834384642457654) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 1117024664419172454) (lf 130306155323595) (lf 130306155323595)) (node (lf 811059) (lf 7674593206973476683784) (lf 811059) (lf 811059)) (lf 774702705905336344)))) (node (node (node (node (lf 1138823) (lf 864774695634288664) (lf 1138823) (lf 1138823)) (node (lf 1450121) (lf 1117002670965063734) (lf 1450121) (lf 1450121)) (node (lf 5302214727) (lf 1103489669972656136) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 8781650052977196253192) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980976582794) (lf 8043591149838238384156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8855301943827497320592) (lf 119855223881786) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098995421161226388) (lf 1130496975293464602) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227925) (lf 96766955749396) (lf 3227925) (lf 3227925))) (node (node (lf 7822122132367603810436) (lf 1116991675177533484) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015575691422) (lf 8412670170690432434248) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1130517867088445482) (lf 6913040483) (lf 6913040483)) (node (lf 819738704393715736) (lf 13959299104) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 53328528777241) (lf 900818888634728500) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 1117024663211212884) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 5682227753418909384712) (lf 15906676941) (lf 15906676941)) (node (lf 1008918476045942860) (lf 13153910852) (lf 1008918476045942860) (lf 1008918476045942860)))) (node (node (node (lf 1409392645) (lf 7822320290746845429784) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 8855464076158700388406) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434573) (lf 1130507969470382092) (lf 62127843434573) (lf 62127843434573)) (node (lf 2105589) (lf 765688905285763084) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 981870486714007580) (lf 1695919) (lf 1695919)) (node (lf 3557179412) (lf 131949851967546) (lf 3557179412) (lf 3557179412)) (node (lf 2039961) (lf 138000520839200) (lf 2039961) (lf 2039961)) (node (lf 3178789) (lf 10066591766) (lf 3178789) (lf 3178789))) (node (node (lf 12282224791) (lf 864785693569187884) (lf 12282224791) (lf 12282224791)) (node (lf 5033746499) (lf 1026930674659786824) (lf 5033746499) (lf 5033746499)) (node (lf 15906676963) (lf 1130534360165761072) (lf 15906676963) (lf 15906676963)) (node (lf 1026906486007955484) (lf 7010555471708161441828) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 12013838499) (lf 8412697181293080428596) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 1080983764853407834) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503584177088541573198) (lf 6051207670890045292552) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 1080989263955099748) (lf 7674728344649111994430) (lf 1080989263955099748) (lf 1080989263955099748)))) (node (node (node (lf 1122439) (lf 8412670144302153367576) (lf 1122439) (lf 1122439)) (node (lf 1062946280693858444) (lf 1026926274868150330) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579145) (lf 1130496974890811412) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248821441) (lf 9395814412) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659219) (lf 8412670146501176623132) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 954868682575216704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 16443015204) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309873) (lf 936831191234428950) (lf 3309873) (lf 3309873))) (node (node (lf 1270046982634954770) (lf 954857687458938924) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 55531042086981) (lf 1117012568046256204) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 138001460543550) (lf 16040911075) (lf 16040911075)) (node (lf 1008906381418037302) (lf 11140644902) (lf 1008906381418037302) (lf 1008906381418037302))) (node (node (lf 125905692565667) (lf 1035926877456089140) (lf 125905692565667) (lf 125905692565667)) (node (lf 981896882577490058) (lf 8855473108646722584676) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507191877809) (lf 9127067656) (lf 132507191877809) (lf 132507191877809)) (node (lf 8412417942723020161048) (lf 8191291228506517274698) (lf 8412417942723020161048) (lf 8412417942723020161048)))) (node (node (node (lf 1663115) (lf 1026904285038542872) (lf 1663115) (lf 1663115)) (node (lf 1369155863667154988) (lf 981896874993221690) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1745107) (lf 1130500273559961622) (lf 1745107) (lf 1745107)) (node (lf 3293449) (lf 7010456383720266088468) (lf 3293449) (lf 3293449))) (node (node (lf 86321931657363) (lf 8486529180390187106332) (lf 86321931657363) (lf 86321931657363)) (node (lf 32438948806682) (lf 8855473088855513284672) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101321375) (lf 16845684774) (lf 15101321375) (lf 15101321375)) (node (lf 3162443) (lf 107762474844186) (lf 3162443) (lf 3162443))) (node (node (lf 17594132414484) (lf 1117024660526858284) (lf 17594132414484) (lf 17594132414484)) (node (lf 125908377182341) (lf 1117012568583127124) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081609) (lf 134704133701702) (lf 16712081609) (lf 16712081609)) (node (lf 105562445430848) (lf 114360618450986) (lf 105562445430848) (lf 105562445430848))) (node (node (lf 161635054829607) (lf 1035927976698921014) (lf 161635054829607) (lf 161635054829607)) (node (lf 130305886871693) (lf 131949851967594) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056437) (lf 104462731952136) (lf 2056437) (lf 2056437)) (lf 7379508360984463310872))))) (node (node (node (node (node (lf 286725) (lf 810731502924365848) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 7379562420672666271798) (lf 15503646887) (lf 15503646887)) (node (lf 1062963875027697860) (lf 1130484879457419272) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023651) (lf 122054918258696) (lf 2023651) (lf 2023651))) (node (node (lf 1207006484530044932) (lf 136349643259928) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12953460911) (lf 1008922871206674490) (lf 12953460911) (lf 12953460911)) (node (lf 1728707) (lf 134700241305622) (lf 1728707) (lf 1728707)) (node (lf 3260685) (lf 9932374036) (lf 3260685) (lf 3260685))) (node (node (lf 117110136283283) (lf 1035913684658733084) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705591) (lf 105561572851776) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 1130517866820010022) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 909811792090808346) (lf 3318163) (lf 3318163))) (node (node (lf 10537353364) (lf 136351521914932) (lf 10537353364) (lf 10537353364)) (node (lf 8412670172895966150788) (lf 1117015867118059604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076801099) (lf 1103496271471706186) (lf 61030076801099) (lf 61030076801099)) (node (lf 981894679258415176) (lf 104465416306736) (lf 981894679258415176) (lf 981894679258415176)))) (node (node (node (lf 1335435) (lf 83571339903000) (lf 1335435) (lf 1335435)) (node (lf 1342104577746755618) (lf 918834386655871030) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 7449862223) (lf 1130525561388253192) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7453151215494289850380) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1116991674103791644) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 1080989262411497530) (lf 3557187603) (lf 3557187603)) (node (lf 2023575) (lf 1130511268944838682) (lf 2023575) (lf 2023575)) (node (lf 3293463) (lf 111060607123476) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 1116992774689177644) (lf 1237015) (lf 1237015)) (node (lf 4362469408) (lf 954873080621727816) (lf 4362469408) (lf 4362469408)) (node (lf 15504023779) (lf 16845766704) (lf 15504023779) (lf 15504023779)) (node (lf 1008889888743620632) (lf 936853181466918944) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 1297089473536073756) (lf 918833287144243252) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 14027399365) (lf 8855446081551400173658) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 5534689829625983565832) (lf 62129856929895) (lf 62129856929895)) (node (lf 136353670029396) (lf 13556596806) (lf 136353670029396) (lf 136353670029396)))) (node (node (node (lf 9463472261) (lf 900803495471939608) (lf 9463472261) (lf 9463472261)) (node (lf 24741830492172) (lf 1117019163639726134) (lf 24741830492172) (lf 24741830492172)) (node (lf 62127843418185) (lf 1130514566540247052) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826975227967) (lf 909804095509102604) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879456905) (lf 8043645193033766928412) (lf 11879456905) (lf 11879456905)) (node (lf 134152566751380) (lf 8855337980866691924032) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101141145) (lf 138001863180320) (lf 15101141145) (lf 15101141145)) (node (lf 3260711) (lf 107762206408726) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768329) (lf 8412616112101741101100) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 1080973869248757832) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 2056262) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 94567328596012) (lf 114360215797796) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 1351717) (lf 981883683269722164) (lf 1351717) (lf 1351717)) (node (lf 12175328513094859710530) (lf 136354072608858) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 131407076245678) (lf 7674521149379438624776) (lf 131407076245678) (lf 131407076245678)) (node (lf 16644137066) (lf 1071961172301365310) (lf 16644137066) (lf 16644137066)))) (node (node (node (lf 1188989885655097348) (lf 954846692342661144) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11745452199) (lf 105561572507706) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 1103489670777962516) (lf 132506252353681) (lf 132506252353681)) (node (lf 3219847) (lf 7674701295563557027852) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 8265123215508996046876) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 981890280339488832) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 134701180829732) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 765696601867157530) (lf 3309887) (lf 3309887))) (node (node (lf 120407060603027) (lf 8412724198492798189612) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853827) (lf 1026932873683042380) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175128805) (lf 1130534361105285182) (lf 16175128805) (lf 16175128805)) (node (lf 109960223064122) (lf 7231979452087373643814) (lf 109960223064122) (lf 109960223064122))) (node (node (lf 12148056197) (lf 136351522308148) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 125352782151780) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174948529) (lf 6125057697579801018376) (lf 16174948529) (lf 16174948529)) (lf 702645113209454616)))) (node (node (node (node (lf 548899) (lf 819738698957897752) (lf 548899) (lf 548899)) (node (lf 1368229) (lf 8486367065097252634678) (lf 1368229) (lf 1368229)) (node (lf 1062962225558880396) (lf 1130493675550572552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 7674701293364533772296) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 7379472334386467536924) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 116556688949306) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1103496267982045206) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 909808493555613716) (lf 3211535) (lf 3211535))) (node (node (lf 117108257235077) (lf 1080949680932519964) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691372719) (lf 8265060189303468556360) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510215200) (lf 1130500274902138922) (lf 6510215200) (lf 6510215200)) (node (lf 3285391) (lf 11140382752) (lf 3285391) (lf 3285391))) (node (node (lf 10671579287) (lf 8486367063997741006900) (lf 10671579287) (lf 10671579287)) (node (lf 1468216364308684866) (lf 1035944469642133588) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 60480320979018) (lf 1103512764146368586) (lf 60480320979018) (lf 60480320979018)) (node (lf 1035937874518523976) (lf 7231979457584931782704) (lf 1035937874518523976) (lf 1035937874518523976)))) (node (node (node (lf 1597603) (lf 8412580072309605793816) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 954863185017077814) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 1130488178260787212) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 7527091322972686172188) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 1080990361923141690) (lf 12148170915) (lf 12148170915)) (node (lf 2040021) (lf 1130514567479771162) (lf 2040021) (lf 2040021)) (node (lf 3244315) (lf 882786895523250196) (lf 3244315) (lf 3244315))) (node (node (lf 152835740336151) (lf 981879282807029804) (lf 152835740336151) (lf 152835740336151)) (node (lf 17181450430) (lf 1008916274808094792) (lf 17181450430) (lf 17181450430)) (node (lf 15504007331) (lf 134701986136112) (lf 15504007331) (lf 15504007331)) (node (lf 83572212875288) (lf 111055641034784) (lf 83572212875288) (lf 83572212875288))) (node (node (lf 2885984291) (lf 8265096207105371308084) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 8855464095949909688410) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897103) (lf 81372987424776) (lf 62129856897103) (lf 62129856897103)) (node (lf 1035947770391609434) (lf 114362765934666) (lf 1035947770391609434) (lf 1035947770391609434)))) (node (node (node (lf 10000375941) (lf 7822338305145354944536) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 1117024661197946934) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540220488) (lf 1130525561656688652) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826908110910) (lf 91268860657676) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1204243) (lf 8855301932278463594524) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 8265060184905422045248) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905947) (lf 134704133701664) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 122055857782806) (lf 3195179) (lf 3195179))) (node (node (lf 10268893321) (lf 900814491930394668) (lf 10268893321) (lf 10268893321)) (node (lf 1017928978064244931) (lf 1080973870188331080) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 56631493189671) (lf 16846028880) (lf 56631493189671) (lf 56631493189671)) (node (lf 900818890580885556) (lf 909817289648947236) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 10773132750418740527108) (lf 8855446060660679245876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410416455883) (lf 1026943868799320160) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584202800) (lf 6125012661583527231496) (lf 7584202800) (lf 7584202800)) (node (lf 6715317487938654404632) (lf 8191291221909447508030) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 9731907717) (lf 1117012564556595224) (lf 9731907717) (lf 9731907717)) (node (lf 16040452263) (lf 1026930672914726970) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906966672) (lf 1103496267847827476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293443) (lf 5682272796012252938260) (lf 3293443) (lf 3293443))) (node (node (lf 29139004465171) (lf 8855419025868775440412) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576115755) (lf 1117015865775882304) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451407) (lf 1130517866685792292) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342661) (lf 84667093221402) (lf 3342661) (lf 3342661))) (node (node (lf 981870491076804746) (lf 1035922479409578028) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747322053) (lf 136353132920908) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974503) (lf 1103496271069052996) (lf 1974503) (lf 1974503)) (node (lf 123154631229498) (lf 909818389160575014) (lf 123154631229498) (lf 123154631229498))) (node (node (lf 125905692565637) (lf 136351522471988) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336164282380) (lf 1080990361923174502) (lf 42336164282380) (lf 42336164282380)) (node (lf 974931) (lf 7231871349203642138632) (lf 974931) (lf 974931)) (lf 8264916047727113371672)))) (node (node (node (node (lf 1204357) (lf 8412535036313332006936) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 7822320307239519846454) (lf 11879620745) (lf 11879620745)) (node (lf 5436465223) (lf 16442785800) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 999873890375745544) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 8855211860285916020764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 119853881704506) (lf 12953460881) (lf 12953460881)) (node (lf 5704810516) (lf 137999044313114) (lf 5704810516) (lf 5704810516)) (node (lf 3326223) (lf 91269397528596) (lf 3326223) (lf 3326223))) (node (node (lf 117110136348821) (lf 8486313016404165951532) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565935550622) (lf 1117004871196311624) (lf 105565935550622) (lf 105565935550622)) (node (lf 17248821457) (lf 138000118366250) (lf 17248821457) (lf 17248821457)) (node (lf 3219847) (lf 13153894432) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 7527172400960118521908) (lf 14966579351) (lf 14966579351)) (node (lf 1468229558850871362) (lf 1080980466318524500) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 16175177957) (lf 1103512765488545886) (lf 16175177957) (lf 16175177957)) (node (lf 109960223506504) (lf 114361960628286) (lf 109960223506504) (lf 109960223506504)))) (node (node (node (lf 1409359877) (lf 1116998270905221144) (lf 1409359877) (lf 1409359877)) (node (lf 95668988559498) (lf 8412724203990356328502) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712209) (lf 1130496974353940492) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 693631313126834188) (lf 2056411) (lf 2056411))) (node (node (lf 1695879) (lf 819740902544556060) (lf 1695879) (lf 1695879)) (node (lf 819754100241744018) (lf 16643866682) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843353) (lf 137999715434528) (lf 1843353) (lf 1843353)) (node (lf 3211553) (lf 8191291198819703324692) (lf 3211553) (lf 3211553))) (node (node (lf 10671562903) (lf 94566456180780) (lf 10671562903) (lf 10671562903)) (node (lf 4765294659) (lf 1026930673317609544) (lf 4765294659) (lf 4765294659)) (node (lf 6778798116) (lf 1130517867491098672) (lf 6778798116) (lf 6778798116)) (node (lf 918820095219302428) (lf 7453232293481722200100) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 6644129827) (lf 8855392017465150701620) (lf 6644129827) (lf 6644129827)) (node (lf 14027399305) (lf 8855473103149164445786) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324303) (lf 8191020976244990836744) (lf 69826438324303) (lf 69826438324303)) (node (lf 119856096591962) (lf 130855843250256) (lf 119856096591962) (lf 119856096591962)))) (node (node (node (lf 13221666949) (lf 1117004867975086104) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907620) (lf 954868679756480570) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 137998641659924) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018049) (lf 7010555458514021908492) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812127763) (lf 1117002669220233244) (lf 1812127763) (lf 1812127763)) (node (lf 531458844581576726) (lf 8486457142587358347328) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 51683154083866) (lf 1130494776941264932) (lf 51683154083866) (lf 51683154083866)) (node (lf 3178801) (lf 7453367393773962166294) (lf 3178801) (lf 3178801))) (node (node (lf 50029725442067) (lf 8486457131592242069548) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734412161093) (lf 8855392030659290234956) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 16846274670) (lf 65427854647335) (lf 65427854647335)) (node (lf 900819990092513334) (lf 96768163708966) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 12148056227) (lf 8855464075059188760628) (lf 12148056227) (lf 12148056227)) (node (lf 8043708269824413548682) (lf 1117024664016519264) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952559) (lf 693629114103578632) (lf 17248952559) (lf 17248952559)) (node (lf 7822122132363240767512) (lf 936859778536783942) (lf 7822122132363240767512) (lf 7822122132363240767512)))) (node (node (node (lf 1155211) (lf 8855446045267516456984) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 136352864206906) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 1130493676490096662) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 6125012668180596998164) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 8486511165991677591580) (lf 46732801187861) (lf 46732801187861)) (node (lf 34088820293674) (lf 1117018064799170624) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321435) (lf 1130496976098770982) (lf 15101321435) (lf 15101321435)) (node (lf 3260743) (lf 7453232287984164061210) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 1080958476085968940) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 8412697198885266473044) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974501) (lf 1130534361507938372) (lf 1974501) (lf 1974501)) (node (lf 9329164346) (lf 104465013653546) (lf 9329164346) (lf 9329164346))) (node (node (lf 56628540137507) (lf 954863182198292534) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 1080990362862747750) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 8191102041038283653128) (lf 679987) (lf 679987)) (lf 8855211858086892765208)))) (node (node (node (node (lf 1204359) (lf 900803493190123544) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 900819989488533558) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989323) (lf 134699301781512) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 6272559594774731063308) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980775231620) (lf 8412526031313100505116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1026943867054456890) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 1130500273828397082) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 7453277320681902964756) (lf 3162391) (lf 3162391))) (node (node (lf 7822230220957885309074) (lf 810742499382820908) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1581121) (lf 8486457146985404858440) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1103503965905731626) (lf 7181475939) (lf 7181475939)) (node (lf 83572212318232) (lf 14898937888) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 53330676293661) (lf 8855337974269622157364) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 1080980467258097748) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 630578716770140168) (lf 15906676909) (lf 15906676909)) (node (lf 136353133191244) (lf 111063828348996) (lf 136353133191244) (lf 136353133191244)))) (node (node (node (lf 2483134469) (lf 8043681219631762702360) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1117018064128081974) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 1103489670241091596) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105581) (lf 9395503116) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 1080949679992553500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 29140413874196) (lf 16644030522) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101239497) (lf 2007072) (lf 15101239497) (lf 15101239497)) (node (lf 3195173) (lf 909809593067241494) (lf 3195173) (lf 3195173))) (node (node (lf 6715326495144419672198) (lf 8855301941074556616748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5570617411) (lf 1035937872572366920) (lf 5570617411) (lf 5570617411)) (node (lf 15369789637) (lf 16443228222) (lf 15369789637) (lf 15369789637)) (node (lf 85771235967004) (lf 104464611000356) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 15235063971) (lf 8486484157588052852788) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 136354072445018) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 6124994647185017716744) (lf 131957436235982) (lf 131957436235982)) (node (lf 136354743771236) (lf 8781532989073698357310) (lf 136354743771236) (lf 136354743771236)))) (node (node (node (lf 1237127) (lf 8486457120597125791768) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 1035933474257109050) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 1130500273425743892) (lf 114912724066449) (lf 114912724066449)) (node (lf 1157561459784024256) (lf 111060070252556) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10403094675) (lf 8486457122796149047324) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8265123235300205346880) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868826) (lf 16845668388) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326257) (lf 7674755344256643710998) (lf 3326257) (lf 3326257))) (node (node (lf 1270064574820999186) (lf 8265123224305089069100) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 55531042021381) (lf 981896877409255500) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007335) (lf 1130514569895690302) (lf 15504007335) (lf 15504007335)) (node (lf 1035927978913873974) (lf 111061815083046) (lf 1035927978913873974) (lf 1035927978913873974))) (node (node (lf 125906229436579) (lf 8855473082258443518004) (lf 125906229436579) (lf 125906229436579)) (node (lf 981897982089117834) (lf 1117019166726733924) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177937) (lf 855758700152094728) (lf 16175177937) (lf 16175177937)) (node (lf 8486204919017992585240) (lf 8781650089261079969866) (lf 8486204919017992585240) (lf 8486204919017992585240)))) (node (node (node (lf 1155085) (lf 1117018062114816024) (lf 1155085) (lf 1155085)) (node (lf 167133284139057) (lf 1035940071326974010) (lf 167133284139057) (lf 167133284139057)) (node (lf 14698586323) (lf 16442900502) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 7231817312605183361044) (lf 3326217) (lf 3326217))) (node (node (lf 99516071190675) (lf 1117018062383251484) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 1117019164310814784) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 1130507971215212582) (lf 14967070927) (lf 14967070927)) (node (lf 3195211) (lf 10335338522) (lf 3195211) (lf 3195211))) (node (node (lf 15944663597068) (lf 136350985601068) (lf 15944663597068) (lf 15944663597068)) (node (lf 8412670172896167502018) (lf 981901275455766612) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040049) (lf 138002668585030) (lf 2040049) (lf 2040049)) (node (lf 918844284475113544) (lf 130853293113386) (lf 918844284475113544) (lf 918844284475113544))) (node (node (lf 1324114369164140578) (lf 100062672142390) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 130306155323589) (lf 16644030570) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 107761266884616) (lf 2007267) (lf 2007267)) (lf 7822230218754297856024))))) (node (node (node (node (node (lf 548869) (lf 8855247886883911794712) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 7822284278442500816950) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 1130485978969063432) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 130851011411976) (lf 2023635) (lf 2023635))) (node (node (lf 1207006484530167821) (lf 1117024659184680984) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686383) (lf 1026937269984591930) (lf 16174686383) (lf 16174686383)) (node (lf 1728659) (lf 137998776188950) (lf 1728659) (lf 1728659)) (node (lf 3293453) (lf 855765297221861396) (lf 3293453) (lf 3293453))) (node (node (lf 99516339658901) (lf 136349911695388) (lf 99516339658901) (lf 99516339658901)) (node (lf 1432179870104240182) (lf 1117024661869035584) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 6510329936) (lf 1103503965637296166) (lf 6510329936) (lf 6510329936)) (node (lf 3342687) (lf 936833390257684506) (lf 3342687) (lf 3342687))) (node (node (lf 10537353356) (lf 7379562419573154644020) (lf 10537353356) (lf 10537353356)) (node (lf 8412670172896167501956) (lf 1008922873220038740) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076801067) (lf 1130517869235929162) (lf 61030076801067) (lf 61030076801067)) (node (lf 1008916276754251848) (lf 11811733552) (lf 1008916276754251848) (lf 1008916276754251848)))) (node (node (node (lf 1597579) (lf 7379562404179991855128) (lf 1597579) (lf 1597579)) (node (lf 1342130966025822242) (lf 1117004869988352054) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14027448523) (lf 1130534357481406472) (lf 14027448523) (lf 14027448523)) (node (lf 2040055) (lf 5682272791614206427148) (lf 2040055) (lf 2040055))) (node (node (lf 1433745) (lf 810733703289798684) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 136354743484474) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104726) (lf 134700509741082) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326231) (lf 114359142055956) (lf 3326231) (lf 3326231))) (node (node (lf 30238247673875) (lf 819749698637578284) (lf 30238247673875) (lf 30238247673875)) (node (lf 141300197744817) (lf 8855419050058031251528) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 1130507971886301232) (lf 15369789635) (lf 15369789635)) (node (lf 1080947482513244184) (lf 1071961172301299744) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 1297089473536073752) (lf 8855355988668131672116) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 14027399365) (lf 1117015867520712794) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574827) (lf 5682263782215928414216) (lf 69826572574827) (lf 69826572574827)) (node (lf 136353670062164) (lf 13959299142) (lf 136353670062164) (lf 136353670062164)))) (node (node (node (lf 10000343173) (lf 8855337958876459368472) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 1035927978309894198) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 1103496267310956556) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826975096895) (lf 936825693675978764) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14026940553) (lf 8412580074508629049372) (lf 14026940553) (lf 14026940553)) (node (lf 1098977826827436180) (lf 1117002671636152384) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867118911640) (lf 16442245152) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3309863) (lf 10066903062) (lf 3309863) (lf 3309863))) (node (node (lf 18143619751945) (lf 8486403088396713525292) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 136352864485448) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 16443326538) (lf 1892455) (lf 1892455)) (node (lf 981879286095626284) (lf 130852890460196) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 55528894275619) (lf 8412724202890844700724) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175328519692063703115) (lf 8486529217773582450784) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1974385) (lf 8191029983444245594120) (lf 1974385) (lf 1974385)) (node (lf 136355549077616) (lf 7674755366246876266558) (lf 136355549077616) (lf 136355549077616)))) (node (node (node (lf 145140366778372) (lf 8412697165899917639704) (lf 145140366778372) (lf 145140366778372)) (node (lf 12819226795) (lf 918844280247222330) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966728) (lf 134700107087892) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3227907) (lf 909804095509413900) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 8412697168098940895260) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 8412724209487914467392) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034767) (lf 137999715713060) (lf 53332690034767) (lf 53332690034767)) (node (lf 3350935) (lf 10335027226) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 1117015864433705004) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289283) (lf 1035940071595622476) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711999717) (lf 134703328313412) (lf 16711999717) (lf 16711999717)) (node (lf 109960491499578) (lf 8781505954281794551846) (lf 109960491499578) (lf 109960491499578))) (node (node (lf 15369412773) (lf 98964503085108) (lf 15369412773) (lf 15369412773)) (node (lf 44535388872717) (lf 1117024664284954724) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419117745) (lf 90169080578056) (lf 141303419117745) (lf 141303419117745)) (lf 6715389545532692463640)))) (node (node (node (node (lf 1161964990027153412) (lf 7084369463003828371480) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11879637129) (lf 864791191127326774) (lf 11879637129) (lf 11879637129)) (node (lf 1062963875027648652) (lf 1130494775062216712) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056371) (lf 8191210127429340741640) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 7822194192156302082076) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 1008926169741606970) (lf 16174686381) (lf 16174686381)) (node (lf 5704925252) (lf 1130517865746268182) (lf 5704925252) (lf 5704925252)) (node (lf 3244303) (lf 936830091722489876) (lf 3244303) (lf 3244303))) (node (node (lf 117110136316053) (lf 136349911859228) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115691372703) (lf 8486421118188385828936) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321425) (lf 16845717546) (lf 15101321425) (lf 15101321425)) (node (lf 3309935) (lf 909818389160312864) (lf 3309935) (lf 3309935))) (node (node (lf 12819095707) (lf 864790091615698996) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106405347394) (lf 8855473099850629562452) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 60480320978986) (lf 1130534361910591562) (lf 60480320978986) (lf 60480320978986)) (node (lf 109960223342664) (lf 107764890763326) (lf 109960223342664) (lf 109960223342664)))) (node (node (node (lf 7158066364012550996100) (lf 8486367048604578218008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 8486484158687564480566) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 137998104789004) (lf 16040714443) (lf 16040714443)) (node (lf 2023607) (lf 84671790792716) (lf 2023607) (lf 2023607))) (node (node (lf 1695883) (lf 8264961085922410414108) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 136354877718586) (lf 12148170899) (lf 12148170899)) (node (lf 1745049) (lf 1130517866014703642) (lf 1745049) (lf 1745049)) (node (lf 3277083) (lf 7674728321559367811092) (lf 3277083) (lf 3277083))) (node (node (lf 152835740327954) (lf 1035922479140782124) (lf 152835740327954) (lf 152835740327954)) (node (lf 140750441922736) (lf 8855446071655795523656) (lf 140750441922736) (lf 140750441922736)) (node (lf 1035953273856082082) (lf 138000521019440) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 774704907143184412) (lf 936859778536783904) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 2886000675) (lf 8412670159695316156468) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 1117018066544001114) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574799) (lf 7231790284410349322248) (lf 69826572574799) (lf 69826572574799)) (node (lf 119856096428122) (lf 122059347443786) (lf 119856096428122) (lf 119856096428122)))) (node (node (node (lf 11074117765) (lf 8265060162915189489688) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 136351656689718) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078771788) (lf 1130534357749841932) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 69826907979838) (lf 7453232280287582666764) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1543675923) (lf 1116998271173656604) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8855355995265201438784) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 138002668584992) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 130851950936086) (lf 3244331) (lf 3244331))) (node (node (lf 10268876937) (lf 1117004869317263404) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 136352864649288) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 16443490398) (lf 65428391780423) (lf 65428391780423)) (node (lf 1080962875944468532) (lf 7674755351953225105444) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 10773348923200854310916) (lf 1117015864970575924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 1117019166458298464) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129789599792) (lf 84671522357256) (lf 62129789599792) (lf 62129789599792)) (node (lf 702645108646051864) (lf 8781587032269226901566) (lf 702645108646051864) (lf 702645108646051864)))) (node (node (node (lf 13490004101) (lf 981868290106933272) (lf 13490004101) (lf 13490004101)) (node (lf 16040583343) (lf 1035937872303685690) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906933904) (lf 1130517865612050452) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3318163) (lf 82473304375316) (lf 3318163) (lf 3318163))) (node (node (lf 29139004497941) (lf 1117012564825030684) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115739) (lf 8486529200181396406336) (lf 34638576115739) (lf 34638576115739)) (node (lf 1576312652513886286) (lf 1103503965503078436) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3162439) (lf 909811792090497050) (lf 3162439) (lf 3162439))) (node (node (lf 981871590588432522) (lf 8855473077860397006892) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840344261) (lf 1117024662674341964) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040039) (lf 1130517868833275972) (lf 2040039) (lf 2040039)) (node (lf 131950724382778) (lf 936839987327451174) (lf 131950724382778) (lf 131950724382778))) (node (node (lf 125906229436549) (lf 864791188308705334) (lf 125906229436549) (lf 125906229436549)) (node (lf 43985633050636) (lf 136354877751398) (lf 43985633050636) (lf 43985633050636)) (node (lf 974899) (lf 747672309632122888) (lf 974899) (lf 974899)) (lf 8412490000317058220056)))) (node (node (node (node (lf 1335429) (lf 1116992773347000344) (lf 1335429) (lf 1335429)) (node (lf 1450149) (lf 8412616117599299239990) (lf 1450149) (lf 1450149)) (node (lf 6376005711) (lf 16845438984) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 8191264170624869285896) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 1116987276057215004) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174817457) (lf 1080983764853276730) (lf 16174817457) (lf 16174817457)) (node (lf 14295916693) (lf 1130493676758532122) (lf 14295916693) (lf 14295916693)) (node (lf 3178773) (lf 7453232284685629177876) (lf 3178773) (lf 3178773))) (node (node (lf 117110136283269) (lf 810742498040643628) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935485086) (lf 918844283602698312) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668560) (lf 1130514568553513002) (lf 140752589668560) (lf 140752589668560)) (node (lf 702645114081869848) (lf 573472) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 14966841503) (lf 8412616116499787612212) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 136353669791828) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 1130534363252768862) (lf 16175177933) (lf 16175177933)) (node (lf 954875280517398604) (lf 122058542137406) (lf 954875280517398604) (lf 954875280517398604)))) (node (node (node (lf 2483101701) (lf 864774699795087384) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1117015865104793654) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 1130500272888872972) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105595) (lf 7453178237092054122508) (lf 2105595) (lf 2105595))) (node (node (lf 1433759) (lf 864776894657544220) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 8456585274) (lf 1482805) (lf 1482805)) (node (lf 2040009) (lf 137999849668640) (lf 2040009) (lf 2040009)) (node (lf 3244321) (lf 693636808134836246) (lf 3244321) (lf 3244321))) (node (node (lf 12282175639) (lf 7379562415175108132908) (lf 12282175639) (lf 12282175639)) (node (lf 5033730115) (lf 8855464086054305038408) (lf 5033730115) (lf 5033730115)) (node (lf 55531914428452) (lf 1103503966308384816) (lf 55531914428452) (lf 55531914428452)) (node (lf 981870490002604060) (lf 93469494558756) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 11208532131) (lf 1117009267900710964) (lf 11208532131) (lf 11208532131)) (node (lf 1646729) (lf 1117019166055645274) (lf 1646729) (lf 1646729)) (node (lf 69826438291535) (lf 5682272789415183171592) (lf 69826438291535) (lf 69826438291535)) (node (lf 1026943869403299936) (lf 882809985267433534) (lf 1026943869403299936) (lf 1026943869403299936)))) (node (node (node (lf 13221798021) (lf 8043735262827291246616) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 981890277923356730) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595533) (lf 1130493676355878932) (lf 132505178595533) (lf 132505178595533)) (node (lf 17248952545) (lf 104463000387596) (lf 17248952545) (lf 17248952545))) (node (node (lf 3422773267) (lf 1117004868243521564) (lf 3422773267) (lf 3422773267)) (node (lf 4353710854812276670486) (lf 8855392024062220468288) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 50033282596890) (lf 1130496975964553252) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211569) (lf 7674728322658879438870) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 8855392013067104190508) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 1117009269511323724) (lf 55530505183301) (lf 55530505183301)) (node (lf 531485236082262086) (lf 1130511271360757822) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 954863185889493046) (lf 104464745218086) (lf 954863185889493046) (lf 954863185889493046))) (node (node (lf 15369281699) (lf 1117018063993864244) (lf 15369281699) (lf 15369281699)) (node (lf 927853687049044106) (lf 136354475262048) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175194321) (lf 738665108095631368) (lf 16175194321) (lf 16175194321)) (node (lf 8043483061248158040088) (lf 999910174259494982) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 1269899) (lf 1117015863091527704) (lf 1269899) (lf 1269899)) (node (lf 167130062790700) (lf 109959619084346) (lf 167130062790700) (lf 167130062790700)) (node (lf 6107586627) (lf 1130494776001740822) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 6272586620770541846548) (lf 3227913) (lf 3227913))) (node (node (lf 83417800140907063963435012) (lf 8855446047466539712540) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34088820293658) (lf 1026926276613275712) (lf 34088820293658) (lf 34088820293658)) (node (lf 123710025195727) (lf 1130500274633703462) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293511) (lf 7453250302382673575962) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 136350985437228) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 981901274113589332) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 134703730999366) (lf 2040037) (lf 2040037)) (node (lf 900825487650652224) (lf 11409080362) (lf 900825487650652224) (lf 900825487650652224))) (node (node (lf 161631833481250) (lf 981884780365168694) (lf 161631833481250) (lf 161631833481250)) (node (lf 130305886871749) (lf 136354877915238) (lf 130305886871749) (lf 130305886871749)) (node (lf 64877763379250) (lf 93467615510536) (lf 64877763379250) (lf 64877763379250)) (lf 1116987275788779544)))) (node (node (node (node (lf 1335431) (lf 954846689523875864) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 7822338321638029361206) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 137997836664840) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 81373255860236) (lf 2007221) (lf 2007221))) (node (node (lf 2211918) (lf 8486313007608072929308) (lf 2211918) (lf 2211918)) (node (lf 3691421747) (lf 1035951066443415610) (lf 3691421747) (lf 3691421747)) (node (lf 1728663) (lf 16845586458) (lf 1728663) (lf 1728663)) (node (lf 3211543) (lf 104463537258516) (lf 3211543) (lf 3211543))) (node (node (lf 7822230218758660702340) (lf 819749694074175532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738356162593) (lf 954873079279550536) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806339) (lf 1130525563669954602) (lf 6778806339) (lf 6778806339)) (node (lf 900803497418096664) (lf 15972810784) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 53330676293657) (lf 1117002670830846004) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 136353669955668) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 76974940848136) (lf 15906480301) (lf 15906480301)) (node (lf 1008922873824018516) (lf 114362363281476) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 4630618117) (lf 8265042148516679974936) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1026920779055136822) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 134699570216972) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007277) (lf 855760899175350284) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 136349911302172) (lf 9731940489) (lf 9731940489)) (node (lf 3557064724) (lf 7822320312737077985344) (lf 3557064724) (lf 3557064724)) (node (lf 16711950549) (lf 2056224) (lf 16711950549) (lf 16711950549)) (node (lf 3162407) (lf 90170020102166) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 1116998272247398444) (lf 1253401) (lf 1253401)) (node (lf 5570650179) (lf 8855473093253559795784) (lf 5570650179) (lf 5570650179)) (node (lf 125909316706469) (lf 16845881406) (lf 125909316706469) (lf 125909316706469)) (node (lf 1080949681804935196) (lf 107763145932836) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 11476983971) (lf 981883681927544884) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 119855224012890) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436235950) (lf 82472499068936) (lf 131957436235950) (lf 131957436235950)) (node (lf 136354743804004) (lf 909831583300108350) (lf 136354743804004) (lf 136354743804004)))) (node (node (node (lf 1368199) (lf 954846691000483864) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 105560230330426) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 16442884116) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162371) (lf 114358605185036) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 8855392004271011168284) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 8486484164185122619456) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331803290) (lf 1130507971080994852) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211583) (lf 8191264178321450680342) (lf 3211583) (lf 3211583))) (node (node (lf 1270064576834273307) (lf 8486484153190006341676) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 97926090784102505085681668) (lf 1117015866581188684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 1103496270666399806) (lf 16577847527) (lf 16577847527)) (node (lf 136351656763446) (lf 114360350015526) (lf 136351656763446) (lf 136351656763446))) (node (node (lf 12148121765) (lf 1117019163505508404) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 1035953267077333092) (lf 1679437) (lf 1679437)) (node (lf 16175177905) (lf 74771488571400) (lf 16175177905) (lf 16175177905)) (lf 702645111867277336))) (node (node (node (lf 42334217805837) (lf 1026904286380720152) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 112157300195386) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 16845553686) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 693635711173345300) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235091) (lf 1035913683316555804) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 1035933475868033088) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 1130511269750145062) (lf 14967070879) (lf 14967070879)) (node (lf 3178833) (lf 111061009776666) (lf 3178833) (lf 3178833))) (node (node (lf 17594132365324) (lf 1116992775226048564) (lf 17594132365324) (lf 17594132365324)) (node (lf 7822338331541218279556) (lf 8412724220483030745172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974473) (lf 138003608223814) (lf 1974473) (lf 1974473)) (node (lf 954873081225707592) (lf 7231979454286396899370) (lf 954873081225707592) (lf 954873081225707592))) (node (node (lf 12282290339) (lf 1080963973643714614) (lf 12282290339) (lf 12282290339)) (node (lf 114912724033677) (lf 136355549003888) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 9127378952) (lf 2007251) (lf 2007251)) (lf 8043591147639215128600))))) (node (node (node (node (node (lf 286739) (lf 1116991673835356184) (lf 286739) (lf 286739)) (node (lf 11879637157) (lf 8043645207327418089526) (lf 11879637157) (lf 11879637157)) (node (lf 8707800064226900869260) (lf 1130488177992351752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 7231979435594699227144) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 136349643423768) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607919) (lf 1080980466318344250) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 1103492969447112726) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 882786895388737556) (lf 3326221) (lf 3326221))) (node (node (lf 117108525703317) (lf 85770363551772) (lf 117108525703317) (lf 117108525703317)) (node (lf 1432213955031851066) (lf 1080969472141819968) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 6510329888) (lf 1130525563401519142) (lf 6510329888) (lf 6510329888)) (node (lf 3211631) (lf 7674755346455666966554) (lf 3211631) (lf 3211631))) (node (node (lf 86321998758028) (lf 8043645206227906461748) (lf 86321998758028) (lf 86321998758028)) (node (lf 56629748359235) (lf 8855464092651374805076) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 1103503968053215306) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008916277022687304) (lf 111062486171696) (lf 1008916277022687304) (lf 1008916277022687304)))) (node (node (node (lf 1335443) (lf 7822284261949826400280) (lf 1335443) (lf 1335443)) (node (lf 1342130966965354539) (lf 918834387998048310) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14966989007) (lf 1130484879725854732) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 82472767504396) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 819740897981153308) (lf 1695889) (lf 1695889)) (node (lf 3959840787) (lf 125352782102586) (lf 3959840787) (lf 3959840787)) (node (lf 1843413) (lf 137999044624410) (lf 1843413) (lf 1843413)) (node (lf 3162395) (lf 122055723565076) (lf 3162395) (lf 3162395))) (node (node (lf 1252030384833749010) (lf 864785690750566444) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12953567408) (lf 1117012567777820744) (lf 12953567408) (lf 12953567408)) (node (lf 15369789603) (lf 1103489672657010736) (lf 15369789603) (lf 15369789603)) (node (lf 136349643497496) (lf 936856480001851424) (lf 136349643497496) (lf 136349643497496))) (node (node (lf 1335331) (lf 1117004869854134324) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 1008926171754922074) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929871) (lf 666607513789169672) (lf 62129856929871) (lf 62129856929871)) (node (lf 1008926172627337306) (lf 14898937926) (lf 1008926172627337306) (lf 1008926172627337306)))) (node (node (node (lf 11074084997) (lf 1117002668951797784) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 136351656525878) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 1130517865075179532) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438225983) (lf 90169349013516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14027202705) (lf 8486367050803601473564) (lf 14027202705) (lf 14027202705)) (node (lf 134152566636692) (lf 900825487046672448) (lf 134152566636692) (lf 134152566636692)) (node (lf 1794139) (lf 16844898336) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 111060741341206) (lf 3326247) (lf 3326247))) (node (node (lf 84122774184073) (lf 8855337969871575646252) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 109959619362888) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 16845979722) (lf 61029808365639) (lf 61029808365639)) (node (lf 1008900883859898412) (lf 7231979450987862016036) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 55528894341157) (lf 8486511179185817124916) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328519692063694914) (lf 1026943867457142880) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856716849) (lf 693629111553441800) (lf 62129856716849) (lf 62129856716849)) (node (lf 136355549110384) (lf 8191264200311683235902) (lf 136355549110384) (lf 136355549110384)))) (node (node (node (lf 1188989885655097348) (lf 8486484142194890063896) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16040452267) (lf 981894675969933370) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 137998641971220) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3252619) (lf 7674755338759085572108) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 8486484144393913319452) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 8486511185782886891584) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701915) (lf 1130514568150859812) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178821) (lf 855768595756744730) (lf 3178821) (lf 3178821))) (node (node (lf 8043492070650799079562) (lf 8855464070661142249516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 1117019165116121164) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892581) (lf 138001863196740) (lf 1892581) (lf 1892581)) (node (lf 119855827861562) (lf 882796791127900198) (lf 119855827861562) (lf 119855827861562))) (node (node (lf 99517413499013) (lf 1117024661063729204) (lf 99517413499013) (lf 99517413499013)) (node (lf 43985633099844) (lf 1080989263351119972) (lf 43985633099844) (lf 43985633099844)) (node (lf 9445818464107209818288) (lf 7010501413119470108680) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 774702702684110872)))) (node (node (node (node (lf 1106053) (lf 7379517368183718068248) (lf 1106053) (lf 1106053)) (node (lf 1450151) (lf 1116998272918487094) (lf 1450151) (lf 1450151)) (node (lf 1695823) (lf 1130496974085505032) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 8781505937789120135176) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 8412490002516081475612) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 1026940568519524410) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704925204) (lf 1130525562327777302) (lf 5704925204) (lf 5704925204)) (node (lf 3260687) (lf 90169885884436) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626117) (lf 7379508371979579588652) (lf 99516339626117) (lf 99516339626117)) (node (lf 864796144030826654) (lf 918844282260521032) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821471) (lf 1130507971483648042) (lf 17248821471) (lf 17248821471)) (node (lf 3252619) (lf 855780690384781344) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 8855301945472603127860) (lf 14966579355) (lf 14966579355)) (node (lf 1468229558448218178) (lf 1117019165652992084) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 60480320782378) (lf 1130525566220091472) (lf 60480320782378) (lf 60480320782378)) (node (lf 1080973870792310856) (lf 12751257662) (lf 1080973870792310856) (lf 1080973870792310856)))) (node (node (node (lf 1089541) (lf 864774698452910104) (lf 1089541) (lf 1089541)) (node (lf 95669055742090) (lf 1117012566569861174) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040845519) (lf 1130493675819008012) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 7010456379322219577356) (lf 2040055) (lf 2040055))) (node (node (lf 1302663) (lf 8486322014807327686684) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 126452293746746) (lf 12282388643) (lf 12282388643)) (node (lf 1843401) (lf 1130525562596212762) (lf 1843401) (lf 1843401)) (node (lf 3293467) (lf 8191237155624174780436) (lf 3293467) (lf 3293467))) (node (node (lf 10268893331) (lf 94565114003500) (lf 10268893331) (lf 10268893331)) (node (lf 17181450416) (lf 1117015866312753224) (lf 17181450416) (lf 17181450416)) (node (lf 1876069) (lf 1130514568956166192) (lf 1876069) (lf 1876069)) (node (lf 819740903416971292) (lf 999910174259494944) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 6644097059) (lf 8486457135990288580660) (lf 6644097059) (lf 6644097059)) (node (lf 1712329) (lf 1026940570264436826) (lf 1712329) (lf 1712329)) (node (lf 69826438324327) (lf 666607516339306504) (lf 69826438324327) (lf 69826438324327)) (node (lf 136354072715354) (lf 130855440597066) (lf 136354072715354) (lf 136354072715354)))) (node (node (node (lf 13221601413) (lf 8412634115505134338072) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 900825483422728250) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771784) (lf 1130485979774369812) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826371108926) (lf 93467883945996) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1812111379) (lf 864776898818342940) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 1117004870659440704) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033349713947) (lf 138003608223776) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 7453340372176197894166) (lf 3260715) (lf 3260715))) (node (node (lf 84122707067016) (lf 8265096202707324796972) (lf 84122707067016) (lf 84122707067016)) (node (lf 55530505150531) (lf 8265096220299510841420) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780391) (lf 16846143582) (lf 65428391780391) (lf 65428391780391)) (node (lf 136351522578484) (lf 93469628776486) (lf 136351522578484) (lf 136351522578484))) (node (node (lf 10773348927598900822020) (lf 1008905281033994292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439491) (lf 1035951068054077536) (lf 120410416439491) (lf 120410416439491)) (node (lf 7583957040) (lf 7010456377123196321800) (lf 7583957040) (lf 7583957040)) (node (lf 7084252369413516525592) (lf 8781587035567761784900) (lf 7084252369413516525592) (lf 7084252369413516525592)))) (node (node (node (lf 13490135177) (lf 8412724187497681911832) (lf 13490135177) (lf 13490135177)) (node (lf 8781505959783715651750) (lf 109958276907066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609772716176) (lf 1130534358286712852) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 981870489130188828) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 1026926275271098432) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932669026382) (lf 1130525563267301412) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3211591) (lf 936833390257373210) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 1117019162968637484) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 1080976069211586636) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892553) (lf 1130525565414785092) (lf 1892553) (lf 1892553)) (node (lf 16644137018) (lf 8191264187117543702566) (lf 16644137018) (lf 16644137018))) (node (node (lf 8412526040113556504708) (lf 900819985864540214) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 126452293779558) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 7453232278088559411208) (lf 811091) (lf 811091)) (lf 8486276976612030644248)))) (node (node (node (node (lf 1597573) (lf 819738703521300504) (lf 1597573) (lf 1597573)) (node (lf 1351817) (lf 900819988146356278) (lf 1351817) (lf 1351817)) (node (lf 7449747535) (lf 1130507969201946632) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 8781559980984648679432) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 774704906270769180) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 136354072313914) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295802005) (lf 1130494776270176282) (lf 14295802005) (lf 14295802005)) (node (lf 3195157) (lf 7453250299084138692628) (lf 3195157) (lf 3195157))) (node (node (lf 6641530511650192507012) (lf 8855247897879028072492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864796144030826654) (lf 8043735289215570313288) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 1103496269324222506) (lf 1859683) (lf 1859683)) (node (lf 774702708119928856) (lf 13556596768) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 35736342732825) (lf 8486403092794760036404) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 116556689129556) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177901) (lf 5460866824533992112136) (lf 16175177901) (lf 16175177901)) (node (lf 981896878281670732) (lf 130854635290686) (lf 981896878281670732) (lf 981896878281670732)))) (node (node (node (lf 4630585349) (lf 7527172385566955733016) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1026920777712959542) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 16442818572) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056429) (lf 7674539165976971395084) (lf 2056429) (lf 2056429))) (node (node (lf 1695903) (lf 918820090991296540) (lf 1695903) (lf 1695903)) (node (lf 3557179428) (lf 136355548889146) (lf 3557179428) (lf 3557179428)) (node (lf 1646745) (lf 138000118136864) (lf 1646745) (lf 1646745)) (node (lf 3277089) (lf 6272586621870053474326) (lf 3277089) (lf 3277089))) (node (node (lf 12282159251) (lf 8043645201829859950636) (lf 12282159251) (lf 12282159251)) (node (lf 5570601027) (lf 1117018065336041544) (lf 5570601027) (lf 5570601027)) (node (lf 6778552356) (lf 1130525564072607792) (lf 6778552356) (lf 6778552356)) (node (lf 1008892087766876188) (lf 96768029491236) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 11476967587) (lf 954862085505450036) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1035947769519194202) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995278) (lf 675614713043927048) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 136354475335776) (lf 7453367415764194721854) (lf 136354475335776) (lf 136354475335776)))) (node (node (node (lf 7231862348606289805445) (lf 8265096191712208519192) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 1008911876090232890) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 1130494775867523092) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248952513) (lf 107761535320076) (lf 17248952513) (lf 17248952513))) (node (node (lf 5570256915) (lf 8043735265026314502172) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841239) (lf 1117009268706017344) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 1130500274499485732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 909809593067552790) (lf 3244337) (lf 3244337))) (node (node (lf 50031738707987) (lf 1117009267363840044) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 8265123241897275113548) (lf 55531042054213) (lf 55531042054213)) (node (lf 531485236082262054) (lf 134702925660222) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 981884783653765174) (lf 107763280150566) (lf 981884783653765174) (lf 981884783653765174))) (node (node (lf 99517413499043) (lf 1026919679543509044) (lf 99517413499043) (lf 99517413499043)) (node (lf 981897982156300426) (lf 1035953265735155812) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175194289) (lf 747672307484590088) (lf 16175194289) (lf 16175194289)) (node (lf 8264843990133075312664) (lf 1071967769371164742) (lf 8264843990133075312664) (lf 8264843990133075312664)))) (node (node (node (lf 1400971) (lf 8486529178191163850776) (lf 1400971) (lf 1400971)) (node (lf 167133284016172) (lf 954875276826345530) (lf 167133284016172) (lf 167133284016172)) (node (lf 6107586579) (lf 1130496975025029142) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 84672327663636) (lf 3260681) (lf 3260681))) (node (node (lf 83418980732527781374738436) (lf 1117015863359963164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34088820228122) (lf 1035933474525855808) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101321423) (lf 16443031590) (lf 15101321423) (lf 15101321423)) (node (lf 3342663) (lf 104463939911706) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 94566456573996) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 8855419056655101018196) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876169) (lf 138002265882694) (lf 1876169) (lf 1876169)) (node (lf 136352327852096) (lf 111062083518506) (lf 136352327852096) (lf 136352327852096))) (node (node (lf 161635054706722) (lf 1026920777309962294) (lf 161635054706722) (lf 161635054706722)) (node (lf 112713566560397) (lf 136355548889194) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 96766150443016) (lf 2023669) (lf 2023669)) (lf 774702707247513624)))) (node (node (node (node (lf 1597575) (lf 1026904284635545624) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 8043699250522946633782) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1130514566271811592) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 7010429357724455305228) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 810733701947621404) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 136354475016250) (lf 3959857203) (lf 3959857203)) (node (lf 2023647) (lf 1130507970409906202) (lf 2023647) (lf 2023647)) (node (lf 3227927) (lf 107762072190996) (lf 3227927) (lf 3227927))) (node (node (lf 7822230220957683957892) (lf 7084369473998944649260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362584112) (lf 8855392028460266979400) (lf 4362584112) (lf 4362584112)) (node (lf 7181492323) (lf 1130534359763107882) (lf 7181492323) (lf 7181492323)) (node (lf 981868290979348504) (lf 882809985133166624) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 1297071879269613592) (lf 900818889976905780) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 43985364631620) (lf 8412724223781565628506) (lf 43985364631620) (lf 43985364631620)) (node (lf 1080994217999302828) (lf 630578719320277000) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1008922874092453972) (lf 122058944790596) (lf 1008922874092453972) (lf 1008922874092453972)))) (node (node (node (lf 2483200005) (lf 8412616101106624823320) (lf 2483200005) (lf 2483200005)) (node (lf 26391299309604) (lf 1035927976967716918) (lf 26391299309604) (lf 26391299309604)) (node (lf 62128917192783) (lf 137998105100300) (lf 62128917192783) (lf 62128917192783)) (node (lf 140754267570412) (lf 882782497342226444) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 11879456909) (lf 85770363158556) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 8412616123096857378880) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101239449) (lf 138001460477984) (lf 15101239449) (lf 15101239449)) (node (lf 3211559) (lf 91269531746326) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768341) (lf 864785694911365164) (lf 18143619768341) (lf 18143619768341)) (node (lf 6644392003) (lf 1117019164847685704) (lf 6644392003) (lf 6644392003)) (node (lf 15906676933) (lf 16443277380) (lf 15906676933) (lf 15906676933)) (node (lf 136349911965724) (lf 11006427172) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 12013887651) (lf 8855419039062914973748) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1117024663613866074) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436039342) (lf 7231799291609604079624) (lf 131957436039342) (lf 131957436039342)) (node (lf 136354877988966) (lf 936853181466984510) (lf 136354877988966) (lf 136354877988966)))) (node (node (node (lf 1122313) (lf 8855392002071987912728) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 1080969471201902650) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 16845537300) (lf 123709085556881) (lf 123709085556881)) (node (lf 3187075) (lf 130851279847436) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 1117009266290098204) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 8855419045659984740416) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1126020317460381850) (lf 1103489671851704356) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244351) (lf 8781559988681230073878) (lf 3244351) (lf 3244351))) (node (node (lf 1270064576834265106) (lf 8855419034664868462636) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 97926681079912863791333380) (lf 8486529206778466173004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1130517868430622782) (lf 16040911015) (lf 16040911015)) (node (lf 136351656796214) (lf 122056931524646) (lf 136351656796214) (lf 136351656796214))) (node (node (lf 11611185285) (lf 1035926878798266420) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 1080989262411546724) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057660081) (lf 909801896485847048) (lf 132507057660081) (lf 132507057660081)) (lf 8855139800492854706200))) (node (node (node (lf 1206988891270258692) (lf 1117019161626460184) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751783085) (lf 136353132675130) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1130507970141470742) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 7674539170375017906196) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626131) (lf 8855473069064303984668) (lf 99516339626131) (lf 99516339626131)) (node (lf 69823350956091) (lf 1080969471202246720) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 137999849930790) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342673) (lf 114359544709146) (lf 3342673) (lf 3342673))) (node (node (lf 86322065875085) (lf 900818886352912436) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 8486511196778003169364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040009) (lf 134706147213382) (lf 2040009) (lf 2040009)) (node (lf 954873081494143048) (lf 7674701312056231444522) (lf 954873081494143048) (lf 954873081494143048))) (node (node (lf 12282355879) (lf 136351656132662) (lf 12282355879) (lf 12282355879)) (node (lf 130306155323533) (lf 1130480481410842632) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 111059801817096) (lf 2007219) (lf 2007219)) (lf 8412526029114077249560))))))
set_option maxRecDepth 524288 in
private def p35414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16cc2f39063215a3402850d0c9217218043048561032241446a98d230c6642840c2911d225a08e44ae892d12d622441108155215a325a896d0fd18614476319840f082e108c2109125187e35ec6be807907ae08e427f845d12d9432685c86010c1215840c890511aa618cc896911919e6344c6078421223a30cc01890c907360e6468c8d111fe634546198c990c66061465b8173227623f41dd88e6a27705cc89cc09d010244d634487110cf9447689a912d217244646078d1300e644741cd83991a32344406083fd226f013c04b5135a25a42e488c8c0f1a2619b40c890510c6e428412981e100e64474026839b0732346468880c107fa0e1404a9133892e060a88cc07704ca08bc88c90a0a25b064431a90ed2172354c6798d13084244b2898c23d04ed44be0398043012544b610b8cd5225706a4894d05903ed449e55785a5155123fe3198bb31556055447f511180b644140388147030544160218045030d19b685c86010c1215840c890511aa6348c31b86350c660e5489390a120ae19b46198cf31932344c21090c9181e0ecc2f38d190b8e2ecc5558155030a23fa864c031219201940fb86710016197c376838c8cdb449c85083952172180430485611aa6348c3199105222219b403c842507ae1164894823912db25ac4b885a512d944a66188c3f17fe43fc21090c8a24f0e5485c8d231aa60ed488e91050cda418e21290628cdb19b4892c41d084235da336c66d224733fc87ed05921fd19b689190ff0d8a43243368c1f0dea43f2891cd01067244861c6911f8dee19be04e866f0d25432635e86c50cbe19b433886f52191447685c9119222e354a88dd05903f144660398265045e092410d51179a26303c2109115813a1a24346865f0cce19c437890c9a1920192889c70f0de141360c883150636413413d5111872a0ecc882510f8d8a1c0c37a51058c0218242b086370c6a179c882510d97d62aac10f8276a20b441420b85c717d62aac10f910ba09a09da884c65f220f1a2404e51059a0635ec87f84210d8a19b437a8390a20707dc880c1a7046543fe0d681f6a1fb0ce41c650fb9a5a43e62a890eea1ef0f7404b506380e618cc83150f5843e2aaa879c6350c1a180417290f1865e0c42877c339072543b61329036a1d715441c650e9804e08ca873c265046543962108d2ca0a301d482850e38aa20e4285ccd5304d218d41978311062a0b2416d8195031a31f410890b8a1c310846be50df80c20004093427984f2027286ec5871a8d436e03f827521b319fc86bc7130da9435603c842501754336866809ca1a71c3c34f50d1960e2bfc2d78af8a19f1a7c387868ca173305465e8c9d2172050c06990cd8d1e432e807812684f31a4413c86d98cda1b62864c0050719431e66d82371a194316388869aa18701cc0b781710126012c62a50c1806a42fe0a190bd80c242ee04e9049a09219c285ccd4f0846027285bc70b0d5942d682186caa16718d4051903699c33384605839919c942c6211904ea15f405c13a50ad813a413c346831b2157199c18886c1059207d2835d06b0d7942a613482e4a14f1c4435e50a58c6a40da851c7130d51428631b909f84aa096403b82652135427612c909b836e08ca84cc3f707e636046b98d9106660e5c84a50978e221bb284ac4132127027434690918cce1bc41c5508f8e261a2a846c6b10341422e18a80bb06364226207819f210f027482486b0a10b18cc841c07502d1420618c825f065d40ee306860100b60174172903aa0ff197c3388060a0fb034c83dc09d0d1a41e6333869f025141de0c69030a0eb000403050738286049c838c1f50d421c2c361506f824e41b6030869b20d71c44338505780ee415a834c1ad20b207d2833c66720cb1a3404e506387e60f5a830c6a3035a07d482fc66d0d89417628d858aa0b706540c884a4a0b31b1404e866d0d2141463199050a0af0994117505580ea4142829c1ad03e94146070816ca09f09d4826c09d20971b4c824c7110d11411e13a86d30cbe1a2404e84131b0141160ad86a92087198c820c68b013940fe0258092a07b107c6c0503b815e02c418c5039892e047281bc32f062940d630f864aa067079416050318c660c4e03a816c86230c4c05a8310a05f09b42e180b7062940b609a82e4a0570224206417982aa05e2813c61d204d40a6138831ea04f0aa41615025a01600b2811c6210c9940860cd8320850f0a5c14380baa03f174431f45eb804e00a4296446f81120612115c26504550cde26885310a6617ac19b80410aae06a4237501d84c608b223bc59906e6100a237c47308ee0d7400686e70e221972232c465014e11ba168c62106020b4280dc01300520df280cc2bf01ba045a160c61d0581405e35e90158e221b4a809c0a3014e13fa808c6f3201f1c2c350500d815a02cc016500b837206ec30a5009876201c2803c42f01754016208844ca007036408c5001884e11b27ffc6ed1ffb1c4437e4ffb84c21702288c5110c7d3fe660f84cd18453fde32c863e9fe701e41a08ff29feb016406283a700e13fce1f7842507a53fc624184850c2617f41608fef83da076c0164fed8c1617f431f4feb877613427f4c60b0bfa3f9e2ce863e89ab0eec26a447f88fa11fc0164fe584e6173a7f1c2a505fa0bca7f0c1bd04c608127efc273047d3f76221844716b9) (ReplayFast.packedGroup 6 0x283618d8a0d23022ad2524c6c9202a09d24bbc32d12d525ce14f82f8927324bc4bb82ff127125ae5068a5c9243414c0fa910119311a5681b80f581ea1834300869522ce248464e869722da063418a82e505120a5410189730b7a45844b549218d2a459c306860112ee0a2418883150322083c1724695a2f21834300917b193e24841448695141924868bd8c9f22f21834300897706061a544904a0d941a0bf41818b02941b292417f8a0ca2f71a5c8bc860d0c020b8c8bd828912ee45f4490517b8c1a1804171917922f62834581917d860634f28bdc60d0c020b8c8bc8d3d05fe0bf452451798c1a180455a892f051209f452e9179193a1a5c171917aa2f30c540c68c9c81eb183430080f5156a45f48bc9167193a1a5c8b6818d062a0b9414a820315622aa42de9160a2f303d48bc8c9ca3030c044fd5179956a1834300869705c627ec2fc917914b945f607a903722fa32728bfc70f0cea01828bec697156a1834300863506520b8c52e917b93f645e61808d3ca2ef11742f3517584521b34365870f0e261b0436a905321fe0c042a2917384f617142dd5037a06e32728b8c19105c940de81b8d22a2df43246ad416980ea05a28b6d16722c7063418c4169846208bc01380b5206103d60b480f4a0a31a4404e4695841e0b820b4cc9d05f605a418182fd160617e631a832a82d31a5c17d816905fe1a5c30686010c6a0b8c1958a0c854f139c28341698c1a18041718a4881eb17e4306860105ea0bdc15382a5053e03d452489e50586327481f869705c503d60b49163046a327c60b869718fe414461c916918c232fc09f869718fe45a463081270d361a84388870b0d2a1b0c07a9053007e33ec1048cdca0a308ec11c8cdd042634920b4d163193e32fc34b8c7f028605a234bc18b20a105a68b5823500c219c433987110e261af434b905319f603d461c823b047233741038d2481eb01d4319916918c203d40b7816902d6028c0098092a2d301d43199168a2d701d43198031006630e4630916981b605fc0b55163993a459c0c6903722c60c528b3c26d22cb097c1105163831a414481f85f90c1a1804691829505060c6416182e5040627842de89d922c316a46a95037831a18d4138822104da40da8afc2a506060bd28aec1430282314a8adc26d22b310a48abc5d50b7d455664c858719553fe67fc8c06a29f034c33350f184e218d4878914f04e20884136860d0c0218d41728191206d454e21480baa29f09c41108635065e453a8a8c3390019453e1888203205d453620f8cfea29702f4897503f81b641da628c0a3015240fa613d14b18a2309c0b88c2a98a305dc0b98c50a297314c64981751859315662a813f18e5452605b91478b8615ac2df5145853e0ada865d0cb0d1e1b0c04e85b503f5446638886c892e344644b88c32a28718cc1eb90c907ba45060188080a27f06b42a881fa925b414c49681f8a27b1c3c360512d98ee3164607911d8282049a88cc23d04723352886c6b5220f1c3c33a50f38b0e3402110c221217243ca87bc341081943d62a8911aa1db02dc18c50d7a23e0e4a864c63300f20f5c61f83f31af542b62108cfe95ef2bdc86885a91605199e04e868d0cce1a7c09650a180ee09941178233046a069c856504d8d96435c13b4971846e30ba336c03300c1088685c866d0441197e68085511aed0886110865e92db436404146638e2619fa32fd0b919f10886110897112da354c2a881ad1a4635dc82690a1044a1b24365865f0cc61b4c35f905305920c4418d8274a143354c2d890ad1a4541366a985511a4608e461f90631af6105c2e391070cbe0274369868d04f6199c18d86c1062235a6164905292e3064482882212172354c4b88bef992e2d962a88ca692e3354c4b6822121720bec5b2858717de33fc2a685470b0e25c25f7c41d099a33fc19c83c717d7410c37d4b659aa625b42c3822105f6153c2a48b6512e325c4267864d0bea0bc455a49718c6625c25b2c2211aa625b42c38633099a25c65de85a9177215ec5dd496d8442354c85c8cf3125b1544689470981821c1e02680928cdb01dc132822f2232064431b8635042e43b412945b7835a43fc11286bf07871c4c36542219aa6348c85c86370c6a182430085610cda43248508073044208d411b896d125a179c2b980c120c60f0c2c3821f1aee339c536804d042e025c60f83fd073235a21e1d125167616dc5eb87070e12198c33386fb0d8243fc67f8d0106720f0c1aa853692db08dc11a85c7224e087c5f7896d0b5a0304831809d00e61a2c34686630cce1bec36090ff19fe340466983390786013487b496d9a0635ec87f842120b124b687a8bea8443428486490b90c0218242b0819120a2354c69186370c6a088464b81ad21fe1af435f865f0cc61b4c36582250b0e32ac83185e7195a171c88642218c6e432410e822104a6070c0f090a10cda42e430086090ac2354c691863512e2179c496896d16ca171c6818d7b035a10848564bf38b4a2eda5b2c0730c6623fc5f58bf3012216cc1eb80b9209925b6892896c92e318dc864821d0442094c0e181e1214219b485c86010c1215846a98d2320c64494496896d9a0206b4856492d8c66161c59d8aa917622f5c0aa853711fa0d540488b648443428486490b90c0218242b08d231aa618dc31a892d12d625c44b682210b0e)) (q (ReplayFast.packedGroup 6 0x133426585851a020b2e16782cb0be91a0e8ff868318ea323c8fd91c3240632448fed1fd2251480e34191ff191e02dc05a8c75238647ec900c5c3067f1514894433d867a0cfc2fa51ff8d06064c63e51fd8aa232128fdc0b50152069c0d6823318ed47e62108cc6a3ef08d41175017a02e07e28fac0b7016a46b28f9c5871a1d47c604e86890d1a1c4438786d30d8209ec0fb85c50b46151457b51ef816e02d42e185bf0a8a17140fb9017a02e09ea341c683197947b61198cb6a3d706b417782350445473631991cd05fa0c0454c4a078c66281c571830314a947a6347809c8d071a0c0ca8123215b180430584a48d43034c0944683a15a19fc85681b50d42050c05a8c9719f6034c8d08683232a1a7c618816f02e21c3c62b86df18a247a4679830585de0c12856c6a1215a33e28f4c235048e092467a8cd3006a09d403091e7a20e1b5a341c1b5192e1a840a180b5015205cc0cf86ab0d6e0bbc3858cf30d0608bc11a91e5806201fa355c0d30d5542b60da8143059a327c06990ad23c705bc8f1819ea15b0b3409180a3015245048f28d5f23ce00bc0188035006e30e466e8d55012602548c4823507ee1b0c6ad8411209d1a860a180a301520c6c35082c9062233e416690ad228247946af91e7005e00c401b8c391aaa02541fb8d5b082242ec03451e7836a327c069814323cd47968a081b5193e034c0a191e523cf018c33887110d3604a28f2c0a3015200bc0188037187247946aa5015816a02a40d381ad202945061ca91e71abe45046aa83991ab1479e1cd8d58a28306d464f80d3028602dc05181290d361c4433e86b123ce0684280846707ba0ff48a08c38a3cf028c054817102e6318461c804b23cb0ff404a50ad836a0b2418882cd193e034c0a1816f215a06848f1d0790d6942b60da818505920c441668c9f01a6050c05b80a30a0204a434d87110ce242b41ca8d5907320e6c6aa8d5f07fa119a856c14300d11aae0ac90790d551a860a181b50cfe325c8d086a10e161a3c856809ca3c300d403051d78062475a856d14d1a0e065467d831d215a33d28eec5450b85475e0b9807ea17f347c1228cf08cff050c83741b5831e19fc0da90bf1a0d06d68ee903d23ae06d48efc143197906d60da91d7217a000486651dd831e353a0dac18f1a9e06d485f51db863a413a85fc67f21de45348eb90bf196943be0188033186245a462b41b5836a40f62119197207906d688f81b499c30c7413d41b5836a43bc10580b70152017c3198ce707b63394198834119c20e2a877d1d7218232f20dad1a902a203d40da85871a1906d616491db036a15148778d42836b02dc05a80af040a170c0da8cf0a3b7475c05b80b523b6170c2a290ef2182331a8edd0c119a147661cc838ca3af1a5c63e51d58a06113a8cbc0b7016a463e2af85c28cff063c34b867f231e323c8e1809d0d1a1c3c36080b50152414c0fa910118ed463e33f818f0d2e02dc054863320de463c0a18c53199e036c0b5816f21be1b143819196a1bf02d4054905303ea440465b506fa1be1c0c36281f5000e000c83750df8cf21a8c86f51d3884640f28e8c14300c219c4388869b0255473e2eb8cd0a39b18cc51882ff13e9472e0a1812aa3071c2c370467f8cfe054407a818d0d2e18d48e5832d0d861a5c638818d18fe0c740c78c8f238602d404e904f0d1208d438881690da631dc13d821f0b8a460c53151cb8d2e063c64791c302a203d405b80b5015218cc04e86890e2219f48e58c29006247348c78c4f01b605ac0b7808100fe0f7411a83d702d2322463b83e10b0e32348bd8c90a39b1a5c8e58c290062063c64791c3217941fe83f8688a3971a5c0c78c8f238631c404e86890e2219c48b48c4f239300cc0a28060a387107c642467f831a0b348b58cbf0286018433886730e221c4c344869b0cfe063465f8143238631848e3c0cd0251471620d809ca38706340c78d61016e02a431980db02d605bc04e841b082a107c8a18d5a8d8734941668c788b634214319807502da036c0c480bf019605bc0d681270d361a84388870b0d621a3c36181a1013a07ec280863300ea05b400d840f0b6202ec27f8261207a36528e0d0d30d5546fe5068a5ca11f003404e908f0cc146f638186d0a137335c6858077213546ee13085bea36f46dc6584245836e09128dcc0b908d946de1778d1ea36b06dc12a51b384b633ca8d8c6e50ded091e0398247045d42b620790ad1a1246be13091ad8bae16fa89ad13501393ff604e844f1ffa1a228d5cd0b05de34928d4c07704c5091603b82450461463e0a0918ea34f44340cf51a580fe018c8d1d1070d0146860698126a33f097c18a4b5f97520eec5af517da2fa02728ced03101b606228cdc2ff063d466612d8232a32f1a44342809d082a106c20f9143199146560cf81272327434c35a51918e161b3a8aed03101b61a5c8ae8c4f231f0514638518d8dfe1b94343518b8da21c0c342518980e602fc12587068cdf19bc37f4263837a098c11951878732328a8c2c7030cd5460e34b80b7031e16fc64786471921412604e904900c5460684381a2a2fb1c2c347517b8bb216fa8bccc9f0d2e31fa4bbc69719391a5614f82b881eb03d434a89771939458620f8d5892ef25dc69e5037885e129280ac2331a1d25de34b8635202a25dc306860105c54056306860105c6) (ReplayFast.packedGroup 6 0x1e41eb803107ba44ea8abc42904ce455a902c41f099a18cc31b920300f210b41eb83db00560cc41a0840d00f642548f88267046542561cd9094a40734546c2807704ce08cc1cd81b719ce465e04e8035232d47fe2df8d2d0bb235ea8fdcc4d20c63642870cd611abe30e426690e0a3e334746198d19099a418c68a4d639922358c06991ef85de057a8f6cd81198e31fc20b817321911a4e349809c8d070bbc2c384cf156a1a0c11451d9991e133464451d78e1e19928dbc3db21360d046aa44f18c8e13c28d2c09d232f1a24388867100c9465624b81490989461e1ee83d6a2df0504094433d828604a20dac33d041e06d2341c6430d05453607a9155196145062c383c691df18cc32384cd11dd449684d809ca187138c856509b8d121c443388b65806e0e640324b0385de0024005815f077e08a20dac1b51a452bfe88f839095ef0e2c1cc8d728d570cc41a09187071506d60da8cbc8d0706cc0d885f48b5b0bc42fa45a78592199a0dac33d016e02d434185bf21722d94341833d016e02d42df90b90c6a0cb43558af7235206d431986370b5a169c6588d1f236e405452a8a5d04aa413c82383bd1b22418c6c645ad9ac6169e82785a70b5a2c0a57bcd3d04e602dc05a85bf067a46a40da8aff14ba25ac8db820315ed2bfe13980b7016a16fc57f8a63160f16946a94aff867a46a410f8d0c8d5718d419e80b7016a1a0c2df90b9065a46a40da86330d562d945838adf14be2bfc10f8d1f1932343c323815702aa0c0c68e819318ee33760a1919496cb0c7469e46ab867a46a405b80b50d0616fc85c8635065a06d431b8b65063a1aac64f807b02e6061412a889296cb09e45838a5f15fe16cc8db8d628d5702dc18e8d632216105c20e842122dd1a0e19e91a90c6a18dc5b2868321720cb4355820b04a533560a191a098ff44946c084191b191aae84d85c5036a0cf48d48cdd1a9e33540c9807b0062061435582392186327c63f914102e64692861c31d202a24e413c893f0b6632c2355c1b500f606140c9833d235232646878c7702e60c7406986ab232a0c0c4674cdd806a018433a870f0dae09dc67082371a1d335619e91a9036a028c6a78193229a31cc66e8c95185e430c66a82ef0d554536105833ca137426c0c98d4ea1c3418c6ad509b828631f281ec00300c9405618e82ef124d2d9619e903d0b8a0cf434190b9013a1a2438886d319c234f2341d197067b02dc05a91ff0d06064419e85bf0b8a2d9465a8cfb1a0e453404e86890e221b4c80a8ce119e940568fa833c96cb02d419e91ff01522d9480a8ccf23ea34dc18e91ef034e06b41198d1ca02b02dc05a833d0b86151480a909b2252107c663509b816a02a40d381ad23d940565b280b7016a0cf42df85c523ea426c80a904b813a0c74825827aa13702d4054841f1a5a0c748f781a7035a08cc6895015867a168405b80b50b7e426c3379014a137473c65c5015816e02d419e85bf0b8a47d42ea8d2d1a66140c1cd844e99270bbc5464b65816e02d419e85c30a8a1a0c0c891ff202a35848b091288b0b0a34117433d9aa61a0c0c891ff036a0cf46838d61195e161468e82ef21c2161468e81ad016e02a4319809d0d161a34389870f0d961bc411485871b120f6c6be8331068215448ec8d6e8b0b02dc05a80a90c6608cc01581a707b6362420e91290aa235f219ec683032218cc31a842316ca0cb419e8c93013a1a3438786f10b0a426c65a8cfb1a0233d432391f0a137475c31a8191065a02d40548633034e06a480a82332136191c65b8d1523e30c742668ae2a3af108c04e868f0e161c04346870f0d821a2438886d30c6a0644196912903ea0b248fd864723ae47c466484cd239947ee21180b50152356c6878d25099a08bc11a82770b5213c28ebc64723e20c748eb91cca3e3108c3198ae323e2475e2668d2e992718d43418191065a108c0da80b50152325c64f8c931936326418e8233034e47c219ec6350d0606445b2832d084606d419e8c97193e324c64d81ad063a47c25b2c423036a02dc054863323ae03d464b8b6522aa02741ed868d17de329c19883410e1e328c37891d896cb06d405a80a90466069c5b29128a3af108c3418191013a1a34347870f0e161bc4380833d0b0a475c65f91fb1991475e211809d0d1a1c3c378833d0b0a1a3c38587010d121c4433e8683032202d405492030c8e13c42668d15045e091c11a91d71885480e05a80a91a1e08bc123823523ae30e28fdc647099a13c2661c6331a1e345432384cd176d161605b80b5015218cc1ed802b06620d041198d1119e643ac689433d88460274347870b0dc21a3438786c10de21a2c38986fb0d121c4433e8683032202dc05486330c12180419e83d707b615841ee83310b0a0d042199063198647ec8e18c3f02e6450a8fdccfd186200dc0b98080a387154487f4cc3996a331c66190eb8aa247622c2c0a9016e18cc34181910846027434587130df61a3c38586e1067a0f6c198868d0e1e1bc42c28cb5199a331c1cd90ea8b0b47fc34186350a2a02a431980b70322108c04e868b0e261bec347870b0dc20cf41eb83dd0d121c4437e867d0b0a191c1778307155e2a840cd85032286154468145859abe3564281839b08910cf621186330b0a356c266858715262ef41e382f10c820cf22c2c6330c8e0bbc54c8309156a))) (q (q (ReplayFast.packedGroup 6 0x242e2d285a9224e055447e41af852e01e40ab91d30c66242c05c83db068206bc8d48d13224a34420d7c29700f218cc48580b907b600ac0588d6904b608c411a81570c0218cc14b86090ac201e41ed834100520f5c26591d302a206d4305809d0d121a3c388870b0ce21b845b28647120e10cc83181af06120b24252813b0292061461388be835f027434487110cfa01e431983d707ba05541768085228630c42a881ae920f18d431b840d0bce02444838155156a2abc2d18ab896cb36045b28d729ad3055c84c8d1e92170a5c0ab91d30c66242c8d48d13013a35a47f9909b1a2135a626591a91a32347c32386350c6e486c10785e71ad2342a90dd1a91a32474c04e868d0e1e1bc468f82ed2166151e2a390678a9a17d2485c1570c0218cc14b86090ac201e48e986350c6e027434487110cfa419c3239099045e08cc11a802b07b60f6421283dd1216055455a8aaf0b462ae42f3824723e24866018808292170f7411a809d0d121c4433e86010c12158431a8637010a47c412380910bce241e48589070b46240a8f8cc47186230fc1cd91758aa2445284cc64702ae474c04e868d0e1e1bc434487110cfa180431982970c12158403c8d1319e615445578155216634648f884250062461c040506780f218cc68f822f046608d401581b707b233c41ee9099006a020c6264297899a0a5c8ba84cd20ce345414b81571b1a474c177864724360974697809d0d1e1c2c3709218a437055c2668d8d0c8e419c68a82ef0a9d419e14b8157099a36348e9826504b6356c6978647013a1a3c38586e120ce486690c8306a0cf055c8e98297099a02ac1318d011b1a09946ad84cb05da197c0d7c09d0d1a1c3c360912903f206bc16785f4852f055c8e9809d02ae133414b8d15036a1a34387869f0d8248346ad83190592414c8338d00a41b1a3c38586e11b1a0bbc3238307241a34bc90cc31d19914836107854f9b1a1824300854e852f055c2668d8d23a60a5a8bad1671ab5153e2b0865f155d15262a785490be9419e16d91d919aa33226b4c5c715712a862818aa0859735a418c429780ee098c1198d01034e197c8944157836a18cc0ab8297059601e4216920707b635f468e83411ade00dc1cc90671b1e418c625915104c209ac69b8d07047206b41118065220e1b328a8c079085a18cc1ed801f22a216fa833c41323490b2e14b81571b120b2c214906704c209ac13682671a6e341c6b08d1d035a48341de9175156948362149197a42644a2833d15905970a5c6c484cf02ae363c208906704d609b41338d071ac234740d6809d0d161a34389870f0d961b0411490530b120b2a833d067228d44de2088339212b0e6c1c65067852e36246c782971afa0e6c19c80a7015a10440ab90671a3a0274344868b0d1a1c44389870f0dfa1b2c378838d0a8a16f42e2844b07ba0eec1ef83e1044e35bc6258235226d419e11981b7232e33ba14bc633099a483405580b904d609b41338297212a343c6ac8d5b07ae0fbc1ed833120ce484e2a291238baa16ea84ac29708664834133826b04c202e405584cd02ae18cc89183d707de0f6c19892130baa16ec2a2906719fe42546965067883e419c37886c1071a0e6487f8cfca42747c46898d110062107c90d512384ce09ac13080b91a2a34bc68085d5212b06b42dd854503ee44a436084eb0e1e2ae436686df044609cc1834297a41a09b405c80ab099a18cc14b8d591ab6357c1ed833121290a5e906826b017202ac26584cd02ae18cc14b921307ae0f6c1ee83310682448c2a285bb0b8a48646bd8d6d083e449290dc3992349486620a9095013a359c344839d0e22485e37e844aa247448c6bd8d6d083e48561cc9114a247105484a9122a42736146808415035a0274894868b0d1a1c4c38786cb0d8208a40fa851f05950a5e9068267052d482e319920aa41b48348a35073836a0c64164855f1a0206b48398cc8a42340ec143520d899a10b46a3520b80f20f6c00f9150a27701dc119801d22754826621825522c308e480a51518c6601e490683d6a27718dc03b822f046602ec0db9208a1670e6c1c84c8f80120e2a14bd13b1a25055e0aa8157052e454464780b104da42cc6b04c8f991e06d48b08d6106320c54164831b19ba333a902c5c504f5458617790b31a3a007400c8232a2a3055490291510866482c130826d04ce438468791611a4a00c411c913500fd483e00f80baa2a34814319863722a201e421683d707b60cc41a0840d00f6482c13690e1212a3562905d151085a451a8a8d205099a0a5c0ab8155036a47646ad826d06320c54164831b19ba332214bc2971a9d42ce0da863705de347403b8267045e481c1198d89034e06dc67780352166363c214920aa167104404e868b0e2619848a88d7c852f016c902920f1ab209b40da8315099a351c03c842d017616fc14b90b2a41f481426681550c66107c90784330852456c8708d5b006201e41eb913987ba44e2907c4cd240a18cc31b8d4700f210b41eb83db06620d04206807b241e09b484a90e0a41f18dc2668d4700f218cc21683d707b60d04206833100b606d405d80bf212a42cc6af520d88c202ea902c4cd05de481468992071aed482e2df80bb0bb248260608258a40f01dc1338233005618cc21683daa40b0bbc89dc41f099a18cc90284330852455c68a8cb723e2) (ReplayFast.packedGroup 6 0x339281cc1b50c6625b427f83930a8a170c672c50d1b2125b6213842f1b2115260ab86330a9201e421583d707b60f74015834119ca33f490382330462096c11a90391b0234b46b38417006e43244b69220a07310842098d7323f62d9401b91a3010533f603c863308560f6c1a081b509fe0f5c17d81510c6a344c688842108260e6468f8d1920c6454422b8c33030a098465b832d02e6342c18e88c099cb18cc215807907b60d04198801f005640e413192070466096c04e86890d1a1c4438786710de22d9467e8ce519fd33f61c583930732154467e50398c6610ac03c83db0662344c88f90388a93055c88a8c7f02ae0274346870f0de215248d48d151a2648768d483392072109c68c90eb87360e2a81cc1b50c6613fc1c5839b21d5152690e8157243e054c81c85491aed48968598c888a9333fc267809d0a92488e0588ce580ee1a3438786c10d121c443698671036a34b491082350462009c0d381b703ea339416482cd23c2321409e813aa44309d435cc31d198d152603b822f046608d40d381b70d1a1c3c36086890e221ae46728035039607dc0fa829d0a9140e604e868d0e1e1b043788ce71a02197c0fb800b0725339e04e868d0e1e1bc40da863306720a5c0d780b909fe0e2c1cd8c2f8a1a340a0d7c0770d161c4c33086890e221ae4338822f046608d400a8027034e06dc6698035001a01840e58065019e04f415a839918ae40e467e415380ee027412d8245048e08bc1198235034e054c6bb868b0e26198434487110cfa339461f8035035d054e04e868b0e26198434487110cfa30bc01a8d6f1a0230c419c8152985f1a2c38986610d121c4433e8ce7185e0ce4018815382a601fa90fc09d0d1a1c3c3788d1519e643e4689521d82ae44546c68c7f013a1a3438786f11b0206d4319833907160e6c6c8921b884e483e28684fea4071a3438786c10d121c443388d1f00ee098c68481b5217e096c0d491e1046607d409e801d004e0b24166813b19214456217911523e309ac8c75115a30e44528eec2cd20dd461e8b28d771a2610448ab8d7aa2cb10642098d1522ae361288ac42f013a1a3438786f10d824454881cd132206099c8ee510399fe344c03b82672205445631981b5085e13fc871833907260e2c2a2839b0b86099c875c50d1a31438e68a91572405438621791aea167034c84cc2cd0ccd35be2a891289ad30bbc6ca8d690c6635f42108079013a1a24388867d1ade34dc88a8ab91b1e418c21288ff18952ae631a86370866171c2f38ab90b5e2ac26b7cd691b2a35f4210809d0d1a1c3c378820f1b2a35f421090e31a0d35a63198d7d07320e6c6b78ff31b1d2bde2b08aa18aa22aa2123c25b048d055e0ab8d4e899708a400381588773160c2fa4297813a1a34142c70f0de243e20d7d21900fe0ee40a9c1530019055e0d78157052e0a1484c8d5300f2474c319809d0d121a3434887110e1e1c0c33e86fd0de21c3426590b91a4a35642dc8d5f1ad2438247fc23915ed16e647f85c70a8e16e2265c15723a606bc14b82852132354c04e868d0e1e1bc434487110dfa06d412e89070996352c0da89070c6a487455a8aa10a8f01e4319839b2166168c87544cb836a097448384cb02aa0bc46a5825d013a1a2438886b1036a47c42a38770a1d7112c1ee838b06620f6284cc2ef2132097410e91d3013a354c34686470e1e1bc48758d4b20c618dc12a8933041625c4691509980ba0874319807923a606d431b809d0d1a1a3c387870b0de21b841078d530c8e0c1c8758d4b20c63fcc212909904aa0f5c05d8ab91266116c1398d2914ea0e6469650eb956a474c31a86370866179c55c85a30b8e42cc6964d698472109457bd18724311dc61cd9114850b055c14b81af0ee20a1403c863301720f6c1a0833123a60274346870f0de245940ab8d531ab233ec8758d54850b01e431980b907b60d04198821d23a60bec177826f013a1804304856115ee191c5578ab50b460a1455c4af78d1a1c3c37891d315ee36023b8c1af02ae1dc46b4920f23a6354c04e868d0e1e1b048e1822119f5483e1108d589ad3055c8e981af0ee2354c04e868d0e1e1b0437886890e221bf430082970c1215840da8635120e483c90e921b155e2ad42d18d691543331c28a8aa0a43702740aa921b19f1487647f8d42a41f483c6bd521b8d121c4435881b5243647c68f88503198d486e346870f0de21544859521585920c62483c0790c66241a907c1b51a06357c0d6855106320b240fd51f19ab20c5418d81a3198d1dc60ab8297035e0bbc6a98647156a18043048561155e168c55c86350c6e06d484c85e723a6027434487110dfa1dc284cc42524151dc63238ab50c0218cc3048561155e168c55c877100f206d431b909907ae0f6c05d920b22870d0484dc0bf0819426632386010c12158455791d3084a350c2a88d03156a168c6b4c5510736475465a4907884a031c90783da91ff0e6c03c863309ce0e2c224833107ba0f620d7c1b50c02182c0d788ff2352343c134831905b6129247fc157035e354c14b807923a618cc68688ff017209941ed8d5919f60d042a892151aa923fe68681571aa60a5c3198079046600ac1ec83dd07b6109411782350c0218242b091d30c6a18dc04e86890e2219f437e921923e20fdc12380910bce241c273890b11fe113468185511af5)) (q (ReplayFast.packedGroup 6 0xb2416d914f190915360ab81b50a9a06c411086f78c1a180412f831909420b922a6c153235e0e3c0d883d1836a09b418a83190b7e170c18d82c90b8a1514696901719fd06c61c781b11ab10e3e0ab8633036a054c27f81b10a9a0f441c791f12172339a36dc09d0d121a34388870f0ce21bc422bc063000a0e2a1c7c3d102a6055c1c78d530842445a1c7c3d10c66055c0da815309fe06c437b8419071e0e648338ce700f20f6c13683410b7e482c6b6438f82a615341e886f70832055c31981b509fe06c40a88637071e02ac13682671abe34946ad8d0f20c60f5c61c8255030a32fc22b81730472222a1c7c1b50b7e170c2e285450baa357c6998ffd062a0e3c18d86da8def0f442a681570c6606d40a984ff0362339c13683150b7e170c18d85c50a8a17547fe8d3307261b6e37b827b0dca1b6a7fec331067243f46c24ce78a1a357a540c09d0d121a34388870f0ce21bc4554838a87a315343198157036a054c27f85010362104c1cd83d11502354c85c8d250b8e3ff2540c26b15010f461cd84130c66055c0da815309fe14040d891271aa6027467383d0a24f0e6c2098a8104da099c6878cfb035a449c1c58331067243f46ad51278dda1bd438887030dfa1b1422781f70b8a15142dd454d841e1532540c4130b7e170c2e28545150115360a98157235e354c210854d222f447c5fcc4210c6606d427f8bf906620ce487e865f20ce0e4287ec633185f01e41ed4bf9884218cc0da84ff07261544617454d82a6055c31981b509fe14048d78d53073615341e8842101392a061c88fff089d0f4621086330d121a34388870f0dfa1bc4224838b07220f7419883d10cbd15361cd8153235e354c21083392125054e6a18157084e352c0d88157085e354c2158427081e138c31a863702a643f42f38a812172356c69285870b8e2fe404e868d0e1e1bc489b854d0c9943f61078a80a1d70274673c68d0e1e1bc457bc39b15570ce41c54a818362055c2178d5302a610ac20780b9036a0274346870f0de21b0467c81ad0aa244dc0fd92151ab5054e0ab842f0362054c54091a92172343a540c157085e054c1cd8d530856103c05c80ad150208bc11a8ce71a5e171c8854a8180be33cc2a8911682a7054c53ed1a91a19054e0d88157085e354c2158427081e02e405681b50c1218042b08af714fa29ec0a98247052e33ca53dc63700f60f842048a7a94fb345432f8d5b045e449c18a828f155529ee53e8a810b5e29ea57bc40f02aa43ac57b8153048e34320a9c157085e354c215840f02a630ca875c157085e354c215840f02a6345257bc03106720f8404086810e1e1bc4875490b859a22ee2c389fa9113109c6bd46c980ba097405d43379b0a36442c383368d07347c1238c4c8a931b2c34143378c12180457b8d028363055c0da86330c6e152410e82ef036201e421583d709fe48849158337213634b41af90c921fa480403d82391b0216cc12a893286bf105c8f88d80866f01e4319815708560f6c1a08d67036a13fc19883d707ba0edc10e84e302a218dc67f88bb0b4246bc6968337219201ec11c8255198e06140b98888866f06b401b839d00ca19c433987110e261af436486e903ee08a41af851f066d22ee03c863308560f5c0a886090c0236042b08417219235ec03d845d23da061445d890b117d48ae91081570362104c914c633085606d427f850d1a9548863198157036a06c421584ff0a0201e41ed834106620f5c1ee8549013a1a2434687110e1e19f437e86f12442359c01b922919fe426c696922b219208e4041522b873a112284dc0790c660f6c1a0801f07ae18dc12e8907213602ea914c1b100f218cc0ab842b07b60d040da84ff06620274346870f0de24884913d0b309423212910d0eb07160e642868d6c8363055c0d8903d1aee055c2a481b1207a0bbc1de9220a1fb09ac87e5221881e48048d78c7ea4030bec31a8d2d198e0cb48a8c31d14b943f62df845d1af540f631981b5081e13fc20c8413207906c62a4809d0d161c4c36581b121fa1a0c6bb50fd8362055c55c8d8123e243f46bb511584ba46b287ec63302ae06d455c84ff0a02152404e868d0e1e1b0434587130d961a2438886fd05de0bec31a8cff035a08a41dd8d8121fa0cfc2dd85c5200a35ec22e832d150229441809052a1fb098455c92011b012ae62178d808363152404e868d0e1e1bc434587130d96055c27181b50c66445434181b109fe419c55c838aa0cf0e6c81ec50d1b092ae619d84d08363152404e868b0e261b2c88a868303621684346870f0de21a2438886fd0ce20bbc0ab84e3084e36141cd903d0452083c6978ab90b8e0e34225833b1fd52aa600280648367190c2fa41b1a22a152404e868b0e261b2c0d88d010cbe43f20d8c5a10c0218242b082ef099e161c1148aa9036606c4833511582ae44548a88d8d23f710bc8f851518a920274346870f0de21a2c38986cb0d52055c0da86331606454405c826b09fe0e2c1cd8ce4a22b44546a38549013a1a3438786f10d161c4c36586a90d121c44369821d05f6055c58190eb12da40e413783930a8a16ec2e285d51a66338466651518a920274346870f0de21a2c38986cb0d52055c58190eb207144560ab911521c2363288ac549013a1a3438786f10d161c4c36586a902ae06d43198b0321d625b481c84ff04c2) (q (ReplayFast.packedGroup 6 0x354c37b8d5b00f246da277c68f0e161c04271838f2352054c3198c930c8e2a6427782ef0a0632da5dec38f04ba46b40d8c38f04ba06d40d88b0786320b2416d8b069743321466a8cc6960f0274346870f0d3e31f48ef91a08def0ce48a041b18dee35641c791a903620274347870b0e021bdc0a986331b0213c468982ef1526161c6be842b1aed1bde0d88153013a1bdc34587130df62c1c6b08d530856356c19c91ea960f0e3c04e868b0e261aa434487110ce21bdc1cd81530f560bbc0af800100c91eae8d48d1d08561ea6346870f0de246a490e8d148def06c469e809d0d161c4c35486890e2219c421984e308620e6c05681530c66113c1778a99224a299c0ae815f0c8e35cc0b780cb0002033c1a0806318de0f6409e805306d60462227c68f0e161c040a984f1240506c61c791a902a618cc217842d036235646898d7d1aee0f161778a93153202742c486450d161c4c354844f02bd06c604e842d073606c469e438f836a0e3c1e2840f0dee46bc12f8d53084235ec4838c7e8def104c37b9214878b0e3c12f81b52076054c31983c50f521eac68180c7120e1ecc05d8d011aa601dc3d6858719e51eae3d58d428f631ecc6a547ab8f520f141c7825f036a40ec0a986330c1218048d78d530ac215446a587ab018e02ea3d4c3c5071e097c0da831502a618cc31a84330dee14543d48cb51a0e140c5d38ba10f4e48442df8b0717451ea612f81b5062a1ea46a982950b7d0f161e28d428f5332f421981b504be0c6416486350a2a353c0a986330a062e9c5d085af22350f161e28d5319f206d41c7825f06320b2487a43c58852352c6a18cf9085e353c1c7839b036a097c18c82c9013a1a2434687110e1e1bf437886c1078a425400581fa878b168412f85450b7a473c2e291d4871f0e3c1e28d5f018e054c0da87b10f661ea46ac4af78c6601dc8f987ac8f53354c67d86330c1218042a885610f521eac5d88a91176e02ec2d2825b1766343c140821f12b91ece130917a8f630e3c1e28d5f19f6054c31986090c0210a46ac85611aa615445d88bb70b4a178c5d943c5871e054c0da83c5081e1ec48d787b311df18cc20781b5197d1ece319840f036a13fc2108ce48f63103c3d891d31b2a10845de47b1881e46ba1e2c3c5071e1ec40da91af013a1a3438786f10f662fe43198cbe8f6718cc0da8ce509fd1ec60a986330c12180405680b9084e10bc215896d1112340c6c285610aa22ec45488bb70b0e0bfc2d2921f15ba2ecc2a5c28f045d0f161c78153036a18cc1e291af0a96341c6818d090c8e031c54c87b10f6602ec17791b28a970f148d7854b013916160b988ee8a97054c0da86330c1218042b08bbd0a9615443d48bb115222edc17786470b4a34749058bb28a971a2c38986a902a618cc6ca920305de2a640af8a910c8a035c06a854b0be90f161c783c50b0a0274347870b0e02054c30486010ac2449c04e868d0e1e1b0405c80ad02a618cc57b855115222edc17783030c8e347488081fa95ef027434587130d52054c3198d951b22480c212920d05de2a4c54c815f0b121914227c0d701aa17d21e2c0b9071e10b42148d851af60ce404e868d0e1e1bc46738392871f2bdc1e28cfb071e054c0da86331ffa13fc8d785011aa6356431986090c020e6c55485510ac21bb45db8bb10e22169437e844e9ffb054c217842b1ab2354c6ad8551067244dc8f586ef8dde2c0e38986fa878b0f1457bc40f0826105c8d78d80878b0e3c1e291af013a1a3438786f11552489c67f4ab980f20f5a554c39b1ff90f161c7842b013a1a3438786f1078a33fc57b8d00878b027434587130df61b2c34487110cfa10ac05c80ad02a62aa41cd8ab91aee42941e283c10b0e001488b4aa9813a1a2c38986fb0d961a243888671085e10ac0a98b031aee429455483c096070274346870f0de21a2c38986a902a62c0c1779175991e057a581c09d22ea480a1c7c38f1606356290ac4151af92c0e581838f02a606d48d78bbd8c6618243008d7d1b0215843238bb715322ef43d885a305de2f04689920b84b647b2900c09d0d121c443388065000644a28f6c077045e0a4405d4b03871e2c0c6ac51eba2820f0468783e1048e30e2581c38f02a62c0c2c251279a0e13c46844585817202b40a986330c1218046be8d810ac2191c54c8bbd176e0bbc2d18d130b0a2f02581c40f017202b42168d7719fe0274344868b0e221c4c33e86a90d961bec85283c1000a2c0c88bcd13048e08bc61f82350105429605380ad07ba0f7c1f08d67187e091c0278d1323d6025a1c7c38f235e0e6c209809d0d1a1c3c3788ffca02f33cc1238c30992710cc31a851502a618cc6ca8cd12406140c6494ffd87160e44198833921fa197c6c6438f8736104c1c78cfb1ffa354c57fc55115fd3ff605c8413085a356c6b6d11f226e339e2a285d70b790e3e2098433071e10c404e868d0e1e1bc434587130d521a2438886fd0ce202b41cd841302a618cc1c583910662001400483d900c6057c0ad83dd05de112490181990aa232d21c7c42d0736104c04e81b18d161a34389870f0d521bc41c5815782a6002419c815f05de438a0a9c1b1071e18cc0ab81b502a632fe27f850d1af5222e6a9854d84da06d485241b182a615348f8888b217206c2445c153036a0e3c2a691f11aa6105c12e81b10632) (ReplayFast.packedGroup 6 0x34640d7c429231d055e1af8157013a1a24345868d0e221c4c38786710da61aa436586c1035e0cfc6ac815303620874227863305de2a4c0af8007044608e486484f10ddb43cc68444f182a60bbc0af8001019618cc3b38a99036a414c87f806105921bb409e813b1ac50cfe0d78d59035e33fc0d7809d01aa13c4911833e8ddb18cc2d785a917e62a4a278c1af1a25105e11a8274867f01dc20b835e835f06c40ab809d0d1a1c3c360868b0e261b2c35486890e2219c41af80d502a60cfc0d784f105de33ec8e18d5289e31804304856102a618cc5498a990ed2057c0ae8a91000e033c0b785af044631bc5b282350472014c62683c58182024a0d7c60102ae18242b0835f02a618cc0d78cfb1a1e354c03b8551176244a45db81a70b4a08c411a910a835f054c06a81b102ae0cfc04e868f0e161c04346870f0de20f146848cf3035e2fe42788d06835f02e421281af067234021e2c15301aa06c40ab833f0c0218242b0809d0d1a1c3c36086890e221b4c1af81b5078a1bb403b913b014a1c242e2910b04f608d48e682310592069c0fa47098c0218242b081530c661c242a88ba10f511c260a980d503620cfc04e868b0e261bec34487110ce218cc5b28ff31b1a0ce41d28a808ddb18cc68f892d0aa22a441818bb6878b054c06a81b102ae0cfc30086090ac2027434587130df60d7c05680b9084e109420b8d1f18fa1544661433f8c0218242b086330c6a18dc68185e71b2215445d08bb282af06c40ab83c50dda222419f8cfb035a465a19fc09d0d161c4c36586a903620f141af81530c660bbc54c876902be0574003816f044608d411c82370e120274346870f0d821a2438886d320a60cfc1809172911306c4376809d0d1a1c3c36086890e221b4c0ab83c506be054c6818d5f035a414c19f82c90b76473490246ed8362055c1e2809d0d1a1c3c360910282af055c376835f02a618cc04e868b0e261aa4365888919f60bbc3b4815f02ba001c0b78223046a08e411b870998621c2466948898d1a1c3c3608429242643fa376c0d50362054c319860d0c0218d46af82ef05c20ca48e68a5482af0d7c0a986330dda10a48ab8d0f013a2224345839507321c4c68886a90df617547f981570b7e438c0528a8187820f7423446ed86be06c46818d191abe01dc1338417846608bc0d3823517810d7e06a835f04420d7c0d880d522b634ca1afc0d51a5a0354692835f013a1a3438786f10d161c4c37d81b11a66054c0da8633082e46a468586ed243631f220bcd391a662c1c2138bf886bf035404e868b0e261aa469680d5036234cc0a991571a1646ac57b815f02ba0e6406580cf01a605bc6948c5b18f205240298497023106c606a8a81081e104c20b8d8106be0f446498417082610446c09215081e054c3198d591aee01e41ed920719fa0d041778d67073a06c2649c413082e360420785bf04ce344c2dd81530c6635641778a95087a15bc5334bf385fe09ea5e0c09d0d1a1c3c3608153209e07d416491cc977318cc2e3864717812a065408d4297432fcc5d84aa9813a1a3438786f115512c1e30086090ac218cc6928cf51a7234dc581c6470aa22eda540c39b15012bde06a809d0d1a1c3c378868b0e261aa410e8153235645d2444c09d0d1a1c3c360868b0e261aa434487110da619c40a98cf31a1e480403285450002000c2dd815f03ea171417e827a8f63169454a47a98c662f045dc85af17651bb669284ef1a710e3e33887110dda0e2a0d8c57d14cd03560da8271071e097406a840f03621ea48ff91d30f5723bc6be47a98362103c12e84190f52241c3d98c7e8f53426c6c241b1881e104c208909b1aed03561c7825d036a03540d8831905920b6c04e868d0e1e1a7c5d041b181aa06c41c7825d235201741388153036a113c8ff8cbf1abe354c063890715ee02ea227c8891a26113c6ac8d7d09df18cc17786471531113e6c083c5885235ea06ac1b1071e09740da80d506320b241e287b11aa6453c27743c581aa0e3c0da825d06320b6c0d891a902a60f146a990c31a9e109c2158d19089e3612277c0d5071e06d412e831905b606c48d48153191a31dc4838c89089f027437b8b030d150f16300860b206d03560d8838f04ba46a40a981b50c6603548d6809d0d161a34389870f0df61bc427783c5192631f427f909b0f52419c19c86f720710f161c7825d036203548d6809d00ba054c0da8633089e0bbc54c87690c8e02ec0638d9081ab06c406a809d078a357c2138d60878b1a2c38986fb03620f141c791a902a61eac63e8427085625b437b8d84878b10bc2148d8e81ab06c41c7825d2352054c0da83c5013a1a2c38986fb01aa13be6878d5f1aa6241c37b8d5a81ab027434587130d5206c40a98633089e0bbc5498a99224a057c32386451ae6035c06a8d911fe648342c485f4878b18cc21684291b0a357c1e28d18836306c41c781b504ba2c1a0d8c1b1071e13bc8f88cbf1ab12bde57b8d5a997f46a40a981b50c66360484d8d1305de2a4c5dec5871aed13be0d8838f2352054c0da839b09de2ef404e868b0e261bec6498d0f1aa61bdc84d8d5a99271a3438786f10d161c4c37d86a9071e46a40a981b518fa426c1c587a9001247ba63ec1531b2a34746b486f71b112ef688a838e89df06c41c791a902a618cc5de809d0d161c4c37d84ef1a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c463a916f18ad16c63198075036a05b406d80cb0d2e06b40068033189e0b3482943d78c6601d40da816d01b61a5c62c87ab18ed09ae0ab80d5195647c40a980d51936035464b914704ce32640d6841901ea18cc04e91290d121a342a287110e1e16ec36986fd0d8217142ea827704f607d4656821f06020e6c22583bb1531055e21787b101aa10a42078cab195a43ac653415381aa03d40da863302ae054c64f91791aa601d40b6916b0052036c630814104d6161c6ad83db1ab2103c2128d5f07364122135c15304d6096c687415382ae06d4319863702a616c48d4825d0f661dc447f843300f20f5c1ed91430d9116c60a980d5036a18cc2d8876700f20f6c653802902d91d9e2d8815702a6035407a81b50c66151c03a869702da1ecc06580db04b61c245de86f51a291c266488d1f1a120b3483088ee8deb18cc03a81b502da036c065869701aa03d420e85870e1116c60ab815301aa06d431985b100f20f6c0158029066240c46588c9717de10841c986f50e061b148cc80d521fe32622d8c1530c6606d43b384ff02ae035407a860d0c02241c34b87b305d2096c28684b3095e45742d88a070736419c2c38d18940f203c4248303103516c60da915d0d2e035407a8c911a3e342466882cd0b61241e63f80d51962325c65588ff0aa20ce41228393192a1f0637a81a90e061b140fb476782ae054c06a81b50c661d9c03c83db00520cc41a09031194632c45f78399084244823b3c60102ae054c30589070ece1804304856101aa06d46568cb1192e32bc47f80c70c8e154403b825b0f8202ea483c15718fe054c55447b38c661eca47fc0d52299054e1078152911331dc66e8cb68ee3035407a81b5195a32c4483915482a703540a988ff017202b40ab81b50c662224653869702da009c06580db04661dc44838d7a91ff02e405680d501ea06d4319842712da10ac6568d8502da161c01382331a3122263008153017203540da860b11fe241c44448ff82ae02e405681b50c6623fc34b816d004e032c06d892d84661dc247fc40f017202b406a80f51962325c8aa8233034e35ba0a9c20f02a6103c05681b50c66151c34b816d0196036c67f8c8518ce0b340a090cc8ee3103c06a80f50ee20274346870f0d3e23bc2c38d0119120d7c63448ef992231bc1af8d088ee3103c384c05f19e631dc166809d219e44b22a3c0d5194d054e0ab8547041e02e40568633036a05b4013823301b6032c34b860d0c020ba43d8842b02a51bb62c38c7682a7103c06a80f502a61c2404e868d0e1e1a7c3768551192231bc1afc2cd2239054e30086090ac2103c05c80ad02a63634680835f191231a40d687708f631a5c8564771859a05048658a448e13347c2a88cf28a8f103c06a80f519621bec8d49155013a1a2434687110e1e1bf437885468df703546588c970aa2103c3b8415781aa06d431982610a9a055c64f8d5f00ea42140b6801b01b61c2406a9179193e18cc03a81b502da036c630814122d6103c2168d5b1ab20ce437d4157a35e153406a86010c1610bc3d8815711131d9c65647b1881e02b404e86890e2219c43d8415781aa10bc21686010c16055c65587678d2e12920abc767081e02cc0568261036a18cc0ab869702da009c444854502a52226306860105c608120abc0d5081e029c056826102ae054c1ee83df07c215146518c2b0b7a013c14680968ecf0354216840f015a06d431988891a021d9c6554889881e09846b647b380ea42140b6801b01b61c2638480ba8f6303540da8633194e1a5c0b68c8501b6319c3d5c0330f53050403047678d2e05b464480cb21311c2605f81888df70e6c37bc38f00c51ae684b86708a9b10a43d9426b81aa06d43198c9f1a1e01d4135435f81aa06d43198cab1a2a09ae874816c82af0e6c0a9809d0a8a1a242de87110b8a485a0a9d11f226d035606a81530442055c0a9840f04da451a0d8c31d14a9054e0d88d5903620d7c13580d502a618cc31a82ef065a1ae452a41b18a9a0d7c1358157081e06d4319841f0362483c6b041b182ae107c20c81b101aa054c17786f7245240f237bc21d0c6618dc6c4906304aa312c11c892a8a9b06c46bd81570362106420f8d852452363a1afc0d506be34b2278d1cd140d0d7e0ab81b101aa106420f8d2f245234da135c157081e06c413591d306be0f1421087aa889f0c7450343c5836a18cc9078d9486bf055c8e981b11b22363c21088ee867f439469c426b82ae06bc6878d13083e459467e8d1c835f481c8c3415781aa055c110815701aa15320abc35f036203540a981572352027434587130d521b2c0d7826b09e23564227863305de2a4c3b4815f02ba0cfc00380cf02de088c11a8239046e43245de83c489e309ac0d781b106be027434587130df61a24388867d02a618cc2788d5f1aa61bdc6ad807920c6109447f8c3889e309ac0d781b106be035404e868d0e1e1bc434587130d961aa40a9863305de2a4c54c876902be05740048007019e05bc1118235047208dc19f83c50b5e0e4a1e2cc6f189a33c402883c4867f18cc54c8a930c6a18dc2f387b11b2109ae53e8156835f06c41af8157013a1a2c38986cb0d5209ac19f84f1035e357a278c26b0362054c31982ef0ed2057c0ae8007019e05bc1118235047208dc8ac8c6d188e33ac8f88051014e024a19fc26b2352) (ReplayFast.packedGroup 6 0x2dc8d786010c12158463f80b5015218341e282e91aa60b2c10e8245048e08bc1198185046a069c1e884c919fe31d465a901719a60ce40698173007600341ed807e89930b348fe43d181aa0f4410c8c0c87a308641e843d78c6627e45168155115d0f4606a8c1d17fe30242a88173115d0b2e10c82ca878b18040a9860d0c6a064c170832b036a13c21dcc2e919120b344fc8a3f148a0bbc17f85a51a2a282c2a58a4085db0bbc45d42cb81aa303c17782ca82a7327406a824907ae054c03b825b04660074306860118fe0ee417482ed0b72151c31b8247081201dc12d822f046a08cc30086090ac2069c10e83c507a233e431b8409059a32346148c8507c229ec2a8830316d10f46123821d07a2190c80b84c91a050f4631983d11459190e2a88d7b187e13261f08a230b5e289a1e8ca3f077628821e2cc911b221a0c85f8d8101a61322176c3b9215906ce17681b2877318041eb8c7f02a601dc12d8233004e00741178235048e091430683d10b720f141dc45f99166229c17f88a88b73031c21380ba87a30f5c0a9807704b608cc1e886010c12158406a8633181a309460e8ff91606308a1ebc15300ee096c11980d50c02182c2dc842f07ae17e460343d782a616e4217807704b608cc06a86010c160f5c60b85f987a212922dcc07704b608cc00e91ed0b7d0f5e2a6815300ee096c11782350466091c122821d230e0ee41e883d70a8f489468043d7a1c2180430682e9048e153403b825b0466069c1178235048a0f5c0698547099a0a2427845479b1e35f46778c4b09930ce401d83e1010600341edd1d70d010f5e31b84090c6647646468c2907c229e45ad8303143d0ee606a83b9183d0f46013801d0c1a18041e2c2e1029604ea1dcc0d51842302c5ff803b07c20d7e89a808285d7229c18088b4859703546068c051216309214bc1a903e909ae17684cf0c860ee20abc64505d60f5a0a9cd0d02a6055c8a641f9850602ea0abc21901aa18243008c0d182e307c61282ef0b0e15845508c1c82a746bc217840f0a9a02740a985f902ae327421780d503f2092610c8c1683f30b242788d47036b13346a74157881e0274346870f0d8202b413081571242325a0abc40f013a1a3438786c1085e183430082e120a633ec6808d07099a13c20a9c68f0e161c042078d151932346468e8cb7099a140c27640d582a603540ab81b5078a42e20dac157049209aa0abc0d502ae054c0fc822081ab054c06a81b504d20c5431a826b065e092603a81b5210a05bc0a9903f04d201743d9915d014e103c845809d18a600cc83f40d582a606d431980d500ea05b401390e702ae054c1108249081e18cc06a8075036a05b4065908502de054c34b815704da170c18a831906360b2444483d1083241cc644424982a603548b3863300ea06d40b680cb210a05bc34b8153062a0c6418d82c922ba0274344868d0e221c3c358869f033e049c63840d582ae054c06a8c9b1956325c124841d1115092606a8153036a0274850868d11fe3264387826d0d820b2a0abc15301aa06d4306860104be0c644bb82e482a7054c06a9179193e18cc03a81b502da036c63081410cda19c4388869b019604a20a9c15302ae09241e2863300f203540da86010c160a5c1af8ca6852f18cc03c81b50c02182c264829701aa0f6a264c0d50d2e0f6e6588421013a1a2434686910e221c3c38186fd0de21c341ed86ab21f90f6e06a8cb10842326c31a8637084a10ac65685e7195e16e45dc43c5885a47c2124c63302ae01e406a81b504921324653424982ae18cc03c81b50c02182c124835f8d2e0a5e0b6802907b610ac252424983f203546588c9717de108412490fd0682328c1cc92008493035421286fb195907e606a81b5085a481c87e8029068240c46518ca7192e326401b839900ca19c438886890d7a027487f84130a8a448c6564157852e35dc0ab81f9235223fc3198075036a05b406d8697049231fc04e424981aa03d48d486ed0d121c4433882490b0e1eac62c42498d121c4433887ab18dd07e614b85470c6601d40da816d01b61a5c364815702a60a5c2a380750d2e18cc0da816d004e032c06d87670c1a180417486f503f2106c20e8411078a36420fcc1690c6601d40da816d01b6032c34b809d0d121a34388870f0ce21a7c477835f03f243bc63a87a918ad07e604e868d0e1e1b0434487110da619f411a80d501ea09dc82785a3239a44a40fc83bb000606a4166808318e60924614435f98f2316c1af8cf48deb18cc03a81b502da036c06586970dea1c2214bc157052e46a43d84907863a067a3d8c8ff0c6601d40da816d01b6032c34b8c7f01aa03d43d8809d0d1a1c3c34f86ed120e161c8b78c6e920f45bc62c46ed8dda32423d8cc8918d2050483d47719a5e342c2c38d38852f055c135863300ea06d40b680db0196009c30686010d2e0ba463f87670ee213fc257850d09664574503839b20ce364414b8d028ee31ec41354767817224b2135c0d51939055e0ab91f10c6606d4135854700ea132634b816d01b613222d8c2cd0259132667f8c850b62319a1ebc4c90be909ae0ab91f102ae09ac34b863300ea06d40b680db228e099c1eb86c99a02322463485b1859a050483743d7867210643198075036a05b406d80cb0d2e0274344868b0d1a1c44389870f0ce2198434f86c107ae)) (q (ReplayFast.packedGroup 6 0x161c17783d1152506ce0a9825d036610bc8d641b382a603540d9826f841a305a0d9c15301aa06cc135c20d183d06ce0a981b3041a13220dad0b5045106ce0a991a90a9a083406a8c0f05de0f120a9c153193906be0248ff482a734f40d781530c1a180431a832d04d602a405a81b31a0234bc6c68cc9063a0a146c4819305d232244b582cd13da284417785b30b4a34548fb8278836709ac05a80a90c6a054c19681af036a138c0c9826f045e0b2c65e82350c1a180417484f103660c744b583bd209d06ce306860105d213c42678cf51a721b0c0d98a0d1fd60bb44f88a01012216942d789fd0ad60f5a176c4f102aa0bfc2fc8091144d06ce27884cf036625aa137c60d0c020ba431a832d04de0cdc65a8cb719a231c416682ec866f13c418e896b077a1bb404e868f0e161b8419b8587216633ca19bcd091a3e0b34182426f8ee246ac8df426b8c6a054c19681af01aa18cc1358c1f1a5e3634664831d04de0a146c48337008602f4348840f0a910cde66486331886061416581730172233c46484ff0b6614048c0428581aa307c02c8cc91b1a18cc8e98647013a2b8c531868902aa1c4446786b1220a06140d1819f017a140c09e90091b0909be6978cc9063a035460f80591b1a18d4196863704de345432282ef00e6010c05e8a5d14c61a0c05d85a5084e179c52f426b8c6a054c19681af04d60cdc0da8285067e32f20d9c58313da06cc508433f81aa18cc18e833f181a010c05e86911a12182430086350c6e109c2f38d030ac20ee219fc31d0c660cfc20e8547008602f4348854980ee02e41178235209d151e20e809d0d1a1c3c37880d521f2307219fc31d01aa18cc6128043017a1a4403b80b912da08bc11a9046850b18cc0c282cb017213fc2808285196a33448fc809d0d1a1c3c37890f9198d0a1618e8285186205cc19f4285867e05cc626841d013a1a341428c3e867f18cc321433799ea0cfc69c809d0d1a1c3c37890fa859701dc31b909d045d09ae31a8153065a06bc30486010c6e09bc16581b507b601641358073017a02ec21385e70ac2151c17783370a9e1a2c38986a90d96161400381ad02be15246844585844608a411b8587042e33c22a3cd1f196e346418e83b98b8e4342135c153035e18d419682cb0c6e09540c2826b0d3e06d431a8153065a18cc1dc842709fe14042a34337866e35ea135c6331a3e32dc619831d02e6230c45a88cf04d623221edc0d5184a303c604858705de4542165c6330ee233d468591ab1a722ad45498a5d0602152438986bf227e34b20d7c2cb04ce01dc1178235043a054c1ed8d2f19920c740d7904e87b7054c1658267229218dc03b8267045e08cc0db8259034e007411a821d01aa06bc1ed842f017602f437d8c1087b718d419686330dea1bec05e80bb085214542c28d03196a0f6c68345858b0a1a3438786c10d121c4436981f70a8a16f42e2865f19c2333a37dc0d523b6302237ac0d50c6618d46088cb91a6e02f426680bb08521454699850315b62a3417f8ba685970b2c05b80b5228d1a7e65a916118610b2e0a982cb0d3d1b2602c90088d57105404e469f9a2a0bbc06a8c1f1a5e18cc31a832d19920c7432280bd00861a0c217869189fe152e02c854a8d0718cc52a8a6301aa307c02c8d8909ce152c52b46459a2a34bc31b920885970b2c2148633241e06d22a3c63704aa061432282ef035a348c2a38683185a08e44978223077a42d2341c68305de151c0c28637063a405452e88b5047225c41dd83bd184e011c52890b3081630a40a38ff48d070354604916117fd19163198d0b186632dc0b9831d0c87068c46488c30d6e0ef48be41b582a606d432245478c662954495831d047230b20d8c0d50c66303c6088c091ff20bbc0d842cb8a8e33cc177815319ea0b2c02c86330c6a0cb41dc8cb5017a010c18e8a55099a190c683465f899a191630686010c6a0b8419484f08a8f054c16580590c6618d419683b9017a010c2a38643885e13fc2a5c4b3095e01c22a3c0bd0a8e0bbc0d685850d161c4c35486cb044608d4897854b02de05740ac80d323b116162a791c51b1d153e208809c8a97010c05e80730c6e44bc04b91110756100a2a3c6350a2a18cc6858cb71a3a34641edc31d099a140c56d43b98c6a054c196860d0c0218dc204818507b6128417483b887b718dc12a86330c6a14542a382ef07b6133445c8a79151a2954495807d033630b22a3c6350a2a342c6198cb71a3a34641f0831d0a062b2a165c0d5181a30846078c1108220274347870b0dc20b2a277c16f02b10b2e17780d518120f1418e8305059a1284602415382a602a405a80a3016e0b2c65591f5229a32c41228247045e107464a8c2b046a00ec1af80d5180e0f741f183e1194632b41d3828d08d1132606a8c251ff2308c60484ef181e091c0c2858517fd0f468218548877318dc204818509920bbc1dc8547059a340c65a83d11861151e6388c8d07a230a2264cd19196e33cc6198c7707c205cc16688aa87b7312c6678d8f07a305cc1f088b6878b18d428a80d50c663fe46118c211812140c54643b98c6627ec4fa83bb13e10b2e16580d504910b2e3008153016e46bc3048561016a02a430682cb1a02363432f83b9016e46bc6c6865f0c0218242b0863303263624323854f176e0bbc0aa8d151206091c0c242cb82a6) (q (ReplayFast.packedGroup 6 0x197637287048c8b1b9437f46438dca1baa2fcc70b0d6d153e389854e8b131c4c37445858e261aea006c66b0019160e334800c8a9f1984006454d8cba00322a4c077203908ae03b822a8a8f014480c43d380f20f4a04dc0730135025e0398096858b187416243d580f20f521ecc07907b1081602e8204846701dc119422d80ee08b2117c077045d08c603b823089b718cc26d44dd8c66137226fc63309bd136631984d88277016c09d407180b201c204ac0730129024e0398092813301cc04c45438c32150a24cc61b09310b0e30e82c2858f1874163416780ea059a0b2c07502c905ae03a816a89c318cc270452180ba3f82278c0d5184513be06a8c20899f035460f44c981aa3072227c0d5182110d606a8c0c882f035460543db81aa30221ebc0d518090e1e06a8c02867f03545ff430781aa301a167c0d5182d027604e8f9084c729241124227883e3ef20d8c1ad019e05140b880330cda19c4388865d0d4e1af400682cf02b643fc829852108ea0bc431185f4828f166431f409d8362051c1138f87013a3bcc71a8ef51dda08e40d683da813b0c1c04e8f768347469c030409d80b60bbc0d68263089e08a409d86cd0d961b4405180b703261c3c38987030cea1a2c36a8685067e02741eb81a3070d0f5e1c38031047205cc032921904ee0e541ee84350b8a11a479643879cd2107c732433f9bbe13246d041a38472068a183cf51067e37ba113c2271f0d0b3e067817102b1089e7bb81470362089c7ad8efd04c706b4177838704521b34365870f0e261b0434586b30daa1b740a482ef027a3a2c18e81a519c2027413190ff060e0b3c2d584e90c91089e1138efd035a016c17782290d9a1b2c368870f0e261c0c360868b0daa1b74357838707ae036409d8193013a43fc20b831d1e5e107c79544178a8a02dc05a830704ea09ec2da82350b8a31442e0816f1fb613ac0ae4387835a0bbc11486cd0e1e1b0433a8665019e09bc0b88ddf006643fc0068065070e3caa1ebc1ad05de08a436587130daa1a2c366870f0d82016c745831d013a43fc670840f0a8a17142d58eb10b82029405a84170275089e02d8def1de63c34177831d07ae3a5406c813b0146064c7b784cf0e261aa43658229044e001c27744cf8d16027420f8f6a87af05140b883d7033d105e065801305de01cc114826f0d9605bc38980930daa105a0a3cf8703623d6c0a38f76899716741294147835a051c2658e351dda08e41edc2250d961c4c36a83da899706b472d8f17099308e40b981a2889f032c06c826f089e05cc0b88e22889f390c0ba8e8a83470bbc11486d10e061a14137800100fd051e77e81ad05de08a436586d10e261c0c34586b30d5e113c137815d0196033c02d8ea31e2e051c18e81a3027602740c984e51f59113e05e816f225e08d436587130daa3c5c1edc31d04e909be177826f02b10f5e35b86b30e161c4c36786a9099506c60d88f9087a30efc8c9819e83633d6c0d88f76878b167420141b19dfa06b417782290d9a1c3c36081b120a50efe16691a0877b034c1dcc6710e221a6c19e426b8d56105428186890e221ac437e81a504e61132113c0730452089c0d582350e0e3cca096c667025a13ac351826b06110cfe72682ef006208e411386d10e061a1403f81731e190cde17781ad05db08a4366870f0d82414a174c15f04df09bc11442cb89fe103c859427989fe120426f426fa3221ab2135c7030dc5098e18290530d821c3c36f41b19eb60b3476341578e221a9a0a9cd471a7a054c0d8824502a21834300869705c603d431a832909e20ef40ab91a90412348c65e831d218e413a0abc1530362091410b815682db08f401d807e82af18d419686970c1a1804174815702a203d427883bd077e0eec131816d016a028c1358cb5059a416486f426b8d2e09e48b4826b063a02748278689046a1c440b4912f0d6205bc1374279859609e418e8971209d09e661a8cd71a1608ec01d835e82db098c03a863302da032c06d8279196a32cc62982cd035200fc142c1f5001a461436242798c6601d40b680db210a05bc34b826b063a02748278689046a1c440b486b104df067c09f8c55046e3162135ccf518b6335c36181a920e20972131c69718e231e4639831d209e08d411b816918ed055e0a880f50d2e01d406a860d0c0218d460b8c11065a30240ab831d02d2098c11a82e9209e0ef422741578d2e03546088c0518120c740ab8c03019a04fc135818f1846106c83d426b81aa1a5c60291e32109055e06a8c0f182218cc31b916901b62ffc12a9031047224e449b818f127e249c2c4815718450976066813f024d06c606a81b1041a3052124c075031e16e2123c219048b035460a41b181aa06c412441b3a1ba354a0d8c1530d2e183430082e90432054407a869700ea03543198c0d183e301416681b1184a10742c38c0f02d20914123825b046608d46058bff004e00ec1af90310776063c5188647184506c606a82610a9a3084208809d0d1a1c3c36081b103f6069c0d68233181d06c61308ce682a7327469e863503660cb40a991a901aa06c460f8d2f19923454322831d05de010c05e8a6314ba1a0c8fd8d8d0b4a16bc52f856b14b506c60a981b30c6a0cb410891a901aa30440d891fb07b506ce0a980d504de054c06a826b0366054c10691a901aa18cc6128c0f083a) (ReplayFast.packedGroup 6 0x4b60ca80d505ad021604280031eb61a3c0ac8f9101ae13ac09681ad05de06d411486cd227a07ec1378423083e3f5a137cfd508423f6a0fdc5d903f5089e048818483f702dc7fd854503ed04b609e826f01b204ec164812d20d2103c11381ad05de08a436686cf227a460c0fd83050a8a065c18485d91ff509be0d686ab036a09bc0a18edd083e3b5a137c2ef035a3aec1b58f2e82b302140018f5b0d1e035c06381ad084e05640c986ab036a09bc0a1850d1dae108476f85d9075e11b20acc4a102b104b60d6812d1e410566355815905950b5e286842704f10b2e0d682ef1d76034c17484c70a1a0b2a06bc0d705ae06440ae42d781ae13ac06a81ad027a0bb40ae80d902763eb47d58d4505ae0b7424e84150c2a41448328fa30a2e46f4889839b0722154c1c58229067616b2176c4a102bb3c5c0acc1431d8d035e27581ad02ba035c091819305da3f147e3841520a2417c8de815885db06b40da82ed082a107c7e942ed9fb2104c7ea426f835a0bbc11486cd21a63aec06985b082bb04f406b80d902760b2419b8f90825b0bbc17640d7835a1aac17781b501ae15340698143059a0ba40968f2e81af06b435582ef04521b3c85b81b509c61a7c356819704de057406b84d08d5b3cb42098f2a8d573c840a18ece8d3f06b417781b504521b3c8c18305059a3b6c2098ed689d73a8c0a28f16861306b417781b504521b34367913d216e460c0fd815d061213ac2da8fda8c4714b430a454d9db6105476e43bf84be0a621b5c0d3059a04b417441b585de06d2112c2cd20e20efa001c0031eed055e15482c080073d6c042868f00063bf40ab822485e31054884422585f609c472d8f17063e0daa0abc2f10ce206b488c8225046a19dc2fc90a720a60b2478b854d02ae3a8a2a6c0bf0096024c0b786ac88eb016c0c880ba85e3478410a8f4080073bf43478f5b010a000c05f82f11f2110de018839d07ca018c8d1808085e306b417782f104510f0e0c9813a800702147ad868f035a000c178822905de398401880610ce219cc33b91090cc617e42078f2102e602040d083dd0a0210dc7e285e308d50bc636683c3220e44f4820806100d243fc01883891cc9000e0428f5b0d1e000c7c84159a0a643fc114862305e20b4a0abc1ad019e00cc0b880610ce219dc0ab854d0bf2056c0d0847502b1000e0d682ef000608a40b786cd07864624883913d2082478403490ff07123d2a347c0850d1708646ff45e5a18a42322efc5e50bbe18fa342c5190a69198601880608b7302e423341598d164422001c1590ce20184000800304dd0566177815722320564003822882b30bbc0ac45ab84be06542dc41a5832a069221ec11902420374160443986660e2a042cf87010a3dda1dec34307010dae018817303450d1621786b684d70b7416b8614834b09b4803409d8cc21a02042cefd034a04f47ad81ad013a08e411291bd0d0a3c5c0b986d120a20d14042803d1bfe3e6c0d78fab08721a5a0d2cefd1eb606b404e8239044a46f434286cf0bf23c5c0b986d1034241441a28085007a140420783dd086e3e6c6ff8fab018a0e9c233409d9dfa396c78b8f5b013a0dac6ff81a5027a05140a18ea31d8e064406c813b094206c61648fad20a61a3c7d141a583620ef4763819104d602940d2426b8322012c0d6826b1f5610f4049809702de0ff47cd80370346018418d867122121aac1368faf08423e8a21ec1ad046a089413186970b6e1b341e1831b227a410482985ab05921a7a135c04b087a08d404b83dd04d612847d646bda21a06821dec3bd014a028c0d2c0c11f56069436e43bd824606c402586df0d8208d404b83fd077a1af47cd46df9f560ef436ec06907363e8a0d8c1b11d450dae05e804306d604f4346c3b500e10dae3468f5b1e2e02f40a6836a868b00c41a246d587ca0202368c17304720d12365c129201e160a2f0c5e10bb618fa362c29f05e51b0e127863e8d8303040d682250d2e1b341e185c5220e434c820806100d2103c0008037072a11a41fe833d1da51af601b8060834b19c433b867922121aac2fc86d906360692348c02b06fd1a2615282f4887b089434b86cd0786441c820843d00d1112e884908c86d7010c03881ad0766010c038839500b21a4411a8237012605bc1b586bd08950dae049809700e60dac201863b065e1a221b5c36106d60db4360811d004e07ba360c0ff03a600b235ecf4d08263d2a348c225078641047d584131f451a367ad81ad013a1a4434681ad044a42ac36646bb82de047a35bc26d0b81112e8289109237a1ac437e8225033e08d411b8273012e3d341ee844a8d5f04a48e0815a8d5b067c18d83108d5706b485381f505920c3a347d05f0d1d1aa601b839d00c91a9e80581ee8d47441c336469f8d063eba34dc1910d33036409d4697a09a0892348c31b04c608d40c1914a8d1b08dc346468f883e4142346c2171e8109ee2a08380834b069421f827a87730ee4030468b89ca13421a2c07f231608921a1c34506861852344c24f0d121fc4139882e8d13013412780970b2a2202341c26d062d19d601d823d21b519ae1aa844307cd089e1138fc685cf18b417042df85be181c173409d813a3dda334d10f071902767ad809d059206b482986bf078608a47c882ef1df9199622283e68cc31c3c34c454d8e22153232fc7110df1)))) (q (q (ReplayFast.packedGroup 6 0x1e7e02180bd00e11e6e05380a50b85057e266815e8f33120c1a486148f2f0f2c16b46af81a605c409f86ae8f2b02442ce84088f0f1e1c3ca87d901e223623cac0ed01e621623c3c7ff113603bc4d6478388f21dfe31686148edb0d5c3b2c51b0a611d861aa853089a313442f7858a8ebf354c13685bc8eab06140c1804b012d1d1628c85308df31be415c4743855a040c16244d189ce13423a0c5a30a3e162a39fc59d0122095239ec30106411cee19482710b951cde7d08e0507323ea239acde91eae0e647ac47318e62000a399c07300ee166c0f482568e6301cc03b828903ba0942397c1dd058d1cb630982c08007000c3b78003096215ec3a1876d0ed602b404f857f0eca11b4223807300ee39747bc823904763e2410a8f428007000c258800313e21cbc05680ab015201dc3a4873f0e5a1ebc3e383190f9216fc52f87c28e5b1e6c03e872d043e1f0a396c07300ee393a001c0030e921cbc3e187c90e2f0a94181890a880f08f472740038956280425a875500061e7c3c387a70f320bbe23983530919000e25a800305de12ac01280110eaa0df4056809f08ce2804203871714f629e43cb471794f21e0a203c77f0f2a110428242ef8956000c32980ad013e0bbc39b84b5080e11b42f1832e880f1414398807900e60094008844708821cf439985710b2a0e0420342ef8ebe1cbc3bc80ab0152008400884b902320c64177400394021de451887170f5a1d7c03c807500ee000c0108011099a12ac25c811914221cb439d87148e2f1cd425587410e5a055425c87168e8312e410f8021002204643b0873709ce1d0239ac02100221d1425584b902321cd2518c6530c2e28c40398075030e18fc54c8a8c9543110c2e44a99815602a42ee8a9386320ca2546c6531462185c31f80ad013e01e4039857f0aea167c2368755092e1012540c07900ea137253ec4470b91298e2ea846c8ebf02ac01187598ada08123abc4450a091d5603c80730eaa0ebc1d484048eab02b404f807900e6009400887550702101420585db08d91d56056809f00f201cc2cc857114191cbe3af8a630e5e28043ab472f89561d643978a790ea929ee22083531f3929e60398075030e03a44b547598eb20084008807502de055425584b90eaa1c6408c819901de39c2531c4b10ebd297e181877094bb0d642984a3f8ad60812497c5930c7d1d1e7418e7702e6387238bc72d0e2e01d43a381991dc91ebe2ca8a3e85df1d8449782ef0f5d295e07682b894a30a7415c473b80ee01d439d821f1d6e39d409f8ee28f5f01cc03a87af125d292611d82371ca5290672482391e7128fe03c807308ba102239ac7350f5a087c3b0c0770ec228fc0b981751d0128fe3b0807300ee386c0b88e38946302ac05480790632054a4bbc07900ea25da516c47301e2123a513c1c3228925de23d84de8f5f289c1668e6b1d6a05dc71247798ef227c44bb8021015204ec3d78a2c8ab3156430a47af89721cfc15282f502aa1ebc03c8075090213843e484e3204528b601080a9027612e43af4a2780e601d47708e7302ee38a23bcc977004202a409d84b90ebe0c0c3e4476180e601dc03a8e2b1dc605dc73a47518ef21d8417f87509447148c30a4a21843e163250fc51b0a6524be0398075125b24bc4968e8502ea38f23bcc2fd06061de2497c92f1dcd284603980751dca38b40bb8e76941b11b42044a0789ce134a500c07900ea27ee24084de93eb187431f49f180e601d40c249ed80e601d40c34977804202a409d84b90edd25c60bb81711c6d25b613885cc92d711cc24749398866173a497ce7902ee38ba496c17102e6387a3b4c4e70ed124ae0278096924316bc81a490b843e0bca0e0c1bf038218521e3c41906720e4c37783c69207107487c48ff8d5630ba477c41b221123260d481ca9177042416348b7808e01c245ac5a9169122be28d8534915709cc18f48a78b0e0212445c03107c20202444c051023922068bf8680905f468c03f47f181ca0c4a3d9c0550059088e0d5823b04451ec6294862b0c290c3e0c68265061d1eae25384af06f91ea605f80968ee3087c2d28f808ecf097c18c47138a3214ca388c289065d1c3e08282c28e1b0774160470b8ca618fa090c0db02c9046e090801302351c262d2864a8e0f030423547058c6618fa1c2c6510c7d0dee1bd801707091c0e06080968e03013c1fb834106f91bfe14e82b68df718442a146f98be214c237ac47b09311bc60f482c48ddb02440c446eb86e61262374c62d09491b9631682e28dc7079416346e18caa18fa169c29d06020b4a36fc3730a851b76316813505c51b462d2858e8d9f195c366c295065d051e30c81468d83067428546b98222126235bc5270a4a00b2356c47b09b11aae24084da8d3f17dc31f469782260b12347c0f302f5175e30c863e8b63186c31f45ad836e08b22a9c28906510fa622283e88a9b146c2c844eb84ca458a1b5c41d22110cde027809486132ae487b8c2e860b1ae403242eda18a19f2174c17700fd0b76021809485af13ec165c48109b109be0c580e102c908a62ce840a83f7029c05285be836b175c14c41b181ca05920d6c31d03450576166812682b3120427984d8825b00f41f2808281af059484180e709b1021611b81ab0d2d000e7bb8efd0d1e3d6c001813d09d6035c042812d02ba03640c881b10275) (ReplayFast.packedGroup 6 0x4ae02c835b072a073c20f8ab51c0204ac7a18a01174d2ad61ad81cf072a003c02c84e300b6006c1cd8dab025637642818ae309662ad408e4ae380b209145d985d70c7e18c43db41cf86b63a847d28f150a0601646fe8a79039e3c5255ac2c11533184c508c6070949226e884907b0ce241d23e2c1c7057903de05980a107f603dc23447b5806a08f444092188eb702841ca80b308d2007c007875a8d77003c38186678b2e18fa2ebc01f001e186c30c838086b7199c02c85d706b61434701435b8bae0164701835b0cce175c35d839500b2143c44d83970f6a12fc1228c130f8a37ea3dac059003e003c12287b51bf5226e2eb80591c011aee2eb80591bf9175e33386bb0bad176e05980a10bb60fc423446bb87320e741a6849b0a1a3e9a2ebc0d50cce0e5400f800f113614342878a99097e28441c08bb30bad073e00f800f072a0e04297805d00360e6c7ac812b1e7e00d40d491e10ce619dc2c285f9039e068415a86ba9533199c1ad889b0a1e143406a8395003e003c3da8a11977a3e72481cf1907363c523dac49707020df42cc87b491373e9c1ca839b1f62144c2538f9f01aa007c0078381028e0df238ec57308d90d6e1ad8ea08ccf1c7409287b6870f11e424c435b86b60e641ca889b11b2199c02c838715c523661cd8ea491370e541ad83990736199c02c8387094e226c7598eaf0a261f1244dc4a70cce01641c3850d1d5a2ecc287863e86b70d6c258812486b71c7402c8db300b230041c383950f6e129c286850f1b620d6c3e2cbb30c7d1c76280871c8f7308f41af47b58036003c4fa811c8e3b00742824667803e003c30d86190702318a278cec302863c4a24dcfa504f70e647ce412b803e003c13d401d872a13c4092805d00b6016400f801b001e00743338d411bfa3d647628fa7177a1c747508497098a0e0409e849f093614bc29d85410c2a3cfc01a91e1035219c433990c50b0a04ac0e782c9056a0aca38ec05900b603a40a7866700b237f402d8ec502821c723d0cf7504723e123cec0311102020204ec17701391d8e3b18eeb02ea39023b1c17702e238ca3adc57306fd0ee601980cd07711c7609287268dd711e437546af89ae13fa341c59d01221032333c4470cce04943e24667888210ec1cd86830cae174c1ca87630cce1d6c38e86ae8eb7131c02e80591be6135c1e08dee8e3b12043ad84d70e391d6e05880af00b6016470c84a50aa218b43148317156a1d6a38ec4c7024a007c007871d095a0e042b1879d0aa21efa3cec0591c2e0f0619c8beb07811c76263812500b21c746f08ddf0672240c37783c08e3b1c9c0ce87768d5f0e5c1cd879c8ccf0e5421d839b072e1a0c32b85d30ec6131c02e805b00b21abc6f58dbf0cce3742357c4c700b6016438e84970d5e36dc6d18db5019e05c482246af8d5e01643338dc71b4a03343bec13f20f5199e05880af00b2034c859907d2082199c85182c902b60c5c0cc8dda8d5f017402d80591b76372c6d486af1bad1d8e05980af00ba016400f84ff1be6386434991b1185e240c70a4683872e0e6c02c86831bf51d2e19c83c08e4311cc246471d803e003c38e4683803e003c1ca86830e3b15cc1c04683872a03dc30d863f09e302cc05780590c6613fc27841f383e6369c6cb81731b4907ce0f98d9b02ea371a0f9c17702e2366207bc01f001e165429f837e813b020404e80f6824b236409284ab072a016400f800f03e637f444d8bbc83e70e5402c801f001e0e6c1cb81f289832ef46fe4125824a15fc38e41258036003c09e835101d20494508811d09821d8c34a874a824b15fc0578125027a236402e805b15321d4c78a8f0b1d72104c1668f110d062bfc78e471d89721c72092c8d9024a12e42bf857b0e421c720f9c89b1bf5049632988d90c2e017402d80590036003c09e812514220b7c81d84ab023a12d40f9863f17660d6c3be879d072e37f23cec0591bf51df61ce81411d850d6e1ad839b073a3aaa1adc0591b5e0e5c6d6435180b601645b441f3803604f4007811d00b601643be874b01e22d946d541258956016400f800f177215d45e0857f070204943c2879d06b61ed2092c57f003e003c46c85750702016c02c856d0f421d4c3be87890f1615ec0f9878f087e36f46fd812506a11e86223857b00b21e843dc835b86ae37ea1a8c35b06a2423a5e0c8d90aea016c00f800f096a0e045de87850af61e3c21f8bc1006e46925f7c125211d2f0676181430a0d2ef61cd839d1f312ee65db805d00b63afc0a18f0a976f017402c8de89767007c007853f07012ec62cd863e8e4b03c424947218e42111c3924ba7a1764782508c62714212c1e8f3827695ef187c2d4864891b3236425a8b0715ed2da65b28b691b56016c02c8ba1827e36f25b4c05b16ca01646ec4b6596ca050c0a28e6c96cb3a0c0a08eb896b7370c09f8db0960f02cc05784ff0c66185c05980a115962802581c1431e352bde02c84f1096a185c7d88ae3814202cc565c5e108d92ad602d80591b8a0b3470648d989722362554c30120452a663c2871d033a1dd2546c0cd20f529ee0a181451cdd29e602d80591d8a37f40a18f149463166c0f486fb8df60b02508c05d00b60aa41724a0180b601644d6cec91c02050c78c48d98a0a1c8244dc57507011eb605980a114c5115e33b86f30736115a3d3c1a903ed)) (q (ReplayFast.packedGroup 6 0xd5c5874ca580aa0e02651c5af0c3e192222cc4590d0505f603e817c901303bc4044c9f936a2e544ab8c991711327631582e48cdb0a543364c9b8af6278a64cc1c7143d325e0e386fe88e311c42474a238c52288a64ac51f0b5e162a121c07d04851d4e00e87529927070c13882529923146c52e4c8d81820252644c3490a593216212842d0bcd31fe21283d498fb11042854c7983c2094a63bc45d185131d6212846c90df066c0cb886e98e730bc212840c98e306642854c6f8332141a415c82b118931b60e185368d730dd435c4c698c361c12633c01d0f251dd600e877498c302dc09d4c5b86260612623c0b5016e311a62cc0e90d29315e0a8897298ab00a400b811c88b7116c05d4c53890600b2627c28d04b1313631083010c95312e0798694988f08cc0158c2e98870bec3254c3f8f3230ba601c28918052e4e5c985a917152cf62d285af167930e62d285af171930d607980f10fc530ce2d285af13b530c62428614985b121409b86e898572f442738bba870b185c1c24c298caa1452503c473140d1c2e30b870a984f168c5c84c2585fe2a92611c28904b1308639c8b42983f03cc5284c1d86ee306e0f58542982f3aa43238ea6982b17c415c4c11921203cc5cc4c0f8b5240d2606c0f30571302e07880f30fad302607982bc980f0d5c4574c05a28a2aca601c1e104b120ae0cc882a980303cc2494791803a1e425ffc4470a152fe606d811e9783066c58245f3891e17cc15c4ae38336142a524c61f15c529065248a40974f0d543a248c980762e9a268c5a509a11e0e30d87828bb700d446442e980720ba22d3c18f0bb5132601c8bc081a718cc0b58029210602dc617818d02a5007e058801b015e40c402d805907ae0c1c06984c9003e18cc0598c2f099e10640a985a706312fce082902697d701340f74b6995720f5423d834109312d060e3824295ff129430982e4959710bc500c19509fd20be028811e8f5b0d64457475b8e722d042d18b468e7316a42d28b3a8e6f2e3c1ac8b668ccf00c433346c982960ec43cf42dd817a0b7235dc47b09b51abe0c781208d4b18541a186938a5600b2336c6570bcd152606286c8837b06f42a44667905e018232ec1c10465176e21586ae8baf195433345bd83220c5a2ddc5bb017216f2276c04f012504b61998413025a424434043ad80920eb4038443b853a17d220ec55103ed01fe0bb807e8773186c30b84c4825717f42fb84a481431434565401d825603a41a883b900b20284700801d082604ac02d8a8d1b79028602c83b900ba37a400e80a11bf60ccc20e86a5201e10ec2868b691c0510ee02c801d072a1eb439b842123d1107602c83b90256016c8e38dbc81431d6c1ee812b00b20ee41ca8245182602846ce803900b636f40668dd9178203de83c8680814303dc05980a107fa119c3708468877304ac019806107721074095805b0ce2431400e839b238e3b2220ec12b00b60e542eb86730cc600cc05980a101ee280423383dd07fa107475c8bc11c4d10760958671218a471a1dcc671218a00741cc812b00b63b0c066833d1e2501fe11e807e813b09cc191401d9e2a027420e843b0256051402d801d07723b6200ec43b0256051401985db0a02007220ec09d025602bc00d816f02e210740b28f04883b006c0b780af025610ec1ce816502e205bc0a280a1001e1d8c780809507ee3c0c20890bb0cd9027621d812b028a00cc1ca80b3014213b4233846d07ba107432e80e9072a016c30c85d71906359461e8189019a05dc04e83570e71107605980a1072a11b4233814500b60fcc32e8c831aea17546bf841d1135197602c869289db10ec0958145006613b48bf86b489db140421d812b028a068409584ed02ee3962276c17102de02bc050801b001e02541f984ed02b2059a276c05909920e5465286ba88770164095839500b637040668ddd027e04a486986b5087613b4708850100b2016c6e0813f183613240d081770d76367a276c50100b2016c6e080cd027e04a486986b50d4a197460d84c9015e028400d800f034205bc0bb81711b3e374c04a809302ce1674263863f0a1e384c20a84ec8877016402d8dc102563774066813f0252434c35a839515fe384400e81a102de10ea00ec503003910ee02c805b1b82033409f812921a61ad4057801b20f610ec0d0816502e2374a57fc0b301422bfc2364bc182ee020257fc05918361a4e26485e08937183c24c435b870e1312095caff093604ac1ad80591bfa37ec20f8397066638043498b6980b237f420f80b3016246c41c985450aa22da470246bb8a2618fc31d80b301420ffc35d8468976f0e5c6e14b698baa170257fcbb709372bfc06a849b17822da42898d410c7d2da65e0839516d200dc57f835b14f21eb40308fa90ce2108c8844bc196d20e7457f8fa48cff0b3433f4bb98286176e35e806089372da401b839d15fe04ac1ad83950936176c7d18a79083642f25d9c4a702312e9e11e808296d32bfc0958f9895ff04ac02d839909e20d6c095839915fe107c44d4aff80b63b0a226c66f08992b8e2d48554956b016c307860309491c762d483012069073e09e889a82570e542eb80b30142007c007812b01ee073c1c0871d1403016412288d98a2618fa0e7c35b092e3a8420f8e8300b639b402c8dab0286226a095c0590256125c6d588d91d41) (q (ReplayFast.packedGroup 6 0x186c7fb4f85871244227bbc027022d3dd60e0822c9ee315047814f6f81a60c1a1c6c33908320e327b5c03100c53d4605180b708d13d3603e87f49e97059479cc0131e713d060c781649e7300a41bf4f35805600a415983428d0f08dc82746438c861a1a479c57f0f3d231e47987db033a231a799c04502393cbe1a08d249e5718ec1294f218f3e086a786c59704a53c1608682c6960f2c1c0324f0380aa07ba780ce1f005a03ec1614edd8226409a384c70905f63b7277ec1e502ad1cee17d873a9deb10548274edf8a363b7c2994ef3851e195c1964eed8c6627d2775c0551ca51c1e1f987068b070cd40208582955710645554ee7819e056a12ec4c905da0972765c3b1018a143470a43d3818210941f98095002e0f4a581cecb1606380a20ec421035210723dbc29f05e91e163c287b69dc7184430182e49dc337a42a88dfc8f0b007425a87849dbf35a40e1821d04a53b7613883289db7166c24d85429daf194c195407f807201fa60ec13f238d1bde04882288dbf196428a46698b3a307222bc5990dbd06d613081b4883b1544334841c867b0e7401b80628003050c22b839b201e0cf400480010ded3b560a48e649da7014c80d81189da30114038448f88e603bc247427f84b2095c13f82329d9f02d405b85be9d8f01cc03c840a9d8704dc1724ebb883613343a54c319c2e30c275bc0bd012d3ad617f897e85c7184430182e29d67428c3394eb188e61242405c2ff10153abe0ca83149d5b136426f82d7031e02ea709c3791c253aae0c4818501b62222753c053023929365268b089d47120c1a54e958cce37e26a3c62d1a8d0a0612b8259050208ca745c21f12e539ce0c4818501fe39ca11fc21f047d2e8627986aa96cb2d946ec8ba11b553a16878844e9d030dcc20642f7843a054417b4e79846e0c7a73bc36908fa126273ac2370d8939ce03a802c880f3dc42038f349ca701e4729491d86020bfc48e4e7185fe0bd2737c4e30d55370e0b18dc28eff12043bf4e6d8c7e46740c2427984f213726adc0a31ab539ae7c18e55047a3cea36ac03d0da939a60db82309ccb062c070813a9cc306341894e43803e06140c480751c86036c81f805302a6394e1a0802c9c9f0f6429283410a85393632b828f04a60cb4724c2650465389e71389189c8700ac0138633062641dc05b8e41a1fa054a6acc6191c6e18646188d589c7b09b42e14e259c4a25ea169c62105a5293655d82fd149938e617f83209c6f0aa43bf490392063762719c48902c638cc71acd2509bd38ce26c84db07aa058c8064e2f82c2136a642cc851571374e3158e170c29283e6e98a0e93df0bfc4f74e2b8942053a714c0a501460c52713c983043e278a712cbfb043e2aea618c62d1861388e07f802c9c3f0aac156802c9c270da47094e17855e385a70dc4d9062504be097814f02660c4a70cc4a3093a1852097c12f029d385e158802c9c2b109c2334e138226384a507ca610606283a709c743058a0aac0164e11956616bc5564df388820fb26f7c113058d37863168485056218526efc64f206a2ed42738bcc9bbb0414163482385fa208a529cdf91d3a05147884a0594a60c0c5024dd386020bfc4ff43c7899a0f1a6e8c1390dd10bce17f82f296df2d2c2208b6e81bb037406f86149b8b0bfc6074dc38912136a4d2c9a50882266a6dfc215058136c60108db09b770fc431f4db79daa36fc1cd8ed09b6b07f41724db39b3e0b026d4c3591b5136c6008811d13d936be4bc81c713cd36b610582e49b530d5c589445f8b463632229c45f08a602ea6d3c51f0b1931866a78c609b4b195c143832e9b4718a430a86938a521a4a6d0c365093135fe0e382bd056e03a42f88d7f0931367e0e981e30059366e316902c9b3316542064d97890614a465a4d9589061ec26c8c621199d363e8c684489b1b287c2e582371ad12c461ac835716212e8e2bd8ba29b1312ac4d8473d833a1cf26c2c4450a152dd607885f2962f2dd42d28a7d0afe2c5a6c0c57f15790c8e13983229aff0d3429a4d7d8b4a35a26bdc759043535de1fc81849ae7071c6b7c2b70be214ca6b6c4470a0935a628d858c88b70054013811c88a3114422d4d6781e229426b1c59f0c7d35860c181851abf012c08e4d5b816e119a6acc4831fdd354e0ce87e89a9f10ac55c4d4789061852177c2ef16d5350e0ce85069a73013c0c34d3788821b02699c0f1057134be07882bc9a5b09cc2d285ca9a5318ec1974ce599ca0ae2692c42b07a9348e2228cea9a3b0f842e64323833a0c8a68cc15119c9135623984d49a2b0d9c2a14d13842a0c9a688c5730cb528360398079013e02b450641d58a4e07542a14d0f888a111c4c94d0b8a3e168c2c64d0989ce341e2d286210c91340e22183ec98c32ae463084a498e731cc2054d01869600b267fc75716d533f61a083d499f711142e44cf589ce1412679c107031133c61dd8c9499df16ec7d94ceb8b4a1722673c3b70e8117a62d2858b0bd2192a672c0e9030533862d485ca99bb11142e74cd78b52335613985ca99a70d041ec4cd182761292667c4e70c9925760e3895c9993071c6594a3592ca325c51a4cc78c5614ac30a4cc394a228d265fc04b017e024a65cc375081932ce15d8cb30a6932de029837e996b18a430a4cb3869a03a424c4cb1895a21ea657c055195b014424c4ca786b2) (ReplayFast.packedGroup 6 0x15fc4cc856913b214646c48530993715d44e8857f13322b8e1ab89e5891a17bc298489f8af6278444f89bd131a43bc4e48ae3088e15fc4cc49bd93c615fc25c88030ca6185c87c8c9b21de27244cc84ab136243ec6c489d10b3218fc31989e5137a139c87550fba1de272464d89e1088e0e842858145092543e687d84e321f143ee4f289a321de272464d89e1088a43ec67a89bca1f7268c4f190ef1392326c4f082cb076e12d4255899913620d4c332492f8c3224ba6c4c3571b1115e62bc8998a1f3326c875c9e121f243ac4ec50f995ee279287bc59d0b61134e239896b1a32134a87ac52308ad43ce0cb8e38a1e3080c16f50ef8962278a875c56d13c52ec630c8bb0a1d3165c7fb50e782a22e82872c4b90a16067440150e38b360a2463c504580aa41140f750e186f60e040278408a07b40f45f885af17ed40f62d285a917d93c765fa8bfd0b462fea766d03d1bf11afe78e8ecd028638122a7c599079a0d9c2054005835208f401d86bf000a198c2c2854f02da03ac0e542db83220b6c34c4e2f89fa38ba86fc65913e943762d485c8a1a3125c855503b80a640ea867cf0b1d7e050c6f450cd8436432e1348204a193146452e4d598552356285fc3031261190e01e835d0c86020285ac5af1b4d10be1d5837a839b10bc0ca8185217e42d40e680751b492d4e21785be96232c4458f835516a5431e149832ea1870ebc2324d018222125c68050b5a16a430c2b78790a18715b485a50bf84da3aba85ac42f1c7900062098000a167237429685eb002a045a856c16502d6063c26c50ab80a631541c049af80f608e42034801802a009c08c43bd80a60ef23edc7db135e03bc0798800935f216c07689ae958f0bf41818ac6948b2914209838ea14b0614025818298a7087c68540df81be314a634c59718d13cb635b81e920d532360258c8c9e0f3cb41f18e449ccf3cb478381731ccd42860258094a13b2d9c5b8871d1449426e0158230a1330534826493f8b2e24fa84ac5950dc1313e2cb81df189d424670f82c486eb0dd424c508f82ae0144813508d8552042416246dd85521b72845c2a91b3542160ee8156a107167412c48dd8052005c08b48a191ba03bc07888a091bb237407689b29353420c46b80ed1351420e07780f1113141fe4bc8965088a253283dc90901da279a83cc63b065141de7648ea50282380283ac18f062541ce32c832a9683031c80042bb853e071c745821f168205d415d50718b461722837d167062941ae2cd8542a0d3195c4fa5067869a0edc37b4c6d869a31b2830c34d038622ba829c1e7022a0b1280fc403081620660608092902f0fdc669480b9016205c18083031031176613085d9053130961f98703002e31fa557c04f1ca52a9e1fb892a94b3174c80f4a4587360192343c0c70d0d28f68898aaa8d0f09848a9431d863a1a1a505c397087107d60fa906b00d11ece1a187b2800f001c0fa47c18aba15443e04a09846e09da4fcc14b035d16de11b85b68abb15441998421072515662ae855893ef021c0c4493f8b2a1d523a3c2c1204e014408c42a38b2e0a34151400b80161d1a499cc2515e5249e5058aaf05fa291248fca3d15ea0bf4553491d923a28241818a58923b0c0417f89f6906b282c18082ff13f1208e411891f124e0c0c49f4823923a249417e8932902f202c41188349017202c40b4a4d941e2932647cad7119a03cc4c84c359012218a46dce170dc913c62788dfa914b1cdc5ed4383809e186430d8382823f014c08f438386820e0a011c02304ad08960d48224901b41ec88f8c8e8fb71f6c46d80f11139202e405880c901330d440488a4a09f13fc13c80baa09b031476849ef860227ba545ca2b15160bf456c5049833a38e2823c015208b00ac1c05043833605e265ac479196940fe08989eca06f16641b98ec69807166c60140238022008c81f4977815602a418c9036803325dc00c8073004a00840088023023239cc08e503f851a07ba13cc633015a02a403c807504f140f678881431d8138860a08e9c8f431e8472c47638ec6388281dc497070140e620c8392a06f01cc03b80030512154c31d8254a05b00ac01482b2a03b07746ee501b8b2e0e1224dc3730936115a80cc029090e3d0626f8f4109b1041e08386eca02f0f2c27a84d89837166c1bc8c1aa02b095c05f8094a01b149c0ec84568547077412940eb854603ac15c50098c3217ec2fb86170b02083c2b0500790ea11144294ffda34648627f0cfe113693fe61cd8ce29feb186430b82030b013fae2b085808db7104c36d4fe186b2269a093c0cd024d3f6e1f980c1084a11a27ecc1c70e251b9e84b86e687070fdc1c14fd787fa0cda7eac20504353f4e47b80f317053f1e40381c710f53f1646f80f111453ebe43f80f113b93ba631083030c953ade1388ede9cfb037401646af89be1abc26c4691802a1a42716c04b013530c6618802c85430a8415c4afd863a19d252dc0431d6d14760268702869f39041a08152839b10bc7d6400b94b63ebc7164005847a002c00286bf0cc6161446481cd0a3a0d3c2984a6781b6037c26d4a5b82ee38b2505cafd14b60c0c5054a65843e29941dd8a669c7f099c1194e319c6205d40b88e3e9c6338c40bb8ee89c4339f47104fbd84320cba73ece8902e639f2716ce3b02e238b27d7c1751dc93eb613685be9f0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4040164e2b861a02ea6c8c1e321192ee62418da2958f02341bf4a758606364250dc1890bae425428e8a5b1c5630a2239c47314322d345398a75164e1a26181902309c6286c3444a7594e60c0c31084a7199e2cba50dc1510d7511ce2398b4d143229cc181862122be280e0a88e6f0c9917d62d2841c88e72d345908b37143229cc5938621054a11cc2fa851b168927be4f78a1b1405293e01a8bb8943727bc5638a4e93df29d417e89ef143534968388d249fdf07041184fe3833605f27b4d14514e53cd623c8da2851709f414580ba9e5b3cb479a83e107be395a79acf9b07ca396a796ce5d1f560f8c7ce4f099cc20cb22bcc5790d053c0679a837e9dd7030c0384ebd8f3e062275cc18d0f2214541ff81849d6f200416241f9852607e2007c00f21dd121e00784869863003c618498d801e26320e8c00f03a1233e00788ce9007003c4014d01801e340273cc00f212139ce0078f2c81bf003c06f4693801e1a4a6d1c00f1b45394e00790d4955f003c55747b3801e1eca711c00f1dd51a1e007868691b7003c46d4dd3801e374a35bc00f0d6d387e007904e83f3003c0fc4e17801e3c024dec00f1379384e0078e529b67003c7394d59801e35626d2c00f1c3d367e0078e1288a7003c2294d43801e385a228c00f08a134660078da498cf003c6cf46a5801e1a920d2c00f034916ae00785aa8493003c1244287801e0a1a55ac00f1fdd29e60078ff08177003c05d402d801e00b223fc00f08fd268e10a85e68f7f15b4420479386b220da3c8cf510a291e3e2ce870a8f130a2400d47859a321eda3c0c61d1fcd1c9e2ce809104ad107675b85ca824b12e441f40b3964236a459b405d833620f202dc00f1b650076007810f1c45003e00784b1003a003c09284e30f0a017402d8625094a12043c084e70f25017625a800e80b30e647b4400f801e0ea43c8400f8f1e003c393821500b6016475e8de502863c22007c05d00b21e44393839500b61e2400790cf083a29e2007c79100b215bc007805b0d7d003e007878f052a02cc7fd47278f7e1c9a1aec33306b91076199841c8f7f12dc3c847bb83d209623d1c59921bd1e3e3c885770ade1eec3df805d00b2086c0e187128f1b195c2d847758b2a16c234bc659065d0d4608983510d2d1d766ec8e030a0638023a9c59520d111c610f8d6886a3184c24c40b18b3616c2057c3b702b1007e17e8e791fc5006e0489082801f003c3c68753096e1c9a007c01b001e04f400f80af091604741a840af8f1a1d4c25487a2803f0d44074805b00b20174867878f0ea61dd400f80b1015e1e8c6338785033a3ae46a184e3156a11c44d1875d062e0b347664c67895e1e323c7c4a90f1b1d4c3c8478b8226126430982c28f13016c02c84f08ea71dd43a9805b00ba007416f82fb00b215d42bf856d0f121e2c38981c32052086a3a9c57b0ea615fc3ba8c67003a1e3c62685a50f19319e2bf8c668ea715fc3a947779e7e3cc42a88f448eeb1dd425a87769a73014c69c510584163faa881c2651b1142a685485c89c8b39140ba81731d19391670e81711c89440631c832ea1ff2eb42738bc8a1fb01f470e50fb846e391a87cc0a9062943be23f84989a8f0d641f64c319a8e30c2244cbc917d22f945f084d11759121e244848700593ace5258b0505fa2ada417c82f023e150a231c4630bcd27864f08eb3239138867108df8a1d706f482b82e0a1cb10b41ea50d9831a06c245fc421217922a605180b708d90bae17588a9117d42a61ef858a9cfb01640228e7ca133071c8a2507b92f225ec607896e900b22843ef80f3100940f60c8813a81cb06c407280af198e387a78ed0110d411d2e063846c8ddf40f478e44ed8e961bbc5554403881213b4201507191ba2da282ac1e120d5409634a88bc973f15d45cf5019888e41c27ebc3570e893f4646490d9226129d64f78a749f9f07041284c35885211b2470c15522bd20264048c3511c203b44db49a982aa1a22459c8b30d69233e0558e1713510bae45482ea83a307440ef802c9167434c35048a9916622a446749a98c5a42a446d48a9860622a23fec9a910aa03cc3fe4fc59f9e3f1407780ed13693f3e43087e101e6201a794d07b11093bb67e88f290a063f3a459c2ff05fa22ca699c29f1a6527f634a8a5113f93b9e5e68bd119462f52756cf39093139364d380ed11a92f06439883103361f7a468cbd317822422460c7d1118206744684e3782e238e248fc4a104de1aaa48ec91d123d38ce17f87b69b13181c2ff860d0c261972072c0e502d532d630d8cb4998f0f3480c49b1804e26c23a5c4190e9531a632b8c689417104c5054c9b8b3a3bb22ecc0c70bb1278e1478f0c80cb00c40324707884a1c1a4f0c1711dcd27661d890988317062c82a49d181823f5a4e4c5971c9904b61cb812c937b120475642818b2e0a024d8c0131c65268e30e8e368eff18cc3bf4999855e331a4c6c051204924e63cf84ad0e0105768d8867b00c1001e869913d000e057248ac23923c9227e027834107ee0dfa192c3250c7d16b613385ac898313047d24803822204043494107820e278a2bcc2711271041e87789c9020e268c4018445088215e44f04803a1de27244de90e5131915a62cb85b0820f326c4d8857f133243bc44f89c9137a26342b489e1088e1b047f28803020e24522b4c57513a2) (ReplayFast.packedGroup 6 0x13140a484a5032a40fa565c6cf1d0e1b8c2c082c703a6082c16182ad0c22181c16384ad070e388c0d88327055a40f45654e878d9e3a1c15582bf04363b4c7dfd0cb064d3b4e36784651d13159c239849704f53a1e08181150e6240cc79a85809cf73e4476b4e318c521a4c2b04e09806e26ba41dc83b1092139c41e42878bbe0a1c36f4c6198c200a41ec4e07892e3b4a143c4f909ee0a1a3b1c7631c120e641ce8fbe8ec73ee4703839b1f6907ce3b181f3073238c470e8e8702e639ea743ce8707323a228aac02907012b2e30391431596423281fc15706313ae60ca8eb89a0340fc0898d00a2a737c44ba4c5b9152119401483cd1fb6316a89ecb49162611145974e0b908a20dc222883c9c1338241cb8e0a90a344f403c83411509157e2af821a909b2144439844310993b661e780ba9b832fec4828ab311c22eea6dbd1531bd105060a08ec4976f36dc76c8bb6984309ec2394bb7976e370259ecb3d18412a166d28a8490a311042238850a19b194c2b690cc901f206c4078ee91091454e7ac839b1eb94546329832ea29f014c1c04f219e423c628a6d1e1073619c47d4836b1f4537ae5ca835316d503be0778a4680b301646f547bb8b361eea4d4c905156626a45dd514989262e528a3c40d1571448621e82c68df716641b386fa9edb097c7a883189ecf2364229859e9be3255c3b689688f770b1c084861d058a1eec1298095014a19726f5cdeb1be137b613691209bd737ac1cb8dec80b301641ce839b1ecd016602c8f6ca26300cc0188e1c967b1d6c59e4ed9873a0e6476c50cda19a0ca2887ce8506512ef645b8071022a0b1a260c659218d09ee2608bbd04f63802877c4971a030d9468050ed9f663eac2c38f78a1af0dcc23241f7835200140fb506b8b3216c2834c611069514ae30885290a562a167f882c292a32a1410f8950a0a7221c5ea819912192cf659e8b4aa01b087c4ab500388822db25decbbd072e37ea7c8c0b921d93c861ce8f129db70b041618051200539e63778ee89cef150483482c09463014c81d8029023103be5ca8b4501de2b8c5f040ef97f624145ca888301de2acc24988e106a62eec5b586330f451bc651884970de107a651881e91ce7451c1634c2198422d1a737c633176138de35b8d430f0531ce7b98f910b0e157c7cb449ba06e0dcc877400f893640dc1b985991cee31cc026800f201a024c05380c1185e11da6cfc47b1b3e0d0426f4da18f621a4c6e94d1580361c9c12d865c86770cec86b47339c6638dc34a429185220254140410b8b4a162a07ed0370936115c07e810b0d6d0b16162873303d228c416081091b4119a603b807304ad0b160f4859d058a19a43088d148cd307a439982c51cf2184433440238b2e01dc039802304a931e61388c789c6b1adc82a482b86e61bd2378c73303d220ac3788e7706f236926d0c3671b49340668082c29b3f11ec71a86ba98db31b46f745238a4632d26c4c19710dd340e24d845717c7044408086b696a31a0c70987948523165c05282911b12094a2bcc57900352c765ef8bd70e3a2f8a47ac333135d228603e8d0290bf2e2c5a88ba71639201640288a110bd232e1468597119507562cd81e120d63b6c0ea8525022239ba0edc1e503b5232e12982590a423c82462c457206e443c24d486f9196067447a482b8e862314835861120a51f663ec886f10562b92680c61322610b6630382d888c7195423141db9b3e40fc0ed4a458ca6154a4d8c029136111f623e8da0892b1254680474785521d1a4d7c39b148906b601a81ac91e309c44d746af89021aba462c7331ce51f6646287d9033a23c28a3c0530879367e81f8d9ea28718a43088560a28316740ee872f0e1a0aac841843d011e44fe12c83d504ad420e393801b07ab09f41194121a0e20f5405b8121210543e61ab835510953d2e05b8f4a94ef0d5c1aa8a7698db31b43c54c6788a61452055c0ab21f118ae154862b04060b9430e81371b2a319a89ec1e300a60b1a89dcff118ce0b1a898c2ab1fe20dd46d247098b4a1c242e541ed9b4a07b23aacecf16a633421a8c0a30ea907b670b802700b5076e0898351093207b40ed4f958a523a8a3d4c4f32261092e12587a89177078c45d4ef78b4a2f722dfc4290b7d249e77b8f911bf23e547888e9d099a278241ac835124d43be30790ef0d6d44de89781e303a644b2898ce2f0902370c668512f85820b1c0878da4a25b00746d282c29d6f0aac75b512786a6124a0edc1db08fd405e2719016a24b055417c512383ca3772834c36905563fc279ac61b1e6906c623c84d909be41a427e81b0a2433b3c18c511d8236387250dc61d0e1e04146ee860d1435446e38b8aa2a233029c14c511781ba0462243c48709b144561448696a223166c7fb47bb8b361eea887c5250a4e3fc2235c0a5017211aa886c1fb186943be080849882630c3409882de90e3231c0cb819b10e135661bc86b6956b2ad42928d58a1bf17ac06e47ed8fb2213c03e87ec96bf2d7c5eb50d58bd63782848c1c104a5423623c84a4a1071aec21590708eab05843aa4e2f890238ba7a5c6f51e961aea838c47b0d5d41a630d863308f61852827c04509310b6630982d909493fc608a8ff0a05303b40cb8e82a0473b240a18e00a02f0edc3564ffb832a02ea7f8c103005913d627a84d9202e1b7c1e78c7e9cdf)) (q (ReplayFast.packedGroup 6 0xc9c17d831920f611ac77686e306b6117c39b46e38dc62daa34dc5a31ded122626081e303ba000c0e980df124200740778a5f0fd207940e183270d363e442448a01094a180c53c4489896a0edc2448b43943e1c4c5f64ab597062d745e490c9179929e61d48ea294cf1a6c7c88a010949297e2b780ee9473259c4bd424384862fd45f48b9d21922dc2508cb8712d62eaa121cc0f048526a65b68be517e243245cc424396ce090c4804967921a414c0be8b7092c70d645cc49218fd20cbc26081e5116e078c08c86350c3a2484533849f222e13040f280ef0ade17aa490c32f0ca6070c3a988e1943e0b6a45bc4a901dd1fa610a84c08fcf38bc76c89bc8fcb2ed44b58b8e85b70b6c5f4477b92122e645df848f11091d9e12286148e630f241a544c181de0ed426046e3972a2fb48648be08b271d4c82e8488898303bc2be80ef0582055c15584c1043615bc7df44c182ae03bc144856f04e215fc37785cb08a725e45fb8ab714961c5c5fe424b8fca1f9c3f587e914ea1fda077c0ef0495084e45b8071008a0b1a077c60d0c6a03bc1608213065d0a1e2c98542849b1974128424b81de092c10b815684971b3c12580ef049a085c6ee424d8e6244dc00b80ef00e20294051829306320c9a125c24b01de1874398903303ca1b8c3038611055639f40a68045222e01c41b482931a52150a125c0ef042e03bc30e82c7058201143038611049612e4255911684970b0407782c7008a084410c858122860c9c13683190146043e0a6807081df1874077810f02ae423c3b389f10cb21a5c839830d0616093431b8e6d017e092c05d845309ee1b7a126d07306160c3434b89f1204e03fc0ab861d1fee2ad4143824d098202ec27b8f670dbd1d9e08780ef1dba2fcc0ab8d4f098907b62bd84c483cf2cec5a18c0f168d043e0878697048e03bc08790730d2e19644f8861d1fee0a1c75c80ef021e1a5c839825f096627c489b84c103ce00a424180bb206604ec27b8a1083cf03bc087869720e6097c25984a713e244dc2608029090602ec09d84f70dbe12942298e530c060dec751410f81de043c306870f0586044c2628d4f058104be03c80731e5a1dea087c731021e03bc80e812f021d075e89781d703ce44b2097c0ef226e0774144802b1bde1d9a087c10f0aea043c37180ef021e076c08284c4821f07b40878657065d043e077812f0586043c07f81ed0006454416b484b8f3210142cf42d78c3a16045dc9136825f07b400180ef05ae04146ee814f064e062409984a1009a060c18c8da5025e029416583cd012d0b5e16b81ed22a213123d1c6110c0e184c75184a50b4e060a3b3d0cd09890b5e15582ad0c0e07b407781130f1621440c18e65211a063c18982d701de12ac6f786110c0e44147d6832683db08540f647559c423b02218c43112cd1bee5198a9b178e258c52f8bca886310c451c462b962218ac1aa8357088e41dc425462b86aa0d5c5a741ed81de0b043038def1bba0b1c262861303d910c65f3911b17bd07b676b869b094a065421840ef83da1964077910f01de18346df40ef83da1a5c07781ed094e12cc31682a902ae3b6c10382e481df07b434b829503da1964197821503da1a5c14481ed096607b431584a70506196407787a31eda145427c903e81df07b417d82c1053612c423980ef22a6242c544876d154918ae83981ed848a07b21e7c21f11790d3e319863702a60d3c8a341ed83da12e431284ab079e055c1548e88886329e48a843cf83da39ec398862522a23b5c1418293042a1d9c23a82c1032a184c25241ed8d9e0f3c0f68efd0b010f3e2b581ed079e3bf40ab81c30c5601cc03c809f015a11b4202834d0a6e1ef21adcbdb12422fa216dc8fb175a2a944708a3a840326a452341ed8d9e0b6c3988201079e131445d81ed207a0d6a201c43101750d6e37d8580840315ac16d83cf0402074c0f1835b058618446d281dd0386159c3148215220a1d548868ded03f641e42014755998e159c1db8489143e1d4e6e08a4686b7187415f8e86840318a416382c10c260ab426281091cee0d6c10d83270402388a1adc283041e2d4c71842db879e1d4c16d903d118a160216dc4ad079e1cc4877835b020604543a984790c3a368c15f8755041e0804314832705b64234711c19506311d56314873108f212b410d8e3105061d521e7c3cf02ae0aa43168e23097212ac744cedb1b59388e1e786cf1dfa160477e8157038618ac3e18a1f0f7929e63b38ed6879f29e41e78d4f842a454253cc3cf0d9e12ac25c8eb70aea43341448a7895971a642524a798b3e1c2a1e7c3cf1c462b2c144829305061cc413886cf0c3a08542c082c7058229e430382ad05563dd426281091a9e0d347098e89227a173c5a44e898582181c26282c71cee2d4c232813d01d21bbc8a490ed1e8a45347024d4f858e29e416086071cee0aac0848e170c22353c7514e77829212926a7c42b1a9e13f470f43cf9c462b2c3678479095a0a4c1418731042a160416382c11cee045430386111b4a3a8c63083cf123e02ec27e908c9c471b3c71184650ace3b4a711cacb042a1b3c2328e89058d2b2e3678acb1c4640f60f285809c470b0410d82ab1f7d2b2e56586cf08ca388c3718ed386f63082711c7310c3a388c02882bf03a63a1e06f8da301f61312711c6290582086c3098201064e) (q (ReplayFast.packedGroup 6 0x404c05c848e84970c445268ecc83e702d4051848e82e71f64788416b90ea066c419406b8952006600c821300d605cc10b912082330d2c34985808033006408c80110042000c1888bb302d507a65ca890b151104660b98119003212c439781dd1ce61c3430681e90fd2000c00c81f30f0211cc526831104963b3425087910d3107ce2898c2082330064258811905860ab416381d303c600b430886070c1a184c0f281730032000c30e8473061a04ec0f9837b212a3b3c882430d85860a6c5b283da83e7399409d8ba10696028c04981f311b20fc46304119823212c400c42fd8a3214c45d3835714ee287417e8ac88233000c18881190ae6159c2dd8205949a1bbc7cb411982e628c4001847302e60c4400c820502322934766824b910621843b6887a8233200400183111cca3b6c250869901b2247c15f8c77016a028c05b87a3023208b4247821b002e23fc5268c730ea508160b98473040a000c23980e9062229347668861224e214a102c0030622187476d86990c1a29343b185e11ea105ce253801881cb0e6478a40198006039404f80ab042605ac00c8779015a02a427f81731d9a2c0c3a8876b0ed21dca0b9c7190e461cac38d8a750e3d05ae3bc807300ea2d94405892d0e29039607281dd02d61c3430686130c0e1f7c3f491411ce6000c262856d0b761194188827b08a105ae072872f0e1a18340ee86130c0e1f7c3f486f1092e12ac386860d000611cc32d8781061903960b58173058e0b0c10b81e3055a074c0e181ed098a15d40018311040a039413c824b0126462405181fb018204ec5b2834f1016100c5718a1f10b9092e0f6824b16ca04ec454843c84970c44405824b125a1f8c3ee87cd0e2e1f2a21ec1ed098a0c4409d8ecf0f4615b421e8451967a27bc7cb443d862207cc260834d0a6e100e3ec845108610816262857503da000c188837b01360814315834e840b119400183111cca04ec0f98ecf13de15b44968b3d11823c920b9c16b02e6011410b843c82e705ac262857503da000c102834f0806078c08c8029070205cc04980c104f505ce30e8003098a15d408c862502e6445c2b685ea8807000c0f684c5040a0d3c4008625058239cc309827b094a2d04800821b014a1d621a7c31113de3b34407884510861694424433f84f61fb2102c80100063b6c34c82bf016a028c235416b800605ac10281d303c62a14014833f058611f414d809b0af60f6c1a78d5b02762d940628212869f000c0f181e503a6085c1a78b6487b7202c3fa88211216220a1a7c029038639942508592867f08140f181e502d6125c19f914b0136024c230834e867f05ac001861d080641342f0817386220b3c7b783db067e05cc1754403840a085c24b81e5069f09ec490420580060c440b582c7058203a424b82ab0af60d3c109879f018a02946cc88230ad61e6c1028f551f1e3e5c7c687c11e750d3e160857b058e125c2b982ab0c1a045407480030c3a17841a78cbf0126086c0528a3e869f11cc1888d9910461d8a0b5c743042e1d0c0e981e3150a00a423f81e500060d3c201847d16ca026c0b586f51c263d02201c74303ca14ac31484028a571d0c15f81e503a6078c23f84030c3a14ac3b3434f950a00a40e183110c3a04ec25586e3094602dc4548c510cb6465415f834f109618fa3a1c2c10c1a187430986071fde184416380e900060c443a182130f3e031406181fb124e115c2b385750dde208c7e68f81148241fa411c823141e259a493c1fb116e100a02ec05d104922de10891428e870b1c24b82c10c26181c1558743227618440018311116e115c2b3857508ca16ec3778927140227bc89e8f9294030c4435f880b109a3f32493c91f18c20d2a45bc8b7124312ac23948b7858e125c20182c10c22183430980030c3a15b41a5827b0cb636ec2324837817244623f6c465062227bc76688371072382c41f83591f711fa60ee856b11951f7e30e82130f3e030c052824c8c5711945b2880b109a3ee4731862b0fd91f3e7908dd88f4702d4051829882d7202c188816b049624b43e787d10fbe21347f246e3950a11f404d8465005204ec73283c301462ef42c9c311095611cc0f98e13124e13060f9834d0a6e24720f9c31103e60bac3b1449f90e220b2247c2991fa911ae14c8d7a88a33c3c79285c71e45100e2558580861b119413d4279998e09e40164003800612dc07742439786090c5ce401d8e6e054a001c01d0005090e247890c803b12bc077400381de15f400e82c3055a13040ee90270006078c6d281e501de090c186840302760ea43d144038c0e184c82d430d9a261302121c57f0952184430981c3061a0bec86c856f08a61bbc83d83a91d460edc2c98cc709b6090c271864f1c490c362bf856f08a61bbc2e58271064d007636780ef0982074c00e846b01fe127c185856f03ba0c3431681130afe0afc0f287371b5a0bec077861d09423864644852d0b760b2c0128e610dc611bc22884028dc726a437786e320f51cde2dd82150441127e00e862d09820afc244c20b05c111ae00e84c1057e18b445b8e88803b1b3c260892114be1fa42448e2f0c66078c0ee800303a6037c089801d057e0794077861d096a114c377846b13f613640bf849f064e0cbc1a182fb0c7641ec20586e38dc636341ad446b8dde16ec22986330f320f341a0849f156a) (ReplayFast.packedGroup 6 0x4243c5827906ae0cfa0eec1dd21050cfe48e8745106904260018019020a019c2b68a4d0ace15bc2398311021234042b7856d002e00a40128e31098a082c6ee41098a523a8c2b780170052009462d8763042238c207dcb5f17ae2f745ec84d11789019e00181050622019c2bf856f0409019e001831101f6054c08280190c3a04240ed857500ce0dec08986310e5e358a033c0fb04021c3403342018c2641a2033c019020a04240ed86310c5e1e2c2ba8465000600a401583110c3a08c42cf87050402019c3b182170e5a084a033c31108ca2cf419f8fcd1f763e04033806b194e0f7c532894083b716040ed9123098904262b6852907b6159c1bd8451041637ba07dc0fb0afe042219fc9ef0691042607d857500320d043c583470006042438681dd0e5e407430686070fbe11941a3834118c238bc34c833e86930c4459e806700d641747dd8359161d042607d85750b3e00ac232856d00320d043c58347000600a4188861d0c5e18c43828ab90402084c05c80a70ec6123c0e182fd00d503ee1a08349003204142358577000629343c58331062215bc3778fc31f7603ec0ee8f4900820ed48618e0f135e3f3207dca4d021203ea235c003149a0c4423283db0dde3f0c7e68fbb072e44f2228c0170052009471842138032085c6ee82130146404c66843db8f16159c31491051bba13121a5c9f1226d0b160ee901d0afa232a082c00306220d2c1ed8153020a16542284173954a2fa451d817312d10416162800306220f6c0a980190696196c4fa85bb08d6100423f8105031111fe00c834b1a0227c489b8361098911ae00c89f11f2a44da1edc34b07b615ec00c834b07b61874235870f0c1a2962235c019069601e489b83410f160f6c229c57d098911462e989f487b7006403c9137079a00a42dd8ecf08a215b40018311149a196c1ed89f488a30c4c6bb43db8c1a0b3c10b82c086970d2c2bd82c506950f5605280a70b810d2e00183d506960c440a9861d14b10d2e1a584b700320d2c6ee912307b612b41bd440384c20a621a5c3d5003227c489b84030e1a077430986111bde0d2c1d484c4887b124c514440380060c441ea81530c3a29642dd856f0006196c18883d502a6006430e84c503b6358a1eac3d50af60b121eac00300320f543878607020a40748918079226e0d041a38017062212dc2398a4d08061d8c38181888807296c0a581810b4e12921edc46508e6085c13d43d587aa15f42b785ba87ab006403c913706821e2c26281ed058b15b42dd42a39736309c5cb406b96622cd459c8a150e3a2afa033cb1b163e2c8c55e871d1425006600c806b00ce22ec0ee82c50b3606ac38682ab0c0e183430983d50f750a467068fc107363f2a033c0190972019a0e5cb990b4a2e72033c0190966019a0d5d01504a5019e035872f00320774033828d054646a40a6821a80cf01ac033870d0c1a000c32d878080cf006403581dd1e0a1c34155823500060c4445d813d056a0a4452683db072a01bc20186ef0b763d24707803500ce19cc2c281cb0bb606ac7b285211f01100e00c8003062201ac0ee8f050e1a0aac45d8291149a15bc1edc37b08e611941ed834f861a0d3c5c443db9f723f744688f1e86b7293407d42fd943e14dc29981e706ae14645c542eb954a2f945798be91b8a2f6a16dca1f0a6e329c42f41098dde2934084903517f62e746488b7084f32a2c50282ff060227ca035c019096601aa100c9ef123a0bf441a406b80d612e400c41098dde2fd457d8c4d148503ee5528a3b17c20a94175406b803212dc08481e303ca074c0e1800300d600642398a4d01f6080413c8cc70042385a100c20105b6301c5c18b9d14522de453a8a8881f7000c0358109038607942398a4d01f60f6c1ad8be087b70c340f9c713115e2fb207dc56b000604240f2847300d6078c0e981c306220064526845304620f6c0f982c301f609e4470820083e7293414d82ad03e50f6e1bd84651fba3ee47bf8deb061a25441a7c35306ae2d82186c35506ae2d52125c749043e1dba084c019096e04220b9c71717c1042616082ab05360064163810901f6000c03581730ae611cc52681f304950bae552890b12d107a60f48956849700640358003058e0b0430681730ae611cc526814d062218741bd85e10ec505ce00c82c7029a0b0415586070c26042407d8003062229340b98453049609e42b3830d1ced092e2328f9304873f7489e4173803201ac16380fb02120b041558003149a0a6c188847302e607ce13c875305b637c43b681e882e70b1c0a6837b08ca1d8a035c4ad0033006425780190afe01aa036c199032e2baa035c06d03c607940ee806b0032000c2b78217038607cc0b985330a3221fa0b9c80b02e507ce18881f305862d941568e650276028c0498a5300160baa0f9c2bf1db6092a036c0190afe01ac89082c100da000c0f98a9909c6092c40a88331552221a0f9c0190afe01ac89082c700963adc0f98c4f000615bc1a7861d0582181c30982c700d6448402580191d6e07cc3068699016a0934138857f189e000c32d85770ade090c64d8ab51352173c222909d159d090e001801900d60b1c0748eb7224207cc0258c4f0ade15fc526877b0486303c3f24173862205ca0f9c06d000615bc2bf857d03e61a64125834f90fe205441988870e3a2212186c1f309fe)))) (q (q (ReplayFast.packedGroup 6 0x55c25a801d002e2fcc0f9857b210a070c241820b05ca0b8409c82fb1c521cdc13583150a2e02e4236827b167a079c17e858d14d6087c4a1401d8af60ef41a0801c81bf024c25c82c501be024c312810c81bf12ac049c093020600645f9862d01f6114c06f859502ae0aa4001845d0caa0d1a081c0931dba0062049c01901260b1418480190c5a0432049c0fb00320b1c08a81570416006431680df0b2a0aa484280030c3a0b841728e29015604e4049810321de41bc22a8119081503ee00182c5038607945a182ea81bf187400c90851dfa074c2bd859f01be18c438240df8006006415480df17e6055c81381d30c4e3bf476e84b5096215ec07480fa83e708241a5807081f7070c10582db05c20bec07d8291181e284207dc0fb1751074e00c80df02ae074c0e1902701d23bf476e8bf30552000c30e81f30afa10f20f9c0b303e60c34262417d813e01c2086c20b02f9037e086801905520ab416383490582366c0fe81ff01bd0b06154861d10020b5a156c0190c5a043431982a90c3a10c4163420780ce3ce47a0410d80320cfc00c8349021a18b4154861d02fa055c3a38edb0412081c86a8e850dc905f600c82a91db60b92086c4a9095600640868003210a409c0748efd055a129c0be83c914720b04244851908d61142244caad120205e45da4451968a2c4c6788b2681670d3c05941f383e60ab221ec2eb087a114223fc93317d111ae3b08b5d11aa29fc8218b5888c7258c5b644518a6a17bc28c8491171d10f638988a4886304843cc907087f311e42548eac87b729ec5ad43c990661fd442987e11fc621d21e1c9750eca25a2109c50716b905f649e88cd159e084c0be435b909a382a1a4cefd0031040e8138103022a3b7431682a900060d241b28d9902ae024c105834b9c520b821a4c2a900b50d1e4d1902f09110cfe1848156861b1dfc64481588613074c845813503fe08240a780df8c5a000c6c886dd026a02ac75780df09490b5e3bf8c890d5d0b56062821a821b043481342c7a04e0062162c15700310b0e28c8556820b013c08242c1833a065c47b406d80da084c0ce88f6855b2f845b08bdb17d233c45d642ab8f36118a148cb3916c62f2c43e8d3715e9084e419806d1199081610e8d0a84032d1458983bb164d07c610e8da683d3125c51841e3910622142d2888682d705ac3f041dd811a06220b9c8390f2620fa091c8830eca21ea08cc91f094630fa084ce6509421aea07fcc750815019e6698f2f1e962da200cc0ff0afa000c00c80670c3a03fc2588a4d0622286c32a81090b2a42543d7845d0e0a054c167913707921e7c18441098006019c258810903ca11cc52684a706220dec1a78f8c820b04140c441098032019c07f8655058218344978def0c0e15ec001861d149a425437085d70536184c1888a1b023231841ad81e90afa0b04309861d0c1a181c7f7857b1bde17141bd84731b523d1c7be8fb70ba2177416288a71f1503966ec80e51e2503fe03384b101fe16ec00183110409041604b80a3062503fe00c8105058603fc16081e303a6159c03384b1000615bc10b8123004a0422091c31105ae2934167410580ce12cc03384b10ace15bc2398019094e041489b87c30f4a1db43de4105820a000c03384b10ace15bc2398019094e0ab415586110536184c1888629004a005c71888b7220a07c416380e902e6420c52682d50246129476684e3102a220c68388848247293416a8311024639941e1818503ba3a8c1a683fd0426080414842d597f62aec485897a8403190452682d5087907761a08c250ec505ce258847306f609ec2868f51159504162b785670c52019c00c8173020a046625987a8820b12cc00b802509620ab430686130c52129c08281dd094a143c27c89f50626061420083f9023107761568ecf027505ce1559137002204260398db2820b0dec100842d1571019e00c8067069501ae52d818880cf019c08280030622006430e857d0af615ac2b9847300d604240ee8595061a0d341a0817302a617842048089067e084c13c874512de2fb45fa871714850cfe10b8ddd07590c3603380190056042400181050afa08c403585730af611cc2b583110c3a1e2c0b982c5061a0d5c6aa85e11f6a1d8c0ed855104223d8a186cb95171e16bc5ce42c59f763e041ab82a283bb00640338109000604142be806b0ae615ec239856b062218740ee834106f6054c6f785e1042e084c6368be917b616bc5f042799c222aea109cfc31f9a0e6c70741dd8f1605cc186874503b71d945f641098ad60b12035c0030af62932033c067003200ac08281dd21360424001831103b60d841b3806b020a019c00c81db02120d84680827900060c447cb8b3d15c6084a0edc27900ce0064015810503ba0424001831103b60e542bf86ef1f86426c7c08e2507ba0cfc7e484ed098e377a19fc3cd1bbd0a8e5ca900d151101ae21886fb00d6111c2e4869b15de2c7451b4213854630e45c941db80060c4400c878b0056019c08281dd04f2426c08481db0aea00a4109820105821c3c0e1821705fa10c437d806b0ec6111c454813b1d9a21e4675887c84270064082810900ce076c13c833100060c441a383cd18b618941098763167a383c7e18fbb1c123f32109c029042509e60848003149a15d413c834d067d09e60018019149a15fc4f78575123a) (ReplayFast.packedGroup 6 0xa3c2cb8c690556321411083d71799088630d8ff702a63e4471e82208557076c2cb828f0cae43dc30583d7179a15f425f82ab0c8209121ebc18b1486076c5fa83030c4231a46678bb483b725bc0c58a4317da2ab4152890b06062fd20c5c1db12de2ab42c2818b17e6277414f82b901d2060c0a88e8b17d9076e556858503162fcc4ee829f05123394193815105f60bd20c5c43103161a54556418b97ea03a48138faf171e16142548b3f0d162f340ed8bb510fe139c2838505027e1104223818903062d9c5f8879f0316195c1eb877483b71a2c5e680e9204e3ebc5c786f5069a076c5b386f300f612a46f98b3e8de703a40c4858483b703a48138faf171e1bd41a6837303b62f6a345c0e9204e3ebc2538b8e8b0b000c4ee8aad053e240415c858501da1a2a36dc5bb1ef51a2e256887e8b5730542c6443180062772215c4b501dd0f4630c85430c6e18521c6c5670b750b362a0837a844b000c08341cd883647a20cfc0b708ce175c7a840f9884e3fea03cc4971d4d016600a8f76800f0a5402c839500f2001c10c8902800f086414980f902620a541498059072a01e413d8289039a001c4958cf3033d001e02c829505060a4c1ca8079201203e413d8245000e0c942008185086201d44de419f86f615d42b386ee81f304f40b7831b21120a54141829300b20e5403c832b20e6387c0c790a50ca6060c07c80a9041e067c76781cd9f6638141cd8fa8833f168471886ee80f3109c03c90730e9501e64f885aa80b301e402c82191bb101e602c8079043237f203cc05905060a545a98079043238142a8820f1bd101e603c813d02de0c6c1c686f30bf2067a098c1a500e6073203cc059000e1a2a02cc007027a05bc18d80690cee17e40cf91071e2a1c3c78b4007827a0a24149829500f210ac0fc8195031e064c8398ed7030a2a9c3838007042a083c09884b700b20b341128ec90db63b12112c2251eb23c2c0008f5c859b3cec01a8722844b0b3450c405980be01645db91dd0ec5001e10c831b02de01e421581f9032a063c0c9820f027a0f446de82251b8e373c6e5819f000e1ad2112c8b3033e376c1128dd687a301e421581f903260c6c0ca818f041e04f40b782151bce378c6dc8dc907a23752395c02d1a8636d21c8c43907223e842a88f568e473e3c7c688f51f2514ce29989188c272d243098a7109722114077899b0e461a52309c4b1165a12e44228ac3033a0c845388575166a2d2c17f8ac301de266c25c884509562c7c0788a2d0f8a124c59289470c262c42391c0f109562c7a38fc8b5167d05e6076819902f105f6008817c8e37228c8a288bc8e332d3456282ff14e507ae75a898483b307ac0ec802c81c303842524717a17e248a38acb3f169a16bc5a2470f8832419213ac23d02da065c13a42c7827a231c163819915cd1c3643781991b122ba2049c05501251c0e039807908111bee6ff8e03099a37320dbc1b7000607ba378c5a50bd2193c2668e328b47168c20e46e798ae27ea28ec1c70a391a160e386848a3b000c4be45118fea087c410424f8a3a093c28846e3802645522dcc0a50b711b8656288d3108e40a44ce46dd884610847d345c188521702357c005052d1a9e5278c7a8d3f3f1c3fa469b9eb2107c7af4655900a20242d487da8c8301c41d6904e8497092c3e1462ba00e2212311ce451dde39144b88e7e8c2718cc3c7460f8a7637821eac3d508d9181e0e8825089ff18b427f45ef8ca61c4204cc0990fe9177632c86490c96138c17d8515064e10cc4b6409990a6046c7e2809921fa1f822edcbfb1c4a369c5fa45d39ab2079a2e8c53b03cd170e0f78f0319590dde1b383771a85164e48280f3172916165c780f3120114ce4ab80f3112914ae2d28aa08a431d94833858a8117022c06440ff81fe1192287c89501da1fd227fc2b11d8513464b287f503322252260c1111a72126224ac2b101b2123a201c3d50805090e1218bd320062d22248c44721b9123e1018c9c891301440f744879866041a241c6e706b901de03b807304a911ae30685ff1fcd11565a99104804b004401283811d8d114e05a80b70b85114650f8106887b094c8d4821a877b024437683bd030910c60c4818501f239821f4d08106550f261ea8c3486970d2c03843bd81b63a9a1a5c0c520550d26300869e868f1e1434a433f8d223ce4557433b82aa281a186c6911e0503ee07d913e8613213c42c8353107d05ce87c817285fb00943f34007859a001a106d06f016e0c441018e3d2172083412242eb8856349216dc10109290b5e00186a682d305a47ba42c7863621c2103c16f0ff906ae23d84bb021a081c0d54121814a0482162c5a521510b061db83e8855b16a4550429186b20d54591423384da0cb2097c27b025d0826709848681f7012c07d41fd8c12150a0f3c60f17c612620f2c37906d238da0e9c0dd105d06ae08686f482af0a24110412181462a4a08cc41f067504560618258821b2374090410585f61b12081cffd0cc103ee0d590a1014a08ca00ec343003902ae43583bb10a5016e5b08bad07762f8200ed00b0c450066074800f9056003a001c01905520074101862905c2000c055801d05521874001862904060b8464e813920de365409b805a81bf062408281828127013c89f401d8c3a024c2ba862501be12ac00184b113e244dc00c82a9204e)) (q (ReplayFast.packedGroup 6 0x3d7a0aecf0b02ba3afc00181b682bb01747ac83ab000237a2087c35d05d101767858065070a057439a816d021e10dc077805d09720f9202ec05d0fa110de08783e506ba12e408d410f80ca0e146f483e502ba3d5c0b6816f09063d7408784371c950e160a68ed0821f144c0b7806519f2012c0bf83850c26043c0b68de9067a19c433b85f9034210fc884448387ca019467c85211de2153c24186710cbe0e1480084650e0e3d7c7ad8f5907ba3aea1c2c93f0709120e0ae8f5713b237a401b816d0906018a2a7c1850a4305747ab89d91bd200dc0b7816d02fe392c29080810d02441c2418f6a8a4301941ee83e31ab616e47298f5a893f1a6c21c43e582ba3d5c1ae84c5029a37a401b8f0b02923afc074816d0906018c33890c52396000c1f2448382ba1cd21f2ca51133905767ac835d00ca0e3c6f4815d06f60f940a48f0b1d7e00042248f5c87cb0d74032838f02ba0dec0b684c50ae211941adc35b1eb90e3e0a683ac82bb3d646f483e51eba37a40b683fd1c960fbc7ad838f08320ce40ae83930cc23e14338415d9bd200c40b6815c87cb3d640b6839b1e1601fc0008f5f1d7e140c0a4883c87234784798403d941600f41f2848286bb12a41c88f5d06ba12ac256849e86bb12b41c88f5d092e3d5c289848b02da01947688de9006e0d7419e4513872e3d6224fc4971eae05b41f28e4b0f3e37a41ce8846872305b4032849f0722144c2548e151ebe1ab44ec8735095a20ea289c49f00ca1094254846687230e9424f8cf719f20e4224fc3dd0916125c7ab89d91bd21cd424f438f867210641c78f6a893f00dc0b6806306bb3d64339858906b911262b98464872317842324305876a1e7a0b6c16d1e1508e61a088fe836f036403c416d827a01940db8de902da3afc09f8e93008a1a3208ec0db022e04740b7817f0916392c1f2864282db06dc6f4813d02da3d7403283ad1eae0ed410b82191eb21e7c7988f531c9608f4096416d836e37a409e83b3042e41343cf82191e623a4c7258f5302ee05b433e84a104710ba6001811a836f017c24f869b1eb2051474990cf01b204f400180791eae1cd401b83050871027e1f28d8f0da901fe1c88f5880cb3d642898e4b00ca01fc04f8f568187444c505409f813e3d7420983e5018503de2248fff1415030e06181b71ea501fe03283ab01ee3d62032c5131c963d641748de90a42153c04f8f5d0826138c03f80650cf6191428384488a9f0f7417485131c96027c7ae83e11eb60f947978f568a4337a404f83911eb9144e04f8f5d05d23d6405e8de91e160e4625080011d7d0ba6174809f1eba3d7c2818f0a85d33d647af82e91ebe3d6c19c809f1eba105403f909285d3027c7ae841500fe0ba422483dd20ca144c88983908a27029c1998cfd1ead0e4603f809f1eba10541c542e9813e3d7417886fc84eb05dc2f28c1c80ff0e5404f8f5d1b6e3d6406180bd08260e5c7a98e4b1e163d5c89a804904ea0f741f08f5b068201fc1be84971d2509d646482171e6103de02480bd1c963c2c0618f53013e3d7420982751eb60d04174813d029a052c7498ebf019a03dc03fc51300fe150479842e9817a392c78580c31ea6085c798803b047a442433e808305d205b41ee8e9302de381a13ac0bd1c96030c7a9809f1eba104c1f081b7842e3cc401d87b8813f03040628e4b1bd209d4330809f1ec203146f48f0b0182392c0638f530ce219cc33183910a423a4c0db82398d3644220dbcde90062143439a80530baa430c1ee88c901063cc411a82390a8206dc7a745218ce6198c0bb807f05d2245479882350b5a3d3a1c8cf590ce2431413a809f1ec20e4420c869b1eb614342508ebf0d42169c77843918ce2425c1c5843915560cc47ab8f5b07de439213ac0c51bd203047258031219e128434d91a5018a37a478590cf027a051474980d90e6a125c0018ea6813f03146f480c11c9600c404f82751ebe1cd41c88063093f128486743919eb2108485d4275813e1684062842320ca444c39a83911eb1027e7ac8421018e3d4c0628de90182392c0188f0b0146027c67b8cf920ca410488491070cc61b4c85e91c9027a433c24f82751d26127425181371e62125c80587b3057e3a9a289c37f20760f742648e92893f3c2c6f490cf028a1a64749446b90ae066c3e943d18a3614821a4c56d16fd0b1e11780b91c81061e0c3821d18ad0aae3868bc084b70b1c24f424985fe1bc2106c59b0c161804304860d0c66159c2b981e10b760f440ab8153102e0766123825882af1834300815720de0c44106917082c3166c30c809102c23f9c7f4846b0692182472181e107a1058615581610c6a1bb411380db00ea024430c824903b20d9c2a786f70f32311c3f842498ae61bb411380db0a26006c12d81610c6a1864240865c82c3089c03a86050556078400d825b0c82058412483cb051509263ca824909b119062b982ab044e1bb406d85138626028c05b8c470f2a144c320468b988e40c2320c7950dee0db423645098c8e14222c2c65b21ed08861108aac886345140e1831f0d8a09c410e8f0c87af316437642ab83c21c9a110cbf50862062c57d82ff068e24040c5873315f5076e1ab872483172ab40c58bf10ae6076a0c5c5c50315076e0c58bed03b62e3c2be8bdb0eda2cfa0edc1db0317062c5218e7917e9076e0c581db0cae) (q (ReplayFast.packedGroup 6 0xcfe3998ac4833f03040cf8e52824b2cdc2bd833f157e03bc4ca8a6b053e0ae419f8abf01de265459b8349163203c4092434989562cda19fc33f14d50b4614e8c4d15521bfc168842322550cfe3098b3716720bfc59985a50ada40d4598433d939a0b161a48107067a0cfc4e2851b139e169420e87650b3a0b144d0435b939a0d6c2b689c686b727344e789890af6272c6e2826e869315ec4e5433d867a0d244e58107138e0cfc4e2845f12210d262b689cc867f15d44e6433d8af62732176d05d0b920f7c29842e98ace11941218cee84df2a7c2bf8a9f0aea09ba13ac5790dda0d3407486f884df2a7c54d8a690ada2a742558fd7008504a60948922849f03b447b4201900e12ac403857f0ff2093c10087fe849f15d4403420195c61fea0e6cb45040232545a641b7920a23b41dd88d4815702ac4414193800626720c3c1070b5e27aa0b8c8531e9a1f820b6c93112f60bfc49e415d8c32288a0adc149036d04a628e8a3a821f141477340f78b4a0f4206dc4eb04a9033e7e2911c8187186488840a185f641ca04fc04b01b605fc08b407f8122061c39340658056005c0f740639dc23812021cb8300c62b442bd856d0aea010c5be406397060d2418d806500c62e02032c57b1705018e5688a831b8a2e12021cb7f170a2e04031894f00862e0a031c0031fb226aa021cb7f0b52187c6218a44806f053424b8003215615d426240099ade1142000cf0b0012010c7ae850300023d6c20d80371d2605b4225816f02e23bc40008f5b0012106c01b8e9302da09bc061404380863d5c0008f5b006e3a4c0328e4b07c6018c2644065808600047ad80371d263d64387807f21a6019439a407f80023d6c51e870e80cb1b2403f4043806e3a4c0328ebf183a403c33b8043239237a2021c04300cb27e46f480371d2600cc0008f5b0012106c0b690bc80870e8c0008f5b00ca01240d780cf1c960ff4256854b089210ba004cf5f00023d6c01b8e9302da3d6420c80430012028404f8db71c961e7c0a580c3951a3afa050cf5f0086019467b8cf9084e0282004c0091ebd027e01b8e9302ee030a004cf5900023d6c01b80091d25010e7ac80011eb600dc74983950013128455581291d7d00060008e4b1e1600dc74981770186027c02140019eb203dc00483f31eba00047ab8397082605b4250880d1d7d03de00483f31eba00047ab839708263c2c1ee8f5f0a0603da004c0091eba3c2c0008f57006e3a4c08784a11eb23afc2098397087204a68088c1c821f3c2c0048f5d00023d5c0b68f5f0a0604a40d0816f05ba37a419e810f0ce104a608786b0823b131c617410f80023d5c84b8a0b1eb1000608780011c95030e7ae80371d2600e40b6811d1bd2030c7ad88811115030e00080c2823b030c7ae80371d2601941d68f0b02963afc08e80390251030e7ae8f571eb21b54061868082530f8460e82ed010104760008f5a821f0fdc027834102da1eac1d48701067e12b42b98fdb06b500061d480011eba0fbc004c0431e15000603280011bd2002425683ac8003043c7ac80011d7e12847af8f0b006e3a4c0bb8503023900060008f0a80131c04725810f06823d642098065009201c41be83dd006e3a4c0b6814b1e163afc26480090cf9043e1a08433006e3a4c03283951b6e012449c83ad095a0df47258f0b02960f742648ebf0d02434c60e40cf9d7e00dc749816d00ca307413a869d201e140433184c907ba0f8c7ab83a71c2a07347af409f82ba018e340866321a600dc7498063094201fe60e8ebe80c71a6c82040439eb210940328cf719f2018c6f483b11d9611a42338f5f013e392c02185d7012d018e0318f59006e3a4c02f807f0ce219dc84b85f9019e05bc0bb8e4b07a6274426b8f570e6a127a067c42500ca033c1d78466819f05b428081a080ff00dc8e48e9280c73d6401b8e9302da3bc4067817100fe37a401981290d6a1acc88390a300c6056c087873482533d6403f8de9006e3a4c0198ef102e210940b680650342140423383950746018c7ab8671220e425c86281290d4210e475f81930d3501fe7788425006e01941d88ecb08ce3d7c03f8e4b0086060c04a415d806e3a4c1ee83f30992392a094c0651ca604a47b08f5908424192094c16d04c209b47a989071ea9043e2638ff2813f1404785841f006e3a4c0b68177089501fe01b8e93083e14040b6817508963c2a02ec003022d00de02e80370966129c174403780ba14040b6806502de3c2c03f8f57006e3d740d086b5220e0cf46f483b5070900de03f8f571e1601740b7850102da27646f4803703421ad4883873500c501fe03f8e4b1e1605bc02e8065013e043c280816d03421ad42fc910707220ff467b8cf9049e1a6c8f4409f9e1605bc02e850102da068435a9107013e37a46db8068821f0e3c6f4407f80ba05bc280810f1bd23c2c03f8db7023b05b435e8f6a80ff01fc7ab805d19ee33e424b83a311b20fec29f837a821f01fc7ab809f80ca0e3a03fc16f00ba1404032807f13b20e147ae8f59072a104c04f407f869a05bc280816d1bd23c2c0d086b5220e1cd47b5405d80fe0ebc02e4009a12e43141c58009025101fe02e84b71eba01741ca835d02da05747ab807f1bd201147ac800306663ccc08e80d91de23afc78e8a0a80ff043c0b6815d1eae0cf433b85f91e1605bc0d0850300fe) (ReplayFast.packedGroup 6 0x442558311149a34f404386ed00ed021e25584a71a2202c203bc011062211e424c816f095208d41bf8095009239543aa8e9480cf12ac25684a708f212641a68e6508fa062403d879f16ca0e2c4298df310e9015e8da825880a702ac0368f16809f27f44f3402394762f245d68be914ea2a92008c4a900a612ac027801100ba160400ec6570ad1004630d84790c5a00440298023009e12b4023801d00ae1e0c8058c890dee12ac10b820b0b021784172827b09421ab40e6822080af013c256802300a6004431684790c36015c0338783003a000c859849880cf18b4023c0470489015e02780ef00ae017631a871080af12b40118053002218b423c861b0f0600748598386809f008c0ef804f040613fa027c04f00ae1674008861b1e6a1c0c03b85df094e283202bc4790022186c02787b10c5a008c256805306fe126424a898d13e20172027c023042e0912011c4ad0952015c011805308f2013c31b849903b20b24033889f02a641bc0ab856b1d9d019e31b823506360a24129825923521e7c21a8417089e42bc14b404f80ae008c02980110c5a11e430d87b100ce18ec2ce849906fe013c04382890aa60c2c1264087804611e424c801100a60d343c18517094e12ac29881b080cf015c00887830ab611e430d87b10046014c255862d0cd2019c12b82530512023c04a808705f60b8204acac70931023e00887830ab618b423c861b070e0dd427f86a4810f129c036832115d62b1463e8ace80cf015c00887830ab611e430d89991c920b9a02bc0110046014c25585810b2e0a3412982590f3e091431684790c361e0c0e0852d06861262011c0530956015c2cb85810406019c02980570b3a11e400886370c361ec425384ab196e1e0c2cb8559004601140be84951c61008e232821b051204bc401802280cf014c02b84ab0b2e160202bc0670022021c3c180571dc6186c043801100ae1e0c25384ab0c7e46a479582e302d5021e08a824480e71a0c37b801b084a178c3a5405780ae044408a81370cd2014c255801108f2186c1228da10b020a3421e405780ae019e00a804b227d015e09b805c80a708342cd84ab08f207840298379094e15cc5d884990096308c32d4053802208343c185250b3607843348e37026e1b9427f8bb1041e07842938e491e550046308805320aa12ac254801080471124121806d0a15004600884ad00a60ac415782a90c2211e42ce8ec7011e0e1c01681171d46089c1e68324802312b402984a705620abc15486110536183431684790c3600442cb828d00ce1e7c21e879f0046070c0e88ea300ae16e40cf4067851a165c14082550386085c32e85b900ad004602984a7055e1844316847908ca160410185611c7e019c0088499055e184431685810406158471f84ad00a60ac4154829b08f2045c4f8818505b60c942168e2f051609440e1821700af09ec15b4011895a014c25382b10552004400b81df0c0e086413d8057022204340bc406780a6129c23284ad05620abc15486110c1a1e7c13d81fb00ce012c04686f502f1019e03984ad08f2186c01680951d461264098842d013e10fc16f405385620abc308860d0c5a11e430d805300ce01cc01681e506c6021c2558711051218ec32b8327220609ac185825308aa2a62043c2b10c1a019c03981e5010e15ec2538053055e00b41b18365069a15ac1108745036306dc0924093844209e44b98186810f129c02982af0562019c039802d095a0d8c1b2807b069a0aa414d80870956090c1f683b111a9021e1588479010e38bc6e890752265021e033808700a60abc1588073005a0d9430681e5094e0d8c308862d01260c4c255820905fa138c0ff8581048615842d081b0836f2bcc5e48b611a6e32c20d8c5c90a0a2f4a049c053055e0ac40338073005a0d8c256860d03ca0aa4868818280cf129c02984a90956125c0c482af0562384c308862d03620aa423c90ad00ce070c005871a80cf0d3489f82810b3a0f4c0db4053869a0ac415786110c5a11e460d84a7011e014c02a8371009e024c14084ab07a6062403381b1215a06de121862311aa23dc48481b70cc9023e23c859d011e0dd4028913e88932f445ea8b5d17a614ac59742d985620b64718443f89421aac55c82da826318b41358131094910e6193865a856f0adc4ce4325856241d46e88312822b1e7c08a807082f32c9c1c5899d14e62cbc0bc88d285c70c94171416b851a196a036c06d02d505360a68003092e046a0a6c029096e40ec0a68619048a183a21bc61906ee14f4618442b9f8a0ae220dcc5d18be18fa1fbd145074d0fce05291b887cb111c63843df843a44921e9c3fb08c90f4639d864a8763214c52b89a6875b000c4f343ab88d6209a1d3c3a7103e208425a84ab07162b8c40e43a78aea20821d1cfd9072315d4092438b9086211c424838b0ca615b42bd88410c26187c384438b9092211c1c5861f0f7d0e2e42488250716184c2d2864b05fe206a1c7c57b0c250e2e2bd884686fb0834835435d8856080201bc3b5006d00f61cb803c85d318cc34541f38a521cc2023c04703e508265408208803304942ba80190ae629cc5a686130ace088438f861f1b8a177456240198ae6184c5a68a73168a0a7c2d2835d11a6303415c8b2100320ba21aec5730c262d145a685a514e6172412181610ace25241a4cc530441))))) (q (q (q (ReplayFast.packedGroup 6 0x21ec64c85c90eca41743fa84330219003e0f18885011e220c3948373001e05840f384570a2239a42b386da801f220c0168875011e000c100800f01d212a41c582bd2032070c87a8220811f000c0848099110614441d380030402023c1db886112e605444fd886b099a134a04cc07d1066023c04c81610156438c10e80a681330264048808f076e08a41a68122813300b404c888510f608d403e808f10c2220c001820110a618ac0558359013e029e410808f076e000c3738200813f146c0b785870a6a0fb40e490db0b99026643d807d10660a3c04783b710c2220c64888530122006c8308228811f026410e8883013e22142b9808e813f026410e88830a9a342c041887a813301f4419809910c200b404f81c313c6029c43d828909960944429862b00f6351a053c07d1066438c04c409f8132027c03e90e31065027e03e8833013221ec144888310c2000c10087ad10a60af439f8fc48133220c28888830006036c34f85910a3e020a047c54d10f500b600180e5005a027c04780ab01a61fd40b884a71f8a046c04c80cf014a029c04d80bf1572005474d8e91045a08dc74b40d3805a023c055886b10a6027c3f080e500fa20cc096811510f6034c2cb8885095219ac1c540d39f0e034c1d38155060e32ac16e83d9005609fa08ac59b0976030c7278609099e306c08a412d813e000c084c2011f8a1a54410408f813e00b403e8833000618cc04788850ae6042434f8c6921d215f47e2811b06f602cc6314109811e22142b9887b0006027c016885311061eb40d58860811f221c319888300fa20cc32c85a502122ec4047887a8213439c04f802d02e21fd442987e100060804347817b10c203a423d849909760d34450838a813f00b403e88330cb2042404f8e6f13621fd41a8812d08f613d400182010fea220c03e88330e520e9c14f890b025f0bec0fc832c825b000c10088831ac2054474583a6813f04242b98885005a027c4414109894e0424074887b005a214c4308359025a01f4419802d0006042462a84f302b231fc36f412d9d6221aa084c883005a214c0c18151021227dc00b8861025a1354435412d80fa20cc01680e509e612040ac86df09ea31fc257846900562722084c18302a2220c00182010fea3a2c410402d81ca01f44198003040200b43c487f5025a042443d412d80fa20cc07286590c32051c2cc87050c1221ac22b854310c20d34390410d876e0d341e24109a1320e9a072c1c301b7000c1fb820081630a7c21540af8ae621ec429856b044215f45d3838a805b000c0168003094e3f1204fc0ab0e82020a03ec07d110d02562ce85f48127417480b8648811f02bc82e407d80fa2082041c567044101f6001820100fa1ccc3f0407d85fe000c1a3820080ef090468e858e80eb269c451807d1231019e078804280b7186c2624053861638aa027c5a907a100f62ca9176805b080434a83a6805300644ce402799860cf200ec01d002e129c256806c803b007471d8027002e12a411a80291e323c540968f13095a07a2014c4a9094e119430d8cbd0bc1009e00e8017095211e425384ad00da3a0c71d802d1e2e009c7a080110952005c25384ad00da3a0c00e8e3b1e2a00b478b80270672106401c8235091600a4789803d1e320f84041868122260e4c3a2805a807b356c0d7813b16ca014a014ce3b07c600f478c8d5b02ce002c46a402780da009c010801300523ce45428f1307c63934429402d802212a400b802d08f2334c24c402d894e12b403681090dea0fe43488e1310a201245b286e110ea31f4429401d802e0b742548011003a32342568497094e01b43e78066803b129c00b84a9002212b416e801d00da0394239401d85ba3ce44e88337014604ec5b2838b00da240a00bc0170306129c254801708f213040168113020203a4255801100ea0c4400e80770b3a166c4bb85811e6a0a6c121804f0572041c67589ea80eb01d403b863b0aa501de016801708f213040898101002201dc0498289011d024e4bb869280ef12a4016801d092e12ac008897700ed023e00884790c3618a465a82b30372424203ac497094e12a4256801708f2130402b84ab002229347c68df900ce0e647c7406787162b145a68b2f0e7a286202bc071017a0612016c017095a004423c84a70c6618045338153044e318200bc4ab002e044c0bf8101022201d425684a9002211e430d802d0c521a4c02b8eeb048a32d415981b90382345412b859b08e63c04033827a80af004400b817f005a015c188808f149a34f2047c075002e044408086930c52044c0bf801108f2186c65a82b303723f3a02bc3271a52036a016c02d00ea12a402b807680cf129c016801702fe040425480111152119403390310e7e43dc275843880ef07542c04067818e11942ce80fe80af125c00b402d851a005c2cb817f0202015c12a808f00220c3c03386510c6a0c3c088810100ea00b408981510c3608748168e3f149a365c0498f9680cf16c41748152802f019c03b8029002e023e6348657051e3c22043c071017a062200bc479093201dc1b4847d002e00a4254806701de12ac0088581095a399430d8629211a063c8188f0080ef12a40338479093212ac25384ad00221bb40ee837f0ae60784232859b1cca04541218567031641dc1c5888710ea12444424067895a004473284a900ce) (ReplayFast.packedGroup 6 0x34fc60986190c3618741d282cd194a35041ee83ef026601946a28031046a10641af40a9815242f20b8cc131a820e641d78018826734fc1fe8c36815b2aec55b85a51565013e0e8804e8153075463d404f841e08640ec856f0032013c05680b703be05c2027c04f015225dc0fc40a983b20864054813d03c502a605481d90ade08640278293050618e41dc8501042a33646098133065632ec0b784750d4d04ce31c86170c3618f430e811b03a5013e0ec856b03a2185c09981dd018e0efc02741e3842a1514609800119b2478433890a70f4d07760ec856f003208640b8413383ba07440f1819503220864099861718f6304c65d8143001d04ce099812a83c709f418b41dd83a2185c02741d183a204e40ec85ff091d07460e881dc83c30f7426441dd83b217fc30b82030ade366c0f0805b0c72077428a41e18c32186c31e80c703be02b4012846883bf17ec2fb86870ac107760ec85ff0942123a0ecc6170c32074410c82150b0233646098035075e0ea46a08d4911ea34fa0eacc13028632ea0e8c21903a1074e7e2841a83a3304c2f1857d01a33524068801882e3304c092cd4901a30e6c6a0404f949a34ea014c59d01220f341b0840a8033078c014804f0032077458d8b7509720e2a027c029000600642b689968033013c00c80d10c3e1514014857b148a2cf462140198a8a07643098b3d024a08746d3801901a2285c38e8ac0824b013c2a28b3d0c2607440148575024a1c4c64985ca803303440ec861300322b046e28a6e8033074c2a281d9167a184c16480d10c3e192400c82c3143e437414b905f02e1074e2a281d9167a000c068861f03d6192a0b5c4651f650346001899f00322d1c02781d1005215ec2d18612809f075409281df009e3f644a5404f824a077c027802901a215ec30981d320b205aa068c61f0a3210ec6268a5106020b4c19080d10b6a1df20efc04f0006267c48780290af6335c309404f8052077c32980ef03c2267c30f857b009e184a0f1c4ab005107860ef86cf0c2607844a585a90c3e17243248ef50b9507861d1802883bf24d40ea812500063f644c241d38a3216a430f8555083e2bda0e8c0290c6e074c80d86130b360744001899f020e16942ce899303ce04920e9c1d303a2000c4c2897f121e267c17f81d91156184a0e8c1df03c207440f081d303c624d464c8ac083c700a41c781e103c600a42b689451b8a24a20f1ccd5038e45142d28a6e83c318dc014901b0b3a184c0f081e3161e2cac2b6875b19f5078e0f8859d162a00a425584b903c60e2a0f8c51b03c200a431b901b0c2616742d281f1161641742b68b0d1946292427384ec83e300a431b901b0c2607a62d281e78a360bb20f1cb2305221c920f0c4b10051077e0ea812483bb15b401441d98af600a20eac5750051074e31d8711005215d409281d503a615b439c863b07a2187c59d894508e229b20eac38f0051074e014839101de267c0e8cb471932252a084c1090679064e17f8346805300a40c9407f8e3a0b42014c07f11a600a45398719068d01fe5398b4d067e00a603f80ef005101fe077899d00fe35cc4a4407f80fe2d120d8ca5101da06da03fc07f11a606c430980ef133a29cc6258b21169a16947748011143106de256800e80ff29cc0d8861301de267403f8949036e2d140e0cc53010506de0e0894880ff2d14077899d053e06c430981b70572451407481c300fe073400b8114839b159c87181c9840a08820dbc0ef133a29cc32c8b4501421c444a440a1853e028448541b1836e252400181b1133906de00181b71339070684c8124836f15cc09281c71ed106c65a28a730b2e45140e1828d0ad6094c110871503e106ae4bc8eb31cd5068e127833c83432f946d78712833f4094451418b954a071c4c14099880e026487d8e5082fb2fac2448e1c82f709841194007800e0cba0bcc5090b9105a656b81690ada2b4a0b8c41520a105a656c8ad702d236020b5c61f0b52146438982970aad05a60b48ad50b5205ac2588ad682d705a40978ad482d315ec56b4167a10e241a0aac0430e4a0d6a061c20d0185011e306804719b504c62cc8e80825f29f4021412d8c32074a091c5fb0c323faa08ac46506f6090c0598f9c821b2d940a7800e8213343c4d240e5960a2c245268a61127a1dc458040db89720d72069c9371aa6256a067c95d137502fe2ba8864815f15d45d540ab8ada26ea053cc0d16f1027e5e1809f0afe2ca204fcbc309722f0c43684ab0aea2ebc00189c303b62dea04cc40711e208ec79b4039828a05dc8e486770bf20684281809902ee472433b85f9034219c486280390346199c85e8423083e139460e89e11d8a0c6c11a807b094612746a08fa91df617643d0826702d1026601c90bd083e3e9203ec4a7075a2e6403e80f10966003a047ca51149501f625780ef13ce2adc36f86590f8e129c5cc896b177e0b2c71786ab084a054409787b68037242448285a51219003e016801b110a003c315888319d6221a00dc0af001f023c441807d1066221c0078657003621ec2b182210a3e16bc1be85110b19006e0018201011e01f4419800f074e0a7c2ca86571106146c04c8fed199232cc3fa81c3051e006a04cc88300060804047807d1066003c1d3829f0fc20aec3fa914518d20a3c0e1886b07be132a007c8830006080444281e3001e)) (q (ReplayFast.packedGroup 6 0x12c4015c02b0af60292015c02b15c22a5c00189c1014e23b2052c0bd014a2a540158adf11d6066c71c809e814b02940158ae10056000c0528a551186261c14f8c0d095605a2052c0bd019222e404f82ff014a23b2064c19b0192027c01fc321007e111c0bc40c98336027c71c8a96817b000c19e802b04de2b6c47180a78e66027a052c8e90b4a192c30f856d11cd00fe2bf8018805700ac032803f000627044768a97053e0044053406580ca2efc54b80a5015f15cc5d640a592c2022e0019099138101964b08003138201945d68bbb0ace08846298a9680cb071c8a28a96807f00ac01f8a2f11da000c0d889c080b7000c4e08d7312c100fe0158003007e2702027c491013d01362bb8019055a020a024c577003100fe4768a2f183e2de2015c4b1097215fc00c8003095600ac16288e3008630041ab8b9e805712ac2bf8019000600fc015889903322ffc36789be805715fc00c804911ae076c01540498afe00640cc80490d9e0f9405740498afe00645ff86cf03b62dda01fc09f095615fc00c856d03da219c2488868805715d447240258056009402786390c7a00fc02685e70766085c0a582111aa2000402485511a81013601f80250c32185c02685810422085c2a2814b009100fe09584e30056009402786390c7a0ed401f85e70a1a15ac015804f0c7218f42f384330c2e043a01fc02b004a17dc30b803e80930094027879f19b2348400081f7186d00fe1088122807b010c605833c805701340158025007a35046a4861700b604f400c8025029631ec01f83971a7d00fe01286190c72186c31e804906f60e041988341081202f41c282170422106c66c8001007e06a406686ca807b03142148a628057013401e8d490056009430c86170b02084410b8545000233646a081a9082644a2026c3b5004900f601283b308520094062802b009e348430c861708d2085c2c08cd91a8208442a2800103ee1e9c61b81330d8e3f6c19991b120723512015c5d51a8200941da80191a92171428086190c36104c1cb8d3f085e0f742264025804a15f403240259826006430c86170c3600941a786190c360dec69f4025803200940b880190c360344032861701ca359428685d5098a35c4250813d0842320483e8ca1190200ac66f90c1198100ae0278d2700ca04f406885c50c3618740158c3b009a00f411a809104ee2fe436b86a318c500f6026881902fe053a015c63d00f6169c205402587ba034402786190c2e186c30e802b1a56009428683fd098a30f409e8103046a08f48228ce2804b186c30c863d004a034430b8d79007a1314250813d1906022c6ba84111135022e30d8065009e18e431e85e70032034430c83410706453c6528c3d18ca029466280c9011500f6032804f0c7218f42f3861b0c32009400c80d1198a00f46ba83410706453c65280c9187a3194052808b834a05dc0d5403d8a0235e403283dd0b8a104433790048057186430d863d004a00640688065009e18e41cd812508ba00f4665814921c2360c0158419011633a40d381430942322a045c02b1996013c69880d100ca171430c861d1e06022c82581a51ab9069e665804f1a62034403285c523c2412c33c8d5d0db206941368a09011608b468b41499996013c69880d10c32186c1a08383229e329462280c918d633a40d2814502ee06b46ae41258c36186400c839b07ba03440278617098a128409e81251a62322c0a48d8306820e0c6528c450f6a33a20a4c419039d049603285d507fa0fbc06886170c36131409e84a10c321b8c30e812520ea061408f91310292106485e41499b16321c654842120f904961fe83ef0c2e186c262813d0c321b8c1ee85fd098e3d040b781250f3a3102092c4190781034606883af197635340958c1301a2019430c861b0032049422e837b02e234fa092c0190c3218e430b861b0c7a016c0a4841b1a820e6469f837b07de0f740998d45099223bc33e40d19826019406880a90c72185c30d83950a2a1312068c4b701a103966b28d6b07363062054c57d003101a62b7801880cb069c3388065015203940928c1300d200642b78d490b8e35440008cbb05e235341a28d3b094219fc63d41a780ca049460980191a921aa41d48d3e80d3013c0328c13024a039405486190c2e18744f3821b000201a402791011976069c30b8b04834f006430b800f033a12bc5e94069827a01a433c86d904ee08d45f281d1034e325c0fa41d3896e0062092cc1300ca0492072c04f1a4102a60328d490416013c60980a90c32185c2c083951a42336407285bb1aa1074630b861917ca186c31e861d1e062fac69f840d08c502a660980650151039601a86170c3a171c4f38619160e071c5f240a98ade0342052cff919d101961d781d1014a138c0728c1300ca013c880821b19b235447fa8269006a1b742de80a883a3039413685be814b03940e981d101ca019402786190c2e029405c826d04ca09a4236850d0b0233b469a8d051b26346c2a281f70b6e31242c38fdb1b0d074e032804f1fea086a0e8c04f220235340ca831681cb304c1d780e48357013c6958d57198a2bf461e40e5803203940b8c3991a8103960b88065009e086c2af8d3f1fea18e402783290c2e019421986190c3618f41a6837b07fa09640de81ab07863f9407241cb83962e520b8c6190c2e0ebc2c0406582e2) (q (ReplayFast.packedGroup 6 0x260a0a3c57313ce008c0a381cd1321051e2b9820d0636196c0a341eb9ada00620f1c08b046a076e713802303c6008c713856703b5079e2b3801e83c7022c6d3822083c335fc00f41df912223e444e8c9911f907761aa801883b735a400f41d9853e0a744ff41d79232294449141d5934e071c4a641d382a21372076c3dd076e0eec015907101d905e6220801882c715cc00f41578eca008a09acef30cae165c09a8573003e0a3c2cb85a11dbe008a09ac15701a501760b1802a805315ac11040238046017400b805d00522c045fd890515660bfc81084a717a101765ca805d0006041c2c985f2804725d4559802916022fec17f831f0006008c083405d844a2fec0148b0115660bfc0e940499ae6007a014c02917a212bc02e4029805200ac024890500ba2acc5fd84a906762e52024c2250052012488a8bd117f630ac09a8bf715660f5c67f41358092195c147832e80bb00a409a8657003200ac024805d0ad2048c1778b94826b2fdc00c802900922fec88a8bd1185635b2014c1d70052000c0ea810680532acc02487c3026a00a402483d7020d04d6024813517ee075c88a8bd1172a2acc5b584450006041c0ec807b07da351c00f857702f1076662c818883af01245598bfb00221a2452340498006041c4ba8049003e071c60240498ae62fdc5fd804905f6303c0414049a0e615cc5e88bfb17ee159c1108491009107562c986951565074e1a38ab283a325e44ba85a512f5073e14a86ef0ace000c14a808b0396007c2f980f10363003c57181d2811727ac04589e682d7090c0b541ad9b8600aa0a4c4450d8205220d5c4dd0055050e0a1802a834f136401541a58d7600aa0d0cae3003105e61a9801882ef14cc1518e2701e60f3c2c940ed9b3e1bd2055c1071232260c0e089e6803f02ac0d880ab034203b4579801f005605dc2598a2d001d03b647d8177034a129c055c0ab001e2f240d08af317d2069c076801f21fe12a40bc801881db05dc05580ed001d06965528c4b171102ae5528177053e02ac25b8be921fe00645e481a115e605e66b686cf17c902ae05588fb095a05e20d0c177063611fc552834717d21ccc47d40ed91f603b40d04179981a2e22055c01f00062754552847f068d007e001801e809f165432b80d2803f02ac00f831b009d02ae0bc8003015505e63de80290dda03a40d2402981de00a40eb40ab93aa2d842408aa5222a2f2409a8be505120c9c69482fb0f6e02ac0a8807b0582137a09ac65702f1007e5528bc912d227543de829f003e2f8448582fb0f2e0c9c71781f8809f2bcc88a804e814318348758d0c809f2bcc001896913aa2f840508aa4804739d48a2401f8046007c43d81a715e62d8469b84a90031008e0278be914761884181850122be280c011404f96c204d443d81a7035611e425486cf0932013c0d68be4803f25a409a8af31476000c4ea801f228904d65f989d50d2a03a40c48a5b026a04320d8c4a7171106b623d875709c61ab41db8665069a12640d5c0e902261a544ea41a79712000c5ba89d4834b27540d0c695154905e62cb814282ef000c4ea4171800627aa0a7cf9f1f36133477c41498eae33ec8588cdc804b009486f4143804a1c12099c0251c3104be01290d4825700946d14125804a374a091c0251fcd04660128de081bb009406e410f804a3fda081c0250d85039601285e081bf009480540d3804a18fa068c0250c29033e4f58be912f632645fd40bd820e2754713854c815f000c2e481a0813f009465782d680cb198c0f0405b84f60062027c37b1e72125c06f402b80b6000c2b68575009e2ea44dd8a910056033c8a2402b805617bc02d404f813e016c015857b0aea194c001804f175626fc3888fd912bd013e057800300b615d425584b90962006403289b9151e2dcc6998864805700ac02d857b15be02f456e80af003212c40278ada81930da41bc8d428057000c01540ab830a0bdc12a402b8056016c055802b00b615ec4df809f181e00ac17f89808153416414b408b8b4a041a032c5a90e8a0d5c097402b80b612e40548d7300b6022c0328ba30192022c068802b002e02a4032804301e21c9415e8359038609d45ab406581a200ac00b809f00b601940698b1716ed034e5ba80c881a3022c18d80d312b6016c25a801917fe15ec4af40cd85fe10c2064c09f0056064c1d340a98152027c0158193151d02f62b6805a815f15fc02d40a98aea016a045c4b100b501962bd805b80ca016c5ac808b175a00ac0578359015102be0458bad0eca2eea054c01716f1022e2b98bbf013e016c0268b5880b7016c5df80af152e00ac045896107ae02f2045c08b152d016e015805b175a05840648367013e16641b9836d069a2eec2d289610b8a2a5c10f80a90ace16ec3af82c71a3d02a600c80250b4a02a47fb8ae105fe242c2f6864a8193027c5dd85a50056016c5d6816112c2032428b8a21152d032654b805b175a16642a181c3019102a65bc8ba5088e1244246850502320e7a02dc09f005602a402d40c9800645144e040bf8a2e14c205ec003138102a607b8bba805b110c00c402b805a12cc01540a586ae02a2016c0a5005600b405f80a5005600b425e80a510aa00ac01687d500060804600857f014f0d5c00c40a5817a029400189c1027a029c0018207014a17cc5bc40bd894e00aa053c8ed014b) (ReplayFast.packedGroup 6 0x12b44f684790932003c064808709de0f6c09b81e48193014c02384a7013627b423c849901921bac05f8573048611943168ccd0ba2034204dc053000602fc2568047094e1bac0368573001e11941218e8d1c9a068c6c28f28808f00440238101028e026c256814d094e014c09b80bf000605240b9417f8ae6090a0b9c06d185a138c2b9846504863c9c7838212829311e417586e8828f011c080814d00a612b400780110b32407c2b383b70046129c1108c2d09c6043664a890d18de2f52023c4ad017e014c00181170ae6043481b85991a06129c0e18047028d04ae7ce8e01041a3e92086c0530ae603a42538011095a003c001810d0256264419e89e7033a3612095c695126209bc5308323156d02fe2bb8053800612ac253801f017e03a40088053095a003c0928229067904963e28965127a24c4824897a817b1f140a4405792ca1f1419e4053803e18b40088479094e099425480530d9e11941218d4b1f3a027c0ee81d480a702f413284a9017e04442568057048a013c0294057870a0d2c31d90c680a702f44f8805304ca12a405f862d002211e4122809f0b0211e40888101048a200c0958203024a0b6410d81f32375014e02b8479017a099425084a9017e0444080862d13e205cc23786cf0e5616040f9805321e105ce05e805704ca12a405f8101094e05fc0c781fb20620734027840b080a18ec5a0832e80af11e405e8265095202fc08084a7003e18b400889f100ae05fc0c781fb206205cc0e6809f1a3211941218f2d03ab07547a14057817a099425084a9017e12b40078111003e03a402b84f104d30774086c10d134d099624b80be83c309a411040bd895a02fc253800f002211e405e80e91232052634a8930813b142c04e8964817b09940f088a313d6066463782a709c6069c1db80bc817f052425584a7017e099600f833d213209ba05fc4ab017e007c0a48479095a003c3678d7f045327ac4c1904913210526255801108f212641a683c2817f09942538011003e18b423c84a9095a1264001800f069a09b448c874912ca081413a8931228a08a40a480d503aa1ae423e8d43017e034213ac00f18e22252136c0030022065c23c81e084cb004400f847912f2000c132426ba132007a133c267044109a63a2801e84cf008c3778da6813b2bac04e8bd284cb35fc4f3426180062642026c04d003d00ae061815900550906001806882b305640b98e1e847f2db45ae8a251a122dc20fcc465048607661308faa836712cc03e410f92f21f144f3410d8d2a29fa03ec6970962003c03e810f094e0a2414a80030052159c0868023032e007c34a81c715121eb453f410f896200a432c810f094e13e428a8295001e0cac76781cf03221afc4ec8ea882ef029c00f4175811607440e3823e821f0a0c00184b10cb2043c63380030962043c0fc415383b20ae2087c0290e9e1a543b7410d92ae2464699893080fb129c03e40f59f4202861068fa880fb0a5425886ef0b760884050807d04420a540148695156e2bdc55d407d89c60a541388003096200a42e58bfd00fa40d408d8c1681430a5413884b1000627ac67089e68127024c18440979b56083475040298962129c04b8003222a0284011819702ee15cc00f8d690006061c01440a1812e000c05080f5012e03cc45e84a700064454299802302ee42d4110909903cd03d64f580f3121902862538097000644544da88df0d2e09c454480f502ea028207ac0970006129c88a85331d16008a050c53302ee090204bc0e90312445432c82670a2a030413281830142043c1ff84af0962296c04b8fdb1ea2004c0c1810d03f612740d340a182a2180407a906302a645b418580a10b7e06ca133c0e90306063c4f8869703f313dc0fc423f8046074411f80ac84cb1964366423d9cba3e2411e8f42827f3b2409f8f1884c33ec42668efe84b304d400e42578c5211e421384ad19a1095638b897a83af246428781d6849f138c0d3423386de435a0edc9a71ae625320cbc08b03b501d6034891900ea279c455819713d501d64f580750642065e17f898280eb01a41198573003e093c03a89a71146065c10084c303ba0fb42198c28849f08cc12789e704aa228c0cb84b304010956034809d1231093e63b82338466260a126c0c3034d08ce451833d033638e44f54019873e0062114c3a10031089e1c48018844b0e5c00c420d87320062104c39b0031081e1ce8018840b111c00c41ff898e2ae20fdc4c7062500ae26d802a83eb138401541d3879600aa0e6c4d7005505ce27d802a82b313f401540c3890200aa023c601008d02562ba81cc812714bc0b940699306008c4f5806913ce04d404985b313220bfc11a910b063d024e03489e7026a2644061801f13d6024c015898300460bfc325905d0bda193c2668e708127008c03489e7026a2644061801f13d6260c17f905d0c960edc0ac40698186007c4f585c5012a008c04580690442187c3a281f501263f820acc64f0bda138c0e982f480d3056403441f58b3a10720acc9eb0b8a022c061801f004641741db8aa10eca33ac4d3834d08660f1204ac02313d6030c015801f0b4a41741dd8095134d030e2b989e70ace030c4f580230442269c0fa81fb067a339c0ac41fb888a43720faccf1005507c63808e34828f196c06940c393d6051c061899102c212cc451800f21e6)))) (q (q (ReplayFast.packedGroup 6 0x11e400a84ab042e091400c809f001e1b3c2548011149a0c446fc8047092e128c3aa40479f1a08347c74019800612b42558009002a007c25484790032170c0dd81b9008e0d341c380590092015c0298c99004501261a68049002a12a42558d4b196a1602024c4ab070e003c2548011115202244ec8a4d06220212023c009002a12ac0e1804a803300542558009003e12a42328243061a00640ee8f9c803312ac00a81db003d00260018019009e12ac0248017000601a4023800909520044256800f00d63ca4047406b840a068c6614049895612a4004804700060064027804900af25e410289648093005400184ab095200240238019009e0124029c33d040a279a027c4bf00f900662568018803b0054255801d094e161200cc4ab0022013c00b8018809f12ac00a80470012007c2548011094e014c1028daf13ce451455b404b8a6e007a023c4ad0006012c32b80090866004414a80470b2a19b42b5832d08a605ec18c404b802212ac00a80030b8a002400f84a9149a0c4479d804b002e04a4253804f00ae1e7c10c8e551fa23e0a02bcdf904123e3a027c179067a325c4b24009800612b4004804f009712ac0088019949a0c44253806d1e210026256804f0032012c2ce84a70011012e255804f0022012c253838701d2015c004c0150956004400f806b0011012e03e804b009e00641fe834d002a12ac0088c23003e01ac29b404f8032012c2558015003e12a40088479002e12b435c804f00e2021c044c0150956027400b84a90022129c1c388a901d20404055808908da095c11086ef015d02ae00f840b076e008c067851b0216043a04ec3fb07fe0fc42538387020212a4454863b002211e40c281fb034e2d04090900080e312ac00a8017002212a40258019095a11e435c804f001e007c03883fb07fe0fc42538387115203a4080818503f6069c2718125015501c623c80190d7212b402584a900e206bc1a54071802212b425584a9002a012c00c801708f21ae40278070810b3c446fc8ecd028a1a6474e4071803e29341888f3b1b5e01c410d80c704e206d40ba8f9680e306f405e8f72809f17142ca846100e2013c3c68a4d06223cec2f185d51f06086c7cb856b037a08847b98237114e02fc042404f882e178c0278e85059d011e255801504b2007c254804703ba076a025c4ad009501ae00781d7038e027202bc15300d1013e094801f04aa071c0c5830313d5012e02b806b000612ac00a801f0022352c7a1804b002e013c6d780df1f26032412a40dfa0ae3de405ec02319d63892025c04b01d212ac001806b00fa004405e40c9838e078a05ec00f02a6027619e8c711145021e1a6815680d70044255809c80af000c00cc4a7003203a40254053946a0cf2025c015095611e424c834d004f055c00f4019802a12ac2568027003e12a4008804b00ae014c3b281e1017a15144be891913060a941f685050a6e08ec00c83e7078e0be2029ca25134e325c4a6404b802a12ac00f84a904d1009e255800f002a007c2548011002e129c0138e4d03ba055a013c069004e294463888b0808f15ac0f04015895612a400a84a70dd615cc121846508f212642568541001e012c0508017008e1e7c10c823d1e3225940ce893c809712ac00a84ad001e12a425386eb0ae6090c23280110096005c0c1806b1cca41da025c4ab002a12b400784790932150425484a70dd615cc1218465008e1e7c10c8f19180608f426840479d4a38040a28f18802b15cc2568015008e151c0258373095612a423c8217048a0574029404780960dcc2cc84ab095a005402884a909360d2c122804700a7088410585bb0dde03d4031404b895612a402584a70486119400a82170255012e2a080158ae6014c02584ab010e231407e84a721ea115c00782210a2e180c011908d09c6005423b83b70219005600884ab09520dcc25380c9044203a480080c118060052064c06d1e263c54112820d014227646ec40ab92fa27ac5548990810f129c255808700a612a42328243095a02860368f18813b0c445268f92810f12ac04381b6813708741334087895204f4255801101de014c02c80e9010e38b42cd80fa810f300c0a980aa80a7044c07484ab002e004401185670442147c00ac1530029012e24b8011095212ac25384ad1daa128434c81a5016e012c3088457050e07fc0fc404b813a04cc29c80110ef2036404e81330d6e012c25686990a4e3b5425081a5016e149408e8ff10ba612a425380e90816356c2b984ab004612a40088243033e399c076823e808f004423c86290a46037406f82bf0565005601189191306061c510401180a615d42568053002a0dcc1b780470c5a004403e86cf013608cc1218f791a96092c0f2853b023100560298015001e011c3678567010e000c23c8499022e04dc27f8211071a1bbc35f409d8c6e07f204dd0eb037e08c2043c4a900a615cc2538015071a159c3778fa102d616641a580a11c09005602985770022026c01184a700a60de400a80470462021c028804b013a166465c90f5081603fc11083b70526026405fcc9512f502762538053008a0de423282430255021e0438052813715cc029404780a6004402384a7095a026c0258111017e0274219813102fd027603685730139026e0298047010f0de41c3404780a6011c37584a7017e026c2b9824308ca) (ReplayFast.packedGroup 6 0xcac197825f004a063402b805903f60562012c0030012060c0128d6080b3001c329832b065e097c0c680bb00ae07ec06181d3034d015e00386530656063409783e880a712e4003404f8aea001a026c4b1000d011e2bf80068037001c2bf8009000612c419e801b040a011c0268595136616644e980a70eca041a026c007000612c42bf801b0af60422023c0070afe000c258833d0036081400485750af6274c4d980a7000e194c3908142804f36ac1048ea08037001c25c84b10afe15ec023801b0e16001a00dc007004e194c195819105f634a41498283051209c42b6857b0aea128424e800309620cf42e780030e9a276c4f480bb0c3e333c00d81a68083001c25c857f0f3e15ec2588040808f18dc1228d4b0f3e01060d780c501fd009e003802701b615fc25886250ca615ec86389f1065e0cac10c820f04be26b407c88a915fe0c62016cf430cea3e22014c4e70185009e00380db000e12e40018009023615fc2588b6511e608646948027035e03142bd80fe804f04fc7524023800e189427184a4803f019c19e401b83a6167a00ac015029d006600182ab02363a0a006c007001a0dea00ac6fb041a011a008c56d000d003e2bd8006801b15c423240078012000c00380110b8a065c1208007801a005400789310032004454480230512025400f8abb000e35f40e1821d04a2132c03d8a7f0036351a00ac015000f003c5448007181222f200ac00f003209bc00882b5031608d42bb8014803306cc006400f853e003c15c8007001a00a47e9400f800e0ad405880270022003c00c8956804f003c00880071896225400cd145038e12dc00f8015840a0102007c015096e007c00885c5040a06840e585c8800f00440068007222a003c137876f157600640b08c030036023467a85050186138c0d381ad0aee07c200cc007001e2a2455d800d222a09bc008801f003229fc00d850509c6009c27383b70499009e1ac86648033001c00682890b3a024484f8326801f001c1eb8a270032001c00691150512003c0378d290879003e00885c5001e34cc02181cb19f62d5200cc007002217140069115002a007c14482350636006405982430b9e07143b28263020a0c9a00ac00d002202540114007801a005432c807d0d2e001c28a8271039e10cc2e68010802b00540208023005a009c00885c5002a070402b40418ace00442e282210dde43742ed402d804e00440b78a89126209bc55d82050a16141467a84e309d2030c0d383b7004616942f486d10b9a059c11b8d2e804f15dc00a401b84de111453f40158032007c0e3893112ae34cc0d84011802a15cc0088015001a04d40018c9e802300542be8573002100561d68ab7173201ac55b801500360f5c1d6401b8036007c55b800313ce36bc8a2401b802a2ff40b085670442006c011401596da2e640118027003e1eb400a80031b5d005600a8027001a44542b78114802b2db40118b99004e007c3d681c317fa003411086ef002a369c14482fb043a3cac2a940278046003401390e30ace026a013cbfd0106006e4bc90b5043e2ada00ac2210dde40d2006c027002a00341d68c110d2a2ada008c1a1003d003600a800d0006021a006c027002a00b400680110006022a008c17100b2005417f864f09c6000c03a400d8046004400d85a50019006e6258aba801b03cc15e801b05fe303460080eb054216ac2f880410b160cd42c1800d216e46f411185ed0d1e057c324401b8c9617b460640118046243445e801b05fe38cc12485e90c9e05441db8010805b2e74544800302d2005446f873313690056013806d002a00b45ce8b7115762c24026897b004609cc0428077000605d4029404d9576000c4f591450386013413880231922007c2cd85670392094a026cabb000627ac34a80e9228a070c3e48189030601ec046815112e6008c26a805d1922007c2cd86b70a860d342e5858707d500b60018023005a005402689a7032629fa026c04d003e07a4036404d80da1694016804d002a013c4d38a7f129a0a7c2cd82f3043a31e42e5404f8b4a013c2e4402d802a01b40b48acf14c2000c4c88d33001e008c2d285c91a4600b42618aea809b01c400a8acf00da09845309145038e0132038c0231a5a01b2034c0a70a6100560018071002a0f5c03440158046000c038806d004e022410f8197011e027458480151fbd027604e851b03cd0276038806d0b4a2882047c34900450226011802703a201b4038897b127a000c48c824902da030c2f483b7049e193a042c023043e38948cd893c80e3009c0368071126202b466a8a6080e3058400f8abb00da03dc011406d804e2ff401383ad004e2c140c98ab680b3000c4c1402780b215cc0134059800601b44c88a6100b201b4044893d02d201c40428ace811301b4001899101122982043c99102d223346258a6080db000c0368a89136a021c4ab80898ae609aa043c0cd173902161ac816280e30d340b0845902ed01b62b980a5003d01ae625890880b3323c34a40538382007a027c5770059012e10481411d4101260ec86fb0412011e7d38efb099a3e8a00ec225040e37f200bc0971d3d00560e381e68023138c0d540098956004400b84a901de01a400481c3002a00666b7801e802f12ac25684a70022005c00484a900da32f400e821701ca376405082091e29004625384ad0012)) (q (ReplayFast.packedGroup 6 0x2c003800300d600341f780371e2e2d9425081391e36093426680591dc9006e02380130412001400783f30b82006c45f80f48037011c009820d04120014029800f08ca018433986630ce20f7400182010012007c040816f1802006a00fc04708ca0fbc1fe83f30b82396c1b58e5e8027002c164801309423b148e88f148027013c0058c2d1f4e017c02980470012000c0128fa90dba004c78a80291f32010401580231abe007c00b402b808e017c0298009000600e404b802b023501060078464805705bc89c401f9f3200ec06a8039028a008c00f809280533c5402980470012000c868837b07fa3a8401c8e588027035402f80470012004a012c0d500be011c00480250027016c009803b06f60fd40694025808e10a42ea83d48027002c616805f00a6011c001800500b64344012849d0272004a012c00b1d420b24762804b20da049a011ce57041a396200fc3ff01a5004e70d80128017003c027801f00a6002c00880230276038c12285eb0265008e00f80531cca1284023804d001602d405180b71152016c01582390091004e02481f48017007c0a58e65000601bc1828047001201340c0801900260014102800b0045004e02388a90a92004c050402380060cf402187d71ace22b200fc04f00a6007c0078047004a0044026802300ee01f402080828047007c0128009009a011c007802900ba21cc0118aa880bb007c023800304020094004807f0053204c0d08810803f01340238009003e00a40398042805300a4012819d0046141a00fc029004a1884180801f0046193200fc003009a002400f4029808e01340048011011e00a404a805d010d00a6004808f009a00940078047002201a4011806d00ea01c40448d730a32019452e8029011901d602381ea80db07ac00c4069800601e42438045840a172200fc33d003e2942012c091008a0134023803f001e00945f382050d8100960268047001e01b403a8045007e02440ce813d00d200240128029014a249451580a70d09029664b8d6712b100a60048028804b0024012406d807e119403680048053013400180288123011c048805310f9024602980090342218a034c04700ea000c4eb85190006002403489b680eb011c00880750012014c42d81a110ed01ee0218b8d12a60814002812308c901d6008800317ba277c00480911721011600880030012011c029808f008a01ec03a80770123029c39240458012023c02e8044810b031c042401980060024029801880e70684519402981220ef47558072804700a4011401580060052050c0530275027e236874b05a9005600a8154813b0054201409b802a1e8a04cc015233d001e3138006812b0054573408f802a05a2046c0151599022e00a8314811300545784087802a2b92042c0150531020e00a883080fb0054414407b802a262a03cc015131d01de00a882c80eb00545764071802a2be2032c0151275011600a8af4807718c4003402d802a20da002c0070afe001c25c80070962001c00a8f19001200147528003005a00ec1d580451f3a029c2ba8786808b0d3400380150aea15b43ec874504b500ee0028ebd00763c6400480051d4a00b470080451cba001c019857500c20dec0328672808b00ec00386310aea00246a5837b0802034a01dc0051d7a04aa002c0e9000600b41008d4b006e016c3cf8217043239741088f431f1200040028a51052d00de03c90d1000e18bc29d80dc805b3c640238003005a38040a290231d4a056c02d402d800e000c09e802d027e3a9402284b51dd63e243cf8e5d00123ccc06584b11d92084410b803700023d0c7ce8fa5035207dc01d8333044e2fbc142402d800e000c78c813d00de3a9400484b1096a007c3cf8199033a397410b8219005901be06c80091e6501b61028b6e80d73c546ec820d1e2500fe00480070aea010c5e580a7000e15b43a28bce8037001c00d84b10085006e00a8007003605a40cd84b9004b000c08d88091d05006e007801502d2066c00d80248033005400c4025802a05a471c8a868033201400c401b802a001c0b4819b007d005602980070afe00542ba857b00120094001811b00d63a94036820500362a1c55180a70eca2ac200dc06b0d2a006a036c00900d6013400d85f3008501ae003857f0af600240268011004a000c01e87db10122014020c20521b9005600380150012013425c81ec802b0134003865311520fa40038465002a0f4c50683fd115210cc0128627008209143c7806f0e960c9c035853b06ee034482b806d01ce0592035c327004a0024371904702ca08ac035406f800e000c0128465002a0104122878f0c4e0b241f783fd07a622a400484330172103c2138429045e035c03682150ada15d410786e30002047c00581df01521dda036c007004a000c004806b0a8214ec04c812d0016224c44b90dd0aca2242035c34d004a000c00486e3208e047c7b8800b0132223c4f2888c808300541e98040802b001c3298fbd11521194012806b1a520fc45a0801480d701ac07f80c722a2001a035c8a9004a1c1c0609001002b035c00a81aa80cf3cfc79e820d1bc90176053874480b307ec24280e0804b001c329832f0432009202bc37b00ad00960038047001200942ba837b0d9e013402bc46500b500960038653065e091c00385750ca6431c2b68053001201f431280031b62) (q (ReplayFast.packedGroup 4 0x7ba00ac0530016004c004800318aa22240288021026e121446d88cf0dd206540454013800e005c6f28dfd048a003c02980470012000c01d801308b600dc02d806b08ca0fcc4548123045a02142e0808b1bea37dc7028df908420c72002c019007a19541028e0507920012009c007002e36ac01d8de5048a003c02980470012000c027805702460054009820f037a37dc6fa8237122601ec07887ee8027005c00780470016086c016809d0136027c04c82df0942004a00ac017001e001c00a821b013a018a00ac007002e379400780530012000c1078df7037a37d411b80150fe625540788916802b000c0048053002a43743fb895916ea246a00ac053008e002400e8205002a1faa00bc0530012000c005821109fe3ccc00080470f3e086400d8189002d006e00582c91d3238743578e8e802f003c00c8053008e0024001803d0caa0112009c007008e380c3ae8e051bf2191c01f400781aa017c02980470006001c0198013000a016c01b80268027002c0078031006a00cc01780d500a6011c004800308ca004c1fe83fb2262391c506845b086e4342009c0d500be014c02380090006005c03380230076013c22d810302f9001e0238013041a0824002801b000e05140048015033a124c047400d8006056c0c4400781aa017c02980470012) (ReplayFast.packedGroup 2 0x9a00440098217001e001c02980470012000c00a8dab000a004c02380090002016c00b85410dc50006003800b002a36ac0078047059211946ec83dd000237ec1fe800d1b3a09746de4001800e003c02383f30b8238146fe84210026082c000911f0ab9005e001805b059a150402a904716a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35414 : (runProg 6 (evenMask 217) (s35414,get4 s35414 0) p35414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h92 h93 h94 h99 h107 h108 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s35414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z950 84),(R (R Z5430 u93 93) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨(R u121 Z2954 121),(R (R Z6843 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R Z4898 u117 117),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1212,(R (R Z5541 u93 93) u127 127),Z1212,Z1212⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6202,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3375,(R Z7070 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z473,(R Z5049 u60 60),Z473,Z473⟩,⟨Z1560,(R (R Z5648 u60 60) u117 117),Z1560,Z1560⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3754,(R Z7370 u99 99),Z3754,Z3754⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5332 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1762,Z5771,Z1762,Z1762⟩,⟨(R u116 Z2713 116),(R Z6652 u99 99),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z4482,Z7659,Z4482,Z4482⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4824 u60 60) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,Z5459,Z1041,Z1041⟩,⟨(R u7 Z1996 7),Z6012,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z6894 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4949,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R (R Z5571 u93 93) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6262,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3427,(R (R (R Z7130 u28 28) u92 92) u99 99),Z3427,Z3427⟩⟩,⟨⟨Z492,(R Z5218 u117 117),Z492,Z492⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5670 u60 60),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2521 57),(R (R Z6494 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z4022,(R Z7455 u80 80),Z4022,Z4022⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5366,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z5819 u117 117),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨Z2825,Z6725,Z2825,Z2825⟩,⟨Z4578,(R (R Z7747 u28 28) u92 92),Z4578,Z4578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4844,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5500,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2041,Z6078,Z2041,Z2041⟩,⟨Z3228,(R (R Z6939 u80 80) u99 99),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z364 71),Z4979,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5594 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u108 Z2282 108),(R Z6318 u80 80),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3501,(R (R Z7248 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z548,Z5247,Z548,Z548⟩,⟨(R u65 Z1692 65),(R Z5701 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R Z4120 u127 127),(R (R Z7525 u28 28) u92 92),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5395 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u5 5),(R Z5836 u127 127),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2876 u127 127),(R Z6757 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4706 u127 127),(R Z7779 u99 99),(R Z4706 u127 127),(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4866 u60 60),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1165 71),(R (R Z5519 u60 60) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,Z6136,Z2072,Z2072⟩,⟨Z3319,Z7003,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R Z5020 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),(R Z5630 u60 60),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2347,Z6372,Z2347,Z2347⟩,⟨Z3610,(R Z7294 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z629,(R Z5290 u60 60),Z629,Z629⟩,⟨Z1739,(R Z5741 u60 60),Z1739,Z1739⟩,⟨(R Z2665 u99 99),Z6592,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z4368 u127 127),(R (R Z7596 u28 28) u92 92),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩,⟨⟨(R u84 Z903 84),(R Z5412 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1928,(R (R Z5858 u60 60) u117 117),Z1928,Z1928⟩,⟨(R u116 Z2921 116),(R Z6792 u80 80),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4749 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4798 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z5437,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1974 u110 110),(R Z5972 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2958 121),(R Z6849 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z288,(R Z4923 u93 93),Z288,Z288⟩,⟨(R u84 Z1219 84),(R (R Z5549 u60 60) u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z6212,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,(R (R Z7075 u80 80) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z480,(R Z5054 u60 60),Z480,Z480⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5652 u60 60) u127 127),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6448,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3821,(R (R (R Z7401 u28 28) u80 80) u92 92),Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5345,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1771,(R Z5777 u60 60),Z1771,Z1771⟩,⟨Z2738,Z6664,Z2738,Z2738⟩,⟨Z4490,(R (R Z7692 u28 28) u92 92),Z4490,Z4490⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5471 u60 60),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u71 Z2013 71),Z6036,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6919,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4953,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1265 121),(R (R Z5577 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6270,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3443,(R (R Z7136 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z5223 u93 93),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R Z1654 u92 92) u94 94),(R Z5686 u127 127),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u121 Z2547 121),Z6504,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4044 u60 60),(R Z7467 u80 80),(R Z4044 u60 60),(R Z4044 u60 60)⟩⟩,⟨⟨(R u1 Z814 1),Z5374,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5823,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2830,Z6735,Z2830,Z2830⟩,⟨Z4630,(R (R (R Z7753 u28 28) u92 92) u99 99),Z4630,Z4630⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4848 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5505 u117 117) u127 127),Z1108,Z1108⟩,⟨(R Z2052 u8 8),Z6090,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6950,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4987 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1341,Z5598,Z1341,Z1341⟩,⟨Z2306,(R Z6328 u80 80),Z2306,Z2306⟩,⟨Z3517,(R (R Z7252 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u108 Z576 108),(R Z5256 u60 60),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1704 65),(R Z5705 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,(R (R Z6550 u28 28) u92 92),Z2626,Z2626⟩,⟨(R Z4248 u60 60),Z7538,(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩,⟨⟨Z884,(R Z5399 u117 117),Z884,Z884⟩,⟨Z1898,(R Z5841 u60 60),Z1898,Z1898⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6765,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨(R (R Z4732 u60 60) u127 127),Z7786,(R (R Z4732 u60 60) u127 127),(R (R Z4732 u60 60) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4880,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1172 71),(R Z5525 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2079,Z6148,Z2079,Z2079⟩,⟨Z3323,Z7024,Z3323,Z3323⟩⟩,⟨⟨Z440,(R Z5032 u117 117),Z440,Z440⟩,⟨Z1393,Z5635,Z1393,Z1393⟩,⟨Z2409,Z6382,Z2409,Z2409⟩,⟨Z3633,(R Z7299 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R Z649 u93 93),(R Z5301 u60 60),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1746,(R Z5746 u127 127),Z1746,Z1746⟩,⟨(R u116 Z2697 116),Z6608,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨(R Z4392 u93 93),Z7607,(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩,⟨⟨Z908,(R Z5416 u127 127),Z908,Z908⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z5862 u60 60) u127 127),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),(R (R Z6808 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5442 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1981 7),Z5988,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6864 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,Z4932,Z293,Z293⟩,⟨Z1224,(R Z5561 u93 93),Z1224,Z1224⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6232,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3388,Z7089,Z3388,Z3388⟩⟩,⟨⟨Z484,Z5201,Z484,Z484⟩,⟨(R (R Z1601 u93 93) u127 127),Z5660,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2488,Z6464,Z2488,Z2488⟩,⟨Z3866,(R (R (R Z7444 u28 28) u80 80) u92 92),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z748 71),(R Z5350 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5782 u127 127),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6688,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4506 u60 60),(R (R Z7735 u28 28) u92 92),(R Z4506 u60 60),(R Z4506 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5487 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2024 u99 99),Z6052,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6924,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4964 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R Z5581 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6292,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3469,Z7162,Z3469,Z3469⟩⟩,⟨⟨Z525,(R (R Z5233 u60 60) u93 93),Z525,Z525⟩,⟨Z1659,Z5693,Z1659,Z1659⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6514,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4076,(R (R Z7491 u28 28) u92 92),Z4076,Z4076⟩⟩,⟨⟨(R u1 Z828 1),(R Z5378 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 Z1862 108),(R Z5828 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2837,Z6743,Z2837,Z2837⟩,⟨(R Z4646 u127 127),(R (R Z7760 u28 28) u92 92),(R Z4646 u127 127),(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4856,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R Z5510 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2057,Z6108,Z2057,Z2057⟩,⟨(R u126 Z3301 126),(R (R Z6982 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4995,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5610,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6348 u80 80),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3524,(R Z7265 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z599,Z5271,Z599,Z599⟩,⟨Z1720,(R Z5713 u117 117),Z1720,Z1720⟩,⟨Z2632,(R (R Z6566 u28 28) u92 92),Z2632,Z2632⟩,⟨Z4320,Z7572,Z4320,Z4320⟩⟩,⟨⟨(R u84 Z891 84),(R Z5404 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1918 u117 117),(R (R Z5848 u60 60) u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 Z2905 116),Z6771,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z4739,Z7816,Z4739,Z4739⟩⟩⟩,⟨⟨⟨Z189,Z4884,Z189,Z189⟩,⟨Z1182,(R Z5529 u93 93),Z1182,Z1182⟩,⟨Z2083,(R Z6176 u80 80),Z2083,Z2083⟩,⟨Z3351,(R Z7053 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z456,Z5036,Z456,Z456⟩,⟨Z1464,Z5640,Z1464,Z1464⟩,⟨(R (R Z2427 u15 15) u43 43),Z6400,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3645,(R (R Z7322 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z653,(R Z5306 u127 127),Z653,Z653⟩,⟨Z1753,(R (R Z5752 u60 60) u127 127),Z1753,Z1753⟩,⟨(R u116 Z2703 116),Z6626,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R (R Z4418 u93 93) u127 127),(R (R Z7633 u28 28) u92 92),(R (R Z4418 u93 93) u127 127),(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨Z917,(R Z5420 u93 93),Z917,Z917⟩,⟨Z1953,(R Z5866 u60 60),Z1953,Z1953⟩,⟨(R u57 Z2946 57),Z6813,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4813 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5452 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1990 7),Z5998,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6882,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z297,Z4944,Z297,Z297⟩,⟨Z1232,(R (R Z5565 u93 93) u127 127),Z1232,Z1232⟩,⟨(R Z2187 u110 110),Z6248,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3415,(R (R Z7118 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨Z488,(R Z5206 u60 60),Z488,Z488⟩,⟨(R (R Z1605 u93 93) u127 127),Z5666,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6476,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3992,(R (R (R Z7448 u28 28) u80 80) u92 92),Z3992,Z3992⟩⟩,⟨⟨Z771,(R Z5359 u117 117),Z771,Z771⟩,⟨Z1822,(R Z5786 u60 60),Z1822,Z1822⟩,⟨(R u126 Z2815 126),Z6715,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4528,(R (R (R Z7741 u28 28) u92 92) u99 99),Z4528,Z4528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4839,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5496,Z1079,Z1079⟩,⟨Z2033,Z6068,Z2033,Z2033⟩,⟨(R u126 Z3200 126),(R Z6934 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4971 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5585 u93 93) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6308 u80 80),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3488,(R (R (R Z7192 u28 28) u80 80) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u107 Z538 107),(R Z5243 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1672 1),(R Z5697 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2587 116),Z6532,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z4098,Z7513,Z4098,Z4098⟩⟩,⟨⟨(R u65 Z845 65),Z5391,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R Z5832 u117 117),Z1876,Z1876⟩,⟨(R Z2849 u23 23),Z6750,(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨Z4682,Z7771,Z4682,Z4682⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5515 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2068,Z6124,Z2068,Z2068⟩,⟨(R u126 Z3306 126),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5015,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R Z5616 u127 127),Z1381,Z1381⟩,⟨(R Z2342 u110 110),(R (R Z6362 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3550,(R Z7273 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5276 u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1729,(R Z5730 u60 60),Z1729,Z1729⟩,⟨(R u116 Z2640 116),(R Z6576 u99 99),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4344,(R (R (R Z7590 u28 28) u92 92) u99 99),Z4344,Z4344⟩⟩,⟨⟨Z897,(R Z5408 u117 117),Z897,Z897⟩,⟨(R Z1922 u117 117),Z5854,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2914,(R (R (R Z6783 u28 28) u80 80) u92 92),Z2914,Z2914⟩,⟨Z4745,Z7834,Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4890 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5534 u93 93),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6192,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3357,Z7059,Z3357,Z3357⟩⟩,⟨⟨Z467,Z5042,Z467,Z467⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5644,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2434 107),(R (R Z6412 u28 28) u92 92),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3661,(R (R Z7354 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5310 u60 60),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1758,(R Z5766 u60 60),Z1758,Z1758⟩,⟨(R u116 Z2709 116),(R Z6634 u99 99),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨(R Z4468 u127 127),(R (R Z7647 u28 28) u92 92),(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5426 u93 93),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1960,(R (R Z5870 u117 117) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2950 121),(R (R Z6839 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4795 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),Z5431,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1971 u110 110),Z5960,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2955 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z4899 u60 60) u117 117),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u84 Z1213 84),(R Z5544 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6206 u99 99),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3376,(R (R (R Z7072 u28 28) u80 80) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z476,(R Z5050 u127 127),Z476,Z476⟩,⟨Z1566,(R (R Z5649 u117 117) u127 127),Z1566,Z1566⟩,⟨Z2463,Z6432,Z2463,Z2463⟩,⟨Z3756,(R Z7377 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5338 u60 60) u93 93),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1763,(R Z5772 u60 60),Z1763,Z1763⟩,⟨Z2731,Z6654,Z2731,Z2731⟩,⟨Z4484,(R (R Z7688 u28 28) u92 92),Z4484,Z4484⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4825 u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5460 u117 117),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u7 Z1997 7),Z6020,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6895,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4950 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R Z5574 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6264,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3428,(R (R Z7131 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z493,(R Z5220 u60 60),Z493,Z493⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5671 u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R (R Z6496 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4024,(R Z7456 u80 80),Z4024,Z4024⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5369 u117 117),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R u108 Z1855 108),Z5820,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2826,Z6731,Z2826,Z2826⟩,⟨(R Z4582 u60 60),(R (R (R Z7748 u28 28) u92 92) u99 99),(R Z4582 u60 60),(R Z4582 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4845 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5501 u60 60),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2042,Z6080,Z2042,Z2042⟩,⟨Z3229,(R Z6940 u80 80),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z366 71),Z4983,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5595,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u108 Z2286 108),(R Z6320 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3503,(R (R Z7249 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨Z551,Z5252,Z551,Z551⟩,⟨(R u65 Z1694 65),(R Z5702 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2611,Z2611⟩,⟨(R Z4200 u93 93),(R (R Z7526 u28 28) u92 92),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z864,(R Z5396 u127 127),Z864,Z864⟩,⟨(R Z1894 u5 5),(R (R Z5837 u60 60) u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6759,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4716 u60 60) u117 117),(R Z7781 u99 99),(R (R Z4716 u60 60) u117 117),(R (R Z4716 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4867 u127 127),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u71 Z1167 71),(R (R Z5520 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,Z6138,Z2076,Z2076⟩,⟨Z3320,Z7004,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z427 65),Z5029,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),(R Z5631 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,(R Z6374 u99 99),Z2401,Z2401⟩,⟨Z3611,(R Z7295 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z632,Z5292,Z632,Z632⟩,⟨Z1740,(R Z5742 u127 127),Z1740,Z1740⟩,⟨(R u116 Z2693 116),Z6600,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4374 u93 93),Z7597,(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5413 u60 60) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,(R (R Z5859 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u116 Z2923 116),Z6793,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4799 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5438,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1975 u110 110),Z5976,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2959 121),Z6851,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,Z4925,Z289,Z289⟩,⟨(R u84 Z1220 84),(R (R Z5550 u93 93) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,Z6214,Z2136,Z2136⟩,⟨Z3384,(R Z7076 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z481,(R Z5055 u127 127),Z481,Z481⟩,⟨Z1584,Z5656,Z1584,Z1584⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z6452,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3823,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z742 71),Z5347,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5779 u117 117),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6670,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4494,Z7697,Z4494,Z4494⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4832,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z5472 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2018 71),Z6040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4955,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z5578 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6272,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3445,(R Z7145 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R Z5227 u93 93),(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R Z5689 u117 117),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2548 121),(R Z6506 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4048 u127 127),(R (R Z7468 u80 80) u99 99),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩,⟨⟨(R u1 Z817 1),Z5375,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1859 108),Z5825,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2831,(R (R Z6738 u28 28) u92 92),Z2831,Z2831⟩,⟨Z4632,(R (R Z7754 u28 28) u92 92),Z4632,Z4632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4849,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5506 u60 60),Z1114,Z1114⟩,⟨(R Z2053 u8 8),Z6092,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z6961 u28 28) u92 92),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z387,Z4988,Z387,Z387⟩,⟨Z1352,Z5601,Z1352,Z1352⟩,⟨Z2308,(R Z6330 u80 80),Z2308,Z2308⟩,⟨Z3519,(R (R Z7254 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u108 Z581 108),(R Z5257 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1706 u99 99),(R Z5706 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2629,(R (R Z6552 u28 28) u92 92),Z2629,Z2629⟩,⟨Z4266,(R Z7546 u99 99),Z4266,Z4266⟩⟩,⟨⟨(R Z885 u20 20),Z5400,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1899,(R Z5842 u127 127),Z1899,Z1899⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6766,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨Z4736,Z7788,Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4881 u60 60),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1174 71),(R Z5526 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2080,Z6150,Z2080,Z2080⟩,⟨Z3325,Z7037,Z3325,Z3325⟩⟩,⟨⟨Z446,Z5033,Z446,Z446⟩,⟨Z1458,(R Z5636 u60 60),Z1458,Z1458⟩,⟨Z2415,Z6384,Z2415,Z2415⟩,⟨Z3641,(R (R Z7300 u80 80) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R Z650 u93 93),(R Z5303 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1749,(R (R Z5748 u60 60) u117 117),Z1749,Z1749⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6610,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨(R Z4396 u93 93),(R Z7612 u99 99),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩,⟨⟨Z909,(R (R Z5417 u60 60) u127 127),Z909,Z909⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5863 u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),Z6810,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4807,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),Z5444,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1984 7),(R (R Z5990 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6866 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,Z4934,Z294,Z294⟩,⟨(R u84 Z1225 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6236 u80 80),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3390,(R (R Z7097 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z485,Z5203,Z485,Z485⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5661 u60 60),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u108 Z2497 108),(R Z6468 u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3868,(R (R (R Z7445 u28 28) u80 80) u92 92),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z749 71),Z5352,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5783 u117 117),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u126 Z2809 126),Z6706,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4510 u127 127),(R (R Z7736 u28 28) u92 92),(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4836 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5488,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2030,Z6056,Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6925 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4965 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1282 u93 93),(R (R (R Z5582 u60 60) u93 93) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6296 u80 80),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3470,Z7164,Z3470,Z3470⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5234 u93 93) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u1 Z1663 1),(R Z5694 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6516,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4080,Z7495,Z4080,Z4080⟩⟩,⟨⟨(R u1 Z830 1),Z5379,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1863 116),Z5829,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2839,Z6745,Z2839,Z2839⟩,⟨(R Z4648 u127 127),(R (R Z7762 u28 28) u92 92),(R Z4648 u127 127),(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4857 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),(R Z5511 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2058,(R Z6112 u80 80),Z2058,Z2058⟩,⟨(R u126 Z3303 126),Z6983,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5000 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5612,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6352,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩,⟨⟨Z606,Z5272,Z606,Z606⟩,⟨Z1723,Z5714,Z1723,Z1723⟩,⟨Z2633,(R (R Z6568 u28 28) u92 92),Z2633,Z2633⟩,⟨Z4322,(R (R Z7578 u28 28) u92 92),Z4322,Z4322⟩⟩,⟨⟨(R u84 Z892 84),Z5405,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1919,(R Z5850 u60 60),Z1919,Z1919⟩,⟨(R u116 Z2909 116),(R Z6772 u99 99),(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨Z4741,(R Z7818 u99 99),Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4886,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,(R (R Z5530 u60 60) u93 93),Z1197,Z1197⟩,⟨(R u57 Z2089 57),Z6180,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩,⟨⟨Z459,Z5037,Z459,Z459⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5641 u60 60),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2428 107),Z6404,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3647,Z7326,Z3647,Z3647⟩⟩,⟨⟨Z654,(R Z5307 u117 117),Z654,Z654⟩,⟨Z1755,Z5762,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6628,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R (R Z4420 u93 93) u127 127),(R (R Z7643 u28 28) u92 92),(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨Z932,(R Z5421 u93 93),Z932,Z932⟩,⟨Z1954,(R Z5867 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z6815,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4814 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5453 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1992 7),(R Z6002 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6889,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z298,Z4946,Z298,Z298⟩,⟨Z1235,(R Z5566 u93 93),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6252,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3422,Z7122,Z3422,Z3422⟩⟩,⟨⟨Z489,(R Z5207 u127 127),Z489,Z489⟩,⟨Z1606,Z5667,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6482,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z3996 u93 93),(R (R (R Z7450 u28 28) u80 80) u92 92),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z774,Z5360,Z774,Z774⟩,⟨Z1825,(R Z5787 u127 127),Z1825,Z1825⟩,⟨(R u126 Z2816 126),(R Z6716 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4548 u60 60),(R (R Z7742 u28 28) u92 92),(R Z4548 u60 60),(R Z4548 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4841,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5497 u60 60),Z1082,Z1082⟩,⟨Z2035,Z6070,Z2035,Z2035⟩,⟨(R u126 Z3201 126),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4976 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5586 u60 60) u93 93) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 Z2279 108),(R (R (R Z6310 u28 28) u80 80) u92 92),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3489,(R Z7196 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z540,Z5244,Z540,Z540⟩,⟨(R u1 Z1674 1),(R Z5698 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2589 116),(R (R Z6534 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨(R Z4108 u117 117),(R (R Z7522 u28 28) u92 92),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u65 Z847 65),Z5392,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R (R Z5833 u60 60) u117 117),Z1879,Z1879⟩,⟨(R (R Z2872 u117 117) u127 127),Z6751,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4686 u60 60),Z7775,(R Z4686 u60 60),(R Z4686 u60 60)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5516 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,Z6128,Z2069,Z2069⟩,⟨(R Z3315 u127 127),(R (R Z6995 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z5016,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5625,Z1384,Z1384⟩,⟨(R Z2344 u110 110),(R (R Z6364 u28 28) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3551,Z7278,Z3551,Z3551⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5285,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1732,(R Z5731 u127 127),Z1732,Z1732⟩,⟨(R u116 Z2643 116),Z6580,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z4350,(R (R Z7591 u28 28) u92 92),Z4350,Z4350⟩⟩,⟨⟨Z899,Z5409,Z899,Z899⟩,⟨(R Z1923 u117 117),(R Z5855 u60 60),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z2916 116),(R Z6784 u80 80),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z4746,Z7841,Z4746,Z4746⟩⟩⟩,⟨⟨⟨Z247,(R Z4892 u60 60),Z247,Z247⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5537 u93 93),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u121 Z2115 121),(R (R Z6194 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z7060,Z3359,Z3359⟩⟩,⟨⟨Z469,(R Z5045 u60 60),Z469,Z469⟩,⟨Z1553,(R Z5645 u60 60),Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z6416,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3663,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5312 u60 60) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1759,(R Z5767 u127 127),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6636 u99 99),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z4472,(R (R Z7651 u28 28) u92 92),Z4472,Z4472⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5427 u93 93) u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1962,(R (R (R Z5871 u60 60) u117 117) u127 127),Z1962,Z1962⟩,⟨(R u121 Z2951 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4796,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5433,Z969,Z969⟩,⟨(R Z1972 u110 110),Z5964,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2956 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z4901 u60 60),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u84 Z1215 84),(R Z5545 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6208 u99 99),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3378,(R Z7073 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z478,(R (R Z5052 u60 60) u117 117),Z478,Z478⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5650 u60 60),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6438,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3757,(R Z7378 u99 99),Z3757,Z3757⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5340,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1764,(R Z5773 u127 127),Z1764,Z1764⟩,⟨Z2732,Z6656,Z2732,Z2732⟩,⟨Z4486,(R (R (R Z7690 u28 28) u92 92) u99 99),Z4486,Z4486⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5462 u60 60),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u71 Z2007 71),Z6028,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6901,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4951 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R (R Z5575 u60 60) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6266 u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3430,(R (R Z7132 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z496,(R Z5221 u127 127),Z496,Z496⟩,⟨Z1641,Z5684,Z1641,Z1641⟩,⟨(R u121 Z2541 121),Z6500,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4038,(R Z7460 u80 80),Z4038,Z4038⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z5370,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u116 Z1856 116),(R Z5821 u60 60),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2827,Z6732,Z2827,Z2827⟩,⟨(R Z4584 u60 60),(R (R (R Z7749 u28 28) u92 92) u99 99),(R Z4584 u60 60),(R Z4584 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4846,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5502 u127 127),Z1103,Z1103⟩,⟨Z2044,Z6082,Z2044,Z2044⟩,⟨Z3230,(R Z6941 u80 80),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z367 71),Z4985,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1339 u94 94),(R Z5596 u60 60),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2294 108),(R (R Z6322 u80 80) u99 99),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3505,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3505,Z3505⟩⟩,⟨⟨Z557,Z5253,Z557,Z557⟩,⟨(R u65 Z1695 65),(R (R Z5703 u60 60) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R (R Z6546 u28 28) u92 92),Z2613,Z2613⟩,⟨Z4224,(R (R Z7530 u28 28) u92 92),Z4224,Z4224⟩⟩,⟨⟨Z873,Z5397,Z873,Z873⟩,⟨(R Z1895 u5 5),Z5838,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2878,Z6761,Z2878,Z2878⟩,⟨(R Z4722 u60 60),Z7782,(R Z4722 u60 60),(R Z4722 u60 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4877,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1169 71),(R Z5521 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2077,(R Z6142 u99 99),Z2077,Z2077⟩,⟨Z3321,(R Z7016 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),Z5030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),Z5632,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2403,(R Z6376 u99 99),Z2403,Z2403⟩,⟨Z3613,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R Z646 u93 93),(R Z5296 u60 60),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1743,(R Z5743 u117 117),Z1743,Z1743⟩,⟨(R u116 Z2694 116),(R Z6602 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4376 u93 93),Z7604,(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5414 u117 117) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1937,(R Z5860 u60 60),Z1937,Z1937⟩,⟨Z2924,(R (R Z6796 u28 28) u92 92),Z2924,Z2924⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4800,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1002 84),(R Z5439 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1976 u110 110),Z5980,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2960 121),Z6853,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,Z4927,Z290,Z290⟩,⟨(R u84 Z1221 84),(R Z5559 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6216,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3385,(R Z7077 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z482,(R (R Z5056 u60 60) u127 127),Z482,Z482⟩,⟨Z1585,Z5658,Z1585,Z1585⟩,⟨(R u108 Z2485 108),(R (R Z6456 u28 28) u92 92),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3824,(R Z7417 u80 80),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z745 71),(R Z5348 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1788 u3 3),Z5780,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6672,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4498 u117 117),(R (R Z7733 u28 28) u92 92),(R Z4498 u117 117),(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),Z5483,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R Z6044 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6922 u28 28) u92 92),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4959,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R (R Z5579 u60 60) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6276,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3446,Z7147,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R Z5230 u93 93),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5690,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2556 u117 117),(R Z6508 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4056,(R Z7474 u80 80),Z4056,Z4056⟩⟩,⟨⟨(R u1 Z823 1),Z5376,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1860 116),(R Z5826 u60 60),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2833,Z6740,Z2833,Z2833⟩,⟨(R Z4636 u117 117),(R (R Z7756 u28 28) u92 92),(R Z4636 u117 117),(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4852,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R (R Z5508 u60 60) u127 127),Z1115,Z1115⟩,⟨(R Z2054 u8 8),Z6100,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6965,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4989 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5605,Z1358,Z1358⟩,⟨Z2310,(R Z6332 u80 80),Z2310,Z2310⟩,⟨Z3521,(R (R Z7256 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u108 Z587 108),(R Z5266 u60 60),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1712,(R (R Z5707 u60 60) u127 127),Z1712,Z1712⟩,⟨Z2630,(R (R Z6558 u28 28) u92 92),Z2630,Z2630⟩,⟨Z4304,Z7552,Z4304,Z4304⟩⟩,⟨⟨(R Z887 u20 20),(R Z5401 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1902,(R Z5845 u60 60),Z1902,Z1902⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z6769 u28 28) u92 92),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨(R Z4737 u93 93),Z7790,(R Z4737 u93 93),(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4882 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1175 71),(R Z5527 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2081,Z6152,Z2081,Z2081⟩,⟨Z3326,(R (R Z7043 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z452,(R Z5034 u60 60),Z452,Z452⟩,⟨Z1459,Z5638,Z1459,Z1459⟩,⟨(R (R Z2423 u15 15) u43 43),Z6390,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3642,(R Z7301 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z651 u93 93),Z5304,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1750,(R Z5750 u60 60),Z1750,Z1750⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6612,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z4412 u93 93),(R Z7613 u99 99),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩,⟨⟨Z910,(R Z5418 u93 93),Z910,Z910⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z5864 u60 60) u117 117),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),(R Z6811 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4811 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5448,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1986 7),(R (R Z5992 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6871,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,(R Z4935 u60 60),Z295,Z295⟩,⟨(R u84 Z1226 84),(R Z5563 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2166 108),Z6240,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3412,Z7101,Z3412,Z3412⟩⟩,⟨⟨Z486,(R Z5204 u117 117),Z486,Z486⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5662 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6472,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3976,(R (R (R (R Z7446 u28 28) u80 80) u92 92) u99 99),Z3976,Z3976⟩⟩,⟨⟨(R u71 Z751 71),Z5357,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R (R Z5784 u60 60) u117 117),Z1818,Z1818⟩,⟨(R u126 Z2812 126),Z6708,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4516,(R (R Z7738 u28 28) u92 92),Z4516,Z4516⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4837 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5492 u60 60),Z1076,Z1076⟩,⟨Z2031,Z6060,Z2031,Z2031⟩,⟨(R u126 Z3195 126),Z6926,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4966 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1288,Z1288⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6300 u80 80),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3471,(R Z7173 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u107 Z529 107),Z5235,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u1 Z1666 1),Z5695,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6522,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4092,(R (R Z7502 u28 28) u92 92),Z4092,Z4092⟩⟩,⟨⟨(R u65 Z840 65),(R Z5380 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5830 u60 60),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2842,Z6748,Z2842,Z2842⟩,⟨Z4650,(R Z7769 u99 99),Z4650,Z4650⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R Z5513 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2059,Z6116,Z2059,Z2059⟩,⟨(R u126 Z3304 126),(R (R Z6992 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5010 u60 60),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1367 u155 155),Z5614,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6356,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3546,Z7267,Z3546,Z3546⟩⟩,⟨⟨Z609,Z5274,Z609,Z609⟩,⟨Z1724,(R Z5715 u60 60),Z1724,Z1724⟩,⟨(R (R Z2634 u52 52) u179 179),Z6572,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨Z4332,(R (R Z7588 u28 28) u92 92),Z4332,Z4332⟩⟩,⟨⟨(R u84 Z894 84),(R Z5406 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1920 u117 117),(R (R Z5852 u60 60) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2910 116),(R Z6779 u80 80),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4743,(R Z7820 u99 99),Z4743,Z4743⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4887 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z5531 u93 93) u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2100 57),Z6184,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩,⟨⟨Z461,Z5039,Z461,Z461⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5642 u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2429,Z6408,Z2429,Z2429⟩,⟨Z3649,Z7337,Z3649,Z3649⟩⟩,⟨⟨Z657,(R (R Z5308 u60 60) u117 117),Z657,Z657⟩,⟨Z1756,(R Z5764 u117 117),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6630 u99 99),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4422,(R (R (R Z7645 u28 28) u92 92) u99 99),Z4422,Z4422⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5423 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1956,(R (R Z5868 u60 60) u127 127),Z1956,Z1956⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z6819 u28 28) u92 92),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4782 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4816 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5454,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z6004 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6891 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z4947,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R u57 Z1239 57),(R Z5567 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z6256 u28 28) u92 92),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3424,(R (R Z7128 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z490,(R Z5208 u93 93),Z490,Z490⟩,⟨Z1614,(R Z5668 u117 117),Z1614,Z1614⟩,⟨(R u57 Z2515 57),Z6484,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4002,(R (R (R Z7452 u28 28) u80 80) u92 92),Z4002,Z4002⟩⟩,⟨⟨Z777,(R Z5361 u60 60),Z777,Z777⟩,⟨Z1831,(R (R Z5788 u60 60) u127 127),Z1831,Z1831⟩,⟨(R u126 Z2818 126),(R (R Z6721 u28 28) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4562,(R (R Z7743 u28 28) u92 92),Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4842,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R Z5498 u127 127),Z1088,Z1088⟩,⟨Z2036,(R Z6074 u99 99),Z2036,Z2036⟩,⟨(R u126 Z3204 126),(R Z6937 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4977 u60 60) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5588,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2280 108),(R (R (R Z6312 u28 28) u80 80) u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3498,(R (R Z7205 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z546,(R Z5245 u60 60),Z546,Z546⟩,⟨(R u1 Z1677 1),Z5699,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2596,(R (R Z6536 u28 28) u92 92),Z2596,Z2596⟩,⟨Z4112,(R (R Z7523 u28 28) u92 92),Z4112,Z4112⟩⟩,⟨⟨(R u65 Z849 65),(R Z5393 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R (R Z5834 u117 117) u127 127),Z1885,Z1885⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6754 u28 28) u92 92),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4688 u60 60),(R Z7776 u99 99),(R Z4688 u60 60),(R Z4688 u60 60)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4864 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,(R (R Z6130 u28 28) u92 92),Z2070,Z2070⟩,⟨Z3317,(R (R Z6996 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),Z5018,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z5627,Z1386,Z1386⟩,⟨(R Z2345 u110 110),Z6368,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3608,Z7280,Z3608,Z3608⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z5287,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1734,(R Z5736 u60 60),Z1734,Z1734⟩,⟨(R u116 Z2644 116),Z6582,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨(R Z4362 u60 60),(R (R Z7592 u28 28) u92 92),(R Z4362 u60 60),(R Z4362 u60 60)⟩⟩,⟨⟨(R u84 Z901 84),(R Z5410 u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1924,(R Z5856 u127 127),Z1924,Z1924⟩,⟨(R u116 Z2917 116),(R (R Z6786 u80 80) u99 99),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z4893 u127 127),Z267,Z267⟩,⟨(R u84 Z1209 84),(R (R Z5538 u93 93) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),(R (R Z6196 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z7061 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z470,(R Z5047 u117 117),Z470,Z470⟩,⟨Z1554,(R Z5646 u127 127),Z1554,Z1554⟩,⟨(R u107 Z2440 107),Z6420,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3689,(R (R Z7356 u28 28) u92 92),Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5325 u60 60),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1760,Z5768,Z1760,Z1760⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6644 u99 99),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z4474,Z7652,Z4474,Z4474⟩⟩,⟨⟨(R u84 Z945 84),(R Z5428 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1963,(R (R Z5872 u60 60) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2952 121),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4797 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z997 84),Z5435,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1973,Z5968,Z1973,Z1973⟩,⟨(R u121 Z2957 121),Z6848,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,(R (R Z4903 u60 60) u127 127),Z287,Z287⟩,⟨Z1217,(R Z5548 u93 93),Z1217,Z1217⟩,⟨(R u121 Z2126 121),Z6210,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,(R Z7074 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z479,(R (R Z5053 u117 117) u127 127),Z479,Z479⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5651 u127 127),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6440,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3820,Z7383,Z3820,Z3820⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5344,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1768,Z5776,Z1768,Z1768⟩,⟨Z2735,Z6662,Z2735,Z2735⟩,⟨Z4488,(R (R Z7691 u28 28) u92 92),Z4488,Z4488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z5463 u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u71 Z2012 71),Z6032,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R (R Z6907 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4952 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1254 57),(R (R Z5576 u93 93) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6268 u99 99),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3441,(R (R Z7134 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5222 u93 93),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5685 u60 60),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2542 121),Z6502,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4042 u60 60),(R Z7463 u80 80),(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩,⟨⟨Z811,(R Z5371 u60 60),Z811,Z811⟩,⟨Z1857,(R Z5822 u127 127),Z1857,Z1857⟩,⟨Z2828,(R Z6733 u80 80),Z2828,Z2828⟩,⟨Z4624,(R (R (R Z7751 u28 28) u92 92) u99 99),Z4624,Z4624⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4847 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R (R Z5504 u60 60) u117 117),Z1105,Z1105⟩,⟨Z2047,Z6084,Z2047,Z2047⟩,⟨Z3231,(R (R Z6949 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z370 71),Z4986,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5597 u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2295,(R (R Z6324 u80 80) u99 99),Z2295,Z2295⟩,⟨Z3506,(R (R Z7251 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z574,Z5255,Z574,Z574⟩,⟨(R u65 Z1703 65),(R (R Z5704 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,(R (R Z6548 u28 28) u92 92),Z2625,Z2625⟩,⟨Z4228,Z7531,Z4228,Z4228⟩⟩,⟨⟨Z882,Z5398,Z882,Z882⟩,⟨(R Z1897 u5 5),(R Z5839 u117 117),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2888,(R Z6764 u80 80),Z2888,Z2888⟩,⟨(R Z4724 u60 60),Z7784,(R Z4724 u60 60),(R Z4724 u60 60)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4878,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u71 Z1171 71),(R Z5524 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,(R Z6144 u99 99),Z2078,Z2078⟩,⟨Z3322,Z7022,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),Z5031,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u92 92),Z5633,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2404,Z6380,Z2404,Z2404⟩,⟨Z3632,(R Z7298 u80 80),Z3632,Z3632⟩⟩,⟨⟨Z647,Z5300,Z647,Z647⟩,⟨Z1744,(R Z5745 u60 60),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6604 u99 99),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨(R Z4390 u93 93),(R Z7605 u99 99),(R Z4390 u93 93),(R Z4390 u93 93)⟩⟩,⟨⟨Z907,(R Z5415 u60 60),Z907,Z907⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5861 u127 127),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2928,Z6797,Z2928,Z2928⟩,(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5441 u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1977,Z5984,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6855,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,Z4931,Z292,Z292⟩,⟨Z1223,(R Z5560 u93 93),Z1223,Z1223⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6224,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3386,(R (R Z7085 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z483,Z5196,Z483,Z483⟩,⟨(R Z1600 u93 93),(R Z5659 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u108 Z2486 108),Z6460,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3854,(R Z7435 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z746 71),Z5349,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5781 u60 60),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6680,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4502,(R (R (R Z7734 u28 28) u92 92) u99 99),Z4502,Z4502⟩⟩⟩,⟨⟨⟨Z35,(R Z4834 u117 117),Z35,Z35⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5486 u60 60),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6048,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6923,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4961,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R Z5580 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6284,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3447,Z7149,Z3447,Z3447⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z5231 u93 93) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),(R Z5691 u60 60),(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨Z2560,Z6512,Z2560,Z2560⟩,⟨Z4064,(R Z7476 u80 80),Z4064,Z4064⟩⟩,⟨⟨(R u1 Z827 1),Z5377,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5827 u127 127),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2836,(R Z6741 u99 99),Z2836,Z2836⟩,⟨(R Z4644 u60 60),(R (R Z7758 u28 28) u92 92),(R Z4644 u60 60),(R Z4644 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4853,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R Z5509 u93 93),Z1121,Z1121⟩,⟨(R Z2055 u8 8),Z6104,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z6972 u28 28) u92 92),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4990 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,(R Z5606 u60 60),Z1359,Z1359⟩,⟨Z2313,(R Z6340 u80 80),Z2313,Z2313⟩,⟨Z3522,Z7259,Z3522,Z3522⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5270,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1718,Z5710,Z1718,Z1718⟩,⟨Z2631,(R (R Z6560 u28 28) u92 92),Z2631,Z2631⟩,⟨(R Z4308 u60 60),(R (R Z7568 u28 28) u92 92),(R Z4308 u60 60),(R Z4308 u60 60)⟩⟩,⟨⟨(R Z888 u20 20),(R Z5402 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1908,(R Z5846 u127 127),Z1908,Z1908⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6770,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨Z4738,Z7811,Z4738,Z4738⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4883,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1177,(R (R Z5528 u93 93) u117 117),Z1177,Z1177⟩,⟨Z2082,Z6168,Z2082,Z2082⟩,⟨Z3328,Z7048,Z3328,Z3328⟩⟩,⟨⟨Z453,(R Z5035 u127 127),Z453,Z453⟩,⟨Z1461,(R Z5639 u117 117),Z1461,Z1461⟩,⟨(R Z2425 u15 15),Z6392,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3644,(R Z7302 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z652,(R Z5305 u60 60),Z652,Z652⟩,⟨Z1752,(R Z5751 u127 127),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6620,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨(R (R Z4416 u60 60) u93 93),Z7620,(R (R Z4416 u60 60) u93 93),(R (R Z4416 u60 60) u93 93)⟩⟩,⟨⟨Z915,(R Z5419 u93 93),Z915,Z915⟩,⟨Z1951,(R (R Z5865 u117 117) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z6812,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4812 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5450 u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1987 7),Z5996,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6873,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,(R Z4936 u127 127),Z296,Z296⟩,⟨Z1228,(R (R Z5564 u60 60) u93 93),Z1228,Z1228⟩,⟨(R u108 Z2177 108),Z6244,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3413,Z7112,Z3413,Z3413⟩⟩,⟨⟨Z487,Z5205,Z487,Z487⟩,⟨(R Z1604 u127 127),Z5664,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,Z6474,Z2507,Z2507⟩,⟨Z3984,(R (R (R Z7447 u28 28) u80 80) u92 92),Z3984,Z3984⟩⟩,⟨⟨Z770,Z5358,Z770,Z770⟩,⟨Z1819,(R (R Z5785 u117 117) u127 127),Z1819,Z1819⟩,⟨(R u126 Z2813 126),Z6713,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4524,(R (R Z7740 u28 28) u92 92),Z4524,Z4524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4838,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5495 u117 117),Z1077,Z1077⟩,⟨Z2032,(R (R Z6062 u28 28) u92 92),Z2032,Z2032⟩,⟨(R u126 Z3197 126),Z6927,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4968 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5584 u60 60) u93 93),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6304 u80 80),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3472,Z7176,Z3472,Z3472⟩⟩,⟨⟨(R u107 Z535 107),Z5239,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1668 1),(R Z5696 u60 60),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6524,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4096,(R (R Z7512 u28 28) u92 92),Z4096,Z4096⟩⟩,⟨⟨(R u65 Z843 65),(R Z5381 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5831 u127 127),Z1871,Z1871⟩,⟨(R Z2848 u23 23),(R Z6749 u80 80),(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨(R Z4666 u60 60),Z7770,(R Z4666 u60 60),(R Z4666 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z4861,Z87,Z87⟩,⟨(R Z1127 u94 94),(R Z5514 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2067,Z6120,Z2067,Z2067⟩,⟨(R u126 Z3305 126),(R (R Z6993 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z405 1),Z5013,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1379,(R Z5615 u60 60),Z1379,Z1379⟩,⟨Z2336,Z6360,Z2336,Z2336⟩,⟨Z3547,(R Z7272 u99 99),Z3547,Z3547⟩⟩,⟨⟨Z618,(R Z5275 u60 60),Z618,Z618⟩,⟨Z1726,Z5725,Z1726,Z1726⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6574 u99 99),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4340,(R (R Z7589 u28 28) u92 92),Z4340,Z4340⟩⟩,⟨⟨Z895,(R Z5407 u127 127),Z895,Z895⟩,⟨(R Z1921 u117 117),(R Z5853 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z2911 116),(R Z6780 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4744,(R Z7822 u99 99),Z4744,Z4744⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4889,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5532 u93 93),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2102 57),Z6188,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,(R (R Z7058 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z462,(R Z5040 u60 60),Z462,Z462⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5643 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2432 107),(R (R Z6410 u28 28) u92 92),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3651,(R (R Z7353 u28 28) u92 92),Z3651,Z3651⟩⟩,⟨⟨Z663,(R (R Z5309 u117 117) u127 127),Z663,Z663⟩,⟨Z1757,Z5765,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6632 u99 99),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨(R Z4462 u60 60),(R (R Z7646 u28 28) u92 92),(R Z4462 u60 60),(R Z4462 u60 60)⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5425 u93 93),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1957,(R (R Z5869 u60 60) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2949 121),(R (R Z6829 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4783 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4820 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z5456,Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6008,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6892,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4948 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R (R Z5570 u60 60) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6260,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3425,(R (R Z7129 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z491,Z5209,Z491,Z491⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5669,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z6492,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4020,(R Z7453 u80 80),Z4020,Z4020⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5362 u127 127),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z5817,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨(R Z2821 u117 117),(R Z6724 u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4564,(R (R Z7745 u28 28) u92 92),Z4564,Z4564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4843,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5499 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2038,(R Z6076 u99 99),Z2038,Z2038⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6938 u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4978 u93 93) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,Z5592,Z1322,Z1322⟩,⟨(R u108 Z2281 108),(R Z6316 u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3500,(R (R Z7217 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z547,(R Z5246 u127 127),Z547,Z547⟩,⟨(R u1 Z1678 1),(R Z5700 u60 60),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2598 116),(R (R Z6538 u28 28) u92 92),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨(R Z4116 u60 60),(R (R (R Z7524 u28 28) u92 92) u99 99),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨(R u65 Z854 65),Z5394,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z5835 u60 60),Z1888,Z1888⟩,⟨(R (R Z2875 u117 117) u127 127),Z6756,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4702 u60 60),(R Z7777 u99 99),(R Z4702 u60 60),(R Z4702 u60 60)⟩⟩⟩,⟨⟨⟨Z141,Z4865,Z141,Z141⟩,⟨(R u71 Z1163 71),(R Z5518 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R (R Z6132 u28 28) u92 92),Z2071,Z2071⟩,⟨Z3318,(R (R Z7000 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R Z5019 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),Z5629,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2346 u110 110),Z6370,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3609,Z7282,Z3609,Z3609⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5289,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1735,Z5738,Z1735,Z1735⟩,⟨(R u116 Z2646 116),Z6584,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z4364 u60 60),(R (R Z7594 u28 28) u92 92),(R Z4364 u60 60),(R Z4364 u60 60)⟩⟩,⟨⟨(R u84 Z902 84),(R Z5411 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1925,(R Z5857 u117 117),Z1925,Z1925⟩,⟨Z2920,(R Z6787 u80 80),Z2920,Z2920⟩,Z4748⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4896 u60 60),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1210,(R (R Z5540 u60 60) u93 93),Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z6200,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z7063,Z3373,Z3373⟩⟩,⟨⟨Z472,Z5048,Z472,Z472⟩,⟨Z1557,(R Z5647 u117 117),Z1557,Z1557⟩,⟨(R Z2451 u127 127),(R Z6424 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3696,(R (R Z7357 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨Z683,(R Z5328 u93 93),Z683,Z683⟩,⟨Z1761,Z5769,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6650 u99 99),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z4476,Z7655,Z4476,Z4476⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5429 u60 60) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1966,Z5956,Z1966,Z1966⟩,⟨(R u121 Z2953 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35414 ok35414)
